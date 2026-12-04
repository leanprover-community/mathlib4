/-
Copyright (c) 2026 Zhuxuan Xiong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuxuan Xiong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Convex.Jensen
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The linear Dirichlet problem on an interval

For a continuous Banach-space-valued function `g` on `[a, b]` with `a < b`,
`ODE.dirichletSolution` solves `u'' = g` with prescribed values at `a` and `b`.
-/

public section

open MeasureTheory Set

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b x : ℝ} {g : ℝ → E} {u₀ u₁ : E}

/-- The Dirichlet solution of `u'' = g`, obtained by adding an affine correction to an
iterated primitive of `g`. -/
@[expose] noncomputable def dirichletSolution (a b : ℝ) (g : ℝ → E) (u₀ u₁ : E) (x : ℝ) : E :=
  let G (t : ℝ) := ∫ y in a..t, ∫ s in a..y, g s
  u₀ + G x + ((x - a) / (b - a)) • (u₁ - u₀ - G b)

@[simp] theorem dirichletSolution_left : dirichletSolution a b g u₀ u₁ a = u₀ := by
  simp [dirichletSolution]

@[simp] theorem dirichletSolution_right (hab : a ≠ b) : dirichletSolution a b g u₀ u₁ b = u₁ := by
  simp only [dirichletSolution, div_self (sub_ne_zero.mpr hab.symm), one_smul]
  abel

variable [CompleteSpace E]

private theorem hasDerivWithinAt_integral (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (fun t ↦ ∫ s in a..t, g s) (g x) (Icc a b) x := by
  let : Fact (x ∈ Icc a b) := ⟨hx⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    ((hg.mono (Icc_subset_Icc_right hx.2)).intervalIntegrable_of_Icc hx.1)
    (hg.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc x) (hg x hx)

/-- The first derivative of the Dirichlet solution within the closed interval, giving
one-sided derivatives at the endpoints when `a < b`. -/
theorem hasDerivWithinAt_dirichletSolution (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (dirichletSolution a b g u₀ u₁)
      ((∫ s in a..x, g s) + (b - a)⁻¹ • (u₁ - u₀ - ∫ y in a..b, ∫ s in a..y, g s))
      (Icc a b) x := by
  have hG := hasDerivWithinAt_integral
    (fun t ht ↦ (hasDerivWithinAt_integral hg ht).continuousWithinAt) hx
  have hlin := ((hasDerivAt_id x).sub_const a).div_const (b - a)
  unfold dirichletSolution
  simpa [id, Pi.add_def] using
    (hG.const_add u₀).add (hlin.hasDerivWithinAt.smul_const
      (u₁ - u₀ - ∫ y in a..b, ∫ s in a..y, g s))

/-- The Dirichlet solution is continuous on the closed interval. -/
theorem continuousOn_dirichletSolution (hg : ContinuousOn g (Icc a b)) :
    ContinuousOn (dirichletSolution a b g u₀ u₁) (Icc a b) :=
  fun _ hx ↦ (hasDerivWithinAt_dirichletSolution hg hx).continuousWithinAt

/-- The first derivative of the Dirichlet solution in the interior. -/
theorem hasDerivAt_dirichletSolution (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (dirichletSolution a b g u₀ u₁)
      ((∫ s in a..x, g s) + (b - a)⁻¹ • (u₁ - u₀ - ∫ y in a..b, ∫ s in a..y, g s)) x :=
  (hasDerivWithinAt_dirichletSolution hg (Ioo_subset_Icc_self hx)).hasDerivAt
    (Icc_mem_nhds hx.1 hx.2)

/-- The second derivative of the Dirichlet solution within a nondegenerate closed interval,
where the first derivative within the interval is unique. -/
theorem hasDerivWithinAt_derivWithin_dirichletSolution (hab : a < b)
    (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (derivWithin (dirichletSolution a b g u₀ u₁) (Icc a b)) (g x) (Icc a b) x :=
  ((hasDerivWithinAt_integral hg hx).add_const
    ((b - a)⁻¹ • (u₁ - u₀ - ∫ y in a..b, ∫ s in a..y, g s))).congr_of_mem
      (fun _ ht ↦ (hasDerivWithinAt_dirichletSolution hg ht).derivWithin
        (uniqueDiffOn_Icc hab _ ht)) hx

/-- In the interior, the second derivative of the Dirichlet solution is the prescribed source. -/
theorem hasDerivAt_deriv_dirichletSolution (hg : ContinuousOn g (Icc a b)) (hx : x ∈ Ioo a b) :
    HasDerivAt (deriv (dirichletSolution a b g u₀ u₁)) (g x) x := by
  have h := (hasDerivWithinAt_derivWithin_dirichletSolution (u₀ := u₀) (u₁ := u₁)
    (hx.1.trans hx.2) hg
    (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2)
  exact h.congr_of_eventuallyEq <| Filter.mem_of_superset (Ioo_mem_nhds hx.1 hx.2) fun _ ht ↦
    (derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)).symm

/-- Uniqueness on a nondegenerate closed interval. No differentiability at the endpoints is
required. -/
theorem eqOn_dirichletSolution (hab : a < b) (hg : ContinuousOn g (Icc a b))
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) (hu' : DifferentiableOn ℝ u (Ioo a b))
    (hu'' : ∀ t ∈ Ioo a b, HasDerivAt (deriv u) (g t) t) (ha : u a = u₀) (hb : u b = u₁) :
    EqOn u (dirichletSolution a b g u₀ u₁) (Icc a b) := by
  let v := dirichletSolution a b g u₀ u₁
  have hv'' : ∀ t ∈ Ioo a b, HasDerivAt (deriv v) (g t) t :=
    fun _ ht ↦ hasDerivAt_deriv_dirichletSolution hg ht
  have hconn := (convex_Ioo a b).isPreconnected
  obtain ⟨c, hc⟩ := IsOpen.exists_eq_add_of_deriv_eq isOpen_Ioo hconn
    (fun t ht ↦ (hu'' t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hv'' t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hu'' t ht).deriv.trans (hv'' t ht).deriv.symm)
  have hlin (t : ℝ) : HasDerivAt (fun y : ℝ ↦ y • c) c t := by
    simpa using (hasDerivAt_id t).smul_const c
  have hw (t : ℝ) (ht : t ∈ Ioo a b) : HasDerivAt (fun y ↦ v y + y • c) (deriv v t + c) t :=
    ((hasDerivAt_dirichletSolution (u₀ := u₀) (u₁ := u₁) hg ht).differentiableAt.hasDerivAt).add
      (hlin t)
  obtain ⟨d, hd⟩ := IsOpen.exists_eq_add_of_deriv_eq isOpen_Ioo hconn hu'
    (fun t ht ↦ (hw t ht).differentiableAt.differentiableWithinAt)
    (fun t ht ↦ (hc ht).trans (hw t ht).deriv.symm)
  have hclosed : EqOn u (fun t ↦ v t + t • c + d) (Icc a b) := by
    have hv : ContinuousOn v (Icc a b) := continuousOn_dirichletSolution hg
    exact hd.of_subset_closure hu
      ((hv.add (continuous_id.smul continuous_const).continuousOn).add_const d)
      Ioo_subset_Icc_self (closure_Ioo hab.ne).ge
  have hleft : a • c + d = 0 := by
    have h := hclosed (left_mem_Icc.mpr hab.le)
    change u a = v a + a • c + d at h
    rw [ha, show v a = u₀ from dirichletSolution_left, add_assoc, eq_comm,
      add_eq_left] at h
    exact h
  have hright : b • c + d = 0 := by
    have h := hclosed (right_mem_Icc.mpr hab.le)
    change u b = v b + b • c + d at h
    rw [hb, show v b = u₁ from dirichletSolution_right hab.ne, add_assoc, eq_comm,
      add_eq_left] at h
    exact h
  have hzero : (b - a) • c = 0 := calc
    (b - a) • c = (b • c + d) - (a • c + d) := by rw [sub_smul, add_sub_add_right_eq_sub]
    _ = 0 := by rw [hleft, hright, sub_zero]
  have hc' := (smul_eq_zero_iff_right (sub_ne_zero.mpr hab.ne')).mp hzero
  have hd' : d = 0 := by simpa [hc'] using hleft
  intro t ht
  simpa [hc', hd'] using hclosed ht

/-- Among functions continuous on a nondegenerate closed interval, the differential equation
and the endpoint values characterize the Dirichlet solution. -/
theorem eqOn_dirichletSolution_iff (hab : a < b) (hg : ContinuousOn g (Icc a b))
    {u : ℝ → E} (hu : ContinuousOn u (Icc a b)) :
    EqOn u (dirichletSolution a b g u₀ u₁) (Icc a b) ↔
      DifferentiableOn ℝ u (Ioo a b) ∧
        (∀ t ∈ Ioo a b, HasDerivAt (deriv u) (g t) t) ∧ u a = u₀ ∧ u b = u₁ := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hdd, ha, hb⟩ ↦ eqOn_dirichletSolution hab hg hu hd hdd ha hb⟩
  have heq (t : ℝ) (ht : t ∈ Ioo a b) : u =ᶠ[nhds t] dirichletSolution a b g u₀ u₁ :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ hy ↦ h (Ioo_subset_Icc_self hy)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · have hd := (hasDerivAt_dirichletSolution hg ht).congr_of_eventuallyEq (heq t ht)
    exact hd.differentiableAt.differentiableWithinAt
  · exact (hasDerivAt_deriv_dirichletSolution hg ht).congr_of_eventuallyEq (heq t ht).deriv
  · exact (h (left_mem_Icc.mpr hab.le)).trans dirichletSolution_left
  · exact (h (right_mem_Icc.mpr hab.le)).trans (dirichletSolution_right hab.ne)

/-- The real-valued Dirichlet solution is antitone in the source and monotone in the endpoint
values. When `a = b`, the comparison reduces to the left endpoint values. -/
theorem dirichletSolution_le_dirichletSolution {g₁ g₂ : ℝ → ℝ} {l₁ l₂ r₁ r₂ : ℝ}
    (hg₁ : ContinuousOn g₁ (Icc a b)) (hg₂ : ContinuousOn g₂ (Icc a b))
    (hg : ∀ t ∈ Ioo a b, g₂ t ≤ g₁ t) (hl : l₁ ≤ l₂) (hr : r₁ ≤ r₂) (hx : x ∈ Icc a b) :
    dirichletSolution a b g₁ l₁ r₁ x ≤ dirichletSolution a b g₂ l₂ r₂ x := by
  rcases lt_or_eq_of_le (hx.1.trans hx.2) with hab | hab
  case inr =>
    subst b
    obtain rfl : x = a := hx.2.antisymm hx.1
    simpa only [dirichletSolution_left] using hl
  let v₁ := dirichletSolution a b g₁ l₁ r₁
  let v₂ := dirichletSolution a b g₂ l₂ r₂
  have hconv : ConvexOn ℝ (Icc a b) (v₁ - v₂) := by
    apply convexOn_of_hasDerivWithinAt2_nonneg (f' := deriv v₁ - deriv v₂) (f'' := g₁ - g₂)
      (convex_Icc a b)
      ((continuousOn_dirichletSolution hg₁).sub (continuousOn_dirichletSolution hg₂))
    · rw [interior_Icc]
      intro t ht
      have hd₁ : HasDerivAt v₁ (deriv v₁ t) t :=
        (hasDerivAt_dirichletSolution (u₀ := l₁) (u₁ := r₁) hg₁ ht).differentiableAt.hasDerivAt
      have hd₂ : HasDerivAt v₂ (deriv v₂ t) t :=
        (hasDerivAt_dirichletSolution (u₀ := l₂) (u₁ := r₂) hg₂ ht).differentiableAt.hasDerivAt
      exact (hd₁.sub hd₂).hasDerivWithinAt
    · rw [interior_Icc]
      intro t ht
      exact ((hasDerivAt_deriv_dirichletSolution hg₁ ht).sub
        (hasDerivAt_deriv_dirichletSolution hg₂ ht)).hasDerivWithinAt
    · simpa only [interior_Icc, Pi.sub_apply, sub_nonneg] using hg
  apply sub_nonpos.mp
  refine (hconv.le_max_of_mem_Icc (left_mem_Icc.mpr hab.le) (right_mem_Icc.mpr hab.le) hx).trans ?_
  simpa [v₁, v₂, hab.ne, max_le_iff, sub_nonpos] using And.intro hl hr

end ODE
