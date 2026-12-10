/-
Copyright (c) 2026 Zhuxuan Xiong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuxuan Xiong
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# The screened Dirichlet problem on an interval

`ODE.screenedDirichletSolution` solves `u'' - c * u = f` with prescribed endpoint values
when `c > 0`, `a < b` and `f` is continuous on `[a, b]`. The formula combines the solution
with zero initial derivative and a homogeneous correction at the right endpoint.

The solution is unique on `[a, b]`, antitone in the source and monotone in the endpoint values.
-/

public section

open MeasureTheory Set
open scoped Topology

namespace ODE

variable {a b c x va vb : ℝ} {f : ℝ → ℝ}

-- Keep the formula differentiable at the endpoints without requiring continuity of `f` outside.
private def extendSource (a b : ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ := f (max a (min b x))

private theorem extendSource_eq (hx : x ∈ Icc a b) : extendSource a b f x = f x := by
  rw [extendSource, min_eq_right hx.2, max_eq_right hx.1]

private theorem continuous_extendSource (hf : ContinuousOn f (Icc a b)) :
    Continuous (extendSource a b f) := by
  by_cases hab : a ≤ b
  · exact hf.comp_continuous (continuous_const.max (continuous_const.min continuous_id))
      (fun t ↦ ⟨le_max_left _ _, max_le hab (min_le_left _ _)⟩)
  · convert (continuous_const : Continuous (fun _ : ℝ ↦ f a)) using 1
    funext t
    rw [extendSource, max_eq_left ((min_le_left b t).trans (le_of_not_ge hab))]

private noncomputable def initialSolution (a k : ℝ) (g : ℝ → ℝ) (va : ℝ) (x : ℝ) : ℝ :=
  Real.cosh (k * (x - a)) * (va - (∫ t in a..x, Real.sinh (k * (t - a)) * g t) / k) +
    Real.sinh (k * (x - a)) * ((∫ t in a..x, Real.cosh (k * (t - a)) * g t) / k)

/-- The Dirichlet solution of `u'' - c * u = f`. For `k = √c > 0`, the particular solution
is the integral from `a` to `x` of `sinh (k * (x - t)) * f t / k`, with `f` extended by
its endpoint values. The `cosh` and `sinh` terms impose the left and right endpoint values. -/
noncomputable def screenedDirichletSolution (a b c : ℝ) (f : ℝ → ℝ) (va vb x : ℝ) : ℝ :=
  let k := Real.sqrt c
  let v := initialSolution a k (extendSource a b f) va
  v x + (vb - v b) / Real.sinh (k * (b - a)) * Real.sinh (k * (x - a))

@[simp] theorem screenedDirichletSolution_left :
    screenedDirichletSolution a b c f va vb a = va := by
  simp [screenedDirichletSolution, initialSolution]

@[simp] theorem screenedDirichletSolution_right (hc : 0 < c) (hab : a ≠ b) :
    screenedDirichletSolution a b c f va vb b = vb := by
  have h := Real.sinh_ne_zero.mpr
    (mul_ne_zero (Real.sqrt_pos.mpr hc).ne' (sub_ne_zero.mpr hab.symm))
  simp [screenedDirichletSolution, div_mul_cancel₀ _ h]

private theorem hasDerivAt_integral {g : ℝ → ℝ} (hg : Continuous g) :
    HasDerivAt (fun y ↦ ∫ t in a..y, g t) (g x) x :=
  intervalIntegral.integral_hasDerivAt_right (hg.intervalIntegrable _ _)
    (hg.stronglyMeasurableAtFilter _ _) hg.continuousAt

private theorem hasDerivAt_add_correction {g : ℝ → ℝ} (hg : Continuous g) (k d : ℝ) :
    HasDerivAt (fun y ↦ initialSolution a k g va y + d * Real.sinh (k * (y - a)))
      (k * (Real.sinh (k * (x - a)) *
        (va - (∫ t in a..x, Real.sinh (k * (t - a)) * g t) / k) +
        Real.cosh (k * (x - a)) * ((∫ t in a..x, Real.cosh (k * (t - a)) * g t) / k + d))) x := by
  have hlin : HasDerivAt (fun y ↦ k * (y - a)) k x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul k
  have hs := hasDerivAt_integral (a := a) (x := x)
    (g := fun y ↦ Real.sinh (k * (y - a)) * g y) (by fun_prop)
  have hc := hasDerivAt_integral (a := a) (x := x)
    (g := fun y ↦ Real.cosh (k * (y - a)) * g y) (by fun_prop)
  apply (((hlin.cosh.mul ((hs.div_const k).const_sub va)).add
    (hlin.sinh.mul (hc.div_const k))).add (hlin.sinh.const_mul d)).congr_deriv
  ring

private theorem hasDerivAt_deriv_add_correction {g : ℝ → ℝ} (hg : Continuous g)
    (k d : ℝ) (hk : k ≠ 0) :
    HasDerivAt (deriv (fun y ↦ initialSolution a k g va y + d * Real.sinh (k * (y - a))))
      (g x + k ^ 2 * (initialSolution a k g va x + d * Real.sinh (k * (x - a)))) x := by
  simp only [show deriv (fun y ↦ initialSolution a k g va y + d * Real.sinh (k * (y - a))) = _
    from funext (fun y ↦ (hasDerivAt_add_correction (x := y) hg k d).deriv)]
  have hlin : HasDerivAt (fun y ↦ k * (y - a)) k x := by
    simpa using ((hasDerivAt_id x).sub_const a).const_mul k
  have hs := hasDerivAt_integral (a := a) (x := x)
    (g := fun y ↦ Real.sinh (k * (y - a)) * g y) (by fun_prop)
  have hc := hasDerivAt_integral (a := a) (x := x)
    (g := fun y ↦ Real.cosh (k * (y - a)) * g y) (by fun_prop)
  apply (((hlin.sinh.mul ((hs.div_const k).const_sub va)).add
    (hlin.cosh.mul ((hc.div_const k).add_const d))).const_mul k).congr_deriv
  unfold initialSolution
  field_simp
  linear_combination g x * Real.cosh_sq_sub_sinh_sq (k * (x - a))

/-- The solution with the source extended by endpoint values is differentiable on the real line. -/
theorem hasDerivAt_screenedDirichletSolution (hf : ContinuousOn f (Icc a b)) :
    HasDerivAt (screenedDirichletSolution a b c f va vb)
      (deriv (screenedDirichletSolution a b c f va vb) x) x := by
  have h := hasDerivAt_add_correction (a := a) (x := x) (va := va) (continuous_extendSource hf)
    (Real.sqrt c) ((vb - initialSolution a (Real.sqrt c) (extendSource a b f) va b) /
      Real.sinh (Real.sqrt c * (b - a)))
  exact h.differentiableAt.hasDerivAt

private theorem differentiableOn_screenedDirichletSolution (hf : ContinuousOn f (Icc a b)) :
    DifferentiableOn ℝ (screenedDirichletSolution a b c f va vb) (Ioo a b) :=
  fun _ _ ↦ (hasDerivAt_screenedDirichletSolution hf).differentiableAt.differentiableWithinAt

/-- The first derivative within the closed Dirichlet interval, including at the endpoints. -/
theorem hasDerivWithinAt_screenedDirichletSolution (hf : ContinuousOn f (Icc a b)) :
    HasDerivWithinAt (screenedDirichletSolution a b c f va vb)
      (deriv (screenedDirichletSolution a b c f va vb) x) (Icc a b) x :=
  (hasDerivAt_screenedDirichletSolution hf).hasDerivWithinAt

/-- The screened Dirichlet solution is continuous on the closed interval. -/
theorem continuousOn_screenedDirichletSolution (hf : ContinuousOn f (Icc a b)) :
    ContinuousOn (screenedDirichletSolution a b c f va vb) (Icc a b) :=
  fun _ _ ↦ (hasDerivWithinAt_screenedDirichletSolution hf).continuousWithinAt

/-- The second derivative satisfies `u'' = f + c * u` on the closed Dirichlet interval. -/
theorem hasDerivAt_deriv_screenedDirichletSolution (hc : 0 < c)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivAt (deriv (screenedDirichletSolution a b c f va vb))
      (f x + c * screenedDirichletSolution a b c f va vb x) x := by
  have h := hasDerivAt_deriv_add_correction (a := a) (x := x) (va := va)
    (continuous_extendSource hf) (Real.sqrt c)
    ((vb - initialSolution a (Real.sqrt c) (extendSource a b f) va b) /
      Real.sinh (Real.sqrt c * (b - a))) (Real.sqrt_pos.mpr hc).ne'
  rwa [Real.sq_sqrt hc.le, extendSource_eq hx] at h

/-- The second derivative within a nondegenerate closed interval, including at the endpoints.

We require `a < b` so that `uniqueDiffOn_Icc` ensures uniqueness of the inner derivative used by
`derivWithin`. On a singleton, `HasDerivWithinAt` holds for every slope, so the restriction excludes
that vacuous case rather than being logically necessary for the conclusion. -/
theorem hasDerivWithinAt_derivWithin_screenedDirichletSolution (hc : 0 < c) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    HasDerivWithinAt (derivWithin (screenedDirichletSolution a b c f va vb) (Icc a b))
      (f x + c * screenedDirichletSolution a b c f va vb x) (Icc a b) x :=
  (hasDerivAt_deriv_screenedDirichletSolution hc hf hx).hasDerivWithinAt.congr_of_mem
    (fun _ hy ↦ (hasDerivWithinAt_screenedDirichletSolution hf).derivWithin
      (uniqueDiffOn_Icc hab _ hy)) hx

/-- The screened equation on the closed interval, written using ordinary derivatives. -/
theorem deriv_deriv_screenedDirichletSolution (hc : 0 < c)
    (hf : ContinuousOn f (Icc a b)) (hx : x ∈ Icc a b) :
    deriv (deriv (screenedDirichletSolution a b c f va vb)) x -
      c * screenedDirichletSolution a b c f va vb x = f x := by
  rw [(hasDerivAt_deriv_screenedDirichletSolution hc hf hx).deriv, add_sub_cancel_right]

private theorem nonpos_of_screened_nonneg {w : ℝ → ℝ} (hc : 0 < c)
    (hw : ContinuousOn w (Icc a b))
    (h : ∀ t ∈ Ioo a b, 0 ≤ deriv (deriv w) t - c * w t)
    (ha : w a ≤ 0) (hb : w b ≤ 0) (hx : x ∈ Icc a b) : w x ≤ 0 := by
  by_contra! hpos
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨x, hx⟩ hw
  have hmpos : 0 < w m := hpos.trans_le (hmax hx)
  have hmi : m ∈ Ioo a b := ⟨hm.1.lt_of_ne (by rintro rfl; exact ha.not_gt hmpos),
    hm.2.lt_of_ne (by rintro rfl; exact hb.not_gt hmpos)⟩
  have hp : ∀ᶠ t in 𝓝 m, t ∈ Ioo a b ∧ 0 < w t :=
    Filter.Eventually.and (Ioo_mem_nhds hmi.1 hmi.2)
      (Filter.Tendsto.eventually_const_lt hmpos
        ((hw m hm).continuousAt (Icc_mem_nhds hmi.1 hmi.2)))
  obtain ⟨ε, hε, hball⟩ := Metric.mem_nhds_iff.mp hp
  have hsub : Ioo (m - ε) (m + ε) ⊆ {t | t ∈ Ioo a b ∧ 0 < w t} := by
    intro t ht
    apply hball
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [ht.1], by linarith [ht.2]⟩
  have hconv := strictConvexOn_of_deriv2_pos (convex_Ioo (m - ε) (m + ε))
    (hw.mono fun _ ht ↦ Ioo_subset_Icc_self (hsub ht).1) (by
      intro t ht
      rw [interior_Ioo] at ht
      have ht' := hsub ht
      exact (mul_pos hc ht'.2).trans_le (le_of_sub_nonneg (h t ht'.1)))
  have hleft : m - ε / 2 ∈ Ioo (m - ε) (m + ε) := ⟨by linarith, by linarith⟩
  have hright : m + ε / 2 ∈ Ioo (m - ε) (m + ε) := ⟨by linarith, by linarith⟩
  have hmid := hconv.2 hleft hright (by linarith : m - ε / 2 ≠ m + ε / 2)
    (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num)
  simp only [smul_eq_mul] at hmid
  rw [show (1 / 2 : ℝ) * (m - ε / 2) + (1 / 2) * (m + ε / 2) = m by ring] at hmid
  have hwl : w (m - ε / 2) ≤ w m := hmax (Ioo_subset_Icc_self (hsub hleft).1)
  have hwr : w (m + ε / 2) ≤ w m := hmax (Ioo_subset_Icc_self (hsub hright).1)
  linarith

private theorem le_of_screened {u v g₁ g₂ : ℝ → ℝ} (hc : 0 < c)
    (hu : ContinuousOn u (Icc a b)) (hv : ContinuousOn v (Icc a b))
    (hu' : DifferentiableOn ℝ u (Ioo a b)) (hv' : DifferentiableOn ℝ v (Ioo a b))
    (hu'' : ∀ t ∈ Ioo a b, HasDerivAt (deriv u) (g₁ t + c * u t) t)
    (hv'' : ∀ t ∈ Ioo a b, HasDerivAt (deriv v) (g₂ t + c * v t) t)
    (hg : ∀ t ∈ Ioo a b, g₂ t ≤ g₁ t) (ha : u a ≤ v a) (hb : u b ≤ v b)
    (hx : x ∈ Icc a b) : u x ≤ v x := by
  refine sub_nonpos.mp (nonpos_of_screened_nonneg (w := fun s ↦ u s - v s) hc
    (hu.sub hv) ?_ (sub_nonpos.mpr ha) (sub_nonpos.mpr hb) hx)
  intro t ht
  have heq : deriv (fun s ↦ u s - v s) =ᶠ[𝓝 t] fun s ↦ deriv u s - deriv v s :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun s hs ↦
      deriv_sub ((hu' s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2))
        ((hv' s hs).differentiableAt (Ioo_mem_nhds hs.1 hs.2))
  rw [(((hu'' t ht).sub (hv'' t ht)).congr_of_eventuallyEq heq).deriv]
  linarith [hg t ht]

/-- The screened Dirichlet solution is antitone in the source and monotone in the endpoint
values. On a singleton interval its value is the prescribed left endpoint value. -/
theorem screenedDirichletSolution_le_screenedDirichletSolution (hc : 0 < c)
    {f₁ f₂ : ℝ → ℝ} {va₁ va₂ vb₁ vb₂ : ℝ}
    (hf₁ : ContinuousOn f₁ (Icc a b)) (hf₂ : ContinuousOn f₂ (Icc a b))
    (hf : ∀ t ∈ Ioo a b, f₂ t ≤ f₁ t) (ha : va₁ ≤ va₂) (hb : vb₁ ≤ vb₂)
    (hx : x ∈ Icc a b) :
    screenedDirichletSolution a b c f₁ va₁ vb₁ x ≤
      screenedDirichletSolution a b c f₂ va₂ vb₂ x := by
  rcases lt_or_eq_of_le (hx.1.trans hx.2) with hab | rfl
  · refine le_of_screened hc (continuousOn_screenedDirichletSolution hf₁)
      (continuousOn_screenedDirichletSolution hf₂)
      (differentiableOn_screenedDirichletSolution hf₁)
      (differentiableOn_screenedDirichletSolution hf₂)
      (fun _ ht ↦ hasDerivAt_deriv_screenedDirichletSolution hc hf₁ (Ioo_subset_Icc_self ht))
      (fun _ ht ↦ hasDerivAt_deriv_screenedDirichletSolution hc hf₂ (Ioo_subset_Icc_self ht)) hf
      (by simpa using ha) (by simpa [hc, hab.ne] using hb) hx
  · obtain rfl : x = a := le_antisymm hx.2 hx.1
    simpa using ha

/-- A function continuous on the closed interval, solving the screened equation in the interior
and attaining the given endpoint values, agrees with the screened Dirichlet solution there. -/
theorem eqOn_screenedDirichletSolution (hc : 0 < c) (hf : ContinuousOn f (Icc a b))
    {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) (hu' : DifferentiableOn ℝ u (Ioo a b))
    (hu'' : ∀ t ∈ Ioo a b, HasDerivAt (deriv u) (f t + c * u t) t)
    (ha : u a = va) (hb : u b = vb) :
    EqOn u (screenedDirichletSolution a b c f va vb) (Icc a b) := by
  intro t ht
  rcases lt_or_eq_of_le (ht.1.trans ht.2) with hab | rfl
  · have hv := continuousOn_screenedDirichletSolution (c := c) (va := va) (vb := vb) hf
    have hv' := differentiableOn_screenedDirichletSolution (c := c) (va := va) (vb := vb) hf
    have hv'' (s : ℝ) (hs : s ∈ Ioo a b) :=
      hasDerivAt_deriv_screenedDirichletSolution (va := va) (vb := vb) hc hf
        (Ioo_subset_Icc_self hs)
    have hleft : u a = screenedDirichletSolution a b c f va vb a := by simpa using ha
    have hright : u b = screenedDirichletSolution a b c f va vb b := by simpa [hc, hab.ne] using hb
    exact le_antisymm
      (le_of_screened hc hu hv hu' hv' hu'' hv'' (fun _ _ ↦ le_rfl) hleft.le hright.le ht)
      (le_of_screened hc hv hu hv' hu' hv'' hu'' (fun _ _ ↦ le_rfl) hleft.ge hright.ge ht)
  · obtain rfl : t = a := le_antisymm ht.2 ht.1
    simpa using ha

/-- On a nondegenerate interval, the equation in the interior and the endpoint values
characterize the screened Dirichlet solution among functions continuous on the closed interval. -/
theorem eqOn_screenedDirichletSolution_iff (hc : 0 < c) (hab : a < b)
    (hf : ContinuousOn f (Icc a b)) {u : ℝ → ℝ} (hu : ContinuousOn u (Icc a b)) :
    EqOn u (screenedDirichletSolution a b c f va vb) (Icc a b) ↔
      DifferentiableOn ℝ u (Ioo a b) ∧
        (∀ t ∈ Ioo a b, HasDerivAt (deriv u) (f t + c * u t) t) ∧ u a = va ∧ u b = vb := by
  refine ⟨fun h ↦ ?_, fun ⟨hd, hdd, ha, hb⟩ ↦
    eqOn_screenedDirichletSolution hc hf hu hd hdd ha hb⟩
  have heq (t : ℝ) (ht : t ∈ Ioo a b) : u =ᶠ[𝓝 t] screenedDirichletSolution a b c f va vb :=
    Filter.mem_of_superset (Ioo_mem_nhds ht.1 ht.2) fun _ hs ↦ h (Ioo_subset_Icc_self hs)
  refine ⟨fun t ht ↦ ?_, fun t ht ↦ ?_, ?_, ?_⟩
  · have hd := (hasDerivAt_screenedDirichletSolution hf).congr_of_eventuallyEq (heq t ht)
    exact hd.differentiableAt.differentiableWithinAt
  · rw [h (Ioo_subset_Icc_self ht)]
    exact (hasDerivAt_deriv_screenedDirichletSolution hc hf
      (Ioo_subset_Icc_self ht)).congr_of_eventuallyEq (heq t ht).deriv
  · exact (h (left_mem_Icc.mpr hab.le)).trans screenedDirichletSolution_left
  · exact (h (right_mem_Icc.mpr hab.le)).trans (screenedDirichletSolution_right hc hab.ne)

/-- An a priori bound by the largest absolute boundary value plus `M / c`, where `M` bounds
the absolute source in the interior. -/
theorem abs_screenedDirichletSolution_le (hc : 0 < c) (hf : ContinuousOn f (Icc a b))
    {M : ℝ} (hM : 0 ≤ M) (hbound : ∀ t ∈ Ioo a b, |f t| ≤ M) (hx : x ∈ Icc a b) :
    |screenedDirichletSolution a b c f va vb x| ≤ max |va| |vb| + M / c := by
  let K := max |va| |vb| + M / c
  have ha : |va| ≤ K := (le_max_left _ _).trans (le_add_of_nonneg_right (div_nonneg hM hc.le))
  have hb : |vb| ≤ K := (le_max_right _ _).trans (le_add_of_nonneg_right (div_nonneg hM hc.le))
  rcases lt_or_eq_of_le (hx.1.trans hx.2) with hab | rfl
  · have hK : M ≤ c * K := by
      dsimp [K]
      rw [mul_add, mul_comm c (M / c), div_mul_cancel₀ _ hc.ne']
      exact le_add_of_nonneg_left (mul_nonneg hc.le ((abs_nonneg va).trans (le_max_left _ _)))
    have hconst (d t : ℝ) : HasDerivAt (deriv (fun _ : ℝ ↦ d)) (-c * d + c * d) t := by
      simpa using hasDerivAt_const t (0 : ℝ)
    have hu := continuousOn_screenedDirichletSolution (c := c) (va := va) (vb := vb) hf
    have hu' := differentiableOn_screenedDirichletSolution (c := c) (va := va) (vb := vb) hf
    have hu'' (t : ℝ) (ht : t ∈ Ioo a b) :=
      hasDerivAt_deriv_screenedDirichletSolution (va := va) (vb := vb) hc hf
        (Ioo_subset_Icc_self ht)
    change |screenedDirichletSolution a b c f va vb x| ≤ K
    refine abs_le.mpr ⟨?_, ?_⟩
    · exact le_of_screened hc continuousOn_const hu (differentiableOn_const (-K)) hu'
        (fun t _ ↦ hconst (-K) t) hu'' (fun t ht ↦ by linarith [(abs_le.mp (hbound t ht)).2])
        (by simpa only [screenedDirichletSolution_left] using (abs_le.mp ha).1)
        (by simpa only [screenedDirichletSolution_right hc hab.ne] using (abs_le.mp hb).1) hx
    · exact le_of_screened hc hu continuousOn_const hu' (differentiableOn_const K) hu''
        (fun t _ ↦ hconst K t) (fun t ht ↦ by linarith [(abs_le.mp (hbound t ht)).1])
        (by simpa only [screenedDirichletSolution_left] using (abs_le.mp ha).2)
        (by simpa only [screenedDirichletSolution_right hc hab.ne] using (abs_le.mp hb).2) hx
  · obtain rfl : x = a := le_antisymm hx.2 hx.1
    simpa using ha

end ODE
