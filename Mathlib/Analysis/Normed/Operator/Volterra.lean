/-
Copyright (c) 2026 Zhuxuan Xiong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuxuan Xiong
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Mathlib.Topology.ContinuousMap.Compact

import Mathlib.Analysis.SpecialFunctions.Exponential
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.TypeStar

/-!
# Linear Volterra integral equations

A continuous operator-valued kernel on the triangle `a ≤ s ≤ t ≤ b` defines the
bounded linear operator `Volterra.op` on `C(Set.Icc a b, E)` by integration in `s`.
The norms of its powers are bounded by `(M * (b - a)) ^ n / n!` when the kernel
is bounded by `M`. Hence the Neumann series `Volterra.resolvent` inverts `1 - Volterra.op`
without any smallness condition on the interval or kernel, and `Volterra.solution`
is the unique continuous solution of the equation of the second kind.
-/

public section

noncomputable section

open Set MeasureTheory
open scoped Interval

namespace Volterra

/-- The domain of a Volterra kernel, with the output time as first coordinate. -/
abbrev Triangle (a b : ℝ) := {p : ℝ × ℝ // a ≤ p.2 ∧ p.2 ≤ p.1 ∧ p.1 ≤ b}

instance (a b : ℝ) : CompactSpace (Triangle a b) :=
  isCompact_iff_compactSpace.mp <|
    (isCompact_Icc.prod isCompact_Icc : IsCompact (Icc a b ×ˢ Icc a b)).of_isClosed_subset
      ((isClosed_le continuous_const continuous_snd).inter
        ((isClosed_le continuous_snd continuous_fst).inter
          (isClosed_le continuous_fst continuous_const)))
      (fun _ ⟨has, hst, htb⟩ ↦ ⟨⟨has.trans hst, htb⟩, ⟨has, hst.trans htb⟩⟩)

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ℝ}
variable (K : C(Triangle a b, E →L[ℝ] E))

private def clip (t : Icc a b) (s : ℝ) : ℝ := max a (min s t)

private theorem le_clip (t : Icc a b) (s : ℝ) : a ≤ clip t s := le_max_left ..

private theorem clip_le (t : Icc a b) (s : ℝ) : clip t s ≤ t :=
  max_le t.property.1 (min_le_right ..)

/-- The integrand for `Volterra.op`, extended in the integration variable by clamping it to
`[a, t]`. On `[a, t]` it evaluates the kernel at `(t, s)`. -/
def integrand (u : C(Icc a b, E)) (t : Icc a b) (s : ℝ) : E :=
  K ⟨(t, clip t s), le_clip t s, clip_le t s, t.property.2⟩
    (u ⟨clip t s, le_clip t s, (clip_le t s).trans t.property.2⟩)

theorem integrand_of_mem (u : C(Icc a b, E)) (t : Icc a b) {s : ℝ} (hs : s ∈ Icc a (t : ℝ)) :
    integrand K u t s =
      K ⟨(t, s), hs.1, hs.2, t.property.2⟩ (u ⟨s, hs.1, hs.2.trans t.property.2⟩) := by
  have h : clip t s = s := by simp [clip, min_eq_left hs.2, max_eq_right hs.1]
  simp only [integrand]
  exact congrArg₂ (fun p x ↦ K p (u x))
    (Subtype.ext (Prod.ext rfl h)) (Subtype.ext h)

private theorem continuous_integrand (u : C(Icc a b, E)) :
    Continuous (fun p : Icc a b × ℝ ↦ integrand K u p.1 p.2) := by
  have ht := continuous_subtypeVal.comp (continuous_fst (X := Icc a b) (Y := ℝ))
  have hc : Continuous (fun p : Icc a b × ℝ ↦ clip p.1 p.2) :=
    continuous_const.max (continuous_snd.min ht)
  exact Continuous.clm_apply (K.continuous.comp ((ht.prodMk hc).subtype_mk _))
    (u.continuous.comp (hc.subtype_mk _))

private theorem continuous_integrand_right (u : C(Icc a b, E)) (t : Icc a b) :
    Continuous (integrand K u t) :=
  (continuous_integrand K u).comp (continuous_const.prodMk continuous_id)

private def integralMap : C(Icc a b, E) →ₗ[ℝ] C(Icc a b, E) where
  toFun u := ⟨fun t ↦ ∫ s in a..t, integrand K u t s,
    (intervalIntegral.continuous_parametric_primitive_of_continuous (μ := volume)
      (continuous_integrand K u)).comp (continuous_id.prodMk continuous_subtypeVal)⟩
  map_add' u v := by
    ext t
    change (∫ s in a..t, integrand K (u + v) t s) =
      (∫ s in a..t, integrand K u t s) + ∫ s in a..t, integrand K v t s
    simpa only [integrand, add_apply, map_add] using
      intervalIntegral.integral_add ((continuous_integrand_right K u t).intervalIntegrable a t)
        ((continuous_integrand_right K v t).intervalIntegrable a t)
  map_smul' c u := by
    ext t
    change (∫ s in a..t, integrand K (c • u) t s) = c • ∫ s in a..t, integrand K u t s
    simpa only [integrand, smul_apply, map_smul] using
      intervalIntegral.integral_smul c (f := integrand K u t) (a := a) (b := t) (μ := volume)

private theorem norm_integralMap_le {M : ℝ} (hM : ∀ p, ‖K p‖ ≤ M) (hM₀ : 0 ≤ M)
    (hab : a ≤ b) (u : C(Icc a b, E)) : ‖integralMap K u‖ ≤ M * (b - a) * ‖u‖ := by
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  change ‖∫ s in a..t, integrand K u t s‖ ≤ M * (b - a) * ‖u‖
  calc
    _ ≤ (M * ‖u‖) * |(t : ℝ) - a| := by
      apply intervalIntegral.norm_integral_le_of_norm_le_const
      intro s _
      exact (ContinuousLinearMap.le_opNorm _ _).trans
        (mul_le_mul (hM _) (ContinuousMap.norm_coe_le_norm u _) (norm_nonneg _) hM₀)
    _ ≤ M * (b - a) * ‖u‖ := by
      rw [abs_of_nonneg (sub_nonneg.mpr t.property.1), mul_right_comm M]
      gcongr
      exact t.property.2

/-- The bounded linear Volterra operator with kernel `K` on the ordered interval `[a, b]`. -/
def op (hab : a ≤ b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  (integralMap K).mkContinuous (‖K‖ * (b - a))
    (norm_integralMap_le K (ContinuousMap.norm_coe_le_norm K) (norm_nonneg K) hab)

theorem op_apply (hab : a ≤ b) (u : C(Icc a b, E)) (t : Icc a b) :
    op K hab u t = ∫ s in a..t, integrand K u t s := by rfl

variable {K} (hab : a ≤ b) {M : ℝ} (hM : ∀ p, ‖K p‖ ≤ M)

include hab hM in
private theorem bound_nonneg : 0 ≤ M :=
  (norm_nonneg _).trans (hM ⟨(a, a), le_rfl, le_rfl, hab⟩)

include hM in
theorem norm_op_apply_le (u : C(Icc a b, E)) :
    ‖op K hab u‖ ≤ M * (b - a) * ‖u‖ :=
  norm_integralMap_le K hM (bound_nonneg hab hM) hab u

include hM in
theorem norm_op_le : ‖op K hab‖ ≤ M * (b - a) :=
  (op K hab).opNorm_le_bound (mul_nonneg (bound_nonneg hab hM) (sub_nonneg.mpr hab))
    (norm_op_apply_le hab hM)

include hM in
/-- Pointwise factorial bound for the iterates of the Volterra operator. -/
theorem norm_op_pow_apply_apply_le (u : C(Icc a b, E)) (n : ℕ) (t : Icc a b) :
    ‖((op K hab ^ n) u) t‖ ≤ ‖u‖ * (M * ((t : ℝ) - a)) ^ n / n.factorial := by
  induction n generalizing t with
  | zero => simpa using ContinuousMap.norm_coe_le_norm u t
  | succ n ih =>
    let v := (op K hab ^ n) u
    let c := M * (‖u‖ * M ^ n / (n.factorial : ℝ))
    have hc : Continuous (fun s : ℝ ↦ c * (s - a) ^ n) := by fun_prop
    rw [pow_succ', ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply, op_apply]
    calc
      _ ≤ ∫ s in a..t, ‖integrand K v t s‖ :=
        intervalIntegral.norm_integral_le_integral_norm t.property.1
      _ ≤ ∫ s in a..t, c * (s - a) ^ n :=
        intervalIntegral.integral_mono_on t.property.1
          ((continuous_integrand_right K v t).norm.intervalIntegrable a t)
          (hc.intervalIntegrable a t)
          (fun s hs ↦ by
            rw [integrand_of_mem K v t hs]
            calc
              _ ≤ M * (‖u‖ * (M * (s - a)) ^ n / (n.factorial : ℝ)) :=
                (ContinuousLinearMap.le_opNorm _ _).trans
                  (mul_le_mul (hM _) (ih _) (norm_nonneg _) (bound_nonneg hab hM))
              _ = c * (s - a) ^ n := by rw [mul_pow]; dsimp [c]; ring)
      _ = _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_comp_sub_right (fun s : ℝ ↦ s ^ n) a,
          sub_self, integral_pow, zero_pow (Nat.succ_ne_zero n), sub_zero,
          Nat.factorial_succ, Nat.cast_mul, Nat.cast_succ, mul_pow, pow_succ M]
        dsimp [c]
        field_simp

include hM in
/-- The supremum norm bound for the iterates on a continuous function. -/
theorem norm_op_pow_apply_le (u : C(Icc a b, E)) (n : ℕ) :
    ‖(op K hab ^ n) u‖ ≤ ‖u‖ * (M * (b - a)) ^ n / n.factorial := by
  have hM₀ := bound_nonneg hab hM
  apply (ContinuousMap.norm_le _ (by positivity)).2
  intro t
  refine (norm_op_pow_apply_apply_le hab hM u n t).trans ?_
  gcongr
  · exact mul_nonneg hM₀ (sub_nonneg.mpr t.property.1)
  · exact t.property.2

include hM in
/-- The factorial bound on the operator norms of the powers. -/
theorem norm_op_pow_le (n : ℕ) : ‖op K hab ^ n‖ ≤ (M * (b - a)) ^ n / n.factorial := by
  have := bound_nonneg hab hM
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro u
  simpa only [mul_div_assoc, mul_comm _ ‖u‖] using norm_op_pow_apply_le hab hM u n

/-- The powers of the Volterra operator are absolutely summable in operator norm. -/
theorem summable_norm_op_pow : Summable (fun n : ℕ ↦ ‖op K hab ^ n‖) :=
  (Real.summable_pow_div_factorial _).of_nonneg_of_le (fun n ↦ norm_nonneg (op K hab ^ n))
    (norm_op_pow_le hab (ContinuousMap.norm_coe_le_norm K))

theorem summable_op_pow [CompleteSpace E] : Summable (fun n : ℕ ↦ op K hab ^ n) := by
  have : CompleteSpace C(Icc a b, E) := inferInstance
  exact Summable.of_norm (f := fun n : ℕ ↦ op K hab ^ n) (summable_norm_op_pow hab)

variable (K) in
/-- The Neumann series for the inverse of `1 - Volterra.op`. -/
def resolvent (hab : a ≤ b) : C(Icc a b, E) →L[ℝ] C(Icc a b, E) :=
  ∑' n : ℕ, op K hab ^ n

section CompleteSpace

variable [CompleteSpace E]

@[simp] theorem one_sub_op_mul_resolvent : (1 - op K hab) * resolvent K hab = 1 := by
  have : IsTopologicalRing (C(Icc a b, E) →L[ℝ] C(Icc a b, E)) :=
    NonUnitalSeminormedRing.toIsTopologicalRing (α := C(Icc a b, E) →L[ℝ] C(Icc a b, E))
  exact Summable.one_sub_mul_tsum_pow (x := op K hab) (summable_op_pow hab)

@[simp] theorem resolvent_mul_one_sub_op : resolvent K hab * (1 - op K hab) = 1 := by
  have : IsTopologicalRing (C(Icc a b, E) →L[ℝ] C(Icc a b, E)) :=
    NonUnitalSeminormedRing.toIsTopologicalRing (α := C(Icc a b, E) →L[ℝ] C(Icc a b, E))
  exact Summable.tsum_pow_mul_one_sub (x := op K hab) (summable_op_pow hab)

theorem isUnit_one_sub_op : IsUnit (1 - op K hab) :=
  ⟨⟨1 - op K hab, resolvent K hab, one_sub_op_mul_resolvent hab,
    resolvent_mul_one_sub_op hab⟩, rfl⟩

omit [CompleteSpace E] in
include hM in
theorem norm_resolvent_le : ‖resolvent K hab‖ ≤ Real.exp (M * (b - a)) := by
  rw [Real.exp_eq_exp_ℝ]
  exact tsum_of_norm_bounded (f := fun n : ℕ ↦ op K hab ^ n)
    (NormedSpace.expSeries_div_hasSum_exp _) (norm_op_pow_le hab hM)

end CompleteSpace

variable (K) in
/-- The Neumann series solution of the linear Volterra equation with forcing `g`. -/
def solution (hab : a ≤ b) (g : C(Icc a b, E)) : C(Icc a b, E) := resolvent K hab g

section CompleteSpace

variable [CompleteSpace E]

theorem hasSum_op_pow_apply (g : C(Icc a b, E)) :
    HasSum (fun n : ℕ ↦ (op K hab ^ n) g) (solution K hab g) :=
  (ContinuousLinearMap.apply ℝ _ g).hasSum (summable_op_pow (K := K) hab).hasSum

theorem solution_eq_tsum (g : C(Icc a b, E)) :
    solution K hab g = ∑' n : ℕ, (op K hab ^ n) g :=
  (hasSum_op_pow_apply hab g).tsum_eq.symm

theorem solution_eq_add_op (g : C(Icc a b, E)) :
    solution K hab g = g + op K hab (solution K hab g) := by
  have h := DFunLike.congr_fun (one_sub_op_mul_resolvent (K := K) hab) g
  exact eq_add_of_sub_eq (by simpa only [solution, ContinuousLinearMap.mul_def,
    ContinuousLinearMap.comp_apply, sub_apply, one_apply_eq_self] using h)

theorem eq_solution_of_eq_add_op {u g : C(Icc a b, E)} (h : u = g + op K hab u) :
    u = solution K hab g := by
  have h' : (1 - op K hab) u = g := by
    simpa only [sub_apply, one_apply_eq_self] using
      sub_eq_of_eq_add h
  have h'' := DFunLike.congr_fun (resolvent_mul_one_sub_op (K := K) hab) u
  simpa only [solution, ContinuousLinearMap.mul_def, ContinuousLinearMap.comp_apply,
    one_apply_eq_self, h'] using h''.symm

/-- The linear Volterra equation of the second kind has a unique continuous solution. -/
theorem existsUnique_eq_add_op (g : C(Icc a b, E)) :
    ∃! u : C(Icc a b, E), u = g + op K hab u :=
  ⟨solution K hab g, solution_eq_add_op hab g, fun _ ↦ eq_solution_of_eq_add_op hab⟩

include hab in
/-- Pointwise form of existence and uniqueness for the second-kind equation. -/
theorem existsUnique_integral_eq (g : C(Icc a b, E)) :
    ∃! u : C(Icc a b, E), ∀ t : Icc a b, u t = g t + ∫ s in a..t, integrand K u t s := by
  simpa only [DFunLike.ext_iff, add_apply, op_apply] using
    existsUnique_eq_add_op hab g

omit [CompleteSpace E] in
include hM in
theorem norm_solution_le (g : C(Icc a b, E)) :
    ‖solution K hab g‖ ≤ Real.exp (M * (b - a)) * ‖g‖ :=
  ((resolvent K hab).le_opNorm g).trans
    (mul_le_mul_of_nonneg_right (norm_resolvent_le hab hM) (norm_nonneg _))

@[simp] theorem solution_apply_left (g : C(Icc a b, E)) : solution K hab g ⟨a, le_rfl, hab⟩ =
    g ⟨a, le_rfl, hab⟩ := by
  conv_lhs => rw [solution_eq_add_op hab g]
  simp [op_apply]

end CompleteSpace

@[simp] theorem op_zero : op (0 : C(Triangle a b, E →L[ℝ] E)) hab = 0 := by
  ext u t
  simp [op_apply, integrand]

@[simp] theorem op_self (K : C(Triangle a a, E →L[ℝ] E)) : op K le_rfl = 0 := by
  ext u t
  have ht : (t : ℝ) = a := le_antisymm t.property.2 t.property.1
  simp [op_apply, ht]

@[simp] theorem solution_zero (K : C(Triangle a b, E →L[ℝ] E)) : solution K hab 0 = 0 :=
  map_zero _

@[simp] theorem solution_zero_kernel [CompleteSpace E] (g : C(Icc a b, E)) :
    solution (0 : C(Triangle a b, E →L[ℝ] E)) hab g = g := by
  conv_lhs => rw [solution_eq_add_op hab g]
  simp

@[simp] theorem solution_self [CompleteSpace E] (K : C(Triangle a a, E →L[ℝ] E))
    (g : C(Icc a a, E)) : solution K le_rfl g = g := by
  conv_lhs => rw [solution_eq_add_op le_rfl g]
  simp

end Volterra
