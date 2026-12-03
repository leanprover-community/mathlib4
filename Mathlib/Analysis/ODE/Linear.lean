/-
Copyright (c) 2026 Zhuxuan Xiong. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhuxuan Xiong
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.ODE.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear ODEs with scalar coefficients

This file defines the variation-of-constants formula for the initial value problem
`u' t = p t • u t + q t`, `u t₀ = u₀` in a real Banach space `E`, where `p : ℝ → ℝ` and
`q : ℝ → E` are continuous on a closed interval `Icc a b` and `t₀ ∈ Icc a b`.

## Main definitions and results

* `ODE.linearSolution`: the variation-of-constants formula
  `t ↦ exp (∫ x in t₀..t, p x) • (u₀ + ∫ x in t₀..t, exp (-∫ y in t₀..x, p y) • q x)`.
* `ODE.hasDerivWithinAt_linearSolution`: `ODE.linearSolution p q t₀ u₀` satisfies the ODE on
  `Icc a b`.
* `ODE.isIntegralCurveOn_linearSolution`: `ODE.linearSolution p q t₀ u₀` is an integral curve of
  `fun t x ↦ p t • x + q t` on `Icc a b`.
* `ODE.eqOn_linearSolution_of_hasDerivAt`: any function continuous on `Icc a b` that satisfies the
  ODE on `Ioo a b` agrees with `ODE.linearSolution p q t₀ (u t₀)` on `Icc a b`.
* `ODE.eqOn_linearSolution_iff`: characterization of solutions to the initial value problem on
  `Icc a b` in terms of `ODE.linearSolution`.
* `ODE.linearSolution_restart`: changing the initial time to any `s ∈ Icc a b` gives the same
  function on `Icc a b`.

## Tags

ODE, linear ODE, variation of constants, integrating factor, integral curve
-/

public section

open Set

namespace ODE

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable {a b t₀ s t : ℝ} {p : ℝ → ℝ} {q u : ℝ → E} {u₀ : E}

/-- The variation-of-constants formula for the linear ODE `u' t = p t • u t + q t` with initial
value `u₀` at `t₀`. -/
@[expose] noncomputable def linearSolution (p : ℝ → ℝ) (q : ℝ → E) (t₀ : ℝ)
    (u₀ : E) (t : ℝ) : E :=
  Real.exp (∫ x in t₀..t, p x) •
    (u₀ + ∫ x in t₀..t, Real.exp (-(∫ y in t₀..x, p y)) • q x)

@[simp] theorem linearSolution_apply_initial : linearSolution p q t₀ u₀ t₀ = u₀ := by
  simp [linearSolution]

variable [CompleteSpace E]

private theorem hasDerivWithinAt_primitive {f : ℝ → E} (hf : ContinuousOn f (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (fun x ↦ ∫ y in t₀..x, f y) (f t) (Icc a b) t := by
  have : Fact (t ∈ Icc a b) := ⟨ht⟩
  exact intervalIntegral.integral_hasDerivWithinAt_right
    (hf.mono (uIcc_subset_Icc ht₀ ht)).intervalIntegrable
    (hf.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc t)
    (hf t ht)

/-- If `u` is continuous on `Icc a b` and satisfies `u' t = p t • u t + q t` on `Ioo a b`, then
`u` agrees with `linearSolution p q t₀ (u t₀)` on `Icc a b`. -/
theorem eqOn_linearSolution_of_hasDerivAt (hp : ContinuousOn p (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (ht₀ : t₀ ∈ Icc a b) (hu : ContinuousOn u (Icc a b))
    (hderiv : ∀ t ∈ Ioo a b, HasDerivAt u (p t • u t + q t) t) :
    EqOn u (linearSolution p q t₀ (u t₀)) (Icc a b) := by
  intro t ht
  let P (x : ℝ) : ℝ := ∫ y in t₀..x, p y
  have hP : ContinuousOn P (Icc a b) := fun x hx ↦
    (hasDerivWithinAt_primitive hp ht₀ hx).continuousWithinAt
  have hfactor : ContinuousOn (fun x ↦ Real.exp (-P x)) (Icc a b) :=
    Real.continuous_exp.comp_continuousOn hP.neg
  have hseg := uIcc_subset_Icc ht₀ ht
  have hFTC : ∫ x in t₀..t, Real.exp (-P x) • q x =
      Real.exp (-P t) • u t - Real.exp (-P t₀) • u t₀ := by
    apply intervalIntegral.integral_eq_sub_of_hasDeriv_right ((hfactor.smul hu).mono hseg) _
      ((hfactor.smul hq).mono hseg).intervalIntegrable
    intro x hx
    have hx' : x ∈ Ioo a b :=
      ⟨(le_min ht₀.1 ht.1).trans_lt hx.1, hx.2.trans_le (max_le ht₀.2 ht.2)⟩
    have hd := ((hasDerivWithinAt_primitive hp ht₀ (Ioo_subset_Icc_self hx')).hasDerivAt
      (Icc_mem_nhds hx'.1 hx'.2)).neg.exp.smul (hderiv x hx')
    apply HasDerivAt.hasDerivWithinAt
    convert hd using 1
    simp only [Pi.neg_apply, smul_add, smul_smul, mul_neg, neg_smul]
    abel
  simp only [P, intervalIntegral.integral_same, neg_zero, Real.exp_zero, one_smul] at hFTC
  simp only [linearSolution, hFTC, add_sub_cancel, smul_smul, ← Real.exp_add, add_neg_cancel,
    Real.exp_zero, one_smul]

/-- For `t ∈ Icc a b`, `linearSolution p q t₀ u₀` has derivative
`p t • linearSolution p q t₀ u₀ t + q t` within `Icc a b`. -/
theorem hasDerivWithinAt_linearSolution (hp : ContinuousOn p (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (ht₀ : t₀ ∈ Icc a b) (ht : t ∈ Icc a b) :
    HasDerivWithinAt (linearSolution p q t₀ u₀) (p t • linearSolution p q t₀ u₀ t + q t)
      (Icc a b) t := by
  let P (x : ℝ) : ℝ := ∫ y in t₀..x, p y
  have hP : ContinuousOn P (Icc a b) := fun x hx ↦
    (hasDerivWithinAt_primitive hp ht₀ hx).continuousWithinAt
  have hq' : ContinuousOn (fun x ↦ Real.exp (-P x) • q x) (Icc a b) :=
    (Real.continuous_exp.comp_continuousOn hP.neg).smul hq
  have hd := (hasDerivWithinAt_primitive hp ht₀ ht).exp.smul
    ((hasDerivWithinAt_primitive hq' ht₀ ht).const_add u₀)
  convert hd using 1
  · rfl
  · simp only [linearSolution, P, smul_smul, ← Real.exp_add, add_neg_cancel,
      Real.exp_zero, one_smul]
    rw [mul_comm (p t), add_comm]

/-- `linearSolution p q t₀ u₀` is an integral curve of `fun t x ↦ p t • x + q t` on
`Icc a b`. -/
theorem isIntegralCurveOn_linearSolution (hp : ContinuousOn p (Icc a b))
    (hq : ContinuousOn q (Icc a b)) (ht₀ : t₀ ∈ Icc a b) :
    IsIntegralCurveOn (linearSolution p q t₀ u₀) (fun t x ↦ p t • x + q t) (Icc a b) :=
  fun _ ht ↦ hasDerivWithinAt_linearSolution hp hq ht₀ ht

/-- A function `u` agrees with `linearSolution p q t₀ u₀` on `Icc a b` iff `u t₀ = u₀` and `u`
is an integral curve of `fun t x ↦ p t • x + q t` on `Icc a b`. -/
theorem eqOn_linearSolution_iff (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) :
    EqOn u (linearSolution p q t₀ u₀) (Icc a b) ↔
      u t₀ = u₀ ∧ IsIntegralCurveOn u (fun t x ↦ p t • x + q t) (Icc a b) := by
  constructor
  · intro heq
    refine ⟨(heq ht₀).trans linearSolution_apply_initial, fun t ht ↦ ?_⟩
    rw [heq ht]
    exact (hasDerivWithinAt_linearSolution hp hq ht₀ ht).congr (fun _ hx ↦ heq hx) (heq ht)
  · rintro ⟨h₀, hu⟩
    rw [← h₀]
    exact eqOn_linearSolution_of_hasDerivAt hp hq ht₀ hu.continuousOn
      (fun x hx ↦ (hu x (Ioo_subset_Icc_self hx)).hasDerivAt (Icc_mem_nhds hx.1 hx.2))

/-- Restarting `linearSolution` at any point `s ∈ Icc a b` yields the same function on
`Icc a b`. -/
theorem linearSolution_restart (hp : ContinuousOn p (Icc a b)) (hq : ContinuousOn q (Icc a b))
    (ht₀ : t₀ ∈ Icc a b) (hs : s ∈ Icc a b) :
    EqOn (linearSolution p q s (linearSolution p q t₀ u₀ s)) (linearSolution p q t₀ u₀)
      (Icc a b) :=
  ((eqOn_linearSolution_iff hp hq hs).2
    ⟨rfl, isIntegralCurveOn_linearSolution hp hq ht₀⟩).symm

end ODE
