/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.Calculus.FDeriv.Pow

/-!
# The Mean Value Property of Complex Differentiable Functions

This file established the classic mean value properties of complex differentiable functions,
computing the value of a function at the center of a circle as a circle average. It also provides
generalized versions that computing the value of a function at arbitrary points of a disk as circle
averages over suitable weighted functions.
-/

public section

open Complex Metric Real Set

variable
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {f : ℂ → E} {R : ℝ} {c w : ℂ} {s : Set ℂ}

/-!
## Generalized Mean Value Properties

For a complex differentiable function `f`, the theorems in this section compute values of `f` in the
interior of a disk as circle averages of a weighted function.
-/

/--
The *Generalized Mean Value Property* of complex differentiable functions: If `f : ℂ → E` is
continuous on a closed disc of radius `R` and center `c`, and is complex differentiable at all but
countably many points of its interior, then for every point `w` in the disk, the circle average
`circleAverage (fun z ↦ ((z - c) * (z - w)⁻¹) • f z) c R` equals `f w`.
-/
theorem circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable (hs : s.Countable)
    (h₁f : ContinuousOn f (closedBall c |R|)) (h₂f : ∀ z ∈ ball c |R| \ s, DifferentiableAt ℂ f z)
    (hw : w ∈ ball c |R|) :
    circleAverage (fun z ↦ ((z - c) / (z - w)) • f z) c R = f w := by
  rw [← circleAverage_abs_radius]
  rcases le_or_gt |R| 0 with hR | hR
  · simp_all [ball_eq_empty.2 hR]
  calc circleAverage (fun z ↦ ((z - c) * (z - w)⁻¹) • f z) c |R|
  _ = (2 * π * I)⁻¹ • (∮ z in C(c, |R|), (z - w)⁻¹ • f z) := by
    simp only [circleAverage_eq_circleIntegral hR.ne', mul_inv_rev, inv_I, neg_mul, neg_smul,
      neg_inj, ne_eq, mul_eq_zero, I_ne_zero, inv_eq_zero, ofReal_eq_zero, pi_ne_zero,
      OfNat.ofNat_ne_zero, or_self, not_false_eq_true, smul_right_inj]
    apply circleIntegral.integral_congr hR.le
    intro z hz
    match_scalars
    have : z - c ≠ 0 := by grind [ne_of_mem_sphere]
    grind
  _ = f w := by
    rw [circleIntegral_sub_inv_smul_of_differentiable_on_off_countable hs hw h₁f h₂f]
    match_scalars
    simp [field]

/--
The *Generalized Mean Value Property* of complex differentiable functions: If `f : ℂ → E` is
complex differentiable at all points of a closed disc of radius `R` and center `c`, then for every
point `w` in the disk, the circle average `circleAverage (fun z ↦ ((z - c) * (z - w)⁻¹) • f z) c R`
equals `f w`.
-/
theorem DiffContOnCl.circleAverage_smul_div (hf : DiffContOnCl ℂ f (ball c |R|))
    (hw : w ∈ ball c |R|) :
    circleAverage (fun z ↦ ((z - c) / (z - w)) • f z) c R = f w := by
  by_cases hR : |R| ≤ 0
  · simp_all [ball_eq_empty.2 hR]
  apply circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable countable_empty _ _ hw
  · simpa [← closure_ball _ (ne_of_not_ge hR).symm] using hf.continuousOn
  · intro z hz
    rw [sdiff_empty] at hz
    apply (hf.differentiableOn z hz).differentiableAt (isOpen_ball.mem_nhds hz)

/-!
## Classic Mean Value Properties

For a complex differentiable function `f`, the theorems in this section compute value of `f` at the
center of a circle as a circle average of the function. This specializes the generalized mean value
properties discussed in the previous section.
-/

/--
The *Mean Value Property* of complex differentiable functions: If `f : ℂ → E` is continuous on a
closed disc of radius `R` and center `c`, and is complex differentiable at all but countably many
points of its interior, then the circle average `circleAverage f c R` equals `f c`.
-/
theorem circleAverage_of_differentiable_on_off_countable (hs : s.Countable)
    (h₁f : ContinuousOn f (closedBall c |R|)) (h₂f : ∀ z ∈ ball c |R| \ s, DifferentiableAt ℂ f z) :
    circleAverage f c R = f c := by
  by_cases hR : R = 0
  · simp [hR]
  · rw [← circleAverage_sub_sub_inv_smul_of_differentiable_on_off_countable hs h₁f h₂f (by aesop)]
    apply circleAverage_congr_sphere fun z hz ↦ ?_
    have : z - c ≠ 0 := by grind [ne_of_mem_sphere]
    simp_all

/--
The *Mean Value Property* of complex differentiable functions: If `f : ℂ → E` is complex
differentiable at all points of a closed disc of radius `R` and center `c`, then the circle average
`circleAverage f c R` equals `f c`.
-/
theorem DiffContOnCl.circleAverage (hf : DiffContOnCl ℂ f (ball c |R|)) :
    circleAverage f c R = f c := by
  by_cases hR : R = 0
  · simp [hR]
  · rw [← circleAverage_smul_div hf (by aesop)]
    apply circleAverage_congr_sphere fun z hz ↦ ?_
    have : z - c ≠ 0 := by grind [ne_of_mem_sphere]
    simp_all

/-- Cauchy's formula for the derivatives of a differentiable function at the center of a ball
expressed in terms of `circleAverage`. -/
theorem DiffContOnCl.circleAverage_one_div_sub_center_pow_smul (n : ℕ)
    (hf : DiffContOnCl ℂ f (ball c R)) (hR : 0 < R) :
    Real.circleAverage (fun z ↦ (1 / (z - c) ^ n) • f z) c R
      = ((1 : ℂ) / n.factorial) • iteratedDeriv n f c := by
  rw [circleAverage_eq_circleIntegral hR.ne', inv_smul_eq_iff₀ (by simp)]
  convert hf.circleIntegral_one_div_sub_center_pow_smul hR n using 1
  · simp [pow_succ, smul_smul]
  · rw [smul_smul]
    field_simp

open scoped ComplexConjugate Nat in
/-- Replacing `f` by `conj f` in Cauchy's formula gives an integral which evaluates to `0`.
The proof expresses the average as the conjugate of an average of a differentiable function. -/
theorem DiffContOnCl.circleAverage_one_div_sub_center_pow_smul_conj {f : ℂ → ℂ} {n : ℕ} (hR : 0 < R)
    (hf : DiffContOnCl ℂ f (ball c R)) (hn : n ≠ 0) :
    Real.circleAverage (fun z ↦ (1 / (z - c) ^ n) • conj (f z)) c R = 0 := by
  calc
  _ = Real.circleAverage (fun z ↦ (1 / ((R : ℂ) ^ 2) ^ n) • conj (f z * (z - c) ^ n)) c R := by
    refine circleAverage_congr_sphere fun z hz ↦ ?_
    simp only [map_mul, map_pow, smul_eq_mul]
    suffices conj (z - c) = R ^ 2 / (z - c) by
      rw [this, div_pow]
      field [pow_ne_zero _ (ofReal_ne_zero.mpr hR.ne')]
    simp only [abs_of_pos hR, mem_sphere_iff_norm] at hz
    rw [eq_div_iff (fun _ ↦ (by simp_all)), mul_comm, mul_conj, normSq_eq_norm_sq, hz, ofReal_pow]
  _ = (1 / ((R : ℂ) ^ 2) ^ n) * Real.circleAverage (fun z ↦ conj (f z * (z - c) ^ n)) c R := by
    rw [circleAverage_fun_smul, smul_eq_mul]
  _ = (1 / ((R : ℂ) ^ 2) ^ n) * conj (Real.circleAverage (fun z ↦ f z * (z - c) ^ n) c R) := by
    rw [circleAverage_fun_conj]
    refine ContinuousOn.circleIntegrable hR.le ?_
    exact (hf.continuousOn_ball.mono sphere_subset_closedBall).mul (by fun_prop)
  _ = _ := by
    rw [DiffContOnCl.circleAverage, sub_self, zero_pow hn, mul_zero, map_zero, mul_zero]
    rw [abs_of_pos hR]
    exact DiffContOnCl.mk_ball (hf.differentiableOn.mul (by fun_prop))
      (hf.continuousOn_ball.mul (by fun_prop))
