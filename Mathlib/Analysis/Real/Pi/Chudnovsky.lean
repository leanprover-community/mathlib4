/-
Copyright (c) 2025 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.Tactic.Positivity

meta import Batteries.Data.Float.Rat  -- shake: keep (for `#eval` sanity check)
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan

/-!
# Chudnovsky's formula for π

This file defines the infinite sum in Chudnovsky's formula for computing `π⁻¹`.
It does not (yet!) contain a proof; anyone is welcome to adopt this problem,
but at present we are a long way off.

## Main definitions

* `chudnovskySum`: The infinite sum in Chudnovsky's formula

## Main results

* `summable_chudnovskyTerm`: the series defining `chudnovskySum` converges.

## TODO

* Use this formula to give approximations for `π`.
* Prove the sum equals `π⁻¹`, as stated using `proof_wanted` in
  `Wanted/Analysis/Real/Pi/Chudnovsky.lean`.
* Show that each imaginary quadratic field of class number 1 (corresponding to Heegner numbers)
  gives a Ramanujan type formula, and that this is the formula coming from 163,
  with `j ((1 + √-163) / 2) = -640320^3`, and the other magic constants coming from
  Eisenstein series.

## References

* [Milla, *A detailed proof of the Chudnovsky formula*][Milla_2018]
* [Chen and Glebov, *On Chudnovsky--Ramanujan type formulae*][Chen_Glebov_2018]
-/

@[expose] public section

open scoped Real
open Nat

/-- The numerator of the nth term in Chudnovsky's series -/
def chudnovskyNum (n : ℕ) : ℤ :=
  (-1 : ℤ) ^ n * (6 * n)! * (545140134 * n + 13591409)

/-- The denominator of the nth term in Chudnovsky's series -/
def chudnovskyDenom (n : ℕ) : ℕ :=
  (3 * n)! * (n)! ^ 3 * 640320 ^ (3 * n)

/-- The term at index `n` in Chudnovsky's series for `π⁻¹` -/
def chudnovskyTerm (n : ℕ) : ℚ :=
  chudnovskyNum n / chudnovskyDenom n

/-- The infinite sum in Chudnovsky's formula for `π⁻¹` -/
noncomputable def chudnovskySum : ℝ :=
  12 / (640320 : ℝ) ^ (3 / 2 : ℝ) * ∑' n : ℕ, (chudnovskyTerm n : ℝ)

/-! ### Convergence -/

lemma norm_chudnovskyTerm (n : ℕ) :
    ‖(chudnovskyTerm n : ℝ)‖ =
      (6 * n)! * (545140134 * n + 13591409) / ((3 * n)! * (n)! ^ 3 * 640320 ^ (3 * n)) := by
  simp only [chudnovskyTerm, chudnovskyNum, chudnovskyDenom, Rat.cast_div, Rat.cast_intCast,
    Rat.cast_natCast, Real.norm_eq_abs, abs_div]
  push_cast
  rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul, abs_of_nonneg (by positivity),
    abs_of_nonneg (by positivity), abs_of_nonneg (by positivity)]

/-- The polynomial inequality behind `norm_chudnovskyTerm_succ_le`. -/
private lemma chudnovsky_ratio_aux (x : ℝ) (hx : 0 ≤ x) :
    2 * ((6 * x + 1) * (6 * x + 2) * (6 * x + 3) * (6 * x + 4) * (6 * x + 5) * (6 * x + 6)) *
        (545140134 * (x + 1) + 13591409) ≤
      (545140134 * x + 13591409) *
        ((3 * x + 1) * (3 * x + 2) * (3 * x + 3) * (x + 1) ^ 3 * 640320 ^ 3) := by
  have hL : 545140134 * (x + 1) + 13591409 ≤ 42 * (545140134 * x + 13591409) := by linarith
  have hP : (6 * x + 1) * (6 * x + 2) * (6 * x + 3) * (6 * x + 4) * (6 * x + 5) * (6 * x + 6) ≤
      46656 * (x + 1) ^ 6 := by
    calc _ ≤ (6 * (x + 1)) * (6 * (x + 1)) * (6 * (x + 1)) * (6 * (x + 1)) * (6 * (x + 1)) *
          (6 * (x + 1)) := by
          gcongr <;> linarith
      _ = 46656 * (x + 1) ^ 6 := by ring
  have hQ : (x + 1) ^ 3 ≤ (3 * x + 1) * (3 * x + 2) * (3 * x + 3) := by
    calc (x + 1) ^ 3 = (x + 1) * (x + 1) * (x + 1) := by ring
      _ ≤ _ := by gcongr <;> linarith
  have hL0 : 0 ≤ 545140134 * x + 13591409 := by positivity
  calc _ ≤ 2 * (46656 * (x + 1) ^ 6) * (42 * (545140134 * x + 13591409)) := by
        gcongr
      _ ≤ (545140134 * x + 13591409) * ((x + 1) ^ 3 * (x + 1) ^ 3 * 640320 ^ 3) := by
        rw [show (x + 1) ^ 3 * (x + 1) ^ 3 = (x + 1) ^ 6 by ring]
        nlinarith [pow_nonneg (show (0 : ℝ) ≤ x + 1 by linarith) 6]
      _ ≤ _ := by gcongr

/-- Each term of Chudnovsky's series is at most half the previous one in absolute value
(in fact the ratio tends to `1728 / 640320 ^ 3 ≈ 6.6 × 10⁻¹⁵`). -/
lemma norm_chudnovskyTerm_succ_le (n : ℕ) :
    ‖(chudnovskyTerm (n + 1) : ℝ)‖ ≤ 1 / 2 * ‖(chudnovskyTerm n : ℝ)‖ := by
  rw [norm_chudnovskyTerm, norm_chudnovskyTerm]
  have e6 : (6 * (n + 1))! =
      (6 * n + 1) * (6 * n + 2) * (6 * n + 3) * (6 * n + 4) * (6 * n + 5) * (6 * n + 6) *
        (6 * n)! := by
    rw [show 6 * (n + 1) = 6 * n + 5 + 1 by ring]
    simp only [factorial_succ]
    ring
  have e3 : (3 * (n + 1))! = (3 * n + 1) * (3 * n + 2) * (3 * n + 3) * (3 * n)! := by
    rw [show 3 * (n + 1) = 3 * n + 2 + 1 by ring]
    simp only [factorial_succ]
    ring
  rw [e6, e3, factorial_succ, show 3 * (n + 1) = 3 * n + 3 by ring, pow_add]
  push_cast
  have hc := chudnovsky_ratio_aux n n.cast_nonneg
  rw [div_le_iff₀ (by positivity)]
  field_simp
  refine le_of_mul_le_mul_right ?_ (by positivity : (0 : ℝ) < n + 1)
  linear_combination hc

/-- The series in Chudnovsky's formula converges. -/
theorem summable_chudnovskyTerm : Summable fun n : ℕ ↦ (chudnovskyTerm n : ℝ) :=
  summable_of_ratio_norm_eventually_le (r := 1 / 2) (by norm_num)
    (.of_forall norm_chudnovskyTerm_succ_le)
