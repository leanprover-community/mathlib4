/-
Copyright (c) 2026 Runtian Zhou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Runtian Zhou
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Pow

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Taylor series bounds for trigonometric functions

## Main statements

* `Real.sum_lt_sin_of_pos` and `Real.sin_lt_sum_of_pos`: for `x > 0`, the partial sum of the
  Taylor series of `sin` with `n` terms is a strict lower bound for `sin x` when `n` is even and
  nonzero, and a strict upper bound when `n` is odd.
* `Real.sum_lt_cos` and `Real.cos_lt_sum`: the same for `cos x` and `x ≠ 0`, where the upper
  bound needs `1 < n`. `Real.cos_le_sum` is the non-strict upper bound, for every `x` and every
  odd `n`.
* `Real.cos_lt_one_sub_sq_div_two_add_pow_four` and `Real.sin_lt_sub_cube_add_pow_five` are the
  low-order corollaries, with their non-strict forms. The matching lower bounds,
  `Real.one_sub_sq_div_two_lt_cos` and `Real.sin_gt_sub_cube`, are in
  `Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean`.

See `Mathlib/Analysis/SpecialFunctions/Trigonometric/Bounds.lean` and
`Mathlib/Analysis/SpecialFunctions/Trigonometric/Basic.lean` for simpler inequalities and
monotonicity results. For bounds on the absolute value of the Taylor remainder when `|x| ≤ 1`, see
`Real.abs_cos_sub_sum_range_le` and `Real.abs_sin_sub_sum_range_le` in
`Mathlib/Analysis/SpecialFunctions/Trigonometric/Series.lean`.

## Implementation notes

The bounds for `x > 0` are statements about the sign of the remainder, proved by induction on
the number of terms: each remainder vanishes at `0`, and up to sign its derivative is the
remainder of the other function of degree one lower. Whether a partial sum is an upper or a
lower bound depends on the parity of its number of terms.

## Tags

sin, cos
-/

public section

open Set
open scoped Nat

/-! ### Bounds by partial sums -/

/-- The derivative of a partial sum of the Taylor series of `sin` is a partial sum for `cos`. -/
private lemma Real.hasDerivAt_sum_sin (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)!)
      (∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i) / (2 * i)!) x := by
  refine .fun_sum fun i _ ↦ ?_
  convert ((hasDerivAt_pow (2 * i + 1) x).const_mul ((-1 : ℝ) ^ i)).div_const ((2 * i + 1)! : ℝ)
    using 1
  push_cast [Nat.factorial_succ]
  field

/-- The derivative of a partial sum of the Taylor series of `cos` is minus a partial sum for
`sin`. -/
private lemma Real.hasDerivAt_sum_cos (n : ℕ) (x : ℝ) :
    HasDerivAt (fun x : ℝ ↦ ∑ i ∈ .range (n + 1), (-1) ^ i * x ^ (2 * i) / (2 * i)!)
      (-∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)!) x := by
  simp_rw [Finset.sum_range_succ' _ n, mul_zero, pow_zero, ← Finset.sum_neg_distrib]
  refine (HasDerivAt.fun_sum fun i _ ↦ ?_).add_const _
  convert ((hasDerivAt_pow (2 * (i + 1)) x).const_mul ((-1 : ℝ) ^ (i + 1))).div_const
    ((2 * (i + 1))! : ℝ) using 1
  push_cast [mul_add, Nat.factorial_succ]
  field

/-- A function that vanishes at `0` and has positive derivative on `(0, ∞)` is positive there. -/
private lemma Real.pos_of_hasDerivAt_pos {f f' : ℝ → ℝ} (hf : ∀ x, HasDerivAt f (f' x) x)
    (h₀ : f 0 = 0) (hf' : ∀ x > 0, 0 < f' x) {x : ℝ} (hx : 0 < x) : 0 < f x := by
  have := strictMonoOn_of_hasDerivWithinAt_pos (convex_Ici 0)
    (fun y _ ↦ (hf y).continuousAt.continuousWithinAt) (fun y _ ↦ (hf y).hasDerivWithinAt)
    (by simpa using hf')
  simpa [h₀] using this self_mem_Ici hx.le hx

/-- The sign of the remainder of `cos` with `n + 2` terms follows from that of `sin` with `n + 1`
terms. -/
private lemma Real.cos_sub_sum_sign (n : ℕ) (h : ∀ x > 0, 0 < (-1) ^ (n + 1) *
      (sin x - ∑ i ∈ .range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)!)) {x : ℝ}
    (hx : 0 < x) :
    0 < (-1) ^ (n + 2) * (cos x - ∑ i ∈ .range (n + 2), (-1) ^ i * x ^ (2 * i) / (2 * i)!) :=
  pos_of_hasDerivAt_pos
    (fun x ↦ ((hasDerivAt_cos x).sub (hasDerivAt_sum_cos (n + 1) x)).const_mul ((-1) ^ (n + 2)))
    (by simp [Finset.sum_range_succ']) (fun x hx ↦ by convert h x hx using 1; ring) hx

/-- For `x > 0`, the difference between `sin x` and the partial sum of its Taylor series over
`Finset.range (n + 1)` has the sign of `(-1) ^ (n + 1)`. -/
private lemma Real.sin_sub_sum_sign (n : ℕ) {x : ℝ} (hx : 0 < x) : 0 < (-1) ^ (n + 1) *
    (sin x - ∑ i ∈ .range (n + 1), (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)!) := by
  induction n generalizing x with
  | zero => simpa using sin_lt hx
  | succ n ih =>
    exact pos_of_hasDerivAt_pos
      (fun x ↦ ((hasDerivAt_sin x).sub (hasDerivAt_sum_sin _ x)).const_mul ((-1) ^ (n + 2)))
      (by simp) (fun _ ↦ cos_sub_sum_sign n fun _ ↦ ih) hx

/-- For `x ≠ 0`, the difference between `cos x` and the partial sum of its Taylor series over
`Finset.range (n + 2)` has the sign of `(-1) ^ (n + 2)`. -/
private lemma Real.cos_sub_sum_sign_of_ne_zero (n : ℕ) {x : ℝ} (hx : x ≠ 0) :
    0 < (-1) ^ (n + 2) * (cos x - ∑ i ∈ .range (n + 2), (-1) ^ i * x ^ (2 * i) / (2 * i)!) := by
  simpa [Even.pow_abs] using
    cos_sub_sum_sign n (fun _ ↦ sin_sub_sum_sign n) (abs_pos.2 hx)

/-- For `x > 0` and even nonzero `n`, the partial sum of the Taylor series of `sin` over
`Finset.range n` is a strict lower bound for `sin x`. -/
theorem Real.sum_lt_sin_of_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    ∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)! < sin x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn0
  simpa [hn.neg_one_pow] using sin_sub_sum_sign m hx

/-- For `x > 0` and odd `n`, the partial sum of the Taylor series of `sin` over `Finset.range n`
is a strict upper bound for `sin x`. -/
theorem Real.sin_lt_sum_of_pos {x : ℝ} (hx : 0 < x) {n : ℕ} (hn : Odd n) :
    sin x < ∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i + 1) / (2 * i + 1)! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.pos.ne'
  simpa [hn.neg_one_pow] using sin_sub_sum_sign m hx

/-- For `x ≠ 0` and even nonzero `n`, the partial sum of the Taylor series of `cos` over
`Finset.range n` is a strict lower bound for `cos x`. -/
theorem Real.sum_lt_cos {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : Even n) (hn0 : n ≠ 0) :
    ∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i) / (2 * i)! < cos x := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' (show 2 ≤ n by grind)
  simpa [hn.neg_one_pow] using cos_sub_sum_sign_of_ne_zero m hx

/-- For `x ≠ 0` and odd `n > 1`, the partial sum of the Taylor series of `cos` over
`Finset.range n` is a strict upper bound for `cos x`.
See `Real.cos_le_sum` for a non-strict version valid for every `x` and every odd `n`. -/
theorem Real.cos_lt_sum {x : ℝ} (hx : x ≠ 0) {n : ℕ} (hn : Odd n) (hn1 : 1 < n) :
    cos x < ∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i) / (2 * i)! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hn1
  simpa [hn.neg_one_pow] using cos_sub_sum_sign_of_ne_zero m hx

/-- For odd `n`, the partial sum of the Taylor series of `cos` over `Finset.range n` is an upper
bound for `cos x`. -/
theorem Real.cos_le_sum (x : ℝ) {n : ℕ} (hn : Odd n) :
    cos x ≤ ∑ i ∈ .range n, (-1) ^ i * x ^ (2 * i) / (2 * i)! := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.pos.ne'
  obtain rfl | hx := eq_or_ne x 0
  · simp [Finset.sum_range_succ']
  obtain rfl | hm := eq_or_ne m 0
  · simpa using cos_le_one x
  · exact (cos_lt_sum hx hn (by lia)).le

/-! ### Low-order corollaries

The matching lower bounds are `Real.one_sub_sq_div_two_lt_cos` and `Real.sin_gt_sub_cube`.
-/

namespace Real

/-- The quartic Taylor polynomial strictly dominates `cos` away from zero.

See `Real.one_sub_sq_div_two_lt_cos` for the matching lower bound and `Real.cos_lt_sum` for the
general bound. -/
theorem cos_lt_one_sub_sq_div_two_add_pow_four {x : ℝ} (hx : x ≠ 0) :
    cos x < 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := cos_lt_sum (n := 3) hx (by decide) (by norm_num)
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The quartic Taylor polynomial dominates `cos`.

See `Real.one_sub_sq_div_two_le_cos` for the matching lower bound and `Real.cos_le_sum` for the
general bound. -/
theorem cos_le_one_sub_sq_div_two_add_pow_four (x : ℝ) : cos x ≤ 1 - x ^ 2 / 2 + x ^ 4 / 24 := by
  have h := cos_le_sum x (n := 3) (by decide)
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The quintic Taylor polynomial strictly dominates `sin` on `(0, ∞)`. Unlike the `cos` bound this
is one-sided: both sides are odd, so the inequality reverses for `x < 0`.

See `Real.sin_gt_sub_cube` for the matching lower bound and `Real.sin_lt_sum_of_pos` for the
general bound. -/
theorem sin_lt_sub_cube_add_pow_five {x : ℝ} (hx : 0 < x) :
    sin x < x - x ^ 3 / 6 + x ^ 5 / 120 := by
  have h := sin_lt_sum_of_pos (n := 3) hx (by decide)
  norm_num [Finset.sum_range_succ] at h
  linarith

/-- The quintic Taylor polynomial dominates `sin` on `[0, ∞)`.

See `Real.sin_ge_sub_cube` for the matching lower bound. -/
theorem sin_le_sub_cube_add_pow_five {x : ℝ} (hx : 0 ≤ x) :
    sin x ≤ x - x ^ 3 / 6 + x ^ 5 / 120 := by
  obtain rfl | h := hx.eq_or_lt
  · simp
  · exact (sin_lt_sub_cube_add_pow_five h).le

end Real
