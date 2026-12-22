module

import Mathlib.Tactic.NormRealRootCount

open Polynomial
open scoped Finset

example : Fintype.card ((X ^ 5 - 4 * X + 2 : ℚ[X]).rootSet ℝ) = 3 := by eval_real_root_count

example : Fintype.card ((X ^ 4 + X + 1 : ℚ[X]).rootSet ℝ) = 0 := by eval_real_root_count

example : Fintype.card ((-2 * X ^ 3 + 8 * X : ℚ[X]).rootSet ℝ) = 3 := by eval_real_root_count

example : Fintype.card ((6 * X - 3 : ℚ[X]).rootSet ℝ) = 1 := by eval_real_root_count

example : Fintype.card (((X - 1) ^ 2 * (X + 2) ^ 3 * (X ^ 2 + 1) : ℚ[X]).rootSet ℝ) = 2 := by
  eval_real_root_count

example : Fintype.card ((C (1 / 3) * X ^ 2 - C (1 / 2) * X - C (5 / 7) : ℚ[X]).rootSet ℝ) = 2 := by
  eval_real_root_count

example : Fintype.card ((2 : ℚ[X]).rootSet ℝ) = 0 := by eval_real_root_count

example : Fintype.card ((X ^ 2 - 2 : ℤ[X]).rootSet ℝ) = 2 := by eval_real_root_count

example : Fintype.card ((X ^ 2 - C (1 / 2) : ℝ[X]).rootSet ℝ) = 2 := by eval_real_root_count

example : Fintype.card ((X : ℚ[X]).rootSet ℝ) = 1 := by eval_real_root_count

example {R : Type*} [CommRing R] [Algebra R ℝ] :
    Fintype.card ((X ^ 2 - 2 : R[X]).rootSet ℝ) = 2 := by
  eval_real_root_count

example {K : Type*} [Field K] [CharZero K] [Algebra K ℝ] :
    Fintype.card ((X ^ 2 - C (1 / 2) * X - C (3 / 4 + 1) : K[X]).rootSet ℝ) = 2 := by
  eval_real_root_count

-- Lehmer's polynomial.
example : Fintype.card ((X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 :
    ℤ[X]).rootSet ℝ) = 2 := by
  eval_real_root_count

-- The cyclotomic polynomial `Φ₁₀₅`.
example : Fintype.card ((X ^ 48 + X ^ 47 + X ^ 46 - X ^ 43 - X ^ 42 - 2 * X ^ 41 - X ^ 40 - X ^ 39 +
    X ^ 36 + X ^ 35 + X ^ 34 + X ^ 33 + X ^ 32 + X ^ 31 - X ^ 28 - X ^ 26 - X ^ 24 - X ^ 22 -
    X ^ 20 + X ^ 17 + X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 - X ^ 9 - X ^ 8 - 2 * X ^ 7 -
    X ^ 6 - X ^ 5 + X ^ 2 + X + 1 : ℤ[X]).rootSet ℝ) = 0 := by
  eval_real_root_count

-- Klein's icosahedral equation `H ^ 3 = 1728 * Z * f ^ 5` at `Z = 2`, of degree 60.
example : Fintype.card (((-(X ^ 20 + 1) + 228 * (X ^ 15 - X ^ 5) - 494 * X ^ 10) ^ 3 -
    1728 * 2 * (X * (X ^ 10 + 11 * X ^ 5 - 1)) ^ 5 : ℤ[X]).rootSet ℝ) = 4 := by
  eval_real_root_count

example : Fintype.card ((X ^ 2 - 2 : ℚ[X]).rootSet ℝ) + 1 = 3 := by
  simp only [norm_real_root_count]

example : Fintype.card ((X ^ 5 - 4 * X + 2 : ℚ[X]).rootSet ℝ) ≤ 4 := by eval_real_root_count

-- the form of `Polynomial.card_roots_Ioo_eq_sturmSignVariations_sub`
example : #{x ∈ (X ^ 5 - 4 * X + 2 : ℝ[X]).roots.toFinset | 0 < x ∧ x < 3 / 2} = 2 := by
  eval_real_root_count

example : #{x ∈ (X ^ 2 - 2 : ℝ[X]).roots.toFinset | 1 / 2 + 1 / 2 < x ∧ x < 2} = 1 := by
  eval_real_root_count

example : #{x ∈ (X ^ 2 - C (1 / 2) : ℝ[X]).roots.toFinset | -1 < x ∧ x < 0} = 1 := by
  eval_real_root_count

example : #{x ∈ ((X ^ 5 - 4 * X + 2 : ℚ[X]).aroots ℝ).toFinset | 0 < x ∧ x < 3 / 2} = 2 := by
  eval_real_root_count

example : #{x ∈ (((X - 1) ^ 2 * (X + 2) ^ 3 * (X ^ 2 + 1) : ℚ[X]).aroots ℝ).toFinset |
    0 < x ∧ x < 2} = 1 := by
  eval_real_root_count

example : #{x ∈ ((X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℤ[X]).aroots
    ℝ).toFinset | 1.17 < x ∧ x < 1.18} = 1 := by
  eval_real_root_count

example : #{x ∈ ((X ^ 2 - 2 : ℝ[X]).aroots ℝ).toFinset | 0 < x ∧ x < 2} = 1 := by
  eval_real_root_count

example {R : Type*} [CommRing R] [Algebra R ℝ] :
    #{x ∈ ((X ^ 2 - 2 : R[X]).aroots ℝ).toFinset | 0 < x ∧ x < 2} = 1 := by
  eval_real_root_count

example {K : Type*} [Field K] [CharZero K] [Algebra K ℝ] :
    #{x ∈ ((X ^ 2 - C (1 / 2) * X - C (3 / 4 + 1) : K[X]).aroots ℝ).toFinset |
      0 < x ∧ x < 2} = 1 := by
  eval_real_root_count

example : #{x ∈ (X ^ 5 - 4 * X + 2 : ℝ[X]).roots.toFinset | 0 < x ∧ x < 3 / 2} + 1 = 3 := by
  simp only [norm_real_root_count_Ioo]

example : #{x ∈ ((X ^ 5 - 4 * X + 2 : ℚ[X]).aroots ℝ).toFinset | -2 < x ∧ x < 0} +
    Fintype.card ((X ^ 2 - 2 : ℚ[X]).rootSet ℝ) = 3 := by
  eval_real_root_count

example : #{x ∈ (X ^ 5 - 4 * X + 2 : ℝ[X]).roots.toFinset | x ∈ Set.Ioo 0 (3 / 2)} = 2 := by
  simp only [Set.mem_Ioo]
  eval_real_root_count

example : #{x ∈ (X ^ 5 - 4 * X + 2 : ℝ[X]).roots.toFinset | x > 0 ∧ 3 / 2 > x} = 2 := by
  eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] expected a nonzero polynomial
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example : Fintype.card ((0 : ℚ[X]).rootSet ℝ) = 0 := by eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] could not parse
      p
    as an explicit polynomial with rational coefficients
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example (p : ℚ[X]) : Fintype.card (p.rootSet ℝ) = 1 := by eval_real_root_count

/--
error: unsolved goals
⊢ 2 = 1
-/
#guard_msgs in
example : Fintype.card ((X ^ 2 - 1 : ℚ[X]).rootSet ℝ) = 1 := by eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] the endpoint -1 is a root of the polynomial
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example : #{x ∈ (X ^ 2 - 1 : ℝ[X]).roots.toFinset | -1 < x ∧ x < 1} = 0 := by
  eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] expected an interval from `a` to `b` with `a < b`
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example : #{x ∈ (X ^ 2 - 2 : ℝ[X]).roots.toFinset | 2 < x ∧ x < 1} = 0 := by
  eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] expected a rational endpoint, not
      a
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example (a : ℝ) : #{x ∈ (X ^ 2 - 2 : ℝ[X]).roots.toFinset | a < x ∧ x < 2} = 1 := by
  eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
-/
#guard_msgs in
example : #{x ∈ (X ^ 2 - 2 : ℚ[X]).roots.toFinset | 0 < x ∧ x < 2} = 0 := by eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] expected `#{x ∈ p.roots.toFinset | a < x ∧ x < b}`
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example : #{x ∈ (X ^ 2 - 2 : ℝ[X]).roots.toFinset | x ∈ Set.Ioo 0 2} = 1 := by
  eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] expected `#{x ∈ p.roots.toFinset | a < x ∧ x < b}`
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example : #{x ∈ (X ^ 2 - 2 : ℝ[X]).roots.toFinset | 0 ≤ x ∧ x ≤ 2} = 1 := by
  eval_real_root_count

/--
error: `eval_real_root_count` made no progress.
Additional information may be available using `set_option trace.Tactic.evalRealRootCount true`.
---
trace: [Tactic.evalRealRootCount] expected `#{x ∈ p.roots.toFinset | a < x ∧ x < b}`
-/
#guard_msgs in
set_option trace.Tactic.evalRealRootCount true in
example : (@Finset.filter ℝ (fun x => 0 < x ∧ x < 2) (Classical.decPred _)
    (X ^ 2 - 2 : ℝ[X]).roots.toFinset).card = 1 := by
  eval_real_root_count
