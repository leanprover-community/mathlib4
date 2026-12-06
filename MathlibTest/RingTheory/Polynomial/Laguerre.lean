module

public import Mathlib.RingTheory.Polynomial.Laguerre.Basic
import Mathlib.Tactic.NormNum

/-! Tests for `Mathlib.RingTheory.Polynomial.Laguerre.Basic`. -/

open Polynomial Finset

/-! ### Explicit small Laguerre polynomials -/

example : laguerre ℚ 0 = 1 := laguerre_zero

example : laguerre ℚ 1 = 1 - X := laguerre_one

example : laguerre ℚ 2 = 1 - 2 * X + C (1 / 2) * X ^ 2 := by
  rw [laguerre_eq_sum]
  simp [sum_range_succ, Nat.choose, C_ofNat]
  ring

example : laguerre ℚ 3 = 1 - 3 * X + C (3 / 2) * X ^ 2 + C (-1 / 6) * X ^ 3 := by
  rw [laguerre_eq_sum]
  norm_num [sum_range_succ, Nat.choose, Nat.factorial, C_ofNat]
  ring

example (α : ℚ) : genLaguerre α 2 =
    C ((α + 1) * (α + 2) / 2) - C (α + 2) * X + C (1 / 2) * X ^ 2 := by
  ext k
  rw [coeff_genLaguerre]
  rcases k with _ | _ | _ | k <;> simp [coeff_X, coeff_C, ascPochhammer_succ_eval] <;> ring

/-! ### Values -/

example : (laguerre ℚ 3).eval 1 = -2 / 3 := by
  norm_num [laguerre_eq_sum, sum_range_succ, Nat.choose, Nat.factorial]

example : (genLaguerre (1 / 2 : ℚ) 2).eval 0 = 15 / 8 := by
  rw [eval_zero_genLaguerre]
  norm_num [ascPochhammer_succ_eval]

example (n : ℕ) : (laguerre ℚ n).eval 0 = 1 := by simp

/-! ### Degree and leading coefficient -/

example : (laguerre ℚ 5).natDegree = 5 := by simp

example (α : ℚ) : (genLaguerre α 4).leadingCoeff = 1 / 24 := by
  norm_num [Nat.factorial]

/-! ### Structural identities -/

example (α : ℚ) : derivative (genLaguerre α 3) = -genLaguerre (α + 1) 2 :=
  derivative_genLaguerre_succ α 2

example : derivative (laguerre ℚ 2) = X - 2 := by
  rw [laguerre_eq_genLaguerre, derivative_genLaguerre_succ, genLaguerre_one]
  norm_num [C_ofNat]

example (α : ℚ) : genLaguerre (α + 1) 2 = genLaguerre α 0 + genLaguerre α 1 + genLaguerre α 2 := by
  simp [genLaguerre_add_one_eq_sum, sum_range_succ]
