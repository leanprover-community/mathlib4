/-
Copyright (c) 2026 James C. Kerr. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: James C. Kerr
-/
module

public import Mathlib.NumberTheory.Real.GoldenRatio

/-!
# Lucas numbers

This file defines the Lucas numbers and proves the Lucas analogue of Binet's formula, the
additive companion of `Real.coe_fib_eq`.

## Main definitions

* `Nat.lucas`: the Lucas numbers, `L 0 = 2`, `L 1 = 1`, `L (n + 2) = L (n + 1) + L n`
  (OEIS [A000032](https://oeis.org/A000032)).

## Main results

* `Real.coe_lucas_eq`: Binet's formula for the Lucas numbers, `L n = φ ^ n + ψ ^ n`.
* `Nat.lucas_succ_eq`: `L (n + 1) = F n + F (n + 2)`.
* `Nat.fib_two_mul_eq`: `F (2 * n) = F n * L n`.
* `Real.coe_lucas_sq_sub_five_mul_fib_sq`: `L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n`.

## Implementation notes

The indexing convention is `L 0 = 2`, `L 1 = 1`, which is the one for which Binet's formula
takes the form `φ ^ n + ψ ^ n` with no shift, matching the convention of `Real.coe_fib_eq`.
Some sources index the Lucas numbers from `L 1 = 1`, `L 2 = 3`.

## Tags

lucas, fibonacci, golden ratio, binet
-/

@[expose] public section

open Real
open scoped goldenRatio

namespace Nat

/-- The Lucas numbers: `L 0 = 2`, `L 1 = 1`, `L (n + 2) = L (n + 1) + L n`. -/
@[oeis A000032]
def lucas : ℕ → ℕ
  | 0 => 2
  | 1 => 1
  | n + 2 => lucas (n + 1) + lucas n

@[simp] theorem lucas_zero : lucas 0 = 2 := rfl

@[simp] theorem lucas_one : lucas 1 = 1 := rfl

theorem lucas_add_two (n : ℕ) : lucas (n + 2) = lucas (n + 1) + lucas n := rfl

/-- `L (n + 1) = F n + F (n + 2)`. -/
theorem lucas_succ_eq (n : ℕ) : lucas (n + 1) = fib n + fib (n + 2) := by
  have key : ∀ n, lucas (n + 1) = fib n + fib (n + 2) ∧
      lucas (n + 2) = fib (n + 1) + fib (n + 3) := by
    intro n
    induction n with
    | zero => constructor <;> simp [lucas, fib_add_two]
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      rw [lucas_add_two, ih.1, ih.2]
      simp only [fib_add_two]
      omega
  exact (key n).1

end Nat

namespace Real

/-- The Lucas sequence satisfies the Fibonacci recurrence. -/
theorem lucas_isSol_fibRec {α : Type*} [CommSemiring α] :
    fibRec.IsSolution (fun n => (Nat.lucas n : α)) := by
  rw [fibRec]
  intro n
  simp [Nat.lucas_add_two, Finset.sum_fin_eq_sum_range, Finset.sum_range_succ', add_comm]

/-- Binet's formula for the Lucas numbers, as a function equality. -/
theorem coe_lucas_eq' :
    (fun n => (Nat.lucas n : ℝ)) = fun n => φ ^ n + ψ ^ n := by
  rw [fibRec.eq_iff_eqOn_range_order]
  · intro i hi
    norm_cast at hi
    fin_cases hi <;> norm_num [goldenRatio_add_goldenConj]
  · exact lucas_isSol_fibRec
  · exact (@fibRec ℝ _).solSpace.add_mem geom_goldenRatio_isSol_fibRec
      geom_goldenConj_isSol_fibRec

/-- Binet's formula for the Lucas numbers. -/
theorem coe_lucas_eq (n : ℕ) : (Nat.lucas n : ℝ) = φ ^ n + ψ ^ n :=
  congrFun coe_lucas_eq' n

/-- `L n ^ 2 - 5 * F n ^ 2 = 4 * (-1) ^ n`. -/
theorem coe_lucas_sq_sub_five_mul_fib_sq (n : ℕ) :
    (Nat.lucas n : ℝ) ^ 2 - 5 * (Nat.fib n : ℝ) ^ 2 = 4 * (-1 : ℝ) ^ n := by
  rw [coe_lucas_eq, coe_fib_eq]
  have h5 : (√5 : ℝ) ^ 2 = 5 := Real.sq_sqrt (by norm_num)
  have h5' : (√5 : ℝ) ≠ 0 := by positivity
  have hstep : 5 * ((φ ^ n - ψ ^ n) / √5) ^ 2 = (φ ^ n - ψ ^ n) ^ 2 := by
    rw [div_pow, h5]; field_simp
  rw [hstep]
  have key : (φ ^ n + ψ ^ n) ^ 2 - (φ ^ n - ψ ^ n) ^ 2 = 4 * (φ ^ n * ψ ^ n) := by ring
  rw [key, ← mul_pow, goldenRatio_mul_goldenConj]

end Real

namespace Nat

/-- `F (2 * n) = F n * L n`. -/
theorem fib_two_mul_eq (n : ℕ) : fib (2 * n) = fib n * lucas n := by
  have h : ((fib (2 * n) : ℝ)) = ((fib n * lucas n : ℕ) : ℝ) := by
    push_cast
    rw [Real.coe_fib_eq, Real.coe_fib_eq, Real.coe_lucas_eq]
    have h5 : (√5 : ℝ) ≠ 0 := by positivity
    field_simp
    rw [two_mul]
    ring
  exact Nat.cast_injective h

end Nat
