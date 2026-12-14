/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Data.Nat.Digits.Defs

/-!
# Lemmas to be moved

`polynomial_irred` uses the lemmas in this file, which are to be moved to other files.
-/

public section

namespace Mathlib.Tactic.PolynomialIrred

variable {M : Type*} [Monoid M] {x y z w : M} {m n : ℕ}

theorem pow_eq_of_eq_two_mul (hn : n = 2 * m) (hy : x ^ m = y) (hz : y * y = z) : x ^ n = z := by
  rw [hn, two_mul, pow_add, hy, hz]

theorem pow_eq_of_eq_two_mul_add_one (hn : n = 2 * m + 1) (hy : x ^ m = y) (hz : y * y = z)
    (hw : z * x = w) : x ^ n = w := by
  rw [hn, pow_succ, two_mul, pow_add, hy, hz, hw]

end Mathlib.Tactic.PolynomialIrred

namespace Polynomial

/-! ### Polynomials over `ℕ` from their values

The coefficients of a polynomial over `ℕ` are the digits in base `b` of its value at `b` when they
are below `b`, which holds when its value at `1` is below `b`. `mulModCheck` relies on this. -/

theorem eval_ofCoeffList_eq_ofDigits (l : List ℕ) (b : ℕ) :
    (ofCoeffList l).eval b = Nat.ofDigits b l := by
  induction l <;> simp_all [ofCoeffList_cons, Nat.ofDigits_cons]

/-- The digits in base `b` of the value at `b` of a polynomial over `ℕ` with coefficients below
`b` are its coefficients. -/
theorem digits_eval {b : ℕ} {p : ℕ[X]} (hp : ∀ i, p.coeff i < b) :
    Nat.digits b (p.eval b) = p.coeffList.reverse := by
  rcases eq_or_ne p 0 with rfl | h0
  · simp
  have hb : 1 < b := (Nat.one_le_iff_ne_zero.mpr (leadingCoeff_ne_zero.mpr h0)).trans_lt (hp _)
  conv_lhs => rw [← ofCoeffList_reverse_coeffList p, eval_ofCoeffList_eq_ofDigits]
  refine Nat.digits_ofDigits b hb _ (fun c hc ↦ ?_) fun _ ↦ by simpa using h0
  obtain ⟨i, hi, rfl⟩ := List.getElem_of_mem hc
  rw [List.getElem_eq_getD 0, ← coeff_ofCoeffList, ofCoeffList_reverse_coeffList]
  exact hp i

theorem coeff_le_eval_one {R : Type*} [Semiring R] [PartialOrder R] [CanonicallyOrderedAdd R]
    (p : R[X]) (i : ℕ) : p.coeff i ≤ p.eval 1 := by
  by_cases hi : i ∈ p.support
  · simpa [eval_eq_sum, Polynomial.sum] using Finset.single_le_sum_of_canonicallyOrdered hi
  · simp [notMem_support_iff.mp hi]

/-- Polynomials over `ℕ` that agree at `b` are equal when their values at `1` are below `b`. -/
theorem eq_of_eval_eq_of_eval_one_lt {b : ℕ} {p q : ℕ[X]} (h : p.eval b = q.eval b)
    (hp : p.eval 1 < b) (hq : q.eval 1 < b) : p = q := by
  rw [← ofCoeffList_reverse_coeffList p, ← ofCoeffList_reverse_coeffList q,
    ← digits_eval fun i ↦ (coeff_le_eval_one p i).trans_lt hp,
    ← digits_eval fun i ↦ (coeff_le_eval_one q i).trans_lt hq, h]

end Polynomial

end
