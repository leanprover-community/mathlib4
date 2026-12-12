/-
Copyright (c) 2026 Loreto Parisi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Loreto Parisi
-/
module

public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.RingTheory.Polynomial.Pochhammer

import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination

/-!
# Laguerre polynomials

This file defines the generalized Laguerre polynomials `Polynomial.genLaguerre α n`
(classically written `L_n^{(α)}`) over a field `R` of characteristic zero, together with the
(plain) Laguerre polynomials `Polynomial.laguerre R n = L_n^{(0)}`.

## Main definitions

* `Polynomial.genLaguerre α n`: the `n`-th generalized Laguerre polynomial with parameter `α`,
  defined by the explicit formula
  `L_n^{(α)}(X) = ∑_{k ≤ n} (-1)^k / (k! (n - k)!) * (α + k + 1)^{(n - k)} * X ^ k`,
  where `x^{(m)} = x (x + 1) ⋯ (x + m - 1)` is the rising factorial (`ascPochhammer`).
  When `α` is a natural number the coefficient is `(-1)^k * (n + α).choose (n - k) / k!`.
* `Polynomial.laguerre R n`: the `n`-th Laguerre polynomial, `genLaguerre (0 : R) n`.

## Main results

* `Polynomial.coeff_genLaguerre`: the coefficients of `genLaguerre α n`.
* `Polynomial.natDegree_genLaguerre`, `Polynomial.leadingCoeff_genLaguerre`:
  `genLaguerre α n` has degree `n` and leading coefficient `(-1)^n / n!`.
* `Polynomial.derivative_genLaguerre_succ`: `(L_{n+1}^{(α)})' = -L_n^{(α+1)}`.
* `Polynomial.genLaguerre_succ_eq_sub`: `L_{n+1}^{(α)} = L_{n+1}^{(α+1)} - L_n^{(α+1)}`.
* `Polynomial.genLaguerre_add_one_eq_sum`: `L_n^{(α+1)} = ∑_{i ≤ n} L_i^{(α)}`.
* `Polynomial.X_mul_genLaguerre_add_one`:
  `X * L_n^{(α+1)} = (n + α + 1) L_n^{(α)} - (n + 1) L_{n+1}^{(α)}`.
* `Polynomial.genLaguerre_recurrence`: the three-term recurrence
  `(n + 2) L_{n+2}^{(α)} = (2n + 3 + α - X) L_{n+1}^{(α)} - (n + 1 + α) L_n^{(α)}`.
* `Polynomial.genLaguerre_differential_equation`: Laguerre's differential equation
  `X y'' + (α + 1 - X) y' + n y = 0` for `y = L_n^{(α)}`.
* `Polynomial.coeff_laguerre`: `(laguerre R n).coeff k = (-1)^k * n.choose k / k!`.

## TODO

* Orthogonality of `L_n^{(α)}` with respect to the weight `x ^ α * exp (-x)` on `(0, ∞)`
  (for real `α > -1`), and completeness in the corresponding weighted `L²` space.
* Rodrigues' formula and the generating function.

## References

* [Laguerre polynomials](https://en.wikipedia.org/wiki/Laguerre_polynomials)
-/

@[expose] public section

noncomputable section

open Finset

open scoped Nat

namespace Polynomial

variable {R : Type*} [Field R]

/-- The `n`-th generalized Laguerre polynomial `L_n^{(α)}`, given by the explicit formula
`L_n^{(α)}(X) = ∑_{k ≤ n} (-1)^k / (k! (n - k)!) * (α + k + 1)^{(n - k)} * X ^ k`, where
`x^{(m)}` denotes the rising factorial `(ascPochhammer R m).eval x`. -/
def genLaguerre (α : R) (n : ℕ) : R[X] :=
  ∑ k ∈ range (n + 1),
    C ((-1) ^ k / (k ! * (n - k)! : R) * (ascPochhammer R (n - k)).eval (α + k + 1)) * X ^ k

/-- `(x)^{(m+1)} = x * (x + 1)^{(m)}`. -/
private lemma eval_ascPochhammer_succ_left (m : ℕ) (x : R) :
    (ascPochhammer R (m + 1)).eval x = x * (ascPochhammer R m).eval (x + 1) := by
  rw [ascPochhammer_succ_left, eval_mul, eval_X, eval_comp, eval_add, eval_X, eval_one]

theorem coeff_genLaguerre (α : R) (n k : ℕ) :
    (genLaguerre α n).coeff k =
      if k ≤ n then
        (-1) ^ k / (k ! * (n - k)! : R) * (ascPochhammer R (n - k)).eval (α + k + 1)
      else 0 := by
  simp only [genLaguerre, finsetSum_coeff, coeff_C_mul_X_pow]
  rw [Finset.sum_ite_eq]
  simp

theorem coeff_genLaguerre_add (α : R) (k m : ℕ) :
    (genLaguerre α (k + m)).coeff k =
      (-1) ^ k / (k ! * m ! : R) * (ascPochhammer R m).eval (α + k + 1) := by
  rw [coeff_genLaguerre, ite_eq_left (Nat.le_add_right k m), Nat.add_sub_cancel_left]

theorem coeff_genLaguerre_of_lt (α : R) {n k : ℕ} (h : n < k) :
    (genLaguerre α n).coeff k = 0 := by
  rw [coeff_genLaguerre, ite_eq_right (by omega)]

variable [CharZero R]

private lemma factorial_ne_zero' (n : ℕ) : (n ! : R) ≠ 0 := by
  exact_mod_cast n.factorial_ne_zero

omit [CharZero R] in
@[simp]
theorem coeff_genLaguerre_self (α : R) (n : ℕ) :
    (genLaguerre α n).coeff n = (-1) ^ n / n ! := by
  simpa using coeff_genLaguerre_add α n 0

theorem coeff_genLaguerre_zero (α : R) (n : ℕ) :
    (genLaguerre α n).coeff 0 = (ascPochhammer R n).eval (α + 1) / n ! := by
  simpa [div_eq_inv_mul, mul_comm] using coeff_genLaguerre_add α 0 n

theorem eval_zero_genLaguerre (α : R) (n : ℕ) :
    (genLaguerre α n).eval 0 = (ascPochhammer R n).eval (α + 1) / n ! := by
  rw [← coeff_zero_eq_eval_zero, coeff_genLaguerre_zero]

@[simp]
theorem genLaguerre_zero (α : R) : genLaguerre α 0 = 1 := by
  simp [genLaguerre]

theorem genLaguerre_one (α : R) : genLaguerre α 1 = C (α + 1) - X := by
  ext k
  rcases k with _ | _ | k
  · simp [coeff_genLaguerre, coeff_X]
  · simp [coeff_one, coeff_X]
  · rw [coeff_genLaguerre_of_lt _ (by omega)]
    simp [coeff_X, coeff_one]

@[simp]
theorem natDegree_genLaguerre (α : R) (n : ℕ) : (genLaguerre α n).natDegree = n :=
  natDegree_eq_of_le_of_coeff_ne_zero
    (natDegree_le_iff_coeff_eq_zero.2 fun _ hk => coeff_genLaguerre_of_lt α hk)
    (by simp [Nat.factorial_ne_zero])

theorem genLaguerre_ne_zero (α : R) (n : ℕ) : genLaguerre α n ≠ 0 := fun h => by
  have := coeff_genLaguerre_self α n
  rw [h, coeff_zero] at this
  exact div_ne_zero (pow_ne_zero _ (neg_ne_zero.2 one_ne_zero)) (factorial_ne_zero' n) this.symm

@[simp]
theorem degree_genLaguerre (α : R) (n : ℕ) : (genLaguerre α n).degree = n := by
  rw [degree_eq_natDegree (genLaguerre_ne_zero α n), natDegree_genLaguerre]

@[simp]
theorem leadingCoeff_genLaguerre (α : R) (n : ℕ) :
    (genLaguerre α n).leadingCoeff = (-1) ^ n / n ! := by
  rw [leadingCoeff, natDegree_genLaguerre, coeff_genLaguerre_self]

theorem derivative_genLaguerre_zero (α : R) : derivative (genLaguerre α 0) = 0 := by
  simp

/-- The derivative of `L_{n+1}^{(α)}` is `-L_n^{(α+1)}`. -/
theorem derivative_genLaguerre_succ (α : R) (n : ℕ) :
    derivative (genLaguerre α (n + 1)) = -genLaguerre (α + 1) n := by
  ext k
  rw [coeff_derivative, coeff_neg]
  rcases le_or_gt k n with h | h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [show k + m + 1 = (k + 1) + m by ring, coeff_genLaguerre_add, coeff_genLaguerre_add,
      show α + ((k + 1 : ℕ) : R) + 1 = α + 1 + k + 1 by push_cast; ring, Nat.factorial_succ]
    have := factorial_ne_zero' (R := R) k
    have := factorial_ne_zero' (R := R) m
    push_cast
    field_simp
    ring
  · rw [coeff_genLaguerre_of_lt _ (by omega), coeff_genLaguerre_of_lt _ h, zero_mul, neg_zero]

/-- `L_{n+1}^{(α)} = L_{n+1}^{(α+1)} - L_n^{(α+1)}`. -/
theorem genLaguerre_succ_eq_sub (α : R) (n : ℕ) :
    genLaguerre α (n + 1) = genLaguerre (α + 1) (n + 1) - genLaguerre (α + 1) n := by
  ext k
  rw [coeff_sub]
  obtain h | rfl | h := lt_trichotomy k (n + 1)
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le (Nat.lt_succ_iff.1 h)
    rw [show k + m + 1 = k + (m + 1) by ring, coeff_genLaguerre_add, coeff_genLaguerre_add,
      coeff_genLaguerre_add, eval_ascPochhammer_succ_left, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    have := factorial_ne_zero' (R := R) k
    have := factorial_ne_zero' (R := R) m
    push_cast
    field_simp
    ring_nf
  · rw [coeff_genLaguerre_self, coeff_genLaguerre_self, coeff_genLaguerre_of_lt _ (by omega),
      sub_zero]
  · rw [coeff_genLaguerre_of_lt _ h, coeff_genLaguerre_of_lt _ h,
      coeff_genLaguerre_of_lt _ (by omega), sub_zero]

/-- `L_n^{(α+1)} = ∑_{i ≤ n} L_i^{(α)}`. -/
theorem genLaguerre_add_one_eq_sum (α : R) (n : ℕ) :
    genLaguerre (α + 1) n = ∑ i ∈ range (n + 1), genLaguerre α i := by
  induction n with
  | zero => simp
  | succ n ih => rw [sum_range_succ, ← ih, genLaguerre_succ_eq_sub α n]; ring

/-- `X * L_n^{(α+1)} = (n + α + 1) L_n^{(α)} - (n + 1) L_{n+1}^{(α)}`. -/
theorem X_mul_genLaguerre_add_one (α : R) (n : ℕ) :
    X * genLaguerre (α + 1) n =
      C (n + α + 1) * genLaguerre α n - C (n + 1 : R) * genLaguerre α (n + 1) := by
  ext k
  rw [coeff_sub, coeff_C_mul, coeff_C_mul]
  rcases k with _ | k
  · rw [coeff_X_mul_zero, coeff_genLaguerre_zero, coeff_genLaguerre_zero, ascPochhammer_succ_eval,
      Nat.factorial_succ]
    have := factorial_ne_zero' (R := R) n
    push_cast
    field_simp
    ring
  rw [coeff_X_mul]
  obtain h | rfl | h := lt_trichotomy k n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show k + m + 1 = k + (m + 1) by ring, coeff_genLaguerre_add,
      show k + (m + 1) = (k + 1) + m by ring, coeff_genLaguerre_add,
      show k + 1 + m + 1 = (k + 1) + (m + 1) by ring, coeff_genLaguerre_add,
      ascPochhammer_succ_eval, ascPochhammer_succ_eval, Nat.factorial_succ, Nat.factorial_succ]
    have := factorial_ne_zero' (R := R) k
    have := factorial_ne_zero' (R := R) m
    push_cast
    field_simp
    ring_nf
  · rw [coeff_genLaguerre_self, coeff_genLaguerre_self, coeff_genLaguerre_of_lt _ (by omega),
      Nat.factorial_succ]
    have := factorial_ne_zero' (R := R) k
    push_cast
    field_simp
    ring
  · rw [coeff_genLaguerre_of_lt _ h, coeff_genLaguerre_of_lt _ (by omega),
      coeff_genLaguerre_of_lt _ (by omega)]
    ring

/-- The three-term recurrence
`(n + 2) L_{n+2}^{(α)} = (2n + 3 + α - X) L_{n+1}^{(α)} - (n + 1 + α) L_n^{(α)}`. -/
theorem genLaguerre_recurrence (α : R) (n : ℕ) :
    C (n + 2 : R) * genLaguerre α (n + 2) =
      (C (2 * n + 3 + α) - X) * genLaguerre α (n + 1) - C (n + 1 + α) * genLaguerre α n := by
  have h1 := X_mul_genLaguerre_add_one α (n + 1)
  have h2 := genLaguerre_succ_eq_sub α n
  have h3 := X_mul_genLaguerre_add_one α n
  simp only [map_add, map_mul, map_natCast, map_ofNat, map_one, Nat.cast_add, Nat.cast_one]
    at h1 h3 ⊢
  linear_combination h1 + X * h2 - h3

/-- The recurrence `genLaguerre_recurrence` solved for `L_{n+2}^{(α)}`. -/
theorem genLaguerre_add_two (α : R) (n : ℕ) :
    genLaguerre α (n + 2) = C (n + 2 : R)⁻¹ *
      ((C (2 * n + 3 + α) - X) * genLaguerre α (n + 1) - C (n + 1 + α) * genLaguerre α n) := by
  have : (n + 2 : R) ≠ 0 := by exact_mod_cast (n + 1).succ_ne_zero
  rw [← genLaguerre_recurrence, ← mul_assoc, ← map_mul, inv_mul_cancel₀ this, map_one, one_mul]

private lemma coeff_genLaguerre_ode_aux (α : R) (n k : ℕ) :
    ((k : R) + 1) * (k + α + 1) * (genLaguerre α n).coeff (k + 1) +
      ((n : R) - k) * (genLaguerre α n).coeff k = 0 := by
  obtain h | rfl | h := lt_trichotomy k n
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_lt h
    rw [show k + m + 1 = (k + 1) + m by ring, coeff_genLaguerre_add,
      show k + 1 + m = k + (m + 1) by ring, coeff_genLaguerre_add, eval_ascPochhammer_succ_left,
      Nat.factorial_succ, Nat.factorial_succ]
    have := factorial_ne_zero' (R := R) k
    have := factorial_ne_zero' (R := R) m
    push_cast
    field_simp
    ring_nf
  · rw [coeff_genLaguerre_of_lt _ (by omega)]
    ring
  · rw [coeff_genLaguerre_of_lt _ h, coeff_genLaguerre_of_lt _ (by omega)]
    ring

/-- Laguerre's differential equation: `y = L_n^{(α)}` satisfies
`X y'' + (α + 1 - X) y' + n y = 0`. -/
theorem genLaguerre_differential_equation (α : R) (n : ℕ) :
    X * derivative (derivative (genLaguerre α n)) +
        (C (α + 1) - X) * derivative (genLaguerre α n) + C (n : R) * genLaguerre α n = 0 := by
  ext k
  have := coeff_genLaguerre_ode_aux α n k
  rcases k with _ | k
  · simp only [coeff_add, coeff_X_mul_zero, sub_mul, coeff_sub, coeff_C_mul, coeff_derivative,
      coeff_zero]
    push_cast at this ⊢
    linear_combination this
  · simp only [coeff_add, coeff_X_mul, sub_mul, coeff_sub, coeff_C_mul, coeff_derivative,
      coeff_zero]
    push_cast at this ⊢
    linear_combination this

/-! ### Plain Laguerre polynomials -/

variable (R) in
/-- The `n`-th Laguerre polynomial `L_n = L_n^{(0)}`. -/
def laguerre (n : ℕ) : R[X] :=
  genLaguerre 0 n

omit [CharZero R] in
theorem laguerre_eq_genLaguerre (n : ℕ) : laguerre R n = genLaguerre 0 n :=
  rfl

theorem coeff_laguerre (n k : ℕ) :
    (laguerre R n).coeff k = (-1) ^ k * n.choose k / k ! := by
  rw [laguerre, coeff_genLaguerre]
  split_ifs with h
  · obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le h
    rw [Nat.add_sub_cancel_left, Nat.cast_choose R (Nat.le_add_right k m),
      Nat.add_sub_cancel_left, zero_add, ← factorial_mul_ascPochhammer R k m]
    have := factorial_ne_zero' (R := R) k
    have := factorial_ne_zero' (R := R) m
    field_simp
  · rw [Nat.choose_eq_zero_of_lt (by omega)]
    simp

theorem laguerre_eq_sum (n : ℕ) :
    laguerre R n = ∑ k ∈ range (n + 1), C ((-1) ^ k * n.choose k / k ! : R) * X ^ k := by
  ext k
  simp only [finsetSum_coeff, coeff_C_mul_X_pow, coeff_laguerre]
  rw [Finset.sum_ite_eq]
  split_ifs with h
  · rfl
  · rw [Nat.choose_eq_zero_of_lt (by simpa [Nat.lt_succ_iff] using h)]
    simp

@[simp]
theorem laguerre_zero : laguerre R 0 = 1 :=
  genLaguerre_zero 0

theorem laguerre_one : laguerre R 1 = 1 - X := by
  simp [laguerre, genLaguerre_one]

@[simp]
theorem natDegree_laguerre (n : ℕ) : (laguerre R n).natDegree = n :=
  natDegree_genLaguerre 0 n

@[simp]
theorem degree_laguerre (n : ℕ) : (laguerre R n).degree = n :=
  degree_genLaguerre 0 n

@[simp]
theorem leadingCoeff_laguerre (n : ℕ) : (laguerre R n).leadingCoeff = (-1) ^ n / n ! :=
  leadingCoeff_genLaguerre 0 n

@[simp]
theorem eval_zero_laguerre (n : ℕ) : (laguerre R n).eval 0 = 1 := by
  rw [laguerre, eval_zero_genLaguerre, zero_add, ascPochhammer_eval_one,
    div_self (factorial_ne_zero' n)]

end Polynomial
