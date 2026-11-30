/-
Copyright (c) 2026 Piotr Paradzinski. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Piotr Paradzinski
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Ring.Finset
/-!
# Multilinear interpolation

A polynomial of individual degree at most one is determined by its
values on the Boolean cube.

The interpolation formula follows by expanding the polynomial into
square-free monomials, applying `Fintype.prod_sum`, and using the identity
`(1 - x) * 0^d + x * 1^d = x^d` for `d ≤ 1`.
-/

public section

open scoped BigOperators

namespace MvPolynomial

/-- Multilinear interpolation over the Boolean cube for polynomials
of individual degree at most one. -/
theorem eval_eq_sum_bool_of_degreeOf_le_one {R σ : Type*} [CommRing R] [Fintype σ]
    [DecidableEq σ] (p : MvPolynomial σ R) (hp : ∀ i, p.degreeOf i ≤ 1) (x : σ → R) :
    eval x p = ∑ b : σ → Fin 2, (∏ i, if b i = 1 then x i else 1 - x i) *
      eval (fun i => if b i = 1 then 1 else 0) p := by
  simp only [eval_eq, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun d hd => ?_
  have hsupp : ∀ y : σ → R, ∏ i ∈ d.support, y i ^ d i = ∏ i, y i ^ d i := fun y =>
    Finset.prod_subset (Finset.subset_univ _)
      (fun i _ hi => by rw [Finsupp.notMem_support_iff.mp hi, pow_zero])
  simp only [hsupp, mul_left_comm _ (p.coeff d), ← Finset.mul_sum, ← Finset.prod_mul_distrib]
  rw [← Fintype.prod_sum (fun i (β : Fin 2) =>
    (if β = 1 then x i else 1 - x i) * (if β = 1 then (1 : R) else 0) ^ d i)]
  congr 1
  refine Finset.prod_congr rfl fun i _ => ?_
  rw [Fin.sum_univ_two]
  rcases Nat.le_one_iff_eq_zero_or_eq_one.mp
    ((monomial_le_degreeOf i hd).trans (hp i)) with h | h <;>
    simp [h]

end MvPolynomial
