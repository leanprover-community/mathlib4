/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman, Rao Xiaojia
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Polynomial.CoeffList
public import Mathlib.Algebra.Polynomial.Derivative
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.List.DropRight

/-!
# Polynomial arithmetic on lists of coefficients

A polynomial is represented by the list of its coefficients, constant term first, as in
`Polynomial.ofCoeffList`. For example the list `[2, -4, 0, 0, 0, 1]` represents `X ^ 5 - 4 * X + 2`.
A list may end in zeros, so `coeffLead p` is the leading coefficient only when it is nonzero.
-/

public section

open Polynomial

namespace Mathlib.Tactic.Polynomial

variable {R : Type*}

/-- The last entry of `p`, or `0` for `[]`. When it is nonzero, it is the leading coefficient of
the polynomial that `p` represents.

`coeffLead p ≠ 0 → (ofCoeffList p).leadingCoeff = coeffLead p` -/
@[expose] def coeffLead [Zero R] (p : List R) : R := p.getLastD 0

theorem neg_one_pow_natDegree_mul_leadingCoeff_ofCoeffList [Ring R] {l : List R}
    (h : coeffLead l ≠ 0) :
    (-1) ^ (ofCoeffList l).natDegree * (ofCoeffList l).leadingCoeff =
      if l.length % 2 = 0 then -coeffLead l else coeffLead l := by
  cases l with
  | nil => contradiction
  | cons c l =>
    rw [natDegree_ofCoeffList h, leadingCoeff_ofCoeffList h]
    rcases Nat.even_or_odd l.length with hl | hl <;>
      simp [coeffLead, ← Nat.even_iff, Nat.even_add_one, hl]

/-- The coefficient list of `c • p + q`. -/
@[expose] def coeffAddSmul [Semiring R] (c : R) : List R → List R → List R
  | [], q => q
  | x :: p, [] => c * x :: coeffAddSmul c p []
  | x :: p, y :: q => (c * x + y) :: coeffAddSmul c p q

theorem ofCoeffList_coeffAddSmul [CommSemiring R] (c : R) (p q : List R) :
    ofCoeffList (coeffAddSmul c p q) = C c * ofCoeffList p + ofCoeffList q := by
  induction p generalizing q with
  | nil => rw [coeffAddSmul, ofCoeffList_nil, mul_zero, zero_add]
  | cons x p ih =>
    cases q with
    | nil =>
      rw [coeffAddSmul, ofCoeffList_cons, ih, ofCoeffList_cons, ofCoeffList_nil, C_mul]
      ring
    | cons y q =>
      rw [coeffAddSmul, ofCoeffList_cons, ih, ofCoeffList_cons, ofCoeffList_cons, C_add, C_mul]
      ring

/-- The coefficient list of `p * q`. -/
@[expose] def coeffMul [Semiring R] (p q : List R) : List R :=
  p.foldr (fun c acc => coeffAddSmul c q (0 :: acc)) []

theorem ofCoeffList_coeffMul [CommSemiring R] (p q : List R) :
    ofCoeffList (coeffMul p q) = ofCoeffList p * ofCoeffList q := by
  induction p with
  | nil => rw [coeffMul, List.foldr_nil, ofCoeffList_nil, zero_mul]
  | cons c p ih =>
    calc ofCoeffList (coeffMul (c :: p) q)
      _ = ofCoeffList (coeffAddSmul c q (0 :: coeffMul p q)) := rfl
      _ = C c * ofCoeffList q + X * (ofCoeffList p * ofCoeffList q) := by
        rw [ofCoeffList_coeffAddSmul, ofCoeffList_zero_cons, ih]
      _ = ofCoeffList (c :: p) * ofCoeffList q := by rw [ofCoeffList_cons, add_mul, mul_assoc]

/-- The derivative of the polynomial that `p` represents. -/
@[expose] def coeffDerivative [Semiring R] (p : List R) : List R :=
  (p.tail.zipIdx 1).map fun x => x.2 * x.1

theorem ofCoeffList_coeffDerivative [Semiring R] (p : List R) :
    ofCoeffList (coeffDerivative p) = derivative (ofCoeffList p) := by
  ext n
  rw [coeff_derivative, coeff_ofCoeffList, coeff_ofCoeffList, coeffDerivative]
  cases p with
  | nil => simp
  | cons c p =>
    rw [List.tail_cons, List.getD_cons_succ, List.getD_eq_getElem?_getD, List.getElem?_map,
      List.getElem?_zipIdx, List.getD_eq_getElem?_getD]
    cases p[n]? with
    | none => simp
    | some a => simp [Nat.cast_comm, add_comm]

/-- Compute the division of the polynomials that `p` and `q` represent. The coefficient arithmetic
is `+` and `*` of `R` followed by `norm`, with `inv` for the inverse and `neg` for the negation
(see `divMod` and `divModFp`).

The three functions are taken as input instead of a `Field` instance for performance. For `𝔽ₚ`
with `p` known only as a tactic runs, `+` and `*` of `ZMod p` are indirect calls through the
instance, which made a tactic computing modulo `p` about 4x slower than with `divModFp`.
`@[specialize]` inlines the three functions for each caller.

Returns `(quot, rem)` which satisfies `p = quot * q + rem` in that arithmetic and `rem` has lower
degree than `q`. Division by the zero polynomial returns `[]` and `p` (after `norm`, without
trailing zeros). -/
@[specialize] def divModWith [Semiring R] [DecidableEq R] (inv neg norm : R → R) (p q : List R) :
    List R × List R := Id.run do
  let q := q.rdropWhile (· == 0)
  let mut rem := (p.map norm).rdropWhile (· == 0)
  if q.isEmpty then return ([], rem)
  let u := inv (coeffLead q)
  let mut quot : List R := []
  for _ in [0:rem.length + 1 - q.length] do
    if rem.length < q.length then break
    let c := norm (coeffLead rem * u)
    let shift := List.replicate (rem.length - q.length) 0
    quot := coeffAddSmul c (shift ++ [1]) quot
    rem := ((coeffAddSmul (neg c) (shift ++ q) rem).map norm).rdropWhile (· == 0)
  return (quot, rem)

/-- Compute the division of the polynomials that `p` and `q` represent, over a field.

Returns `(quot, rem)` which satisfies `p = quot * q + rem` and `rem` has lower degree than `q`.
Division by the zero polynomial is defined as: `divMod p [] = ([], p)`. Both results are
without trailing zeros. -/
def divMod {K : Type*} [Field K] [DecidableEq K] (p q : List K) : List K × List K :=
  divModWith (·⁻¹) (-·) id p q

/-- Compute the division of the polynomials that `g` and `f` represent modulo the prime `p`, where
the coefficients of `f` are below `p` and the last one is nonzero.

Returns `(quot, rem)` with `g ≡ quot * f + rem` modulo `p`, coefficients below `p`, and `rem`
shorter than `f`. -/
def divModFp (p : ℕ) (g f : List ℕ) : List ℕ × List ℕ :=
  -- `a ^ (p - 2)` is the inverse of `a` modulo `p`.
  divModWith (Nat.powMod · (p - 2) p) (p - ·) (· % p) g f

/-- The gcd of the coefficients of `p`. -/
@[expose] def coeffGcd (p : List ℤ) : ℕ := p.foldr (fun a d ↦ Int.gcd a d) 0

end Mathlib.Tactic.Polynomial
