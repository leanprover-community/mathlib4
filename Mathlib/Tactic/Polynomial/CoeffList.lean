/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman, Rao Xiaojia
-/
module

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Ring.Nat
public import Mathlib.Data.List.DropRight

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Polynomial arithmetic on lists of coefficients

A polynomial is represented by the list of its coefficients, constant term first, as in
`Polynomial.ofCoeffList`. For example the list `[2, -4, 0, 0, 0, 1]` represents `X ^ 5 - 4 * X + 2`.
A list may end in zeros, so `coeffLead p` is the leading coefficient only when it is nonzero.
-/

public section

namespace Mathlib.Tactic.Polynomial

variable {R : Type*}

/-- The last entry of `p`, or `0` for `[]`. When it is nonzero, it is the leading coefficient of
the polynomial that `p` represents.

`coeffLead p ≠ 0 → (ofCoeffList p).leadingCoeff = coeffLead p` -/
@[expose] def coeffLead [Zero R] (p : List R) : R := p.getLastD 0

/-- The coefficient list of `c • p + q`.

`ofCoeffList (coeffAddSmul c p q) = c • ofCoeffList p + ofCoeffList q` -/
@[expose] def coeffAddSmul [Semiring R] (c : R) : List R → List R → List R
  | [], q => q
  | x :: p, [] => c * x :: coeffAddSmul c p []
  | x :: p, y :: q => (c * x + y) :: coeffAddSmul c p q

/-- The coefficient list of `p * q`.

`ofCoeffList (coeffMul p q) = ofCoeffList p * ofCoeffList q` -/
@[expose] def coeffMul [Semiring R] (p q : List R) : List R :=
  p.foldr (fun c acc => coeffAddSmul c q (0 :: acc)) []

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
