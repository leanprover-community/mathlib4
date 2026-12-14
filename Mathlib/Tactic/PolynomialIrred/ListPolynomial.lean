/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Algebra.Ring.Defs
public meta import Mathlib.Data.List.DropRight

/-!
# Polynomial arithmetic on lists of coefficients

This file is copied from `Mathlib.Tactic.RealRootCount.SturmCertificate`, with `ℚ` generalised to
`K`.

TODO: refactor the two files to share it.
-/

public meta section

namespace Mathlib.Tactic.PolynomialIrred

variable {R : Type*}

/-- The last entry of `p`, or `0` for `[]`. When it is nonzero, it is the leading coefficient of
the polynomial that `p` represents.

`coeffLead p ≠ 0 → (ofCoeffList p).leadingCoeff = coeffLead p` -/
def coeffLead [Zero R] (p : List R) : R := p.getLastD 0

/-- The coefficient list of `c • p + q`.

`ofCoeffList (coeffAddSmul c p q) = c • ofCoeffList p + ofCoeffList q` -/
def coeffAddSmul [Semiring R] (c : R) : List R → List R → List R
  | [], q => q
  | x :: p, [] => c * x :: coeffAddSmul c p []
  | x :: p, y :: q => (c * x + y) :: coeffAddSmul c p q

/-- The coefficient list of `p * q`.

`ofCoeffList (coeffMul p q) = ofCoeffList p * ofCoeffList q` -/
def coeffMul [Semiring R] (p q : List R) : List R :=
  p.foldr (fun c acc => coeffAddSmul c q (0 :: acc)) []

-- These are the classes that `ZMod p` has for every `p`, so that the tactic needs no
-- `Fact p.Prime` to compute in `ZMod p`.
variable {K : Type*} [CommRing K] [Inv K] [DecidableEq K]

/-- Compute the division of the polynomials that `p` and `q` represent, when `K` is a field.

Returns `(quot, rem)` which satisfies `p = quot * q + rem` and `rem` has lower degree than `q`.
Division by the zero polynomial is defined as: `divMod p [] = ([], p)`. -/
def divMod (p q : List K) : List K × List K := Id.run do
  let q := q.rdropWhile (· == 0)
  if q.isEmpty then return ([], p.rdropWhile (· == 0))
  let mut rem := p.rdropWhile (· == 0)
  let mut quot : List K := []
  for _ in [0:rem.length + 1 - q.length] do
    if rem.length < q.length then break
    let c := coeffLead rem * (coeffLead q)⁻¹
    let shift := List.replicate (rem.length - q.length) 0
    quot := coeffAddSmul c (shift ++ [1]) quot
    rem := (coeffAddSmul (-c) (shift ++ q) rem).rdropWhile (· == 0)
  return (quot, rem)

end Mathlib.Tactic.PolynomialIrred
