/-
Copyright (c) 2024 Jz Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jz Pan
-/
module

public import Mathlib.Algebra.Polynomial.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Basis of a polynomial ring
-/

@[expose] public noncomputable section

open Module

universe u

variable (R : Type u) [Semiring R]

namespace Polynomial

/-- The monomials form a basis on `R[X]`. To get the rank of a polynomial ring,
use this and `Module.Basis.mk_eq_rank`. -/
def basisMonomials : Basis ℕ R R[X] :=
  .ofRepr <| AddMonoidAlgebra.coeffLinearEquiv _

@[simp]
theorem coe_basisMonomials : (basisMonomials R : ℕ → R[X]) = fun s => monomial s 1 := rfl

end Polynomial
