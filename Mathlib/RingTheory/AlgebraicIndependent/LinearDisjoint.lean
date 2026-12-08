/-
Copyright (c) 2026 Jack McCarthy. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jack McCarthy
-/
module

public import Mathlib.FieldTheory.LinearDisjoint
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.RingTheory.TensorProduct.MvPolynomial

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Algebraic independence and linear disjointness

Let `x : ι → S` be a family of elements of a commutative `R`-algebra `S` which is algebraically
independent over `R`, and let `A` be an `R`-subalgebra of `S`. Then `A` and `R[x]` are linearly
disjoint over `R` if and only if `x` remains algebraically independent over `A`.

## Main results

* `Subalgebra.linearDisjoint_adjoin_iff_algebraicIndependent`: the statement above.
* `IntermediateField.linearDisjoint_adjoin_iff_algebraicIndependent`: the analogous statement for
  an intermediate field `A` of a field extension `E / F` and the purely transcendental intermediate
  field `F(x)`.
* `IntermediateField.LinearDisjoint.of_algebraicIndependent`: an algebraic extension is linearly
  disjoint from a purely transcendental extension. Consequently, `[A(x) : F(x)] = [A : F]`
  (`IntermediateField.adjoin_rank_eq_rank_of_algebraicIndependent`).
-/

public section

open MvPolynomial

open scoped TensorProduct

namespace Subalgebra

variable {R S ι : Type*} [CommRing R] [CommRing S] [Algebra R S]
variable {A : Subalgebra R S} {x : ι → S}

/-- If `x` is algebraically independent over `R`, then a subalgebra `A` is linearly disjoint from
`R[x]` if and only if `x` is algebraically independent over `A`. -/
theorem linearDisjoint_adjoin_iff_algebraicIndependent (hx : AlgebraicIndependent R x) :
    A.LinearDisjoint (Algebra.adjoin R (Set.range x)) ↔ AlgebraicIndependent A x := by
  -- `aeval x : A[X] → S` is the composite of `A[X] ≃ A ⊗[R] R[X] ≃ A ⊗[R] R[x]` with the
  -- multiplication map `A ⊗[R] R[x] → S`.
  let e : MvPolynomial ι A ≃ₐ[R] A ⊗[R] Algebra.adjoin R (Set.range x) :=
    ((algebraTensorAlgEquiv R A).symm.restrictScalars R).trans
      (Algebra.TensorProduct.congr AlgEquiv.refl hx.aevalEquiv)
  have key : ⇑(aeval x : MvPolynomial ι A →ₐ[A] S) =
      A.mulMap (Algebra.adjoin R (Set.range x)) ∘ e :=
    congrArg DFunLike.coe <| MvPolynomial.algHom_ext' (f := (aeval x).restrictScalars R)
      (g := (A.mulMap (Algebra.adjoin R (Set.range x))).comp e.toAlgHom)
      (by ext; simp [e]) (by simp [e])
  rw [linearDisjoint_iff_injective, algebraicIndependent_iff_injective_aeval, key,
    Function.Injective.of_comp_iff' _ e.bijective]

end Subalgebra

namespace IntermediateField

variable {F E ι : Type*} [Field F] [Field E] [Algebra F E]
variable {A : IntermediateField F E} {x : ι → E}

open scoped algebraAdjoinAdjoin in
/-- An intermediate field `A` is linearly disjoint from `F(S)` if and only if it is linearly
disjoint (as a subalgebra) from `F[S]`. -/
theorem linearDisjoint_adjoin_iff (S : Set E) :
    A.LinearDisjoint (adjoin F S) ↔ A.toSubalgebra.LinearDisjoint (Algebra.adjoin F S) :=
  ⟨fun H ↦ (linearDisjoint_iff'.1 H).of_le_right_of_flat (algebra_adjoin_le_adjoin F S),
    fun H ↦ .of_basis_left _ <| (LinearIndependent.iff_fractionRing (Algebra.adjoin F S) _).1 <|
      H.linearIndependent_left_of_flat (Module.Free.chooseBasis F A).linearIndependent⟩

/-- If `x` is algebraically independent over `F`, then an intermediate field `A` is linearly
disjoint from `F(x)` if and only if `x` is algebraically independent over `A`. -/
theorem linearDisjoint_adjoin_iff_algebraicIndependent (hx : AlgebraicIndependent F x) :
    A.LinearDisjoint (adjoin F (Set.range x)) ↔ AlgebraicIndependent A x :=
  (linearDisjoint_adjoin_iff _).trans (Subalgebra.linearDisjoint_adjoin_iff_algebraicIndependent hx)

/-- An algebraic extension is linearly disjoint from a purely transcendental extension:
if `A / F` is algebraic and `x` is algebraically independent over `F`,
then `A` and `F(x)` are linearly disjoint over `F`. -/
theorem LinearDisjoint.of_algebraicIndependent [Algebra.IsAlgebraic F A]
    (hx : AlgebraicIndependent F x) : A.LinearDisjoint (adjoin F (Set.range x)) :=
  (linearDisjoint_adjoin_iff_algebraicIndependent hx).2 (hx.extendScalars A)

/-- If `A / F` is algebraic and `x` is algebraically independent over `F`,
then `[A(x) : F(x)] = [A : F]`. -/
theorem adjoin_rank_eq_rank_of_algebraicIndependent [Algebra.IsAlgebraic F A]
    (hx : AlgebraicIndependent F x) :
    Module.rank (adjoin F (Set.range x)) (adjoin (adjoin F (Set.range x)) (A : Set E)) =
      Module.rank F A :=
  (LinearDisjoint.of_algebraicIndependent hx).adjoin_rank_eq_rank_left_of_isAlgebraic_left

end IntermediateField
