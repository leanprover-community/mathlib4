/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.RingTheory.Bialgebra.Quotient
public import Mathlib.RingTheory.HopfAlgebra.Convolution

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Hopf algebra structure on quotients

If the antipode of an `R`-Hopf algebra `A` descends along a bialgebra congruence `c`, then
`c.Quotient` is again a Hopf algebra. A _Hopf ideal_ of `A` is a biideal stable under the
antipode, and the quotient by a Hopf ideal inherits a Hopf algebra structure.

## Main definitions

* `RingCon.IsHopfAlgebraCon R c` : `IsBialgebraCon R c` together with descent of the antipode.
* `Ideal.IsHopfIdeal R I` : `I` is a coideal (as an `R`-submodule) stable under the antipode.

## Main results

* `HopfAlgebra R c.Quotient` instance when `[c.IsHopfAlgebraCon R]`.
* `HopfAlgebra R (A ⧸ I)` instance when `[I.IsTwoSided]` and `[I.IsHopfIdeal R]`.
-/

public section

namespace RingCon

open HopfAlgebra

variable {R A : Type*} [CommSemiring R] [Semiring A]

section HopfAlgebraStruct

variable [HopfAlgebraStruct R A]

variable (R) in
/-- A ring congruence `c` on an `R`-Hopf algebra is a Hopf algebra congruence if it is a
bialgebra congruence along which the antipode also descends. -/
@[mk_iff]
class IsHopfAlgebraCon (c : RingCon A) : Prop extends IsBialgebraCon R c where
  antipode_rel : ∀ ⦃x y : A⦄, c x y → c (antipode R x) (antipode R y)

variable (c : RingCon A) [hc : c.IsHopfAlgebraCon R]

/-- The antipode of `c.Quotient`, sending `↑a` to `↑(antipode R a)`. -/
instance Quotient.instHopfAlgebraStruct : HopfAlgebraStruct R c.Quotient where
  antipode :=
    { toFun := Quotient.map (antipode R) hc.antipode_rel
      map_add' := Quotient.ind₂ fun x y ↦ congrArg c.mk' (map_add (antipode R) x y)
      map_smul' r := Quotient.ind fun x ↦ congrArg c.mk' (map_smul (antipode R) r x) }

@[simp]
lemma antipode_coe (a : A) : antipode R (a : c.Quotient) = ↑(antipode R a) := rfl

end HopfAlgebraStruct

variable [HopfAlgebra R A] {c : RingCon A}

/-- A bialgebra congruence is a Hopf algebra congruence if it lies below the kernel of the
antipode followed by the quotient map, as a homomorphism into the opposite algebra. -/
lemma IsHopfAlgebraCon.of_le_ker [c.IsBialgebraCon R]
    (h : c ≤ ker ((AlgHom.op (c.mkₐ R)).comp (antipodeAlgHomOp R A)).toRingHom) :
    c.IsHopfAlgebraCon R where
  antipode_rel _ _ hxy := c.eq.1 <| MulOpposite.op_injective <| h hxy

variable (c) [hc : c.IsHopfAlgebraCon R]

variable (R) in
lemma IsHopfAlgebraCon.le_ker_antipode :
    c ≤ ker ((AlgHom.op (c.mkₐ R)).comp (antipodeAlgHomOp R A)).toRingHom :=
  fun _ _ hxy ↦ congrArg MulOpposite.op <| c.eq.2 <| hc.antipode_rel hxy

/-- The Hopf algebra structure on `c.Quotient` when `c` is a Hopf algebra congruence. -/
noncomputable instance Quotient.instHopfAlgebra : HopfAlgebra R c.Quotient :=
  .ofSurjective (c.mkBialgHom R) (c.mkBialgHom_surjective R) fun _ ↦ rfl

end RingCon

section Ideal

open Bialgebra.Quotient Coalgebra HopfAlgebra Ideal.Quotient LinearMap

variable {R A : Type*} [CommRing R] [Ring A]

section HopfAlgebraStruct

variable [HopfAlgebraStruct R A]

variable (R) in
/-- An ideal whose underlying `R`-submodule is a coideal and which is stable under the
antipode (`S(I) ⊆ I`). Together with `I.IsTwoSided`, this makes `I` a _Hopf ideal_. -/
@[mk_iff]
class Ideal.IsHopfIdeal (I : Ideal A) : Prop extends (I.restrictScalars R).IsCoideal where
  antipode_mem : ∀ ⦃x : A⦄, x ∈ I → antipode R x ∈ I

end HopfAlgebraStruct

namespace HopfAlgebra.Quotient

section HopfAlgebraStruct

variable [HopfAlgebraStruct R A] (I : Ideal A) [I.IsTwoSided] [I.IsHopfIdeal R]

instance : HopfAlgebraStruct R (A ⧸ I) where
  antipode := Submodule.mapQ (I.restrictScalars R) (I.restrictScalars R)
    (antipode R) (Ideal.IsHopfIdeal.antipode_mem (R := R))

@[simp]
lemma antipode_mk (a : A) :
    antipode R (Ideal.Quotient.mk I a) = Ideal.Quotient.mk I (antipode R a) := rfl

@[deprecated antipode_mk +typeChanged (since := "2026-09-19")]
lemma antipode_comp_mkₐ :
    antipode R ∘ₗ (Ideal.Quotient.mkₐ R I).toLinearMap =
      (Ideal.Quotient.mkₐ R I).toLinearMap ∘ₗ antipode R := by ext; simp

end HopfAlgebraStruct

variable [HopfAlgebra R A] (I : Ideal A) [I.IsTwoSided] [I.IsHopfIdeal R]

noncomputable instance : HopfAlgebra R (A ⧸ I) :=
  .ofSurjective (mkBialgHom I) mk_surjective fun _ ↦ rfl

end HopfAlgebra.Quotient

end Ideal
