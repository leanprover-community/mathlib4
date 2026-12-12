/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Algebra.Equiv
public import Mathlib.Algebra.Algebra.Rat

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Homomorphisms of `ℚ`-algebras
-/

@[expose] public section

variable {R S : Type*} [Ring R] [Ring S] [Algebra ℚ R] [Algebra ℚ S]

namespace RingHom

/-- Reinterpret a `RingHom` as a `ℚ`-algebra homomorphism. This actually yields an equivalence,
see `RingHom.equivRatAlgHom`. -/
def toRatAlgHom (f : R →+* S) : R →ₐ[ℚ] S :=
  { f with commutes' := f.map_rat_algebraMap }

@[simp]
theorem toRingHom_toRatAlgHom (f : R →+* S) :
    f.toRatAlgHom.toRingHom = f :=
  RingHom.ext fun _x => rfl

@[deprecated toRingHom_toRatAlgHom +typeChanged (since := "2026-12-09")]
theorem toRatAlgHom_toRingHom (f : R →+* S) :
    RingHom.ofClass f.toRatAlgHom = f :=
  RingHom.ext fun _x => rfl

@[simp]
theorem toRatAlgHom_apply (f : R →+* S) (x : R) :
    f.toRatAlgHom x = f x :=
  rfl

end RingHom

@[simp]
theorem AlgHom.toRatAlgHom_toRingHom (f : R →ₐ[ℚ] S) : f.toRingHom.toRatAlgHom = f :=
  AlgHom.ext fun _x => rfl

@[deprecated AlgHom.toRatAlgHom_toRingHom +typeChanged (since := "2026-12-09")]
theorem AlgHom.toRingHom_toRatAlgHom (f : R →ₐ[ℚ] S) : (RingHom.ofClass f).toRatAlgHom = f :=
  AlgHom.ext fun _x => rfl

variable (R) (S) in
/-- The equivalence between `RingHom` and `ℚ`-algebra homomorphisms. -/
@[simps]
def RingHom.equivRatAlgHom : (R →+* S) ≃ (R →ₐ[ℚ] S) where
  toFun := RingHom.toRatAlgHom
  invFun := AlgHom.toRingHom

namespace RingEquiv

/-- Reinterpret a `RingEquiv` as a `ℚ`-algebra isomorphism. This actually yields an
equivalence, see `RingEquiv.equivRatAlgEquiv`. -/
@[simps! -isSimp apply]
def toRatAlgEquiv (f : R ≃+* S) : R ≃ₐ[ℚ] S where
  toEquiv := f
  __ := f.toRingHom.toRatAlgHom

@[simp]
theorem coe_toRatAlgEquiv (f : R ≃+* S) : ⇑f.toRatAlgEquiv = ⇑f := rfl

@[simp]
theorem toRingEquiv_toRatAlgEquiv (f : R ≃+* S) :
    f.toRatAlgEquiv = f :=
  rfl

theorem toAlgHom_toRatAlgEquiv (f : R ≃+* S) :
    f.toRatAlgEquiv.toAlgHom = f.toRingHom.toRatAlgHom :=
  rfl

@[simp]
theorem symm_toRatAlgEquiv (f : R ≃+* S) :
    f.toRatAlgEquiv.symm = f.symm.toRatAlgEquiv :=
  rfl

end RingEquiv

@[simp]
theorem AlgEquiv.toRatAlgEquiv_toRingEquiv (f : R ≃ₐ[ℚ] S) : (f : R ≃+* S).toRatAlgEquiv = f :=
  rfl

variable (R) (S) in
/-- The equivalence between `RingEquiv` and `ℚ`-algebra isomorphisms. -/
@[simps apply symm_apply]
def RingEquiv.equivRatAlgEquiv : (R ≃+* S) ≃ (R ≃ₐ[ℚ] S) where
  toFun := RingEquiv.toRatAlgEquiv
  invFun := AlgEquiv.toRingEquiv

lemma RingEquiv.toRatAlgEquiv_injective :
    Function.Injective (RingEquiv.toRatAlgEquiv : (R ≃+* S) → _) :=
  (RingEquiv.equivRatAlgEquiv R S).injective
