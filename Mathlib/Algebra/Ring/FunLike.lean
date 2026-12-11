/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Algebra.GroupWithZero.FunLike
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Algebra.Ring.Pi

import Mathlib.Tactic.Finiteness.Attr

/-! # Ring instances for `FunLike` types
In this file we define various instances related to ring for `FunLike` types.
There are two different variants: either the multiplication is given by composition or it is
pointwise multiplication.

Note that currently, these are not registered as instances, but only `abbrev`s to avoid long
typeclass searches. See note [IsApply classes].
-/

public section

variable {F α R : Type*} {β : α → Type*}

namespace FunLike

section RingHom

variable [DFunLike F α β] [NonAssocSemiring F] [∀ a, NonAssocSemiring (β a)]
  [IsZeroApply F] [IsOneApply F] [IsAddApply F] [IsMulApply F]

variable (F) in
/-- Coercion as a ring homomorphism. -/
@[expose]
def coeRingHom : F →+* (a : α) → β a where
  toFun f := f
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp

@[simp]
theorem coeRingHom_apply (f : F) : coeRingHom F f = f := rfl

@[norm_cast]
theorem coe_coeRingHom : (coeRingHom F : F → (a : α) → β a) = DFunLike.coe := rfl

@[simp, norm_cast]
theorem toMonoidHom_coeRingHom : (coeRingHom F : F →* (a : α) → β a) = coeMonoidHom F α β := rfl

@[simp, norm_cast]
theorem toAddMonoidHom_coeRingHom : (coeRingHom F : F →+ (a : α) → β a) = coeAddMonoidHom F α β :=
  rfl

@[simp, norm_cast]
theorem toMulHom_coeRingHom : (coeRingHom F : F →ₙ* (a : α) → β a) = coeMulHom F α β := rfl

@[simp, norm_cast]
theorem toAddHom_coeRingHom : (coeRingHom F : F →ₙ+ (a : α) → β a) = coeAddHom F α β := rfl

variable (F) in
/-- Evaluation as a ring homomorphism. -/
@[expose, simps!]
def evalRingHom (x : α) : F →+* β x := (Pi.evalRingHom _ x).comp (coeRingHom F)

@[simp, norm_cast]
theorem toMonoidHom_evalRingHom (x : α) : (evalRingHom F x : F →* β x) = evalMonoidHom F x := rfl

@[simp, norm_cast]
theorem toAddMonoidHom_evalRingHom (x : α) : (evalRingHom F x : F →+ β x) = evalAddMonoidHom F x :=
  rfl

@[simp, norm_cast]
theorem toMulHom_evalRingHom (x : α) : (evalRingHom F x : F →ₙ* β x) = evalMulHom F x := rfl

@[simp, norm_cast]
theorem toAddHom_evalRingHom (x : α) : (evalRingHom F x : F →ₙ+ β x) = evalAddHom F x := rfl

end RingHom

section Comp

section Semiring

variable [FunLike F α α] [Zero F] [One F] [Mul F] [Add F] [NPow F] [AddCommMonoid α]
  [IsZeroApply F] [IsAddApply F] [IsOneApplyEqSelf F] [IsMulApplyEqComp F] [IsNPowApplyEqIterate F]
  [SMul ℕ+ F] [IsSMulApply ℕ+ F]
  [SMul ℕ F] [IsSMulApply ℕ F] [AddMonoidHomClass F α α] [NatCast F] [IsNatCastApplyEqSMul F]

/-- A `FunLike` type with `(f * g) x = f (g x)` is a `Semiring`. -/
protected abbrev compSemiring : Semiring F where
  __ := FunLike.compMonoidWithZero
  __ := FunLike.addCommMonoid
  left_distrib f g h := by apply DFunLike.ext; simp
  right_distrib _ _ _ := by apply DFunLike.ext; simp
  natCast_zero := by apply DFunLike.ext; simp
  natCast_succ n := by apply DFunLike.ext; simp [succ_nsmul]

end Semiring

section Ring

variable [FunLike F α α] [Zero F] [One F] [Mul F] [Add F] [Neg F] [Sub F] [NPow F]
  [AddCommGroup α]
  [IsZeroApply F] [IsAddApply F] [IsOneApplyEqSelf F] [IsMulApplyEqComp F]
  [IsNegApply F] [IsSubApply F] [IsNPowApplyEqIterate F]
  [SMul ℕ+ F] [IsSMulApply ℕ+ F]
  [SMul ℕ F] [IsSMulApply ℕ F]
  [SMul ℤ F] [IsSMulApply ℤ F] [AddMonoidHomClass F α α]
  [NatCast F] [IsNatCastApplyEqSMul F] [IntCast F] [IsIntCastApplyEqSMul F]

/-- A `FunLike` type with `(f * g) x = f (g x)` is a `Ring`. -/
protected abbrev compRing : Ring F where
  __ := FunLike.compSemiring
  __ := FunLike.addCommGroup
  intCast_ofNat _ := by apply DFunLike.ext; simp
  intCast_negSucc n := by apply DFunLike.ext; simp [succ_nsmul]

end Ring

end Comp

section PointwiseMul

variable [DFunLike F α β] [Add F] [Mul F]

/-- A `FunLike` type with `(f * g) x = f x * g x` has left distributivity if `β` does. -/
protected theorem leftDistribClass [∀ a, Mul (β a)] [∀ a, Add (β a)]
    [∀ a, LeftDistribClass (β a)] [IsAddApply F] [IsMulApply F] :
    LeftDistribClass F where
  left_distrib _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [left_distrib]

/-- A `FunLike` type with `(f * g) x = f x * g x` has right distributivity if `β` does. -/
protected theorem rightDistribClass [∀ a, Mul (β a)] [∀ a, Add (β a)]
    [∀ a, RightDistribClass (β a)] [IsAddApply F] [IsMulApply F] :
    RightDistribClass F where
  right_distrib _ _ _ := DFunLike.ext _ _ fun _ ↦ by simp [right_distrib]

variable [Zero F] [One F] [Neg F] [Sub F] [SMul ℕ+ F] [SMul ℕ F] [SMul ℤ F]
  [Pow F ℕ+] [Pow F ℕ] [NatCast F] [IntCast F]

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `Distrib` if `β` is a `Distrib`. -/
protected abbrev distrib [∀ a, Distrib (β a)] [IsAddApply F] [IsMulApply F] :
    Distrib F :=
  DFunLike.coe_injective.distrib (fun (f : F) ↦ (f : (a : α) → β a)) coe_add coe_mul

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `HasDistribNeg` if `β` is a
`HasDistribNeg`. -/
protected abbrev hasDistribNeg [∀ a, Mul (β a)] [∀ a, HasDistribNeg (β a)] [IsNegApply F]
    [IsMulApply F] :
    HasDistribNeg F :=
  DFunLike.coe_injective.hasDistribNeg (fun (f : F) ↦ (f : (a : α) → β a)) coe_neg coe_mul

/-- A `FunLike` type with `(f * g) x = f x * g x` is an `AddMonoidWithOne` if `β` is an
`AddMonoidWithOne`. -/
protected abbrev addMonoidWithOne [∀ a, AddMonoidWithOne (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsNatCastApply F] :
    AddMonoidWithOne F :=
  DFunLike.coe_injective.addMonoidWithOne (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one
    coe_add coe_smul coe_smul coe_natCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is an `AddCommMonoidWithOne` if `β` is an
`AddCommMonoidWithOne`. -/
protected abbrev addCommMonoidWithOne [∀ a, AddCommMonoidWithOne (β a)] [IsZeroApply F]
    [IsOneApply F] [IsAddApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsNatCastApply F] :
    AddCommMonoidWithOne F :=
  DFunLike.coe_injective.addCommMonoidWithOne (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one
    coe_add coe_smul coe_smul coe_natCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is an `AddGroupWithOne` if `β` is an
`AddGroupWithOne`. -/
protected abbrev addGroupWithOne [∀ a, AddGroupWithOne (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsNegApply F] [IsSubApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F]
    [IsSMulApply ℤ F] [IsNatCastApply F] [IsIntCastApply F] :
    AddGroupWithOne F :=
  DFunLike.coe_injective.addGroupWithOne (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one
    coe_add coe_neg coe_sub coe_smul coe_smul coe_smul coe_natCast coe_intCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is an `AddCommGroupWithOne` if `β` is an
`AddCommGroupWithOne`. -/
protected abbrev addCommGroupWithOne [∀ a, AddCommGroupWithOne (β a)] [IsZeroApply F]
    [IsOneApply F] [IsAddApply F] [IsNegApply F] [IsSubApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F]
    [IsSMulApply ℤ F] [IsNatCastApply F] [IsIntCastApply F] :
    AddCommGroupWithOne F :=
  DFunLike.coe_injective.addCommGroupWithOne (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one
    coe_add coe_neg coe_sub coe_smul coe_smul coe_smul coe_natCast coe_intCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalNonAssocSemiring` if `β` is a
`NonUnitalNonAssocSemiring`. -/
protected abbrev nonUnitalNonAssocSemiring [∀ a, NonUnitalNonAssocSemiring (β a)] [IsZeroApply F]
    [IsAddApply F] [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] :
    NonUnitalNonAssocSemiring F :=
  DFunLike.coe_injective.nonUnitalNonAssocSemiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero
    coe_add coe_mul coe_smul coe_smul

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalNonAssocCommSemiring` if `β` is a
`NonUnitalNonAssocCommSemiring`. -/
protected abbrev nonUnitalNonAssocCommSemiring [∀ a, NonUnitalNonAssocCommSemiring (β a)]
    [IsZeroApply F] [IsAddApply F] [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] :
    NonUnitalNonAssocCommSemiring F :=
  DFunLike.coe_injective.nonUnitalNonAssocCommSemiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero
    coe_add coe_mul coe_smul coe_smul

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalSemiring` if `β` is a
`NonUnitalSemiring`. -/
protected abbrev nonUnitalSemiring [∀ a, NonUnitalSemiring (β a)] [IsZeroApply F]
    [IsAddApply F] [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsPowApply ℕ+ F] :
    NonUnitalSemiring F :=
  DFunLike.coe_injective.nonUnitalSemiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_add
    coe_mul coe_smul coe_smul coe_pow

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonAssocSemiring` if `β` is a
`NonAssocSemiring`. -/
protected abbrev nonAssocSemiring [∀ a, NonAssocSemiring (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsNatCastApply F] :
    NonAssocSemiring F :=
  DFunLike.coe_injective.nonAssocSemiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one
    coe_add coe_mul coe_smul coe_smul coe_natCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonAssocCommSemiring` if `β` is a
`NonAssocCommSemiring`. -/
protected abbrev nonAssocCommSemiring [∀ a, NonAssocCommSemiring (β a)] [IsZeroApply F]
    [IsOneApply F] [IsAddApply F] [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F]
    [IsNatCastApply F] :
    NonAssocCommSemiring F :=
  DFunLike.coe_injective.nonAssocCommSemiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one
    coe_add coe_mul coe_smul coe_smul coe_natCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `Semiring` if `β` is a `Semiring`. -/
protected abbrev semiring [∀ a, Semiring (β a)] [IsZeroApply F] [IsOneApply F] [IsAddApply F]
    [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsPowApply ℕ+ F] [IsPowApply ℕ F]
    [IsNatCastApply F] :
    Semiring F :=
  DFunLike.coe_injective.semiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one coe_add
    coe_mul coe_smul coe_smul coe_pow coe_pow coe_natCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalCommSemiring` if `β` is a
`NonUnitalCommSemiring`. -/
protected abbrev nonUnitalCommSemiring [∀ a, NonUnitalCommSemiring (β a)] [IsZeroApply F]
    [IsAddApply F] [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsPowApply ℕ+ F] :
    NonUnitalCommSemiring F :=
  DFunLike.coe_injective.nonUnitalCommSemiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_add
    coe_mul coe_smul coe_smul coe_pow

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `CommSemiring` if `β` is a `CommSemiring`. -/
protected abbrev commSemiring [∀ a, CommSemiring (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsMulApply F] [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsPowApply ℕ+ F]
    [IsPowApply ℕ F] [IsNatCastApply F] :
    CommSemiring F :=
  DFunLike.coe_injective.commSemiring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one coe_add
    coe_mul coe_smul coe_smul coe_pow coe_pow coe_natCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalNonAssocRing` if `β` is a
`NonUnitalNonAssocRing`. -/
protected abbrev nonUnitalNonAssocRing [∀ a, NonUnitalNonAssocRing (β a)] [IsZeroApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] :
    NonUnitalNonAssocRing F :=
  DFunLike.coe_injective.nonUnitalNonAssocRing (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_add
    coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalNonAssocCommRing` if `β` is a
`NonUnitalNonAssocCommRing`. -/
protected abbrev nonUnitalNonAssocCommRing [∀ a, NonUnitalNonAssocCommRing (β a)] [IsZeroApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] :
    NonUnitalNonAssocCommRing F :=
  DFunLike.coe_injective.nonUnitalNonAssocCommRing (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero
    coe_add coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalRing` if `β` is a
`NonUnitalRing`. -/
protected abbrev nonUnitalRing [∀ a, NonUnitalRing (β a)] [IsZeroApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] [IsPowApply ℕ+ F] :
    NonUnitalRing F :=
  DFunLike.coe_injective.nonUnitalRing (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_add
    coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul coe_pow

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonAssocRing` if `β` is a `NonAssocRing`. -/
protected abbrev nonAssocRing [∀ a, NonAssocRing (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] [IsNatCastApply F]
    [IsIntCastApply F] :
    NonAssocRing F :=
  DFunLike.coe_injective.nonAssocRing (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one coe_add
    coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul coe_natCast coe_intCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonAssocCommRing` if `β` is a
`NonAssocCommRing`. -/
protected abbrev nonAssocCommRing [∀ a, NonAssocCommRing (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] [IsNatCastApply F] [IsIntCastApply F] :
    NonAssocCommRing F :=
  DFunLike.coe_injective.nonAssocCommRing (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one
    coe_add coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul coe_natCast coe_intCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `Ring` if `β` is a `Ring`. -/
protected abbrev ring [∀ a, Ring (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] [IsPowApply ℕ+ F] [IsPowApply ℕ F]
    [IsNatCastApply F] [IsIntCastApply F] :
    Ring F :=
  DFunLike.coe_injective.ring (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one coe_add
    coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul coe_pow coe_pow coe_natCast coe_intCast

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `NonUnitalCommRing` if `β` is a
`NonUnitalCommRing`. -/
protected abbrev nonUnitalCommRing [∀ a, NonUnitalCommRing (β a)] [IsZeroApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] [IsPowApply ℕ+ F] :
    NonUnitalCommRing F :=
  DFunLike.coe_injective.nonUnitalCommRing (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_add
    coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul coe_pow

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `CommRing` if `β` is a `CommRing`. -/
protected abbrev commRing [∀ a, CommRing (β a)] [IsZeroApply F] [IsOneApply F]
    [IsAddApply F] [IsMulApply F] [IsNegApply F] [IsSubApply F]
    [IsSMulApply ℕ+ F] [IsSMulApply ℕ F] [IsSMulApply ℤ F] [IsPowApply ℕ+ F] [IsPowApply ℕ F]
    [IsNatCastApply F] [IsIntCastApply F] :
    CommRing F :=
  DFunLike.coe_injective.commRing (fun (f : F) ↦ (f : (a : α) → β a)) coe_zero coe_one coe_add
    coe_mul coe_neg coe_sub coe_smul coe_smul coe_smul coe_pow coe_pow coe_natCast coe_intCast

end PointwiseMul

end FunLike
