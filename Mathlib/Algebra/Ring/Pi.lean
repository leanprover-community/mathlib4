/-
Copyright (c) 2018 Simon Hudon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simon Hudon, Patrick Massot
-/
module

public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Algebra.GroupWithZero.Pi
public import Mathlib.Algebra.Ring.CompTypeclasses

import Mathlib.Data.Int.Cast.Pi
import Mathlib.Data.Nat.Cast.Pi

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Pi instances for ring

This file defines instances for ring, semiring and related structures on Pi Types
-/

@[expose] public section

-- Porting note: used to import `tactic.pi_instances`

namespace Pi

universe u v w

variable {I : Type u}

-- The indexing type
variable {f : I → Type v}

variable (i : I)

instance leftDistribClass [∀ i, Mul (f i)] [∀ i, Add (f i)] [∀ i, LeftDistribClass (f i)] :
    LeftDistribClass (∀ i : I, f i) where
  left_distrib _ _ _ := funext fun _ ↦ left_distrib _ _ _

instance rightDistribClass [∀ i, Mul (f i)] [∀ i, Add (f i)] [∀ i, RightDistribClass (f i)] :
    RightDistribClass (∀ i : I, f i) where
  right_distrib _ _ _ := funext fun _ ↦ right_distrib _ _ _

instance distrib [∀ i, Distrib <| f i] : Distrib (∀ i : I, f i) where
  left_distrib := by intros; ext; exact mul_add _ _ _
  right_distrib := by intros; ext; exact add_mul _ _ _

instance hasDistribNeg [∀ i, Mul (f i)] [∀ i, HasDistribNeg (f i)] : HasDistribNeg (∀ i, f i) where
  neg_mul _ _ := funext fun _ ↦ neg_mul _ _
  mul_neg _ _ := funext fun _ ↦ mul_neg _ _

instance addMonoidWithOne [∀ i, AddMonoidWithOne (f i)] : AddMonoidWithOne (∀ i, f i) where
  __ := instNatCast
  natCast_zero := funext fun _ ↦ AddMonoidWithOne.natCast_zero
  natCast_succ n := funext fun _ ↦ AddMonoidWithOne.natCast_succ n

instance addCommMonoidWithOne [∀ i, AddCommMonoidWithOne (f i)] :
    AddCommMonoidWithOne (∀ i, f i) :=
  { Pi.addMonoidWithOne, Pi.addCommMonoid with }

instance addGroupWithOne [∀ i, AddGroupWithOne (f i)] : AddGroupWithOne (∀ i, f i) where
  __ := addGroup
  __ := addMonoidWithOne
  __ := instIntCast
  intCast_ofNat n := funext fun _ ↦ AddGroupWithOne.intCast_ofNat n
  intCast_negSucc n := funext fun _ ↦ AddGroupWithOne.intCast_negSucc n

/-- A product of `AddCommGroupWithOne`s is an `AddCommGroupWithOne`. -/
instance addCommGroupWithOne [∀ i, AddCommGroupWithOne (f i)] : AddCommGroupWithOne (∀ i, f i) :=
  { Pi.addGroupWithOne, Pi.addCommGroup with }

instance nonUnitalNonAssocSemiring [∀ i, NonUnitalNonAssocSemiring <| f i] :
    NonUnitalNonAssocSemiring (∀ i : I, f i) :=
  { Pi.distrib, Pi.addCommMonoid, Pi.mulZeroClass with }

instance nonUnitalNonAssocCommSemiring [∀ i, NonUnitalNonAssocCommSemiring <| f i] :
    NonUnitalNonAssocCommSemiring (∀ i : I, f i) :=
  { Pi.nonUnitalNonAssocSemiring, Pi.commMagma with }

instance nonUnitalSemiring [∀ i, NonUnitalSemiring <| f i] : NonUnitalSemiring (∀ i : I, f i) :=
  { Pi.nonUnitalNonAssocSemiring, Pi.semigroupWithZero with }

instance nonAssocSemiring [∀ i, NonAssocSemiring <| f i] : NonAssocSemiring (∀ i : I, f i) :=
  { Pi.nonUnitalNonAssocSemiring, Pi.mulZeroOneClass, Pi.addMonoidWithOne with }

instance nonAssocCommSemiring [∀ i, NonAssocCommSemiring <| f i] :
    NonAssocCommSemiring (∀ i : I, f i) :=
  { Pi.nonAssocSemiring, Pi.nonUnitalNonAssocCommSemiring with }

instance semiring [∀ i, Semiring <| f i] : Semiring (∀ i : I, f i) :=
  { Pi.nonUnitalSemiring, Pi.nonAssocSemiring, Pi.monoidWithZero with }

instance nonUnitalCommSemiring [∀ i, NonUnitalCommSemiring <| f i] :
    NonUnitalCommSemiring (∀ i : I, f i) :=
  { Pi.nonUnitalSemiring, Pi.commSemigroup with }

instance commSemiring [∀ i, CommSemiring <| f i] : CommSemiring (∀ i : I, f i) :=
  { Pi.semiring, Pi.commMonoid with }

instance nonUnitalNonAssocRing [∀ i, NonUnitalNonAssocRing <| f i] :
    NonUnitalNonAssocRing (∀ i : I, f i) :=
  { Pi.addCommGroup, Pi.nonUnitalNonAssocSemiring with }

instance nonUnitalNonAssocCommRing [∀ i, NonUnitalNonAssocCommRing <| f i] :
    NonUnitalNonAssocCommRing (∀ i : I, f i) :=
  { Pi.nonUnitalNonAssocRing, Pi.commMagma with }

instance nonUnitalRing [∀ i, NonUnitalRing <| f i] : NonUnitalRing (∀ i : I, f i) :=
  { Pi.nonUnitalNonAssocRing, Pi.nonUnitalSemiring with }

instance nonAssocRing [∀ i, NonAssocRing <| f i] : NonAssocRing (∀ i : I, f i) :=
  { Pi.nonUnitalNonAssocRing, Pi.nonAssocSemiring, Pi.addGroupWithOne with }

instance nonAssocCommRing [∀ i, NonAssocCommRing <| f i] : NonAssocCommRing (∀ i : I, f i) :=
  { Pi.nonAssocRing, Pi.nonUnitalNonAssocCommRing with }

instance ring [∀ i, Ring <| f i] : Ring (∀ i : I, f i) :=
  { Pi.semiring, Pi.addCommGroup, Pi.addGroupWithOne with }

instance nonUnitalCommRing [∀ i, NonUnitalCommRing <| f i] : NonUnitalCommRing (∀ i : I, f i) :=
  { Pi.nonUnitalRing, Pi.commSemigroup with }

instance commRing [∀ i, CommRing <| f i] : CommRing (∀ i : I, f i) :=
  { Pi.ring, Pi.commSemiring with }

end Pi

section NonUnitalRingHom

universe u v

variable {I : Type u}

/-- A family of non-unital ring homomorphisms `f a : γ →ₙ+* β a` defines a non-unital ring
homomorphism `NonUnitalRingHom.pi f : γ →+* Π a, β a` given by
`NonUnitalRingHom.pi f x b = f b x`. -/
@[simps]
def NonUnitalRingHom.pi {f : I → Type*} {γ : Type*} [∀ i, NonUnitalNonAssocSemiring (f i)]
    [NonUnitalNonAssocSemiring γ] (g : ∀ i, γ →ₙ+* f i) : γ →ₙ+* ∀ i, f i :=
  { MulHom.pi fun i => (g i).toMulHom, AddMonoidHom.pi fun i => (g i).toAddMonoidHom with
    toFun := fun x b => g b x }

@[deprecated (since := "2026-05-30")] protected alias Pi.nonUnitalRingHom := NonUnitalRingHom.pi
@[deprecated (since := "2026-05-30")] protected alias Pi.nonUnitalRingHom_apply :=
  NonUnitalRingHom.pi_apply

theorem NonUnitalRingHom.pi_injective {f : I → Type*} {γ : Type*} [Nonempty I]
    [∀ i, NonUnitalNonAssocSemiring (f i)] [NonUnitalNonAssocSemiring γ] (g : ∀ i, γ →ₙ+* f i)
    (hg : ∀ i, Function.Injective (g i)) : Function.Injective (NonUnitalRingHom.pi g) :=
  MulHom.pi_injective (fun i => (g i).toMulHom) hg

@[deprecated (since := "2026-05-30")] protected alias Pi.nonUnitalRingHom_injective :=
  NonUnitalRingHom.pi_injective

/-- Evaluation of functions into an indexed collection of non-unital rings at a point is a
non-unital ring homomorphism. This is `Function.eval` as a `NonUnitalRingHom`. -/
@[simps!]
def Pi.evalNonUnitalRingHom (f : I → Type v) [∀ i, NonUnitalNonAssocSemiring (f i)] (i : I) :
    (∀ i, f i) →ₙ+* f i :=
  { Pi.evalMulHom f i, Pi.evalAddMonoidHom f i with }

/-- `Function.const` as a `NonUnitalRingHom`. -/
@[simps]
def Pi.constNonUnitalRingHom (α β : Type*) [NonUnitalNonAssocSemiring β] : β →ₙ+* α → β :=
  { NonUnitalRingHom.pi fun _ => NonUnitalRingHom.id β with toFun := Function.const _ }

/-- Non-unital ring homomorphism between the function spaces `I → α` and `I → β`, induced by a
non-unital ring homomorphism `f` between `α` and `β`. -/
@[simps]
protected def NonUnitalRingHom.compLeft {α β : Type*} [NonUnitalNonAssocSemiring α]
    [NonUnitalNonAssocSemiring β] (f : α →ₙ+* β) (I : Type*) : (I → α) →ₙ+* I → β :=
  { f.toMulHom.compLeft I, f.toAddMonoidHom.compLeft I with toFun := fun h => f ∘ h }

end NonUnitalRingHom

section RingHom

universe u v

variable {I : Type u}

/-- A family of ring homomorphisms `f a : γ →+* β a` defines a ring homomorphism
`RingHom.pi f : γ →+* Π a, β a` given by `RingHom.pi f x b = f b x`. -/
@[simps]
protected def RingHom.pi {f : I → Type*} {γ : Type*} [∀ i, NonAssocSemiring (f i)]
    [NonAssocSemiring γ] (g : ∀ i, γ →+* f i) : γ →+* ∀ i, f i :=
  { MonoidHom.pi fun i => (g i).toMonoidHom, AddMonoidHom.pi fun i => (g i).toAddMonoidHom with
    toFun := fun x b => g b x }

@[deprecated (since := "2026-05-30")] protected alias Pi.ringHom := RingHom.pi
@[deprecated (since := "2026-05-30")] protected alias Pi.ringHom_apply := RingHom.pi_apply

theorem RingHom.pi_injective {f : I → Type*} {γ : Type*} [Nonempty I] [∀ i, NonAssocSemiring (f i)]
    [NonAssocSemiring γ] (g : ∀ i, γ →+* f i) (hg : ∀ i, Function.Injective (g i)) :
    Function.Injective (RingHom.pi g) :=
  MonoidHom.pi_injective (fun i => (g i).toMonoidHom) hg

@[deprecated (since := "2026-05-30")] protected alias Pi.ringHom_injective := RingHom.pi_injective

/-- Evaluation of functions into an indexed collection of rings at a point is a ring
homomorphism. This is `Function.eval` as a `RingHom`. -/
@[simps!]
def Pi.evalRingHom (f : I → Type v) [∀ i, NonAssocSemiring (f i)] (i : I) : (∀ i, f i) →+* f i :=
  { Pi.evalMonoidHom f i, Pi.evalAddMonoidHom f i with }

instance (f : I → Type*) [∀ i, Semiring (f i)] (i) :
    RingHomSurjective (Pi.evalRingHom f i) where
  is_surjective x := ⟨by classical exact (if h : · = i then h ▸ x else 0), by simp⟩

/-- `Function.const` as a `RingHom`. -/
@[simps]
def Pi.constRingHom (α β : Type*) [NonAssocSemiring β] : β →+* α → β :=
  { RingHom.pi fun _ => RingHom.id β with toFun := Function.const _ }

/-- Ring homomorphism between the function spaces `I → α` and `I → β`, induced by a ring
homomorphism `f` between `α` and `β`. -/
@[simps]
protected def RingHom.compLeft {α β : Type*} [NonAssocSemiring α] [NonAssocSemiring β]
    (f : α →+* β) (I : Type*) : (I → α) →+* I → β :=
  { f.toMonoidHom.compLeft I, f.toAddMonoidHom.compLeft I with toFun := fun h => f ∘ h }

end RingHom
