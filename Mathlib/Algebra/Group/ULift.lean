/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.InjSurj

import Mathlib.Tactic.FastInstance

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# `ULift` instances for groups and monoids

This file defines instances for group, monoid, semigroup and related structures on `ULift` types.

(Recall `ULift α` is just a "copy" of a type `α` in a higher universe.)

We also provide `MulEquiv.ulift : ULift R ≃* R` (and its additive analogue).
-/

@[expose] public section

assert_not_exists MonoidWithZero DenselyOrdered

universe u v w

variable {α : Type u} {β : Type v} {x y : ULift.{w} α}

namespace ULift

@[to_additive]
instance one [One α] : One (ULift α) :=
  ⟨⟨1⟩⟩

@[to_additive (attr := simp)]
theorem one_down [One α] : (1 : ULift α).down = 1 :=
  rfl

@[to_additive]
instance mul [Mul α] : Mul (ULift α) :=
  ⟨fun f g => ⟨f.down * g.down⟩⟩

@[to_additive (attr := simp)]
theorem mul_down [Mul α] : (x * y).down = x.down * y.down :=
  rfl

@[to_additive]
instance div [Div α] : Div (ULift α) :=
  ⟨fun f g => ⟨f.down / g.down⟩⟩

@[to_additive (attr := simp)]
theorem div_down [Div α] : (x / y).down = x.down / y.down :=
  rfl

@[to_additive]
instance inv [Inv α] : Inv (ULift α) :=
  ⟨fun f => ⟨f.down⁻¹⟩⟩

@[to_additive (attr := simp)]
theorem inv_down [Inv α] : x⁻¹.down = x.down⁻¹ :=
  rfl

@[to_additive (attr := to_additive) smul]
instance pow [Pow α β] : Pow (ULift α) β :=
  ⟨fun x n => up (x.down ^ n)⟩

@[to_additive (attr := to_additive, simp) smul_down]
theorem pow_down [Pow α β] (a : ULift.{w} α) (b : β) : (a ^ b).down = a.down ^ b :=
  rfl

/-- The multiplicative equivalence between `ULift α` and `α`.
-/
@[to_additive /-- The additive equivalence between `ULift α` and `α`. -/]
def _root_.MulEquiv.ulift [Mul α] : ULift α ≃* α :=
  { Equiv.ulift with map_mul' := fun _ _ => rfl }

@[to_additive]
instance semigroup [Semigroup α] : Semigroup (ULift α) :=
  fast_instance% MulEquiv.ulift.injective.semigroup _ (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance commMagma [CommMagma α] : CommMagma (ULift α) :=
  fast_instance% Equiv.ulift.injective.commMagma _ fun _ _ => rfl

@[to_additive]
instance commSemigroup [CommSemigroup α] : CommSemigroup (ULift α) :=
  fast_instance% Equiv.ulift.injective.commSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance mulOneClass [MulOneClass α] : MulOneClass (ULift α) :=
  fast_instance% Equiv.ulift.injective.mulOneClass _ rfl (by intros; rfl)

@[to_additive]
instance monoid [Monoid α] : Monoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.monoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance commMonoid [CommMonoid α] : CommMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.commMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

@[to_additive]
instance involutiveInv [InvolutiveInv α] : InvolutiveInv (ULift α) :=
  fast_instance% Equiv.ulift.injective.involutiveInv _ fun _ => rfl

@[to_additive]
instance invOneClass [InvOneClass α] : InvOneClass (ULift α) :=
  fast_instance% Equiv.ulift.injective.invOneClass _ rfl fun _ => rfl

@[to_additive]
instance divInvMonoid [DivInvMonoid α] : DivInvMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.divInvMonoid _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance divInvOneMonoid [DivInvOneMonoid α] : DivInvOneMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.divInvOneMonoid _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance divisionMonoid [DivisionMonoid α] : DivisionMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.divisionMonoid _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[to_additive subtractionCommMonoid]
instance divisionCommMonoid [DivisionCommMonoid α] : DivisionCommMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.divisionCommMonoid _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance group [Group α] : Group (ULift α) :=
  fast_instance% Equiv.ulift.injective.group _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance commGroup [CommGroup α] : CommGroup (ULift α) :=
  fast_instance% Equiv.ulift.injective.commGroup _ rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance isLeftCancelMul [Mul α] [IsLeftCancelMul α] : IsLeftCancelMul (ULift α) :=
  Equiv.ulift.injective.isLeftCancelMul _ fun _ _ => rfl

@[to_additive]
instance isRightCancelMul [Mul α] [IsRightCancelMul α] : IsRightCancelMul (ULift α) :=
  Equiv.ulift.injective.isRightCancelMul _ fun _ _ => rfl

@[to_additive]
instance isCancelMul [Mul α] [IsCancelMul α] : IsCancelMul (ULift α) :=
  Equiv.ulift.injective.isCancelMul _ fun _ _ => rfl

@[to_additive]
instance leftCancelSemigroup [LeftCancelSemigroup α] : LeftCancelSemigroup (ULift α) :=
  fast_instance% Equiv.ulift.injective.leftCancelSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance rightCancelSemigroup [RightCancelSemigroup α] : RightCancelSemigroup (ULift α) :=
  fast_instance% Equiv.ulift.injective.rightCancelSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

@[to_additive]
instance leftCancelMonoid [LeftCancelMonoid α] : LeftCancelMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.leftCancelMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

@[to_additive]
instance rightCancelMonoid [RightCancelMonoid α] : RightCancelMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.rightCancelMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

@[to_additive]
instance cancelMonoid [CancelMonoid α] : CancelMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.cancelMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

@[to_additive]
instance cancelCommMonoid [CancelCommMonoid α] : CancelCommMonoid (ULift α) :=
  fast_instance% Equiv.ulift.injective.cancelCommMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

instance nontrivial [Nontrivial α] : Nontrivial (ULift α) :=
  Equiv.ulift.symm.injective.nontrivial

-- TODO: We don't do `IsOrderedCancelMonoid`.
-- We'd need to add instances for `ULift` in `Order.Basic`.
end ULift
