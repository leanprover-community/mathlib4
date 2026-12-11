/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Group.ULift
public import Mathlib.Algebra.GroupWithZero.InjSurj

import Mathlib.Tactic.FastInstance

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# `ULift` instances for groups and monoids with zero

This file defines instances for group and monoid with zero and related structures on `ULift` types.

(Recall `ULift α` is just a "copy" of a type `α` in a higher universe.)
-/

public section

assert_not_exists Ring

universe u

variable {α : Type u}

namespace ULift

instance mulZeroClass [MulZeroClass α] : MulZeroClass (ULift α) :=
  fast_instance% Equiv.ulift.injective.mulZeroClass _ rfl fun _ _ => rfl

instance noZeroDivisors [Mul α] [Zero α] [NoZeroDivisors α] : NoZeroDivisors (ULift α) :=
  Equiv.ulift.injective.noZeroDivisors _ rfl fun _ _ => rfl

instance isLeftCancelMulZero [Mul α] [Zero α] [IsLeftCancelMulZero α] :
    IsLeftCancelMulZero (ULift α) :=
  Equiv.ulift.injective.isLeftCancelMulZero _ rfl fun _ _ => rfl

instance isRightCancelMulZero [Mul α] [Zero α] [IsRightCancelMulZero α] :
    IsRightCancelMulZero (ULift α) :=
  Equiv.ulift.injective.isRightCancelMulZero _ rfl fun _ _ => rfl

instance isCancelMulZero [Mul α] [Zero α] [IsCancelMulZero α] :
    IsCancelMulZero (ULift α) :=
  Equiv.ulift.injective.isCancelMulZero _ rfl fun _ _ => rfl

instance semigroupWithZero [SemigroupWithZero α] : SemigroupWithZero (ULift α) :=
  fast_instance% Equiv.ulift.injective.semigroupWithZero _ rfl (fun _ _ => rfl) fun _ _ => rfl

instance mulZeroOneClass [MulZeroOneClass α] : MulZeroOneClass (ULift α) :=
  fast_instance% Equiv.ulift.injective.mulZeroOneClass _ rfl rfl (by intros; rfl)

instance monoidWithZero [MonoidWithZero α] : MonoidWithZero (ULift α) :=
  fast_instance% Equiv.ulift.injective.monoidWithZero _ rfl rfl (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

instance commMonoidWithZero [CommMonoidWithZero α] : CommMonoidWithZero (ULift α) :=
  fast_instance% Equiv.ulift.injective.commMonoidWithZero _ rfl rfl (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

instance mulDivCancelClass [MonoidWithZero α] [Div α] [MulDivCancelClass α] :
    MulDivCancelClass (ULift α) where
  mul_div_cancel a b hb :=
    Equiv.ulift.injective <|
      MulDivCancelClass.mul_div_cancel a.down b.down fun h => hb <| Equiv.ulift.injective h

instance groupWithZero [GroupWithZero α] : GroupWithZero (ULift α) :=
  fast_instance% Equiv.ulift.injective.groupWithZero _ rfl rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance commGroupWithZero [CommGroupWithZero α] : CommGroupWithZero (ULift α) :=
  fast_instance% Equiv.ulift.injective.commGroupWithZero _ rfl rfl (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

end ULift
