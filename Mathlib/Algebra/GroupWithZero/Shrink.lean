/-
Copyright (c) 2021 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Group.Shrink
public import Mathlib.Algebra.GroupWithZero.Action.TransferInstance
public import Mathlib.Algebra.GroupWithZero.TransferInstance

/-!
# Transfer group with zero structures from `α` to `Shrink α`
-/

public section

universe v
variable {M α : Type*} [Small.{v} α]

noncomputable instance [SemigroupWithZero α] : SemigroupWithZero (Shrink α) :=
  fast_instance% (equivShrink _).symm.semigroupWithZero

noncomputable instance [MulZeroClass α] : MulZeroClass (Shrink α) :=
  fast_instance% (equivShrink _).symm.mulZeroClass

noncomputable instance [MulZeroOneClass α] : MulZeroOneClass (Shrink α) :=
  fast_instance% (equivShrink _).symm.mulZeroOneClass

noncomputable instance [Monoid M] [AddCommMonoid α] [DistribMulAction M α] :
    DistribMulAction M (Shrink.{v} α) :=
  fast_instance% Shrink.addEquiv.distribMulAction M
