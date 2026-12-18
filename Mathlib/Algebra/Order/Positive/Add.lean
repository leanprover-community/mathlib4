/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Positive.Order

import Mathlib.Tactic.TermCongr

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Additive structures on the type of positive elements
-/

@[expose] public section

variable {α : Type*}

namespace Pos

section Add
variable [AddZeroClass α] [Preorder α] [AddLeftStrictMono α]

instance add : Add (Pos α) where
  add x y := ⟨x + y, add_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem val_add (a b : Pos α) : ((a + b : Pos α) : α) = a + b := rfl

@[deprecated (since := "2026-12-16")] protected alias coe_add := Pos.val_add

@[simp]
theorem mk_add_mk {x y : α} (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Pos α) + ⟨y, hy⟩ = ⟨x + y, add_pos hx hy⟩ :=
  rfl

instance [IsLeftCancelAdd α] : IsLeftCancelAdd (Pos α) where
  add_left_cancel _ _ _ eq := Pos.ext (add_left_cancel congr(Pos.val $eq))

instance [IsRightCancelAdd α] : IsRightCancelAdd (Pos α) where
  add_right_cancel _ _ _ eq := Pos.ext (add_right_cancel congr(Pos.val $eq))

instance [IsCancelAdd α] : IsCancelAdd (Pos α) where

instance addLeftStrictMono : AddLeftStrictMono (Pos α) :=
  ⟨fun x y z h ↦ show x.val + y.val < x.val + z.val by have := val_lt_val.mpr h; gcongr⟩

instance addRightStrictMono [AddRightStrictMono α] : AddRightStrictMono (Pos α) :=
  ⟨fun x y z h ↦ show y.val + x.val < z.val + x.val by have := val_lt_val.mpr h; gcongr⟩

instance addLeftMono [AddLeftMono α] : AddLeftMono (Pos α) :=
  ⟨fun x y z h ↦ show x.val + y.val ≤ x.val + z.val by have := val_le_val.mpr h; gcongr⟩

instance addRightMono [AddRightMono α] : AddRightMono (Pos α) :=
  ⟨fun x y z h ↦ show y.val + x.val ≤ z.val + x.val by have := val_le_val.mpr h; gcongr⟩

instance addLeftReflectLT [AddLeftReflectLT α] : AddLeftReflectLT (Pos α) :=
  ⟨fun x y z h ↦
    val_lt_val.mp <| lt_of_add_lt_add_left (show x.val + y.val < x.val + z.val from h)⟩

instance addRightReflectLT [AddRightReflectLT α] : AddRightReflectLT (Pos α) :=
  ⟨fun x y z h ↦
    val_lt_val.mp <| lt_of_add_lt_add_right (show y.val + x.val < z.val + x.val from h)⟩

instance addLeftReflectLE [AddLeftReflectLE α] : AddLeftReflectLE (Pos α) :=
  ⟨fun {x y z} h ↦
    val_le_val.mp <| le_of_add_le_add_left (show x.val + y.val ≤ x.val + z.val from h)⟩

instance addRightReflectLE [AddRightReflectLE α] : AddRightReflectLE (Pos α) :=
  ⟨fun {x y z} h ↦
    val_le_val.mp <| le_of_add_le_add_right (show y.val + x.val ≤ z.val + x.val from h)⟩

end Add

instance addSemigroup [AddMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddSemigroup (Pos α) :=
  fast_instance% val_injective.addSemigroup _ Pos.val_add

instance addCommSemigroup [AddCommMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddCommSemigroup (Pos α) :=
  fast_instance% val_injective.addCommSemigroup _ Pos.val_add

instance addLeftCancelSemigroup [AddLeftCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddLeftCancelSemigroup (Pos α) :=
  fast_instance% val_injective.addLeftCancelSemigroup _ Pos.val_add

instance addRightCancelSemigroup [AddRightCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddRightCancelSemigroup (Pos α) :=
  fast_instance% val_injective.addRightCancelSemigroup _ Pos.val_add

end Pos
