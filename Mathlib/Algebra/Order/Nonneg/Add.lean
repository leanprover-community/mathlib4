/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yury Kudryashov, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Nonneg.Order

import Mathlib.Tactic.TermCongr

/-!
# Additive structures on the types of nonnegative and positive elements
-/

@[expose] public section

variable {α : Type*}

namespace Nonneg

instance zero [Zero α] [Preorder α] : Zero (Nonneg α) :=
  ⟨⟨0, le_rfl⟩⟩

@[simp, norm_cast]
protected theorem coe_zero [Zero α] [Preorder α] : ((0 : Nonneg α) : α) = 0 :=
  rfl

@[simp]
theorem mk_eq_zero [Zero α] [Preorder α] {x : α} (hx : 0 ≤ x) :
    (⟨x, hx⟩ : Nonneg α) = 0 ↔ x = 0 :=
  Nonneg.ext_iff

@[simp] lemma mk_zero [Zero α] [Preorder α] : (⟨0, le_rfl⟩ : Nonneg α) = 0 := rfl

-- See note [specialised high priority simp lemma]
@[simp high]
protected lemma nonpos_iff_eq_zero [Zero α] [PartialOrder α] (a : Nonneg α) : a ≤ 0 ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm h a.val_nonneg, fun h ↦ h.symm ▸ a.val_nonneg⟩

instance add [AddZeroClass α] [Preorder α] [AddLeftMono α] : Add (Nonneg α) :=
  ⟨fun x y => ⟨x + y, add_nonneg x.val_nonneg y.val_nonneg⟩⟩

@[simp]
theorem mk_add_mk [AddZeroClass α] [Preorder α] [AddLeftMono α] {x y : α}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (⟨x, hx⟩ : Nonneg α) + ⟨y, hy⟩ = ⟨x + y, add_nonneg hx hy⟩ :=
  rfl

@[simp, norm_cast]
protected theorem coe_add [AddZeroClass α] [Preorder α] [AddLeftMono α]
    (a b : Nonneg α) : ((a + b : Nonneg α) : α) = a + b :=
  rfl

instance [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsLeftCancelAdd α] :
    IsLeftCancelAdd (Nonneg α) where
  add_left_cancel _ _ _ eq := Nonneg.ext (add_left_cancel congr($eq))

instance [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsRightCancelAdd α] :
    IsRightCancelAdd (Nonneg α) where
  add_right_cancel _ _ _ eq := Nonneg.ext (add_right_cancel congr($eq))

instance [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsCancelAdd α] :
    IsCancelAdd (Nonneg α) where

end Nonneg

namespace Pos

section Add
variable [AddZeroClass α] [Preorder α] [AddLeftStrictMono α]

instance add : Add (Pos α) where
  add x y := ⟨x + y, add_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem val_add (a b : Pos α) : ((a + b : Pos α) : α) = a + b := rfl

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

section PSMul
variable [AddMonoid α] [Preorder α] [AddLeftStrictMono α]

instance psmul : SMul ℕ+ (Pos α) where
  smul n x := ⟨n • x.val, by
    induction n using AddSemigroup.psmul_induction x.val with
    | h1 => exact x.val_pos
    | hsucc n ih => exact add_pos ih x.val_pos⟩

@[simp, norm_cast]
protected theorem val_psmul (n : ℕ+) (a : Pos α) : ((n • a : Pos α) : α) = n • (a : α) := rfl

@[simp]
theorem psmul_mk (n : ℕ+) {x : α} (hx : 0 < x) :
    n • (⟨x, hx⟩ : Pos α) = ⟨n • x, (n • (⟨x, hx⟩ : Pos α)).val_pos⟩ :=
  rfl

end PSMul

instance addSemigroup [AddMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddSemigroup (Pos α) :=
  fast_instance% val_injective.addSemigroup _ Pos.val_add fun _ _ ↦ rfl

instance addCommSemigroup [AddCommMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddCommSemigroup (Pos α) :=
  fast_instance% val_injective.addCommSemigroup _ Pos.val_add fun _ _ ↦ rfl

instance addLeftCancelSemigroup [AddLeftCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddLeftCancelSemigroup (Pos α) :=
  fast_instance% val_injective.addLeftCancelSemigroup _ Pos.val_add fun _ _ ↦ rfl

instance addRightCancelSemigroup [AddRightCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddRightCancelSemigroup (Pos α) :=
  fast_instance% val_injective.addRightCancelSemigroup _ Pos.val_add fun _ _ ↦ rfl

end Pos

@[deprecated (since := "2026-12-18")] alias Positive.coe_add := Pos.val_add
