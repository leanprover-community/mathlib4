/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Jireh Loreaux
-/
module

public meta import Lean.PrettyPrinter.Delaborator.Builtins
public import Mathlib.Algebra.Order.Nonneg.Defs
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Lift

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Order structure on the types of nonnegative and positive elements
-/

@[expose] public section

variable {α : Type*}

namespace Nonneg

open Lean.PrettyPrinter.Delaborator in
/-- This prevents `mk x hx` being printed as `{ val := x, val_nonneg := hx }`
by `delabStructureInstance`. -/
@[app_delab mk] meta def delabMk : Delab := delabApp

section LE
variable [Zero α] [LE α]

instance instCanLift : CanLift α (Nonneg α) val (0 ≤ ·) where prf x hx := ⟨⟨x, hx⟩, rfl⟩

end LE

section Preorder
variable [Zero α] [Preorder α] {a b : Nonneg α} {x y : α}

instance : Preorder (Nonneg α) := fast_instance% Preorder.lift val

@[simp, norm_cast, gcongr] lemma val_le_val : (a : α) ≤ b ↔ a ≤ b := .rfl
@[simp, norm_cast, gcongr] lemma val_lt_val : (a : α) < b ↔ a < b := .rfl

@[simp, gcongr] lemma mk_le_mk {hx : 0 ≤ x} {hy : 0 ≤ y} : mk x hx ≤ mk y hy ↔ x ≤ y := .rfl
@[simp, gcongr] lemma mk_lt_mk {hx : 0 ≤ x} {hy : 0 ≤ y} : mk x hx < mk y hy ↔ x < y := .rfl

instance : Inhabited (Nonneg α) := ⟨⟨0, le_rfl⟩⟩

instance [DecidableLE α] : DecidableLE (Nonneg α) := fun _ _ ↦ decidable_of_iff _ val_le_val
instance [DecidableLT α] : DecidableLT (Nonneg α) := fun _ _ ↦ decidable_of_iff _ val_lt_val

end Preorder

section PartialOrder
variable [Zero α]

instance [PartialOrder α] : PartialOrder (Nonneg α) :=
  fast_instance% .lift val val_injective

instance [LinearOrder α] : LinearOrder (Nonneg α) :=
  fast_instance% @.lift (Nonneg α) _ _
    ⟨fun x y ↦ ⟨max x.val y.val, max_rec' _ x.val_nonneg y.val_nonneg⟩⟩
    ⟨fun x y ↦ ⟨min x.val y.val, min_rec' _ x.val_nonneg y.val_nonneg⟩⟩ val val_injective
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end PartialOrder

end Nonneg

namespace Pos

open Lean.PrettyPrinter.Delaborator in
/-- This prevents `mk x hx` being printed as `{ val := x, val_pos := hx }`
by `delabStructureInstance`. -/
@[app_delab mk] meta def delabMk : Delab := delabApp

attribute [ext (iff := false)] Pos.ext

lemma val_injective [Zero α] [LT α] : Function.Injective (val : Pos α → α) :=
  fun _ _ ↦ Pos.ext

section Preorder
variable [Zero α] [Preorder α] {a b : Pos α} {x y : α}

instance instPreorder : Preorder (Pos α) := fast_instance% Preorder.lift val

@[simp, norm_cast, gcongr] lemma val_le_val : (a : α) ≤ b ↔ a ≤ b := .rfl

@[simp, norm_cast, gcongr] lemma val_lt_val : (a : α) < b ↔ a < b := .rfl

@[simp, gcongr] lemma mk_le_mk {hx : 0 < x} {hy : 0 < y} :
    (⟨x, hx⟩ : Pos α) ≤ ⟨y, hy⟩ ↔ x ≤ y := .rfl

@[simp, gcongr] lemma mk_lt_mk {hx : 0 < x} {hy : 0 < y} :
    (⟨x, hx⟩ : Pos α) < ⟨y, hy⟩ ↔ x < y := .rfl

lemma val_nonneg (a : Pos α) : 0 ≤ a.val := a.val_pos.le

lemma val_ne_zero (a : Pos α) : a.val ≠ 0 := a.val_pos.ne'

instance decidableLE [h : DecidableLE α] : DecidableLE (Pos α) := fun a b ↦ h a b

instance decidableLT [h : DecidableLT α] : DecidableLT (Pos α) := fun a b ↦ h a b

end Preorder

section LT
variable [Zero α] [LT α]

instance canLift : CanLift α (Pos α) val (0 < ·) where prf x hx := ⟨⟨x, hx⟩, rfl⟩

end LT

variable [Zero α]

instance instPartialOrder [PartialOrder α] : PartialOrder (Pos α) :=
  fast_instance% PartialOrder.lift val val_injective

instance instLinearOrder [LinearOrder α] : LinearOrder (Pos α) :=
  fast_instance% @LinearOrder.lift (Pos α) _ _
    ⟨fun x y ↦ ⟨max x.val y.val, max_rec' _ x.val_pos y.val_pos⟩⟩
    ⟨fun x y ↦ ⟨min x.val y.val, min_rec' _ x.val_pos y.val_pos⟩⟩ val val_injective
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end Pos
