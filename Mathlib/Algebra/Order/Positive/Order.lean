/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Positive.Basic
public import Mathlib.Order.Basic
public import Mathlib.Tactic.Lift

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Order structure on the type of positive elements
-/

public section

variable {M : Type*}

namespace Pos

section Preorder
variable [Zero M] [Preorder M] {a b : Pos M} {x y : M}

instance instPreorder : Preorder (Pos M) := fast_instance% Preorder.lift val

@[simp, norm_cast, gcongr] lemma val_le_val : (a : M) ≤ b ↔ a ≤ b := .rfl

@[simp, norm_cast, gcongr] lemma val_lt_val : (a : M) < b ↔ a < b := .rfl

@[simp, gcongr] lemma mk_le_mk {hx : 0 < x} {hy : 0 < y} :
    (⟨x, hx⟩ : Pos M) ≤ ⟨y, hy⟩ ↔ x ≤ y := .rfl

@[simp, gcongr] lemma mk_lt_mk {hx : 0 < x} {hy : 0 < y} :
    (⟨x, hx⟩ : Pos M) < ⟨y, hy⟩ ↔ x < y := .rfl

lemma val_nonneg (a : Pos M) : 0 ≤ a.val := a.val_pos.le

lemma val_ne_zero (a : Pos M) : a.val ≠ 0 := a.val_pos.ne'

instance decidableLE [h : DecidableLE M] : DecidableLE (Pos M) := fun a b ↦ h a b

instance decidableLT [h : DecidableLT M] : DecidableLT (Pos M) := fun a b ↦ h a b

end Preorder

section LT
variable [Zero M] [LT M]

instance canLift : CanLift M (Pos M) val (0 < ·) where prf x hx := ⟨⟨x, hx⟩, rfl⟩

end LT

variable [Zero M]

instance instPartialOrder [PartialOrder M] : PartialOrder (Pos M) :=
  fast_instance% PartialOrder.lift val val_injective

instance instLinearOrder [LinearOrder M] : LinearOrder (Pos M) :=
  fast_instance% @LinearOrder.lift (Pos M) _ _
    ⟨fun x y ↦ ⟨max x.val y.val, max_rec' _ x.val_pos y.val_pos⟩⟩
    ⟨fun x y ↦ ⟨min x.val y.val, min_rec' _ x.val_pos y.val_pos⟩⟩ val val_injective
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

end Pos
