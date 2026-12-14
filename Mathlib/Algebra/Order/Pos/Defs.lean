/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Logic.Function.Defs
public import Mathlib.Tactic.Ext

/-!
# The type of positive elements
-/

@[expose] public section

variable {α : Type*}

/-- The type of positive elements of `α`. -/
@[ext]
structure Pos (α : Type*) [Zero α] [LT α] where
  /-- The underlying element. -/
  val : α
  /-- The underlying element is positive. -/
  val_pos : 0 < val
deriving DecidableEq

namespace Pos

attribute [coe] val

variable [Zero α] [LT α] {a b : Pos α} {x : α}

instance : CoeOut (Pos α) α := ⟨val⟩

@[simp, norm_cast] lemma coe_mk (hx : 0 < x) : ((⟨x, hx⟩ : Pos α) : α) = x := rfl

@[simp] lemma mk_val (a : Pos α) : (⟨a.val, a.val_pos⟩ : Pos α) = a := rfl

lemma val_injective : Function.Injective (val : Pos α → α) := fun _ _ ↦ Pos.ext

@[simp, norm_cast] lemma coe_inj : (a : α) = b ↔ a = b :=
  ⟨fun h ↦ val_injective h, congrArg val⟩

@[norm_cast] lemma coe_ne_coe : (a : α) ≠ b ↔ a ≠ b := not_congr coe_inj

protected lemma «forall» {p : Pos α → Prop} : (∀ a, p a) ↔ ∀ x hx, p ⟨x, hx⟩ :=
  ⟨fun h _ _ ↦ h _, fun h ⟨_, hx⟩ ↦ h _ hx⟩

protected lemma «exists» {p : Pos α → Prop} : (∃ a, p a) ↔ ∃ x hx, p ⟨x, hx⟩ :=
  ⟨fun ⟨⟨_, hx⟩, h⟩ ↦ ⟨_, hx, h⟩, fun ⟨_, hx, h⟩ ↦ ⟨⟨_, hx⟩, h⟩⟩

end Pos
