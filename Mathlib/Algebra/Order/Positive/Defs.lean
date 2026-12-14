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
structure Positive (α : Type*) [Zero α] [LT α] where
  /-- The underlying element. -/
  val : α
  /-- The underlying element is positive. -/
  val_pos : 0 < val
deriving DecidableEq

namespace Positive

attribute [coe] val

variable [Zero α] [LT α] {a b : Positive α} {x : α}

instance : CoeOut (Positive α) α := ⟨val⟩

@[simp, norm_cast] lemma val_mk (hx : 0 < x) : ((⟨x, hx⟩ : Positive α) : α) = x := rfl

@[simp] lemma mk_val (a : Positive α) : (⟨a.val, a.val_pos⟩ : Positive α) = a := rfl

lemma val_injective : Function.Injective (val : Positive α → α) := fun _ _ ↦ Positive.ext

@[simp, norm_cast] lemma val_inj : (a : α) = b ↔ a = b :=
  ⟨fun h ↦ val_injective h, congrArg val⟩

@[norm_cast] lemma val_ne_val : (a : α) ≠ b ↔ a ≠ b := not_congr val_inj

protected lemma «forall» {p : Positive α → Prop} : (∀ a, p a) ↔ ∀ x hx, p ⟨x, hx⟩ :=
  ⟨fun h _ _ ↦ h _, fun h ⟨_, hx⟩ ↦ h _ hx⟩

protected lemma «exists» {p : Positive α → Prop} : (∃ a, p a) ↔ ∃ x hx, p ⟨x, hx⟩ :=
  ⟨fun ⟨⟨_, hx⟩, h⟩ ↦ ⟨_, hx, h⟩, fun ⟨_, hx, h⟩ ↦ ⟨⟨_, hx⟩, h⟩⟩

end Positive
