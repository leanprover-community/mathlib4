/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The type of positive elements
-/

@[expose] public section

variable {α : Type*}

/-- The type of positive elements of `α`. -/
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

@[simp, norm_cast] lemma val_mk (hx : 0 < x) : ((⟨x, hx⟩ : Pos α) : α) = x := rfl

@[simp] lemma mk_val (a : Pos α) : (⟨a.val, a.val_pos⟩ : Pos α) = a := rfl

@[simp, norm_cast] lemma val_inj : (a : α) = b ↔ a = b :=
  ⟨fun h ↦ by cases a; cases b; cases h; rfl, congrArg val⟩

protected lemma ext {a b : Pos α} (val : a.val = b.val) : a = b := val_inj.mp val

protected lemma ext_iff : a = b ↔ a.val = b.val := val_inj.symm

@[norm_cast] lemma val_ne_val : (a : α) ≠ b ↔ a ≠ b := not_congr val_inj

protected lemma «forall» {p : Pos α → Prop} : (∀ a, p a) ↔ ∀ x hx, p ⟨x, hx⟩ :=
  ⟨fun h _ _ ↦ h _, fun h ⟨_, hx⟩ ↦ h _ hx⟩

protected lemma «exists» {p : Pos α → Prop} : (∃ a, p a) ↔ ∃ x hx, p ⟨x, hx⟩ :=
  ⟨fun ⟨⟨_, hx⟩, h⟩ ↦ ⟨_, hx, h⟩, fun ⟨_, hx, h⟩ ↦ ⟨⟨_, hx⟩, h⟩⟩

end Pos
