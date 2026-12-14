/-
Copyright (c) 2026 Pavel Zorin-Kranich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Zorin-Kranich
-/
module

public import Mathlib.Order.Defs.PartialOrder
public import Mathlib.Order.Notation
public import Mathlib.Tactic.Basic
public import Mathlib.Tactic.Finiteness.Attr

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Discrete partial order

The bottom partial order `⊥` is the discrete order, which is given by the Eq relation.
-/

public section

variable {α : Type*}

/-- The bottom partial order is the discrete order. -/
instance PartialOrder.instBot : Bot (PartialOrder α) where
  bot.le:= Eq
  bot.le_refl := Eq.refl
  bot.le_trans _ _ _ := Eq.trans
  bot.le_antisymm _ _ h _ := h

@[simp] theorem bot_le_iff_eq {x y : α} : (⊥ : PartialOrder α).le x y ↔ x = y := Iff.rfl

instance isDiscreteOrder_bot : @IsDiscreteOrder α ⊥ :=
  @IsDiscreteOrder.mk α (⊥ : PartialOrder α) (fun _ _ hab ↦ hab)
