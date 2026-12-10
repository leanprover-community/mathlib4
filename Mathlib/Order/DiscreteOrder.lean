/-
Copyright (c) 2026 Pavel Zorin-Kranich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Zorin-Kranich
-/
module

public import Mathlib.Order.BoundedOrder.Basic

import Mathlib.Tactic.Tauto

/-!
# Discrete preorder

The bottom preorder `⊥` is the discrete order, which is given by the Eq relation.
It is also the bottom partial order.
-/

public section

variable {α : Type*}

/-- The bottom preorder is the discrete order. -/
instance Preorder.instBot : Bot (Preorder α) where
  bot.le := Eq
  bot.lt _ _ := False
  bot.le_refl := Eq.refl
  bot.le_trans _ _ _ := Eq.trans
  bot.lt_iff_le_not_ge a b := by tauto

/-- The bottom partial order is the discrete order. -/
instance PartialOrder.instBot : Bot (PartialOrder α) where
  bot.toPreorder := ⊥
  bot.le_antisymm _ _ h _ := h

@[simp] theorem bot_le_iff_eq {x y : α} : (⊥ : PartialOrder α).le x y ↔ x = y := Iff.rfl

instance isDiscreteOrder_bot : @IsDiscreteOrder α ⊥ :=
  @IsDiscreteOrder.mk α (⊥ : Preorder α) (fun _ _ hab ↦ hab)
