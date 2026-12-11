/-
Copyright (c) 2026 Pavel Zorin-Kranich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Zorin-Kranich
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.BoundedOrder.Basic

import Mathlib.Tactic.Tauto

/-!
# Discrete preorder

The bottom preorder `⊥` is the discrete order, which is given by the Eq relation.
It is also the bottom partial order.

The top preorder `⊤` is the codiscrete order, in which the `le` relation is total.
-/

public section

variable {α : Type*}

/-- The bottom preorder is discrete. -/
instance Preorder.instBot : Bot (Preorder α) where
  bot.le := Eq
  bot.lt _ _ := False
  bot.le_refl := Eq.refl
  bot.le_trans _ _ _ := Eq.trans
  bot.lt_iff_le_not_ge a b := by tauto

/-- The top preorder is codiscrete. -/
instance Preorder.instTop : Top (Preorder α) where
  top.le _ _ := True
  top.lt _ _ := False
  top.le_refl _ := by trivial
  top.le_trans _ _ _ _ _ := by trivial
  top.lt_iff_le_not_ge a b := by tauto

/-- The bottom partial order is discrete. -/
instance PartialOrder.instBot : Bot (PartialOrder α) where
  bot.toPreorder := ⊥
  bot.le_antisymm _ _ h _ := h

@[simp] theorem bot_le_iff_eq {x y : α} : (⊥ : PartialOrder α).le x y ↔ x = y := Iff.rfl

instance isDiscreteOrder_bot : @IsSymmetricOrder α ⊥ :=
  @IsSymmetricOrder.mk α (⊥ : Preorder α) (fun _ _ hab ↦ hab.symm)

namespace IsSymmetricOrder

variable [Preorder α] [IsSymmetricOrder α]

theorem not_lt (a b : α) : ¬ (a < b) :=
  fun hab ↦ not_le_of_gt hab (symm hab.le)

theorem antichain (s : Set α) : IsAntichain (α := α) (· < ·) s :=
  fun a _ b _ _ ↦ not_lt a b

end IsSymmetricOrder
