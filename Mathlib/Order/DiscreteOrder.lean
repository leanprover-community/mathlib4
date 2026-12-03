/-
Copyright (c) 2026 Pavel Zorin-Kranich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Zorin-Kranich
-/
module

public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Defs.OrderOnOrders

/-!
# Discrete partial order

The bottom partial order `⊥` is the discrete order, which is given by the Eq relation.
-/

@[expose] public section

namespace PartialOrder

variable {α : Type*}

theorem le_def {p q : PartialOrder α} : p ≤ q ↔ ∀ x y, p.le x y → q.le x y :=
  Iff.rfl

/-- The bottom partial order is the discrete order. -/
instance orderBot : OrderBot (PartialOrder α) where
  bot.le:= Eq
  bot.le_refl := Eq.refl
  bot.le_trans _ _ _ := Eq.trans
  bot.le_antisymm _ _ h _ := h
  bot_le p := by
    rw [le_def]
    intro x y h
    exact le_of_eq h

@[simp] theorem bot_le_iff_eq {x y : α} : (⊥ : PartialOrder α).le x y ↔ x = y :=
  Iff.rfl

instance orderBot.IsDiscreteOrder : @IsDiscreteOrder α ⊥ :=
  @IsDiscreteOrder.mk α (⊥ : PartialOrder α)
    (by intro a b hab; exact hab)

end PartialOrder
