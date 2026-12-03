/-
Copyright (c) 2026 Pavel Zorin-Kranich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Zorin-Kranich
-/
module

public import Mathlib.Order.Basic

/-!
# Ordering orders by inclusion

Partial orders on a fixed type are ordered by inclusion of their LE relations.
-/

@[expose] public section

variable {α : Type*}

instance Preorder.partialOrder : PartialOrder (Preorder α) :=
  PartialOrder.lift (fun p : Preorder α ↦ p.le) (by intro _ _ h; dsimp at h; ext _ _; rw [h])

instance PartialOrder.partialOrder : PartialOrder (PartialOrder α) :=
  PartialOrder.lift (@PartialOrder.toPreorder α) PartialOrder.toPreorder_injective
