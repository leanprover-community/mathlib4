/-
Copyright (c) 2026 Pavel Zorin-Kranich. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pavel Zorin-Kranich
-/
module

public import Mathlib.Order.BoundedOrder.Basic

/-!
# Ordering orders by inclusion

Partial orders on a fixed type are ordered by inclusion of their LE relations.
-/

@[expose] public section

namespace PartialOrder

variable {α : Type*}

instance : PartialOrder (PartialOrder α) :=
  PartialOrder.lift (fun p : PartialOrder α ↦ p.le) (by intro _ _ h; dsimp at h; ext _ _; rw [h])

/-- This typeclass allows automatic deduction of order properties
for types equipped with the discrete order. -/
class IsDiscreteOrder (α : Type*) [p : PartialOrder α] : Prop where
  isMin : IsMin (p : PartialOrder α)

end PartialOrder
