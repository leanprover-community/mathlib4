/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Positive.Basic

/-!
# Ordered monoid structure on the type of positive elements
-/

public section

variable {α : Type*}

namespace Positive

section PartialOrder
variable [CommMonoidWithZero α] [PartialOrder α] [PosMulStrictMono α] [ZeroLEOneClass α]
  [NeZero (1 : α)]

instance isOrderedMonoid : IsOrderedMonoid (Positive α) where
  mul_le_mul_left a b h c := show a.val * c.val ≤ b.val * c.val by
    rw [mul_comm a.val, mul_comm b.val]
    exact mul_le_mul_of_nonneg_left (val_le_val.mpr h) c.val_nonneg
  mul_le_mul_right a b h c := show c.val * a.val ≤ c.val * b.val from
    mul_le_mul_of_nonneg_left (val_le_val.mpr h) c.val_nonneg

end PartialOrder

instance isOrderedCancelMonoid [CommMonoidWithZero α] [LinearOrder α] [PosMulStrictMono α]
    [ZeroLEOneClass α] [NeZero (1 : α)] : IsOrderedCancelMonoid (Positive α) where
  le_of_mul_le_mul_left a _ _ h := (mul_le_mul_iff_right₀ a.val_pos).mp h
  le_of_mul_le_mul_right a b c h := (mul_le_mul_iff_right₀ a.val_pos).mp <|
    show a.val * b.val ≤ a.val * c.val by rw [mul_comm a.val, mul_comm a.val]; exact h

end Positive
