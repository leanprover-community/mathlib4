/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Positive.Add
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.InjSurj

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Algebraic structures on the set of positive numbers

In this file we define various instances (`Monoid`, `IsOrderedMonoid` etc) on the
type `Pos R`. In each case we try to require the weakest possible typeclass
assumptions on `R` but possibly, there is a room for improvements.
-/

@[expose] public section

variable {α : Type*}

namespace Pos

section Mul
variable [MulZeroClass α] [Preorder α] [PosMulStrictMono α]

instance mul : Mul (Pos α) where
  mul x y := ⟨x * y, mul_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem val_mul (a b : Pos α) : ((a * b : Pos α) : α) = a * b := rfl

@[simp]
theorem mk_mul_mk {x y : α} (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Pos α) * ⟨y, hy⟩ = ⟨x * y, mul_pos hx hy⟩ :=
  rfl

end Mul

instance semigroup [SemigroupWithZero α] [Preorder α] [PosMulStrictMono α] :
    Semigroup (Pos α) :=
  fast_instance% val_injective.semigroup _ Pos.val_mul

instance distrib [NonUnitalNonAssocSemiring α] [Preorder α] [AddLeftStrictMono α]
    [PosMulStrictMono α] : Distrib (Pos α) :=
  fast_instance% val_injective.distrib _ Pos.val_add Pos.val_mul

section One
variable [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)]

instance one : One (Pos α) where
  one := ⟨1, zero_lt_one⟩

@[simp, norm_cast]
protected theorem val_one : ((1 : Pos α) : α) = 1 := rfl

@[simp]
theorem mk_eq_one {x : α} (hx : 0 < x) : (⟨x, hx⟩ : Pos α) = 1 ↔ x = 1 := Pos.ext_iff

end One

section Pow
variable [MonoidWithZero α] [PartialOrder α] [PosMulStrictMono α] [ZeroLEOneClass α]

instance pow : Pow (Pos α) ℕ where
  pow x n := ⟨x.val ^ n, pow_pos x.val_pos n⟩

@[simp, norm_cast]
protected theorem val_pow (a : Pos α) (n : ℕ) : ((a ^ n : Pos α) : α) = (a : α) ^ n := rfl

@[simp]
theorem mk_pow {x : α} (hx : 0 < x) (n : ℕ) :
    (⟨x, hx⟩ : Pos α) ^ n = ⟨x ^ n, pow_pos hx n⟩ :=
  rfl

variable [NeZero (1 : α)]

instance monoid : Monoid (Pos α) :=
  fast_instance% val_injective.monoid _ Pos.val_one Pos.val_mul Pos.val_pow

end Pow

instance commMonoid [CommMonoidWithZero α] [PartialOrder α] [PosMulStrictMono α]
    [ZeroLEOneClass α] [NeZero (1 : α)] : CommMonoid (Pos α) :=
  fast_instance% val_injective.commMonoid _ Pos.val_one Pos.val_mul Pos.val_pow

section PartialOrder
variable [CommMonoidWithZero α] [PartialOrder α] [PosMulStrictMono α] [ZeroLEOneClass α]
  [NeZero (1 : α)]

instance isOrderedMonoid : IsOrderedMonoid (Pos α) where
  mul_le_mul_left a b h c := show a.val * c.val ≤ b.val * c.val by
    rw [mul_comm a.val, mul_comm b.val]
    exact mul_le_mul_of_nonneg_left (val_le_val.mpr h) c.val_nonneg
  mul_le_mul_right a b h c := show c.val * a.val ≤ c.val * b.val from
    mul_le_mul_of_nonneg_left (val_le_val.mpr h) c.val_nonneg

end PartialOrder

instance isOrderedCancelMonoid [CommMonoidWithZero α] [LinearOrder α] [PosMulStrictMono α]
    [ZeroLEOneClass α] [NeZero (1 : α)] : IsOrderedCancelMonoid (Pos α) where
  le_of_mul_le_mul_left a _ _ h := (mul_le_mul_iff_right₀ a.val_pos).mp h
  le_of_mul_le_mul_right a b c h := (mul_le_mul_iff_right₀ a.val_pos).mp <|
    show a.val * b.val ≤ a.val * c.val by rw [mul_comm a.val, mul_comm a.val]; exact h

end Pos

@[deprecated (since := "2026-12-18")] alias Positive.val_mul := Pos.val_mul
@[deprecated (since := "2026-12-18")] alias Positive.val_pow := Pos.val_pow
@[deprecated (since := "2026-12-18")] alias Positive.val_one := Pos.val_one
