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
type `Positive R`. In each case we try to require the weakest possible typeclass
assumptions on `R` but possibly, there is a room for improvements.
-/

@[expose] public section

variable {α : Type*}

namespace Positive

section Mul
variable [MulZeroClass α] [Preorder α] [PosMulStrictMono α]

instance mul : Mul (Positive α) where
  mul x y := ⟨x * y, mul_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem val_mul (a b : Positive α) : ((a * b : Positive α) : α) = a * b := rfl

@[simp]
theorem mk_mul_mk {x y : α} (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Positive α) * ⟨y, hy⟩ = ⟨x * y, mul_pos hx hy⟩ :=
  rfl

end Mul

instance semigroup [SemigroupWithZero α] [Preorder α] [PosMulStrictMono α] :
    Semigroup (Positive α) :=
  fast_instance% val_injective.semigroup _ Positive.val_mul

instance distrib [NonUnitalNonAssocSemiring α] [Preorder α] [AddLeftStrictMono α]
    [PosMulStrictMono α] : Distrib (Positive α) :=
  fast_instance% val_injective.distrib _ Positive.val_add Positive.val_mul

section One
variable [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)]

instance one : One (Positive α) where
  one := ⟨1, zero_lt_one⟩

@[simp, norm_cast]
protected theorem val_one : ((1 : Positive α) : α) = 1 := rfl

@[simp]
theorem mk_eq_one {x : α} (hx : 0 < x) : (⟨x, hx⟩ : Positive α) = 1 ↔ x = 1 := Positive.ext_iff

end One

section Pow
variable [MonoidWithZero α] [PartialOrder α] [PosMulStrictMono α] [ZeroLEOneClass α]

instance pow : Pow (Positive α) ℕ where
  pow x n := ⟨x.val ^ n, pow_pos x.val_pos n⟩

@[simp, norm_cast]
protected theorem val_pow (a : Positive α) (n : ℕ) : ((a ^ n : Positive α) : α) = (a : α) ^ n := rfl

@[simp]
theorem mk_pow {x : α} (hx : 0 < x) (n : ℕ) :
    (⟨x, hx⟩ : Positive α) ^ n = ⟨x ^ n, pow_pos hx n⟩ :=
  rfl

variable [NeZero (1 : α)]

instance monoid : Monoid (Positive α) :=
  fast_instance% val_injective.monoid _ Positive.val_one Positive.val_mul Positive.val_pow

end Pow

instance commMonoid [CommMonoidWithZero α] [PartialOrder α] [PosMulStrictMono α]
    [ZeroLEOneClass α] [NeZero (1 : α)] : CommMonoid (Positive α) :=
  fast_instance% val_injective.commMonoid _ Positive.val_one Positive.val_mul Positive.val_pow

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
