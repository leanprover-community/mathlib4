/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Basic
public import Mathlib.Algebra.Order.Positive.Order
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.InjSurj

import Mathlib.Tactic.TermCongr

/-!
# Algebraic structures on the type of positive elements
-/

@[expose] public section
assert_not_exists IsOrderedMonoid

variable {α : Type*}

namespace Positive

section Add
variable [AddZeroClass α] [Preorder α] [AddLeftStrictMono α]

instance add : Add (Positive α) where
  add x y := ⟨x + y, add_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem val_add (a b : Positive α) : ((a + b : Positive α) : α) = a + b := rfl

@[simp]
theorem mk_add_mk {x y : α} (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Positive α) + ⟨y, hy⟩ = ⟨x + y, add_pos hx hy⟩ :=
  rfl

instance [IsLeftCancelAdd α] : IsLeftCancelAdd (Positive α) where
  add_left_cancel _ _ _ eq := Positive.ext (add_left_cancel congr(Positive.val $eq))

instance [IsRightCancelAdd α] : IsRightCancelAdd (Positive α) where
  add_right_cancel _ _ _ eq := Positive.ext (add_right_cancel congr(Positive.val $eq))

instance [IsCancelAdd α] : IsCancelAdd (Positive α) where

instance addLeftStrictMono : AddLeftStrictMono (Positive α) :=
  ⟨fun x y z h ↦ show x.val + y.val < x.val + z.val by have := val_lt_val.mpr h; gcongr⟩

instance addRightStrictMono [AddRightStrictMono α] : AddRightStrictMono (Positive α) :=
  ⟨fun x y z h ↦ show y.val + x.val < z.val + x.val by have := val_lt_val.mpr h; gcongr⟩

instance addLeftMono [AddLeftMono α] : AddLeftMono (Positive α) :=
  ⟨fun x y z h ↦ show x.val + y.val ≤ x.val + z.val by have := val_le_val.mpr h; gcongr⟩

instance addRightMono [AddRightMono α] : AddRightMono (Positive α) :=
  ⟨fun x y z h ↦ show y.val + x.val ≤ z.val + x.val by have := val_le_val.mpr h; gcongr⟩

instance addLeftReflectLT [AddLeftReflectLT α] : AddLeftReflectLT (Positive α) :=
  ⟨fun x y z h ↦
    val_lt_val.mp <| lt_of_add_lt_add_left (show x.val + y.val < x.val + z.val from h)⟩

instance addRightReflectLT [AddRightReflectLT α] : AddRightReflectLT (Positive α) :=
  ⟨fun x y z h ↦
    val_lt_val.mp <| lt_of_add_lt_add_right (show y.val + x.val < z.val + x.val from h)⟩

instance addLeftReflectLE [AddLeftReflectLE α] : AddLeftReflectLE (Positive α) :=
  ⟨fun {x y z} h ↦
    val_le_val.mp <| le_of_add_le_add_left (show x.val + y.val ≤ x.val + z.val from h)⟩

instance addRightReflectLE [AddRightReflectLE α] : AddRightReflectLE (Positive α) :=
  ⟨fun {x y z} h ↦
    val_le_val.mp <| le_of_add_le_add_right (show y.val + x.val ≤ z.val + x.val from h)⟩

end Add

instance addSemigroup [AddMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddSemigroup (Positive α) :=
  fast_instance% val_injective.addSemigroup _ Positive.val_add

instance addCommSemigroup [AddCommMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddCommSemigroup (Positive α) :=
  fast_instance% val_injective.addCommSemigroup _ Positive.val_add

instance addLeftCancelSemigroup [AddLeftCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddLeftCancelSemigroup (Positive α) :=
  fast_instance% val_injective.addLeftCancelSemigroup _ Positive.val_add

instance addRightCancelSemigroup [AddRightCancelMonoid α] [Preorder α] [AddLeftStrictMono α] :
    AddRightCancelSemigroup (Positive α) :=
  fast_instance% val_injective.addRightCancelSemigroup _ Positive.val_add

section One
variable [Zero α] [One α] [PartialOrder α] [ZeroLEOneClass α] [NeZero (1 : α)]

instance one : One (Positive α) where
  one := ⟨1, zero_lt_one⟩

@[simp, norm_cast]
protected theorem val_one : ((1 : Positive α) : α) = 1 := rfl

@[simp]
theorem mk_eq_one {x : α} (hx : 0 < x) : (⟨x, hx⟩ : Positive α) = 1 ↔ x = 1 := Positive.ext_iff

end One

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

end Positive
