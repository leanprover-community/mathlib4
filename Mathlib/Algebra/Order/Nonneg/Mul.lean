/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yury Kudryashov, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Nonneg.Add
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.InjSurj

import Mathlib.Tactic.TermCongr

/-!
# Multiplicative structures on the types of nonnegative and positive elements
-/

@[expose] public section
assert_not_exists IsOrderedMonoid

variable {α : Type*}

namespace Nonneg

section One

variable [Zero α] [One α] [LE α] [ZeroLEOneClass α]

instance one : One (Nonneg α) where
  one := ⟨1, zero_le_one⟩

@[simp, norm_cast]
protected theorem coe_one : ((1 : Nonneg α) : α) = 1 :=
  rfl

@[simp]
theorem mk_eq_one {x : α} (hx : 0 ≤ x) :
    (⟨x, hx⟩ : Nonneg α) = 1 ↔ x = 1 :=
  Nonneg.ext_iff

end One

instance [Zero α] [One α] [Preorder α] [ZeroLEOneClass α] [NeZero (1 : α)] :
    Nontrivial (Nonneg α) where
  exists_pair_ne := ⟨1, 0, fun h ↦ one_ne_zero congr($(h).val)⟩

section Mul

variable [MulZeroClass α] [Preorder α] [PosMulMono α]

instance mul : Mul (Nonneg α) where
  mul x y := ⟨x * y, mul_nonneg x.val_nonneg y.val_nonneg⟩

@[simp, norm_cast]
protected theorem coe_mul (a b : Nonneg α) :
    ((a * b : Nonneg α) : α) = a * b :=
  rfl

@[simp]
theorem mk_mul_mk {x y : α} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (⟨x, hx⟩ : Nonneg α) * ⟨y, hy⟩ = ⟨x * y, mul_nonneg hx hy⟩ :=
  rfl

end Mul

section PPow

variable [SemigroupWithZero α] [Preorder α] [PosMulMono α]

instance ppow : Pow (Nonneg α) ℕ+ where
  pow x n := ⟨(x : α) ^ n, ppow_nonneg x.val_nonneg n⟩

@[simp, norm_cast]
protected theorem coe_ppow (a : Nonneg α) (n : ℕ+) : ((a ^ n : Nonneg α) : α) = (a : α) ^ n :=
  rfl

@[simp]
theorem mk_ppow {x : α} (hx : 0 ≤ x) (n : ℕ+) :
    (⟨x, hx⟩ : Nonneg α) ^ n = ⟨x ^ n, ppow_nonneg hx n⟩ :=
  rfl

end PPow

section Pow

variable [MonoidWithZero α] [Preorder α] [ZeroLEOneClass α] [PosMulMono α]

instance pow : Pow (Nonneg α) ℕ where
  pow x n := ⟨(x : α) ^ n, pow_nonneg x.val_nonneg n⟩

@[simp, norm_cast]
protected theorem coe_pow (a : Nonneg α) (n : ℕ) :
    (↑(a ^ n) : α) = (a : α) ^ n :=
  rfl

@[simp]
theorem mk_pow {x : α} (hx : 0 ≤ x) (n : ℕ) :
    (⟨x, hx⟩ : Nonneg α) ^ n = ⟨x ^ n, pow_nonneg hx n⟩ :=
  rfl

end Pow

end Nonneg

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

section PPow

variable [SemigroupWithZero α] [Preorder α] [PosMulStrictMono α]

instance ppow : Pow (Pos α) ℕ+ where
  pow x n := ⟨(x : α) ^ n, ppow_pos x.val_pos n⟩

@[simp, norm_cast]
protected theorem val_ppow (a : Pos α) (n : ℕ+) : ((a ^ n : Pos α) : α) = (a : α) ^ n :=
  rfl

@[simp]
theorem mk_ppow {x : α} (hx : 0 < x) (n : ℕ+) :
    (⟨x, hx⟩ : Pos α) ^ n = ⟨x ^ n, ppow_pos hx n⟩ :=
  rfl

end PPow

instance semigroup [SemigroupWithZero α] [Preorder α] [PosMulStrictMono α] :
    Semigroup (Pos α) :=
  fast_instance% val_injective.semigroup _ Pos.val_mul Pos.val_ppow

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
  fast_instance% val_injective.monoid _ Pos.val_one Pos.val_mul Pos.val_ppow Pos.val_pow

end Pow

instance commMonoid [CommMonoidWithZero α] [PartialOrder α] [PosMulStrictMono α]
    [ZeroLEOneClass α] [NeZero (1 : α)] : CommMonoid (Pos α) :=
  fast_instance% val_injective.commMonoid _ Pos.val_one Pos.val_mul Pos.val_ppow Pos.val_pow

end Pos

@[deprecated (since := "2026-12-18")] alias Positive.val_mul := Pos.val_mul
@[deprecated (since := "2026-12-18")] alias Positive.val_pow := Pos.val_pow
@[deprecated (since := "2026-12-18")] alias Positive.val_one := Pos.val_one
