/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Floris van Doorn, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Algebra.Order.Nonneg.Mul

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Group structures on the types of nonnegative and positive elements
-/

@[expose] public section

variable {α : Type*}

namespace Nonneg

section GroupWithZero
variable [GroupWithZero α] [PartialOrder α] [PosMulReflectLT α] {x y : α}

instance inv : Inv (Nonneg α) :=
  ⟨fun x => ⟨x⁻¹, inv_nonneg.2 x.val_nonneg⟩⟩

@[simp, norm_cast]
protected theorem coe_inv (a : Nonneg α) : ((a⁻¹ : Nonneg α) : α) = (a : α)⁻¹ :=
  rfl

@[simp]
theorem inv_mk (hx : 0 ≤ x) :
    (⟨x, hx⟩ : Nonneg α)⁻¹ = ⟨x⁻¹, inv_nonneg.2 hx⟩ :=
  rfl

instance div : Div (Nonneg α) :=
  ⟨fun x y => ⟨x / y, div_nonneg x.val_nonneg y.val_nonneg⟩⟩

@[simp, norm_cast]
protected theorem coe_div (a b : Nonneg α) : ((a / b : Nonneg α) : α) = a / b :=
  rfl

@[simp]
theorem mk_div_mk (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (⟨x, hx⟩ : Nonneg α) / ⟨y, hy⟩ = ⟨x / y, div_nonneg hx hy⟩ :=
  rfl

variable [ZeroLEOneClass α]

instance zpow : Pow (Nonneg α) ℤ :=
  ⟨fun a n => ⟨(a : α) ^ n, zpow_nonneg a.val_nonneg _⟩⟩

@[simp, norm_cast]
protected theorem coe_zpow (a : Nonneg α) (n : ℤ) :
    ((a ^ n : Nonneg α) : α) = (a : α) ^ n :=
  rfl

@[simp]
theorem mk_zpow (hx : 0 ≤ x) (n : ℤ) :
    (⟨x, hx⟩ : Nonneg α) ^ n = ⟨x ^ n, zpow_nonneg hx n⟩ :=
  rfl

end GroupWithZero

end Nonneg

namespace Pos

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

section GroupWithZero
variable [GroupWithZero α] [PartialOrder α] [PosMulReflectLT α] {x y : α}

instance inv : Inv (Pos α) where
  inv x := ⟨x.val⁻¹, inv_pos.mpr x.val_pos⟩

@[simp, norm_cast]
protected theorem val_inv (a : Pos α) : ((a⁻¹ : Pos α) : α) = (a : α)⁻¹ := rfl

@[simp]
theorem inv_mk (hx : 0 < x) : (⟨x, hx⟩ : Pos α)⁻¹ = ⟨x⁻¹, inv_pos.mpr hx⟩ := rfl

instance div : Div (Pos α) where
  div x y := ⟨x.val / y.val, div_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem val_div (a b : Pos α) : ((a / b : Pos α) : α) = a / b := rfl

@[simp]
theorem mk_div_mk (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Pos α) / ⟨y, hy⟩ = ⟨x / y, div_pos hx hy⟩ :=
  rfl

variable [ZeroLEOneClass α]

instance zpow : Pow (Pos α) ℤ where
  pow x n := ⟨x.val ^ n, zpow_pos x.val_pos n⟩

@[simp, norm_cast]
protected theorem val_zpow (a : Pos α) (n : ℤ) :
    ((a ^ n : Pos α) : α) = (a : α) ^ n := rfl

@[simp]
theorem mk_zpow (hx : 0 < x) (n : ℤ) : (⟨x, hx⟩ : Pos α) ^ n = ⟨x ^ n, zpow_pos hx n⟩ := rfl

instance group [PosMulStrictMono α] : Group (Pos α) where
  __ := monoid
  div_eq_mul_inv _ _ := Pos.ext <| div_eq_mul_inv _ _
  zpow n x := x ^ n
  zpow_zero' _ := Pos.ext <| DivInvMonoid.zpow_zero' _
  zpow_succ' _ _ := Pos.ext <| DivInvMonoid.zpow_succ' _ _
  zpow_neg' _ _ := Pos.ext <| DivInvMonoid.zpow_neg' _ _
  inv_mul_cancel a := Pos.ext <| inv_mul_cancel₀ a.val_ne_zero

end GroupWithZero

instance commGroup [CommGroupWithZero α] [PartialOrder α] [PosMulStrictMono α]
    [PosMulReflectLT α] [ZeroLEOneClass α] : CommGroup (Pos α) where
  __ := group
  mul_comm a b := Pos.ext <| mul_comm a.val b.val

end Pos

@[deprecated (since := "2026-12-18")] alias Positive.coe_inv := Pos.val_inv
@[deprecated (since := "2026-12-18")] alias Positive.coe_zpow := Pos.val_zpow
