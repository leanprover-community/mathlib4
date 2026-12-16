/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Positive.Ring

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Algebraic structures on the set of positive numbers

In this file we prove that the set of positive elements of an ordered group with zero is a group.
-/

@[expose] public section

variable {α : Type*}

namespace Positive

section GroupWithZero
variable [GroupWithZero α] [PartialOrder α] [PosMulReflectLT α] {x y : α}

instance inv : Inv (Positive α) where
  inv x := ⟨x.val⁻¹, inv_pos.mpr x.val_pos⟩

@[simp, norm_cast]
protected theorem val_inv (a : Positive α) : ((a⁻¹ : Positive α) : α) = (a : α)⁻¹ := rfl

@[deprecated (since := "2026-12-16")] protected alias coe_inv := Positive.val_inv

@[simp]
theorem inv_mk (hx : 0 < x) : (⟨x, hx⟩ : Positive α)⁻¹ = ⟨x⁻¹, inv_pos.mpr hx⟩ := rfl

instance div : Div (Positive α) where
  div x y := ⟨x.val / y.val, div_pos x.val_pos y.val_pos⟩

@[simp, norm_cast]
protected theorem val_div (a b : Positive α) : ((a / b : Positive α) : α) = a / b := rfl

@[simp]
theorem mk_div_mk (hx : 0 < x) (hy : 0 < y) :
    (⟨x, hx⟩ : Positive α) / ⟨y, hy⟩ = ⟨x / y, div_pos hx hy⟩ :=
  rfl

variable [ZeroLEOneClass α]

instance zpow : Pow (Positive α) ℤ where
  pow x n := ⟨x.val ^ n, zpow_pos x.val_pos n⟩

@[simp, norm_cast]
protected theorem val_zpow (a : Positive α) (n : ℤ) :
    ((a ^ n : Positive α) : α) = (a : α) ^ n := rfl

@[deprecated (since := "2026-12-16")] protected alias coe_zpow := Positive.val_zpow

@[simp]
theorem mk_zpow (hx : 0 < x) (n : ℤ) : (⟨x, hx⟩ : Positive α) ^ n = ⟨x ^ n, zpow_pos hx n⟩ := rfl

instance group [PosMulStrictMono α] : Group (Positive α) where
  __ := monoid
  div_eq_mul_inv _ _ := Positive.ext <| div_eq_mul_inv _ _
  zpow n x := x ^ n
  zpow_zero' _ := Positive.ext <| DivInvMonoid.zpow_zero' _
  zpow_succ' _ _ := Positive.ext <| DivInvMonoid.zpow_succ' _ _
  zpow_neg' _ _ := Positive.ext <| DivInvMonoid.zpow_neg' _ _
  inv_mul_cancel a := Positive.ext <| inv_mul_cancel₀ a.val_ne_zero

end GroupWithZero

instance commGroup [CommGroupWithZero α] [PartialOrder α] [PosMulStrictMono α]
    [PosMulReflectLT α] [ZeroLEOneClass α] : CommGroup (Positive α) where
  __ := group
  mul_comm a b := Positive.ext <| mul_comm a.val b.val

end Positive
