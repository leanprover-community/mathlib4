/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module -- deprecated_module: ignore

public import Mathlib.Algebra.Field.Defs
public import Mathlib.Algebra.Order.Pos.Field
public import Mathlib.Algebra.Order.Positive.Ring

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Algebraic structures on the set of positive numbers

In this file we prove that the set of positive elements of a linear ordered field is a linear
ordered commutative group.
-/

deprecated_module "Use `Pos` from `Mathlib.Algebra.Order.Pos.Field` \
  instead." (since := "2026-12-11")

public section

variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]

namespace Positive

instance Subtype.inv : Inv { x : K // 0 < x } := ⟨fun x => ⟨x⁻¹, inv_pos.2 x.property⟩⟩

@[deprecated "Use `Pos.coe_inv` instead." (since := "2026-12-11")]
theorem coe_inv (x : { x : K // 0 < x }) : ↑x⁻¹ = (x⁻¹ : K) :=
  rfl

instance : Pow { x : K // 0 < x } ℤ :=
  ⟨fun x n => ⟨(x : K) ^ n, zpow_pos x.property _⟩⟩

@[deprecated "Use `Pos.coe_zpow` instead." (since := "2026-12-11")]
theorem coe_zpow (x : { x : K // 0 < x }) (n : ℤ) : ↑(x ^ n) = (x : K) ^ n :=
  rfl

instance : CommGroup { x : K // 0 < x } where
  inv_mul_cancel a := Subtype.ext <| inv_mul_cancel₀ a.property.ne'
  zpow_zero' x := Subtype.ext <| zpow_zero _
  zpow_succ' n x := Subtype.ext <| DivInvMonoid.zpow_succ' _ _
  zpow_neg' n x := Subtype.ext <| DivInvMonoid.zpow_neg' _ _

end Positive
