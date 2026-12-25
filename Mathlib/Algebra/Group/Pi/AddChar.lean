/-
Copyright (c) 2026 Moe Tabei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moe Tabei
-/
module

public import Mathlib.Algebra.Group.AddChar

/-!
# Additive characters of finite products

## Main definitions

* `AddChar.pi χ`: the character `x ↦ ∏ i, χ i (x i)` of `∀ i, A i`, for characters `χ i` of `A i`.
-/

@[expose] public section

namespace AddChar

variable {ι M : Type*} {A : ι → Type*} [Fintype ι] [∀ i, AddMonoid (A i)] [CommMonoid M]

/-- A family of additive characters `χ i` of `A i` defines the additive character
`x ↦ ∏ i, χ i (x i)` of `∀ i, A i`. -/
protected def pi (χ : ∀ i, AddChar (A i) M) : AddChar (∀ i, A i) M where
  toFun x := ∏ i, χ i (x i)
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [map_add_eq_mul, Finset.prod_mul_distrib]

@[simp]
lemma pi_apply (χ : ∀ i, AddChar (A i) M) (x : ∀ i, A i) : AddChar.pi χ x = ∏ i, χ i (x i) := rfl

end AddChar
