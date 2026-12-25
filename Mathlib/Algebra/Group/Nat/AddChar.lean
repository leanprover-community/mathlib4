/-
Copyright (c) 2026 Moe Tabei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moe Tabei
-/
module

public import Mathlib.Algebra.Group.AddChar

/-!
# Additive characters of `ℕ` and `ι → ℕ`

## Main definitions

* `AddChar.natPow a`: the character `n ↦ a ^ n` of `ℕ`.
* `AddChar.piNatPow a`: the character `n ↦ ∏ i, a i ^ n i` of `ι → ℕ`.
-/

@[expose] public section

namespace AddChar

variable {M : Type*}

/-- The additive character `n ↦ a ^ n` of `ℕ`. -/
def natPow [Monoid M] (a : M) : AddChar ℕ M where
  toFun n := a ^ n
  map_zero_eq_one' := pow_zero a
  map_add_eq_mul' := pow_add a

@[simp]
lemma natPow_apply [Monoid M] (a : M) (n : ℕ) : natPow a n = a ^ n := rfl

/-- The additive character `n ↦ ∏ i, a i ^ n i` of `ι → ℕ`. -/
def piNatPow [CommMonoid M] {ι : Type*} [Fintype ι] (a : ι → M) : AddChar (ι → ℕ) M where
  toFun n := ∏ i, a i ^ n i
  map_zero_eq_one' := by simp
  map_add_eq_mul' := by simp [pow_add, Finset.prod_mul_distrib]

@[simp]
lemma piNatPow_apply [CommMonoid M] {ι : Type*} [Fintype ι] (a : ι → M) (n : ι → ℕ) :
    piNatPow a n = ∏ i, a i ^ n i := rfl

end AddChar
