/-
Copyright (c) 2026 Moe Tabei. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moe Tabei
-/
module

public import Mathlib.Algebra.Group.AddChar

/-!
# Additive characters of `ℕ`

## Main definitions

* `AddChar.pow a`: the character `n ↦ a ^ n` of `ℕ`.
-/

@[expose] public section

namespace AddChar

variable {M : Type*}

/-- The additive character `n ↦ a ^ n` of `ℕ`. -/
protected def pow [Monoid M] (a : M) : AddChar ℕ M where
  toFun n := a ^ n
  map_zero_eq_one' := pow_zero a
  map_add_eq_mul' := pow_add a

@[simp]
protected lemma pow_apply [Monoid M] (a : M) (n : ℕ) : AddChar.pow a n = a ^ n := rfl

end AddChar
