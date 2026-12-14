/-
Copyright (c) 2022 Christopher Hoskin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Hoskin
-/
module

public import Mathlib.Algebra.Group.Idempotent
public import Mathlib.Algebra.GroupWithZero.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Idempotent elements of a group with zero
-/

public section

assert_not_exists Ring

variable {M₀ : Type*}

namespace IsIdempotentElem

lemma zero [MulZeroClass M₀] : IsIdempotentElem (0 : M₀) := mul_zero _

section CancelMonoidWithZero
variable {G₀ : Type*} [MonoidWithZero G₀] [IsLeftCancelMulZero G₀]

@[simp]
lemma iff_eq_zero_or_one {p : G₀} : IsIdempotentElem p ↔ p = 0 ∨ p = 1 where
  mp h := or_iff_not_imp_left.mpr fun hp ↦ mul_left_cancel₀ hp (h.trans (mul_one p).symm)
  mpr h := h.elim (fun hp => hp.symm ▸ zero) fun hp => hp.symm ▸ one

alias ⟨eq_zero_or_one, _⟩ := iff_eq_zero_or_one

end CancelMonoidWithZero
end IsIdempotentElem

namespace IdempotentElem

@[simps (attr := norm_cast)]
instance [MulZeroClass M₀] : Zero (IdempotentElem M₀) where zero := ⟨0, .zero⟩

end IdempotentElem

@[deprecated (since := "2026-12-14")]
alias IsIdempotentElem.coe_zero := IdempotentElem.coe_zero
