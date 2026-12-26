/-
Copyright (c) 2026 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import Mathlib.Data.ENat.Basic
public import Mathlib.Order.WithBotTop

/-!

# Lemmas for WithBot ENat

-/

public section

namespace ENat.WithBot

lemma eq_natCast_of_ne_bot_of_ne_top {x : WithBot ℕ∞} (hbot : x ≠ ⊥) (htop : x ≠ ⊤) :
    ∃ n : ℕ, x = n :=
  WithBotTop.eq_coe_of_ne_bot_of_ne_top hbot htop

variable {C : WithBot ℕ∞ → Sort*} (bot : C ⊥) (top : C ⊤) (coe : ∀ n : ℕ, C n)

/-- A recursor for `WithBot ℕ∞` in terms of the `NatCast`. -/
@[expose, elab_as_elim]
def recBotTopCoe : ∀ x, C x
  | ⊥ => bot
  | (m : ℕ∞) => ENat.recTopCoe top coe m

@[simp] lemma recBotTopCoe_bot : recBotTopCoe (C := C) bot top coe ⊥ = bot := rfl
@[simp] lemma recBotTopCoe_coe (a : ℕ) : recBotTopCoe (C := C) bot top coe a = coe a := rfl
@[simp] lemma recBotTopCoe_zero : recBotTopCoe (C := C) bot top coe 0 = coe 0 := rfl
@[simp] lemma recBotTopCoe_one : recBotTopCoe (C := C) bot top coe 1 = coe 1 := rfl
@[simp] lemma recBotTopCoe_top : recBotTopCoe (C := C) bot top coe ⊤ = top := rfl

end ENat.WithBot
