/-
Copyright (c) 2026 Janos Wolosz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Janos Wolosz
-/
module

public import Mathlib.Order.Interval.Finset.Basic

import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-!
# Signed distance in a locally finite linear order

`Order.signedDist a b` is the signed number of steps from `a` to `b` in a locally finite linear
order. This distance is negative when `b < a`.

## Main definitions

* `Order.signedDist`: the signed number of steps between two elements.

## Main results

* `Order.signedDist_add_signedDist`: signed distances add.
-/

public section

section SignedDist

open Finset OrderDual

namespace Order

variable {α : Type*} [LinearOrder α] [LocallyFiniteOrder α] {a b c : α}

/-- The signed number of steps from `a` to `b` in a locally finite linear order. -/
def signedDist (a b : α) : ℤ :=
  #(Ico a b) - #(Ico b a)

@[simp]
theorem signedDist_self (a : α) : signedDist a a = 0 := by
  simp [signedDist]

theorem signedDist_of_le (h : a ≤ b) : signedDist a b = #(Ico a b) := by
  simp [signedDist, Ico_eq_empty_of_le h]

theorem signedDist_of_ge (h : b ≤ a) : signedDist a b = -#(Ico b a) := by
  simp [signedDist, Ico_eq_empty_of_le h]

theorem signedDist_swap (a b : α) : signedDist b a = -signedDist a b := by
  simp only [signedDist, neg_sub]

theorem signedDist_lt_zero_iff : signedDist a b < 0 ↔ b < a := by
  rcases le_or_gt a b with h | h
  · rw [signedDist_of_le h]
    exact iff_of_false (not_lt.mpr (Nat.cast_nonneg _)) (not_lt.mpr h)
  · rw [signedDist_of_ge h.le]
    exact iff_of_true (neg_neg_of_pos (Nat.cast_pos.mpr (card_pos.mpr (nonempty_Ico.mpr h)))) h

theorem signedDist_nonneg_iff : 0 ≤ signedDist a b ↔ a ≤ b :=
  not_lt.symm.trans (signedDist_lt_zero_iff.not.trans not_lt)

theorem signedDist_nonpos_iff : signedDist a b ≤ 0 ↔ b ≤ a := by
  rw [← neg_nonneg, ← signedDist_swap, signedDist_nonneg_iff]

private theorem signedDist_cycle_of_le (hab : a ≤ b) (hbc : b ≤ c) :
    signedDist a b + signedDist b c + signedDist c a = 0 := by
  rw [signedDist_of_le hab, signedDist_of_le hbc, signedDist_of_ge (hab.trans hbc),
    ← Ico_union_Ico_eq_Ico hab hbc, card_union_of_disjoint (Ico_disjoint_Ico_consecutive a b c),
    Nat.cast_add]
  abel

theorem signedDist_add_signedDist (a b c : α) :
    signedDist a b + signedDist b c = signedDist a c := by
  rw [← sub_eq_zero, signedDist_swap c a, sub_neg_eq_add]
  wlog hab : a ≤ b generalizing a b c
  · linarith [this b a c ((le_total a b).resolve_left hab),
      signedDist_swap a b, signedDist_swap b c, signedDist_swap c a]
  rcases le_total b c with hbc | hcb
  · exact signedDist_cycle_of_le hab hbc
  rcases le_total a c with hac | hca
  · linarith [signedDist_cycle_of_le hac hcb,
      signedDist_swap a b, signedDist_swap b c, signedDist_swap c a]
  · linarith [signedDist_cycle_of_le hca hab]

@[simp]
theorem signedDist_toDual (a b : α) : signedDist (toDual a) (toDual b) = signedDist b a := by
  simp only [signedDist, card_Ico_eq_card_Icc_sub_one, Icc_toDual, card_map]

theorem signedDist_lt_iff_card_Icc_le (n : ℕ) : signedDist a b < n ↔ (Icc a b).card ≤ n := by
  by_cases h : a ≤ b
  · rw [signedDist_of_le h, Icc_eq_cons_Ico h, card_cons]
    omega
  · have h' : b < a := lt_of_not_ge h
    have hd := signedDist_lt_zero_iff.mpr h'
    rw [Icc_eq_empty h, card_empty]
    omega

end Order

end SignedDist
