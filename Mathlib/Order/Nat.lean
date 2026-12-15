/-
Copyright (c) 2014 Floris van Doorn (c) 2016 Microsoft Corporation. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Leonardo de Moura, Jeremy Avigad, Mario Carneiro
-/
module

public import Mathlib.Data.Nat.Find
public import Mathlib.Order.BoundedOrder.Basic
public import Mathlib.Order.Bounds.Defs

/-!
# The natural numbers form a linear order

This file contains the linear order instance on the natural numbers.

See note [foundational algebra order theory].

## TODO

Move the `LinearOrder ℕ` instance here (https://github.com/leanprover-community/mathlib4/pull/13092).
-/

public section

namespace Nat

instance instOrderBot : OrderBot ℕ where
  bot := 0
  bot_le := zero_le

instance instNoMaxOrder : NoMaxOrder ℕ where
  exists_gt n := ⟨n + 1, n.lt_succ_self⟩

/-! ### Miscellaneous lemmas -/

@[simp high] protected lemma bot_eq_zero : ⊥ = 0 := rfl

/-- `Nat.find` is the minimum natural number satisfying a predicate `p`. -/
lemma isLeast_find {p : ℕ → Prop} [DecidablePred p] (hp : ∃ n, p n) :
    IsLeast {n | p n} (Nat.find hp) :=
  ⟨Nat.find_spec hp, fun _ ↦ Nat.find_min' hp⟩

/-- If each index before the final window admits a bounded forward step that
does not increase the value, some index in the final window has value at most
the value at the starting index. -/
theorem exists_le_in_final_window_of_bounded_descent
    {α : Type*} [Preorder α] (f : ℕ → α) {i n h : ℕ} (hi : i ≤ n)
    (step : ∀ j, i ≤ j → j + h ≤ n → ∃ k, j < k ∧ k ≤ j + h ∧ f k ≤ f j) :
    ∃ j, i ≤ j ∧ j ≤ n ∧ n < j + h ∧ f j ≤ f i := by
  classical
  let eligible (k : ℕ) := i ≤ k ∧ f k ≤ f i
  let j := findGreatest eligible n
  have hj : eligible j := findGreatest_spec hi (show eligible i from ⟨le_rfl, le_rfl⟩)
  by_cases hfinal : n < j + h
  · exact ⟨j, hj.1, findGreatest_le n, hfinal, hj.2⟩
  · have hbefore : j + h ≤ n := Nat.le_of_not_gt hfinal
    obtain ⟨k, hjk, hk, hkf⟩ := step j hj.1 hbefore
    have hke : eligible k := ⟨hj.1.trans hjk.le, hkf.trans hj.2⟩
    exact (findGreatest_is_greatest hjk (hk.trans hbefore) hke).elim

end Nat

/-- `Nat.find` is the minimum element of a nonempty set of natural numbers. -/
lemma Set.Nonempty.isLeast_natFind {s : Set ℕ} [DecidablePred (· ∈ s)] (hs : s.Nonempty) :
    IsLeast s (Nat.find hs) :=
  Nat.isLeast_find hs
