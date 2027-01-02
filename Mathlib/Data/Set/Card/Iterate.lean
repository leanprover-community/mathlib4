/-
Copyright (c) 2026 Steven Hrovat. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Steven Hrovat
-/
module

public import Mathlib.Data.Set.Card

/-!
# Stabilization of inflationary set updates on a finite carrier

An inflationary update `f : Set X → Set X` (that is, `A ⊆ f A` for every `A`) on subsets of a
finite type `X` reaches a fixed point within `Fintype.card X` iterations starting from `∅`.
The update need not be monotone as a function of sets: each non-stationary step strictly increases
the natural cardinality, so there can be at most `Fintype.card X` such steps.

## Main results

* `Function.ncard_lt_apply_of_inflationary`: an inflationary set update that is not stationary
  strictly increases `Set.ncard`.
* `Function.isFixedPt_iterate_card_of_inflationary`: `f^[Fintype.card X] ∅` is a fixed point of an
  inflationary update `f`.
-/

public section

open Function

/-- An inflationary set update that is not stationary strictly increases the natural cardinality
on a finite carrier. -/
theorem Function.ncard_lt_apply_of_inflationary {X : Type*} [Finite X]
    (f : Set X → Set X) (hf : ∀ A, A ⊆ f A) {A : Set X}
    (hne : ¬ IsFixedPt f A) : A.ncard < (f A).ncard := by
  refine lt_of_le_of_ne (Set.ncard_le_ncard (hf A)) fun heq ↦ hne ?_
  exact (Set.eq_of_subset_of_ncard_le (hf A) heq.ge).symm

/-- After at most one update per element, an inflationary iteration from `∅` has stabilized.
The update need not be monotone as a function of sets. -/
theorem Function.isFixedPt_iterate_card_of_inflationary {X : Type*} [Fintype X]
    (f : Set X → Set X) (hf : ∀ A, A ⊆ f A) :
    IsFixedPt f (f^[Fintype.card X] ∅) := by
  have hgrow : ∀ n : ℕ, ¬ IsFixedPt f (f^[n] ∅) → n + 1 ≤ (f^[n + 1] ∅).ncard := by
    intro n
    induction n with
    | zero =>
      intro hnot
      simpa using Nat.succ_le_of_lt (ncard_lt_apply_of_inflationary f hf hnot)
    | succ n ih =>
      intro hnot
      have hprev : ¬ IsFixedPt f (f^[n] ∅) := by
        intro hfix
        apply hnot
        change f (f^[n + 1] ∅) = f^[n + 1] ∅
        simpa only [iterate_succ_apply'] using congrArg f hfix
      have hlt := ncard_lt_apply_of_inflationary f hf hnot
      simpa only [iterate_succ_apply'] using
        Nat.succ_le_of_lt (lt_of_le_of_lt (ih hprev) hlt)
  by_contra hnot
  have hlarge := hgrow (Fintype.card X) hnot
  have hsmall : (f^[Fintype.card X + 1] ∅).ncard ≤ Fintype.card X := by
    simpa only [Nat.card_eq_fintype_card] using Set.ncard_le_card (f^[Fintype.card X + 1] ∅)
  exact Nat.not_succ_le_self _ (hlarge.trans hsmall)

-- Boundary case: on an empty carrier the iteration is stationary from the start.
example (f : Set Empty → Set Empty) (hf : ∀ A, A ⊆ f A) :
    IsFixedPt f (f^[Fintype.card Empty] ∅) :=
  isFixedPt_iterate_card_of_inflationary f hf

-- Boundary case: the stationary update `id` on a finite carrier is a fixed point at the
-- cardinality iterate.
example : IsFixedPt (id : Set Bool → Set Bool) ((id : Set Bool → Set Bool)^[Fintype.card Bool] ∅) :=
  isFixedPt_iterate_card_of_inflationary id fun _ ↦ Set.Subset.rfl
