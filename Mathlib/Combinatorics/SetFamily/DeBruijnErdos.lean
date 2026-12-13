/-
Copyright (c) 2026 HABAI182. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HABAI182
-/
module

public import Mathlib.Data.Finset.Card

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith

/-!
# The De Bruijn–Erdős theorem for linear spaces

This file proves the combinatorial De Bruijn–Erdős theorem: in a finite linear space whose points
are not all on one line, there are at least as many lines as points.

We model the points as a finite set `P` and the lines as a finite family `L` of subsets of `P`,
such that no line contains all of `P` and any two distinct points of `P` lie on exactly one line.
Lines are not required to have at least two points.

## Main declarations

* `Finset.card_le_card_filter_mem_of_notMem`: If a point `p` does not lie on a line `l`, then
  there are at least `#l` lines through `p`.
* `Finset.exists_mem_notMem_of_existsUnique_mem_of_ne`: If `P` has at least two points, then
  every point of `P` misses some line.
* `Finset.card_le_card_of_existsUnique_mem_of_ne`: The De Bruijn–Erdős theorem `#P ≤ #L`.

## Implementation notes

We use a weighted double counting argument. Write `r p` for the number of lines through the point
`p`. Suppose `#L < #P`. For every non-incident pair `(p, l)` we have
`#l ≤ r p < #L`, hence `#l / (#P - #l) < r p / (#L - r p)`. Summing over all non-incident pairs,
the left-hand side equals `∑ l ∈ L, #l` and the right-hand side equals `∑ p ∈ P, r p`. Both are the
number of incident pairs, a contradiction.

## Tags

linear space, De Bruijn–Erdős theorem, incidence, double counting
-/

public section

open Finset

namespace Finset

variable {α : Type*} {P : Finset α} {L : Finset (Finset α)}

/-- In a linear space, if the point `p` does not lie on the line `l`, then there are at least `#l`
lines through `p`: the lines joining `p` to the points of `l` are pairwise distinct. -/
theorem card_le_card_filter_mem_of_notMem [DecidableEq α] (hsub : ∀ l ∈ L, l ⊆ P)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃! l ∈ L, p ∈ l ∧ q ∈ l) {p : α} (hp : p ∈ P)
    {l : Finset α} (hl : l ∈ L) (hpl : p ∉ l) : #l ≤ #{m ∈ L | p ∈ m} := by
  have h : ∀ q ∈ l, ∃ m ∈ L, p ∈ m ∧ q ∈ m := fun q hq ↦
    (hpair p hp q (hsub l hl hq) (by rintro rfl; exact hpl hq)).exists
  choose! f hfL hpf hqf using h
  refine card_le_card_of_injOn f (fun q hq ↦ mem_filter.2 ⟨hfL q hq, hpf q hq⟩) ?_
  intro q₁ hq₁ q₂ hq₂ heq
  by_contra hne
  have hq₁P := hsub l hl hq₁
  have hq₂P := hsub l hl hq₂
  have := (hpair q₁ hq₁P q₂ hq₂P hne).unique ⟨hl, hq₁, hq₂⟩
    ⟨hfL q₁ hq₁, hqf q₁ hq₁, heq ▸ hqf q₂ hq₂⟩
  exact hpl (this ▸ hpf q₁ hq₁)

/-- In a linear space with at least two points and no line containing every point, every point
misses some line. -/
theorem exists_mem_notMem_of_existsUnique_mem_of_ne (hproper : ∀ l ∈ L, #l < #P)
    (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃! l ∈ L, p ∈ l ∧ q ∈ l) (hP : 1 < #P) {p : α}
    (hp : p ∈ P) : ∃ l ∈ L, p ∉ l := by
  obtain ⟨q, hq, hqp⟩ := exists_mem_ne hP p
  obtain ⟨l₁, ⟨hl₁, hpl₁, hql₁⟩, hu₁⟩ := hpair p hp q hq hqp.symm
  obtain ⟨s, hs, hsl₁⟩ : ∃ s ∈ P, s ∉ l₁ := by
    by_contra! h
    exact (hproper l₁ hl₁).not_ge (card_le_card h)
  obtain ⟨l₂, ⟨hl₂, hql₂, hsl₂⟩, -⟩ := hpair q hq s hs (by rintro rfl; exact hsl₁ hql₁)
  refine ⟨l₂, hl₂, fun hpl₂ ↦ hsl₁ ?_⟩
  rw [← hu₁ l₂ ⟨hl₂, hpl₂, hql₂⟩]
  exact hsl₂

/-- **De Bruijn–Erdős theorem**: a finite linear space with at least two points, in which no line
contains every point, has at least as many lines as points. -/
theorem card_le_card_of_existsUnique_mem_of_ne (hsub : ∀ l ∈ L, l ⊆ P)
    (hproper : ∀ l ∈ L, #l < #P) (hpair : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → ∃! l ∈ L, p ∈ l ∧ q ∈ l)
    (hP : 1 < #P) : #P ≤ #L := by
  classical
  by_contra! hLP
  set r : α → ℕ := fun p ↦ #{m ∈ L | p ∈ m} with hr
  have hrL (p : α) (hp : p ∈ P) : r p < #L := by
    obtain ⟨l, hl, hpl⟩ := exists_mem_notMem_of_existsUnique_mem_of_ne hproper hpair hP hp
    exact card_lt_card (filter_ssubset.2 ⟨l, hl, hpl⟩)
  have hr0 (p : α) (hp : p ∈ P) : 0 < r p := by
    obtain ⟨q, hq, hqp⟩ := exists_mem_ne hP p
    obtain ⟨l, ⟨hl, hpl, -⟩, -⟩ := hpair p hp q hq hqp.symm
    exact card_pos.2 ⟨l, mem_filter.2 ⟨hl, hpl⟩⟩
  -- The key inequality for a non-incident pair `(p, l)`.
  have key (p : α) (hp : p ∈ P) (l : Finset α) (hl : l ∈ L) (hpl : p ∉ l) :
      (#l : ℚ) / (#P - #l) < r p / (#L - r p) := by
    have h₁ : (#l : ℚ) ≤ r p := by
      exact_mod_cast card_le_card_filter_mem_of_notMem hsub hpair hp hl hpl
    have h₂ : (0 : ℚ) < #P - #l := sub_pos.2 (by exact_mod_cast hproper l hl)
    have h₃ : (0 : ℚ) < #L - r p := sub_pos.2 (by exact_mod_cast hrL p hp)
    have h₄ : (#L : ℚ) < #P := by exact_mod_cast hLP
    have h₅ : (0 : ℚ) < r p := by exact_mod_cast hr0 p hp
    rw [div_lt_div_iff₀ h₂ h₃]
    nlinarith [mul_le_mul_of_nonneg_right h₁ (Nat.cast_nonneg (α := ℚ) #L)]
  -- Count the incident pairs in two ways.
  have hinc : ∑ l ∈ L, #l = ∑ p ∈ P, r p := by
    calc ∑ l ∈ L, #l = ∑ l ∈ L, ∑ p ∈ P, if p ∈ l then 1 else 0 := by
          refine sum_congr rfl fun l hl ↦ ?_
          rw [sum_boole, Nat.cast_id, filter_mem_eq_inter, inter_eq_right.2 (hsub l hl)]
      _ = ∑ p ∈ P, r p := by
          rw [sum_comm]
          exact sum_congr rfl fun p _ ↦ by simp [hr]
  -- Sum the key inequality over all non-incident pairs.
  have hlt : ∑ l ∈ L, ∑ p ∈ P with p ∉ l, (#l : ℚ) / (#P - #l) <
      ∑ p ∈ P, ∑ l ∈ L with p ∉ l, (r p : ℚ) / (#L - r p) := by
    rw [sum_comm' (t' := P) (s' := fun p ↦ {l ∈ L | p ∉ l}) (by simp; tauto)]
    refine sum_lt_sum_of_nonempty (card_pos.1 (by omega)) fun p hp ↦ ?_
    obtain ⟨l, hl, hpl⟩ := exists_mem_notMem_of_existsUnique_mem_of_ne hproper hpair hP hp
    exact sum_lt_sum_of_nonempty ⟨l, mem_filter.2 ⟨hl, hpl⟩⟩ fun l hl ↦
      key p hp l (mem_filter.1 hl).1 (mem_filter.1 hl).2
  have hleft : ∑ l ∈ L, ∑ p ∈ P with p ∉ l, (#l : ℚ) / (#P - #l) = ∑ l ∈ L, (#l : ℚ) := by
    refine sum_congr rfl fun l hl ↦ ?_
    have hc := card_filter_add_card_filter_not (s := P) (· ∈ l)
    rw [filter_mem_eq_inter, inter_eq_right.2 (hsub l hl)] at hc
    have h₂ : (#P : ℚ) - #l ≠ 0 := (sub_pos.2 (by exact_mod_cast hproper l hl)).ne'
    rw [sum_const, nsmul_eq_mul, show (#{p ∈ P | p ∉ l} : ℚ) = #P - #l by
      rw [← hc, Nat.cast_add, add_sub_cancel_left], mul_div_cancel₀ _ h₂]
  have hright : ∑ p ∈ P, ∑ l ∈ L with p ∉ l, (r p : ℚ) / (#L - r p) = ∑ p ∈ P, (r p : ℚ) := by
    refine sum_congr rfl fun p hp ↦ ?_
    have hc := card_filter_add_card_filter_not (s := L) (p ∈ ·)
    have h₃ : (#L : ℚ) - r p ≠ 0 := (sub_pos.2 (by exact_mod_cast hrL p hp)).ne'
    rw [sum_const, nsmul_eq_mul, show (#{l ∈ L | p ∉ l} : ℚ) = #L - r p by
      rw [← hc, Nat.cast_add, add_sub_cancel_left], mul_div_cancel₀ _ h₃]
  rw [hleft, hright] at hlt
  exact hlt.ne (by exact_mod_cast hinc)

end Finset
