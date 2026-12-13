/-
Copyright (c) 2026 HABAI182. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: HABAI182
-/
module

public import Mathlib.Data.Finset.Card
public import Mathlib.Data.Finset.Union
public import Mathlib.Order.Antichain

import Mathlib.Data.Finset.Max
import Mathlib.Data.Finset.Powerset
import Mathlib.Order.Preorder.Finite

/-!
# Dilworth's theorem

This file proves Dilworth's theorem for finite subsets of a poset: the minimum number of chains
needed to cover a finite set `s` equals the maximum size of an antichain contained in `s`.

## Main declarations

* `Finset.card_le_card_of_isAntichain_of_biUnion_isChain`: The easy direction. If a family of
  chains `C` covers `s`, then every antichain contained in `s` has at most `#C` elements.
* `Finset.exists_chain_partition_of_forall_antichain_card_le`: Dilworth's theorem. If every
  antichain contained in `s` has at most `k` elements, then `s` can be partitioned into at most
  `k` chains.
* `Finset.dilworth_exists_chain_cover_eq_max_antichain`: The min-max form of Dilworth's theorem.
  There is an antichain `A` of maximum size in `s` and a cover of `s` by exactly `#A` chains.

## Implementation notes

We follow Galvin's short inductive proof. Remove a maximal element `a` from `s`. If `s.erase a`
has no antichain of size `k`, add the chain `{a}` to a partition of `s.erase a` into `k - 1`
chains. Otherwise, take a partition of `s.erase a` into `k` chains. Every chain meets every
antichain of size `k` in `s.erase a`; the largest such meeting points on each chain form an
antichain of size `k`, so one of them, say on the chain `c₀`, lies below `a`. The part of `c₀`
below that point together with `a` is a chain whose removal leaves no antichain of size `k`.

## Tags

Dilworth, chain, antichain, partition, poset
-/

public section

namespace Finset

variable {α : Type*} [PartialOrder α] [DecidableEq α]

/-- The easy direction of Dilworth's theorem: if `s` is covered by a family `C` of chains, then
every antichain contained in `s` has at most `#C` elements. -/
theorem card_le_card_of_isAntichain_of_biUnion_isChain {s A : Finset α}
    {C : Finset (Finset α)} (hA : A ⊆ s) (hAc : IsAntichain (· ≤ ·) (A : Set α))
    (hC : ∀ c ∈ C, IsChain (· ≤ ·) (c : Set α)) (hs : s ⊆ C.biUnion id) : #A ≤ #C := by
  have h (x : α) (hx : x ∈ A) : ∃ c ∈ C, x ∈ c := mem_biUnion.1 (hs (hA hx))
  choose! f hfC hf using h
  refine card_le_card_of_injOn f (fun x hx ↦ hfC x hx) fun x hx y hy hxy ↦ ?_
  have hy' : y ∈ f x := by
    rw [hxy]
    exact hf y hy
  exact ((hC _ (hfC x hx)).total (hf x hx) hy').elim (hAc.eq hx hy) (hAc.eq' hx hy)

/-- **Dilworth's theorem**: if every antichain contained in a finite set `s` has at most `k`
elements, then `s` can be partitioned into at most `k` chains. -/
theorem exists_chain_partition_of_forall_antichain_card_le (s : Finset α) (k : ℕ)
    (h : ∀ A ⊆ s, IsAntichain (· ≤ ·) (A : Set α) → #A ≤ k) :
    ∃ C : Finset (Finset α), #C ≤ k ∧ (∀ c ∈ C, IsChain (· ≤ ·) (c : Set α)) ∧
      (∀ c ∈ C, c ⊆ s) ∧ (C : Set (Finset α)).PairwiseDisjoint id ∧ s ⊆ C.biUnion id := by
  classical
  induction s using Finset.strongInduction generalizing k with
  | H s ih =>
  obtain rfl | hne := s.eq_empty_or_nonempty
  · exact ⟨∅, by simp⟩
  obtain ⟨a, ha⟩ := exists_maximal hne
  have hk : 1 ≤ k := by
    simpa using h {a} (singleton_subset_iff.2 ha.prop) (by simp)
  have hs's : s.erase a ⊆ s := erase_subset a s
  have has' : a ∉ s.erase a := notMem_erase a s
  by_cases hcase : ∀ A ⊆ s.erase a, IsAntichain (· ≤ ·) (A : Set α) → #A ≤ k - 1
  · -- No antichain of size `k` avoids `a`: add the chain `{a}`.
    obtain ⟨C, hCk, hCc, hCs, hCd, hsC⟩ := ih (s.erase a) (erase_ssubset ha.prop) (k - 1) hcase
    refine ⟨insert {a} C, (card_insert_le _ _).trans (by omega), ?_, ?_, ?_, ?_⟩
    · intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · simp
      · exact hCc c hc
    · intro c hc
      rcases mem_insert.1 hc with rfl | hc
      · exact singleton_subset_iff.2 ha.prop
      · exact (hCs c hc).trans hs's
    · rw [coe_insert]
      refine hCd.insert fun c hc _ ↦ disjoint_singleton_left.2 fun hac ↦ has' (hCs c hc hac)
    · intro x hx
      by_cases hxa : x = a
      · exact mem_biUnion.2 ⟨{a}, mem_insert_self _ _, hxa ▸ mem_singleton_self _⟩
      · obtain ⟨c, hc, hxc⟩ := mem_biUnion.1 (hsC (mem_erase.2 ⟨hxa, hx⟩))
        exact mem_biUnion.2 ⟨c, mem_insert_of_mem hc, hxc⟩
  -- Some antichain of size `k` avoids `a`.
  push Not at hcase
  obtain ⟨A', hA's, hA'c, hA'k⟩ := hcase
  replace hA'k : #A' = k := le_antisymm (h A' (hA's.trans hs's) hA'c) (by omega)
  obtain ⟨C, hCk, hCc, hCs, hCd, hsC⟩ :=
    ih (s.erase a) (erase_ssubset ha.prop) k fun B hB hBc ↦ h B (hB.trans hs's) hBc
  replace hCk : #C = k := le_antisymm hCk
    (hA'k ▸ card_le_card_of_isAntichain_of_biUnion_isChain hA's hA'c hCc hsC)
  -- Every chain of `C` meets every antichain of size `k` in `s.erase a`.
  have meet (B : Finset α) (hB : B ⊆ s.erase a) (hBc : IsAntichain (· ≤ ·) (B : Set α))
      (hBk : #B = k) (c : Finset α) (hc : c ∈ C) : ∃ x ∈ B, x ∈ c := by
    by_contra! hBc'
    have hBC : B ⊆ (C.erase c).biUnion id := by
      intro x hx
      obtain ⟨d, hd, hxd⟩ := mem_biUnion.1 (hsC (hB hx))
      refine mem_biUnion.2 ⟨d, mem_erase.2 ⟨?_, hd⟩, hxd⟩
      rintro rfl
      exact hBc' x hx hxd
    have := card_le_card_of_isAntichain_of_biUnion_isChain subset_rfl hBc
      (fun d hd ↦ hCc d (mem_of_mem_erase hd)) hBC
    rw [card_erase_of_mem hc] at this
    omega
  -- For each chain `c ∈ C`, `m c` is the largest element of `c` lying in a `k`-antichain.
  have hm (c : Finset α) (hc : c ∈ C) : ∃ x ∈ c,
      (∃ B ⊆ s.erase a, IsAntichain (· ≤ ·) (B : Set α) ∧ #B = k ∧ x ∈ B) ∧
      ∀ y ∈ c, (∃ B ⊆ s.erase a, IsAntichain (· ≤ ·) (B : Set α) ∧ #B = k ∧ y ∈ B) →
        y ≤ x := by
    obtain ⟨x, hxA, hxc⟩ := meet A' hA's hA'c hA'k c hc
    obtain ⟨y, hy⟩ := exists_maximal (s := c.filter fun y ↦
      ∃ B ⊆ s.erase a, IsAntichain (· ≤ ·) (B : Set α) ∧ #B = k ∧ y ∈ B)
      ⟨x, mem_filter.2 ⟨hxc, A', hA's, hA'c, hA'k, hxA⟩⟩
    obtain ⟨hyc, hyB⟩ := mem_filter.1 hy.prop
    refine ⟨y, hyc, hyB, fun z hzc hzB ↦ ?_⟩
    rcases (hCc c hc).total hzc hyc with hzy | hyz
    · exact hzy
    · exact hy.2 (mem_filter.2 ⟨hzc, hzB⟩) hyz
  have : Nonempty α := ⟨a⟩
  choose! m hmc hmB hmmax using hm
  have hminj : Set.InjOn m (C : Set (Finset α)) := by
    intro c hc d hd hcd
    by_contra hne
    refine disjoint_left.1 (hCd hc hd hne) (hmc c hc) ?_
    rw [hcd]
    exact hmc d hd
  have hMs : C.image m ⊆ s.erase a := by
    intro x hx
    obtain ⟨c, hc, rfl⟩ := mem_image.1 hx
    obtain ⟨B, hBs, -, -, hB⟩ := hmB c hc
    exact hBs hB
  -- The points `m c` form an antichain.
  have hMc : IsAntichain (· ≤ ·) ((C.image m : Finset α) : Set α) := by
    rw [coe_image]
    rintro _ ⟨c, hc, rfl⟩ _ ⟨d, hd, rfl⟩ hne hle
    obtain ⟨B, hBs, hBc, hBk, hmd⟩ := hmB d hd
    obtain ⟨x, hxB, hxc⟩ := meet B hBs hBc hBk c hc
    have hxm : x ≤ m c := hmmax c hc x hxc ⟨B, hBs, hBc, hBk, hxB⟩
    have hxd : x = m d := hBc.eq hxB hmd (hxm.trans hle)
    rw [hxd] at hxm
    exact hne (le_antisymm hle hxm)
  -- Since `a` is maximal and there is no antichain of size `k + 1`, some `m c₀` lies below `a`.
  obtain ⟨c₀, hc₀, hlt⟩ : ∃ c ∈ C, m c < a := by
    by_contra! hno
    have hanti : IsAntichain (· ≤ ·) ((insert a (C.image m) : Finset α) : Set α) := by
      rw [coe_insert]
      refine hMc.insert (fun b hb hab hba ↦ ?_) fun b hb hab hab' ↦ ?_
      · obtain ⟨c, hc, rfl⟩ := mem_image.1 hb
        exact hno c hc (lt_of_le_of_ne hba (Ne.symm hab))
      · exact hab (le_antisymm hab' (ha.2 (hs's (hMs hb)) hab'))
    have := h _ (insert_subset_iff.2 ⟨ha.prop, hMs.trans hs's⟩) hanti
    rw [card_insert_of_notMem fun haM ↦ has' (hMs haM), card_image_of_injOn hminj, hCk] at this
    omega
  -- The new chain `K`.
  set K := insert a (c₀.filter (· ≤ m c₀)) with hK
  have hKs : K ⊆ s :=
    insert_subset_iff.2 ⟨ha.prop, (filter_subset _ _).trans ((hCs c₀ hc₀).trans hs's)⟩
  have hKc : IsChain (· ≤ ·) (K : Set α) := by
    rw [hK, coe_insert]
    exact ((hCc c₀ hc₀).mono (coe_subset.2 (filter_subset _ _))).insert
      fun b hb _ ↦ Or.inr ((mem_filter.1 hb).2.trans hlt.le)
  obtain ⟨D, hDk, hDc, hDs, hDd, hsD⟩ :=
    ih (s \ K) (sdiff_ssubset hKs ⟨a, mem_insert_self _ _⟩) (k - 1) fun B hB hBc ↦ by
      by_contra! hBk
      have hBs : B ⊆ s.erase a := fun x hx ↦
        mem_erase.2 ⟨fun hxa ↦ (mem_sdiff.1 (hB hx)).2 (hxa ▸ mem_insert_self _ _),
          (mem_sdiff.1 (hB hx)).1⟩
      have hBk' : #B = k := le_antisymm (h B (hBs.trans hs's) hBc) (by omega)
      obtain ⟨x, hxB, hxc⟩ := meet B hBs hBc hBk' c₀ hc₀
      have hxm := hmmax c₀ hc₀ x hxc ⟨B, hBs, hBc, hBk', hxB⟩
      exact (mem_sdiff.1 (hB hxB)).2 (mem_insert_of_mem (mem_filter.2 ⟨hxc, hxm⟩))
  refine ⟨insert K D, (card_insert_le _ _).trans (by omega), ?_, ?_, ?_, ?_⟩
  · intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact hKc
    · exact hDc c hc
  · intro c hc
    rcases mem_insert.1 hc with rfl | hc
    · exact hKs
    · exact (hDs c hc).trans sdiff_subset
  · rw [coe_insert]
    exact hDd.insert fun d hd _ ↦
      disjoint_left.2 fun x hxK hxd ↦ (mem_sdiff.1 (hDs d hd hxd)).2 hxK
  · intro x hx
    by_cases hxK : x ∈ K
    · exact mem_biUnion.2 ⟨K, mem_insert_self _ _, hxK⟩
    · obtain ⟨d, hd, hxd⟩ := mem_biUnion.1 (hsD (mem_sdiff.2 ⟨hx, hxK⟩))
      exact mem_biUnion.2 ⟨d, mem_insert_of_mem hd, hxd⟩

/-- **Dilworth's theorem**, min-max form: a finite set `s` in a poset contains an
antichain `A` of maximum size and can be covered by exactly `#A` chains. -/
theorem dilworth_exists_chain_cover_eq_max_antichain (s : Finset α) :
    ∃ A ⊆ s, IsAntichain (· ≤ ·) (A : Set α) ∧
      (∀ B ⊆ s, IsAntichain (· ≤ ·) (B : Set α) → #B ≤ #A) ∧
      ∃ C : Finset (Finset α), #C = #A ∧
        (∀ c ∈ C, c ⊆ s ∧ IsChain (· ≤ ·) (c : Set α)) ∧ s ⊆ C.biUnion id := by
  classical
  obtain ⟨A, hA, hmax⟩ := exists_max_image
    (s.powerset.filter fun A : Finset α ↦ IsAntichain (· ≤ ·) (A : Set α)) card
    ⟨∅, mem_filter.2 ⟨empty_mem_powerset s, by simp⟩⟩
  rw [mem_filter, mem_powerset] at hA
  have hmax' (B : Finset α) (hB : B ⊆ s) (hBc : IsAntichain (· ≤ ·) (B : Set α)) : #B ≤ #A :=
    hmax B (mem_filter.2 ⟨mem_powerset.2 hB, hBc⟩)
  obtain ⟨C, hCk, hCc, hCs, -, hsC⟩ := exists_chain_partition_of_forall_antichain_card_le s #A hmax'
  exact ⟨A, hA.1, hA.2, hmax', C,
    le_antisymm hCk (card_le_card_of_isAntichain_of_biUnion_isChain hA.1 hA.2 hCc hsC),
    fun c hc ↦ ⟨hCs c hc, hCc c hc⟩, hsC⟩

end Finset
