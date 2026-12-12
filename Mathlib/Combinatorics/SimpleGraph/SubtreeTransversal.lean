/-
Copyright (c) 2026 Urs Müller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Urs Müller, Korollar (OpenAI Codex)
-/
module

public import Mathlib.Combinatorics.SetFamily.Intersecting
public import Mathlib.Combinatorics.SimpleGraph.Acyclic

set_option doc.verso true

/-!
# Transversals of subtrees of a finite tree

For a finite family of connected vertex sets in a common finite tree, there is a set of vertices
meeting every member (a transversal) and an equally large subfamily of pairwise disjoint members
(a packing). Any transversal needs a different vertex for each member of a packing, so the two
witnesses certify one another's optimality. The family is indexed and may contain repetitions.

The proof deletes a leaf. If its singleton belongs to the family, take the leaf in the transversal
and its singleton in the packing, and discard all members containing the leaf. Otherwise, every
member containing the leaf also contains its unique neighbor. Erasing the leaf then preserves both
connectivity and the intersections between members.

As a consequence, a pairwise intersecting family of subtrees has a common vertex (the Helly
property).

## References

{cite "bujtasTuza2010"}[Bujtás and Tuza, _Voloshin's conjecture for C-perfect hypertrees_],
§ 2, pp. 258–259, states the min–max equality for hypertrees and gives a rooted-tree algorithm.
-/

public section

namespace SimpleGraph

open Finset

variable {V ι : Type*} {G : SimpleGraph V} {d : Finset V} {s : Finset ι} {A : ι → Finset V}

/-- Removing a vertex from an induced graph amounts to erasing it from the inducing finset. -/
private def induceEraseIso [DecidableEq V] (G : SimpleGraph V) (s : Finset V) {x : V}
    (hx : x ∈ s) :
    (G.induce (s : Set V)).induce ({(⟨x, hx⟩ : ↥s)} : Set ↥s)ᶜ ≃g
      G.induce (↑(s.erase x) : Set V) where
  toFun y := ⟨y.val.val, mem_erase.mpr ⟨fun h ↦ y.prop (Subtype.ext h), y.val.prop⟩⟩
  invFun y := ⟨⟨y.val, (mem_erase.mp y.prop).2⟩,
    fun h ↦ (mem_erase.mp y.prop).1 (congrArg Subtype.val h)⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := Iff.rfl

/-- A connected set other than the leaf singleton stays connected after erasing the leaf.
If the set contained the leaf, it also contains its unique neighbor. -/
private theorem connected_erase_and_neighbor_mem [DecidableEq V] {t : Finset V} {x y : V}
    (hc : (G.induce (t : Set V)).Connected) (ht : t ≠ {x})
    (hy : ∀ z ∈ t, G.Adj x z → z = y) :
    (G.induce (↑(t.erase x) : Set V)).Connected ∧ (x ∈ t → y ∈ t) := by
  classical
  by_cases hx : x ∈ t
  · let _ : Nontrivial ↥t := ((Finset.nontrivial_iff_ne_singleton hx).2 ht).coe_sort
    obtain ⟨z, hz⟩ := hc.preconnected.exists_adj_of_nontrivial (⟨x, hx⟩ : ↥t)
    have hzy := hy z.val z.prop hz
    have hdeg : (G.induce (t : Set V)).degree (⟨x, hx⟩ : ↥t) = 1 :=
      degree_eq_one_iff_existsUnique_adj.mpr ⟨z, hz,
        fun v hv ↦ Subtype.ext ((hy v.val v.prop hv).trans hzy.symm)⟩
    exact ⟨(induceEraseIso G t hx).connected_iff.mp
      (hc.induce_compl_singleton_of_degree_eq_one hdeg), fun _ ↦ hzy ▸ z.prop⟩
  · rw [show t.erase x = t from erase_eq_of_notMem hx]
    exact ⟨hc, fun h ↦ (hx h).elim⟩

/-- A finite family of connected vertex sets in a common finite tree admits a transversal and a
pairwise disjoint subfamily of the same cardinality. -/
theorem exists_transversal_pairwiseDisjoint_of_induce_isTree
    (ht : (G.induce (d : Set V)).IsTree) (hsub : ∀ i ∈ s, A i ⊆ d)
    (hc : ∀ i ∈ s, (G.induce (A i : Set V)).Connected) :
    ∃ p ⊆ d, ∃ q ⊆ s, (∀ i ∈ s, ¬Disjoint p (A i)) ∧
      (q : Set ι).PairwiseDisjoint A ∧ p.card = q.card := by
  classical
  induction d using Finset.strongInduction generalizing s A with | H d ih
  obtain hs | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · subst s
    exact ⟨∅, empty_subset _, ∅, empty_subset _, by simp, by simp, rfl⟩
  by_cases hd : d.card ≤ 1
  · obtain ⟨x, hx⟩ := (hc i hi).nonempty
    have hxd := hsub i hi hx
    refine ⟨{x}, singleton_subset_iff.mpr hxd, {i}, singleton_subset_iff.mpr hi, ?_, ?_, by simp⟩
    · intro j hj
      obtain ⟨w, hw⟩ := (hc j hj).nonempty
      have hxw := Finset.card_le_one.mp hd x hxd w (hsub j hj hw)
      simpa using hxw ▸ hw
    · simpa only [coe_singleton] using Set.pairwiseDisjoint_singleton i A
  let _ : Nontrivial ↥d := Fintype.one_lt_card_iff_nontrivial.mp (by simpa using lt_of_not_ge hd)
  obtain ⟨x, hx⟩ := ht.exists_vert_degree_one_of_nontrivial
  obtain ⟨y, hxy, hy⟩ := degree_eq_one_iff_existsUnique_adj.mp hx
  have ht' : (G.induce (↑(d.erase x.val) : Set V)).IsTree :=
    (induceEraseIso G d x.prop).isTree_iff.mp
      ⟨ht.connected.induce_compl_singleton_of_degree_eq_one hx, ht.isAcyclic.induce _⟩
  by_cases hsingle : ∃ k ∈ s, A k = {x.val}
  · -- Take the singleton in the packing and the leaf in the transversal.
    obtain ⟨k, hk, hAk⟩ := hsingle
    let rest := s.filter fun j ↦ x.val ∉ A j
    have hsub' (j) (hj : j ∈ rest) : A j ⊆ d.erase x.val := fun v hv ↦
      mem_erase.mpr ⟨fun e ↦ (mem_filter.mp hj).2 (e ▸ hv), hsub j (mem_filter.mp hj).1 hv⟩
    obtain ⟨p, hp, q, hq, hit, pack, hcard⟩ := ih _ (erase_ssubset x.prop)
      (s := rest) (A := A) ht' hsub' (fun j hj ↦ hc j (mem_filter.mp hj).1)
    have hxp : x.val ∉ p := fun h ↦ (mem_erase.mp (hp h)).1 rfl
    have hkq : k ∉ q := fun h ↦ (mem_filter.mp (hq h)).2 (hAk ▸ mem_singleton_self _)
    refine ⟨insert x.val p, insert_subset x.prop (hp.trans (erase_subset _ _)),
      insert k q, insert_subset hk (hq.trans (filter_subset _ _)), ?_, ?_, ?_⟩
    · intro j hj
      by_cases hxj : x.val ∈ A j
      · exact not_disjoint_iff.mpr ⟨_, mem_insert_self _ _, hxj⟩
      · exact fun h ↦ hit j (mem_filter.mpr ⟨hj, hxj⟩) (h.mono_left (subset_insert _ _))
    · rw [coe_insert]
      apply pack.insert
      intro j hj _
      rw [hAk, disjoint_singleton_left]
      exact (mem_filter.mp (hq hj)).2
    · simp [card_insert_of_notMem hxp, card_insert_of_notMem hkq, hcard]
  · -- A shared leaf forces a shared neighbor, so disjointness lifts from the smaller tree.
    let B (i : ι) := (A i).erase x.val
    have keep (i) (hi : i ∈ s) := connected_erase_and_neighbor_mem (hc i hi)
      (fun he ↦ hsingle ⟨i, hi, he⟩) (fun z hz h ↦
        congrArg Subtype.val (hy (⟨z, hsub i hi hz⟩ : ↥d) h))
    obtain ⟨p, hp, q, hq, hit, pack, hcard⟩ := ih _ (erase_ssubset x.prop)
      (s := s) (A := B) ht' (fun i hi ↦ erase_subset_erase _ (hsub i hi))
      (fun i hi ↦ (keep i hi).1)
    refine ⟨p, hp.trans (erase_subset _ _), q, hq,
      fun i hi h ↦ hit i hi (h.mono_right (erase_subset _ _)), ?_, hcard⟩
    intro i hi j hj hij
    apply Finset.disjoint_left.mpr
    intro v hvi hvj
    have hdis := Finset.disjoint_left.mp (pack hi hj hij)
    obtain rfl | hv := eq_or_ne x.val v
    · have hyx : y.val ≠ x.val := fun h ↦ hxy.ne (Subtype.ext h.symm)
      exact hdis (mem_erase.mpr ⟨hyx, (keep i (hq hi)).2 hvi⟩)
        (mem_erase.mpr ⟨hyx, (keep j (hq hj)).2 hvj⟩)
    · exact hdis (mem_erase.mpr ⟨hv.symm, hvi⟩) (mem_erase.mpr ⟨hv.symm, hvj⟩)

/-- The Helly property for subtrees: a pairwise intersecting family of connected vertex sets
in a common finite tree has a vertex belonging to every member. -/
theorem exists_mem_all_of_induce_isTree_of_intersecting
    (ht : (G.induce (d : Set V)).IsTree) (hsub : ∀ i ∈ s, A i ⊆ d)
    (hc : ∀ i ∈ s, (G.induce (A i : Set V)).Connected)
    (h : ((fun i ↦ (A i : Set V)) '' (s : Set ι)).Intersecting) :
    ∃ x ∈ d, ∀ i ∈ s, x ∈ A i := by
  classical
  obtain hs | ⟨i, hi⟩ := s.eq_empty_or_nonempty
  · subst s
    simpa using ht.connected.nonempty
  obtain ⟨p, hp, q, hq, hit, pack, hcard⟩ :=
    exists_transversal_pairwiseDisjoint_of_induce_isTree ht hsub hc
  have hq₁ : q.card ≤ 1 := Finset.card_le_one.mpr fun i hi j hj ↦ by
    by_contra hne
    exact h ⟨i, hq hi, rfl⟩ ⟨j, hq hj, rfl⟩ (Finset.disjoint_coe.mpr (pack hi hj hne))
  obtain ⟨x, hx, _⟩ := not_disjoint_iff.mp (hit i hi)
  refine ⟨x, hp hx, fun j hj ↦ ?_⟩
  obtain ⟨y, hy, hyj⟩ := not_disjoint_iff.mp (hit j hj)
  exact Finset.card_le_one.mp (hcard.le.trans hq₁) x hx y hy ▸ hyj

end SimpleGraph
