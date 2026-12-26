/-
Copyright (c) 2026 l8342085-eng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: l8342085-eng
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Matching
public import Mathlib.Combinatorics.SimpleGraph.VertexCover

import Mathlib.Order.Zorn
import Mathlib.SetTheory.Cardinal.Arithmetic

/-!
# Matchings of maximum cardinality

Every matching extends to a maximal matching by Zorn's lemma.
The vertices of a maximal matching form a vertex cover, so they bound the
cardinality of every matching. This gives a matching of maximum cardinality
even when the graph is infinite.
-/

@[expose] public section

namespace SimpleGraph.Subgraph

open Cardinal

variable {V : Type*} {G : SimpleGraph V} {M : G.Subgraph}

/-- A directed supremum of matchings is a matching. -/
theorem IsMatching.sSup_of_directedOn {s : Set G.Subgraph} (hs : ∀ H ∈ s, H.IsMatching)
    (hd : DirectedOn (· ≤ ·) s) : (sSup s).IsMatching := by
  intro v hv
  rw [verts_sSup] at hv
  obtain ⟨A, hA, hvA⟩ := Set.mem_iUnion₂.mp hv
  obtain ⟨w, hw, -⟩ := hs A hA hvA
  refine ⟨w, sSup_adj.mpr ⟨A, hA, hw⟩, fun u hu ↦ ?_⟩
  obtain ⟨B, hB, hvu⟩ := sSup_adj.mp hu
  obtain ⟨C, hC, hAC, hBC⟩ := hd A hA B hB
  exact (hs C hC).eq_of_adj_left (hBC.2 hvu) (hAC.2 hw)

theorem IsMatching.iSup_of_directedOn {ι : Sort*} {f : ι → G.Subgraph}
    (hf : ∀ i, (f i).IsMatching) (hd : DirectedOn (· ≤ ·) (Set.range f)) :
    (⨆ i, f i).IsMatching := by
  apply IsMatching.sSup_of_directedOn _ hd
  rintro - ⟨i, rfl⟩
  exact hf i

theorem IsMatching.biSup_of_directedOn {ι : Type*} {s : Set ι} {f : ι → G.Subgraph}
    (hf : ∀ i ∈ s, (f i).IsMatching) (hd : DirectedOn (· ≤ ·) (f '' s)) :
    (⨆ i ∈ s, f i).IsMatching := by
  rw [← sSup_image]
  apply IsMatching.sSup_of_directedOn _ hd
  rintro - ⟨i, hi, rfl⟩
  exact hf i hi

/-- Every matching extends to one that is maximal under inclusion. -/
theorem IsMatching.exists_le_maximal (h : M.IsMatching) :
    ∃ N : G.Subgraph, M ≤ N ∧ Maximal IsMatching N := by
  apply zorn_le_nonempty₀ {H : G.Subgraph | H.IsMatching} _ M h
  intro c hc hchain _ _
  exact ⟨sSup c, IsMatching.sSup_of_directedOn (fun _ hH ↦ hc hH) hchain.directedOn,
    fun _ hH ↦ le_sSup hH⟩

/-- An edge disjoint from all matched vertices would extend the matching. -/
theorem isVertexCover_of_maximal_isMatching (h : Maximal IsMatching M) :
    G.IsVertexCover M.verts := by
  intro v w hvw
  by_contra! hn
  have hd : Disjoint M.support (G.subgraphOfAdj hvw).support := by
    rwa [h.prop.support_eq_verts, support_subgraphOfAdj, Set.disjoint_insert_right,
      Set.disjoint_singleton_right]
  have hsup := h.prop.sup (IsMatching.subgraphOfAdj hvw) hd
  have hle := h.2 hsup le_sup_left
  exact hn.1 (hle.2 (sup_adj.mpr (.inr (subgraphOfAdj_adj_self hvw)))).fst_mem

/-- The edges of a matching can be covered by distinct vertices of any vertex cover. -/
theorem IsMatching.cardinalMk_edgeSet_le_of_isVertexCover (h : M.IsMatching)
    {s : Set V} (hs : G.IsVertexCover s) : #M.edgeSet ≤ #s := by
  let f : ↥(s ∩ M.verts) → M.edgeSet := fun v ↦ h.toEdge ⟨v.val, v.property.2⟩
  have hf : Function.Surjective f := by
    rintro ⟨⟨v, w⟩, he⟩
    have hvw : M.Adj v w := he
    rcases hs (M.adj_sub hvw) with hv | hw
    · exact ⟨⟨v, hv, hvw.fst_mem⟩, h.toEdge_eq_of_adj hvw⟩
    · exact ⟨⟨w, hw, hvw.snd_mem⟩,
        (h.toEdge_eq_toEdge_of_adj hvw).symm.trans (h.toEdge_eq_of_adj hvw)⟩
  exact (mk_le_of_surjective hf).trans (mk_le_mk_of_subset Set.inter_subset_left)

/-- An infinite matching that is maximal under inclusion has maximum cardinality. -/
theorem maximalFor_edgeSet_of_infinite_maximal_isMatching (h : Maximal IsMatching M)
    (hi : M.edgeSet.Infinite) : MaximalFor IsMatching (fun N ↦ #N.edgeSet) M := by
  refine ⟨h.prop, fun N hN _ ↦ ?_⟩
  have hb := hN.cardinalMk_edgeSet_le_of_isVertexCover (isVertexCover_of_maximal_isMatching h)
  have ha := aleph0_le_mk_set.mpr hi
  rwa [h.prop.cardinalMk_verts, mul_eq_right ha (ofNat_le_aleph0.trans ha) two_ne_zero] at hb

/-- Every graph admits a matching of maximum cardinality. -/
theorem exists_maximalFor_isMatching_cardinalMk_edgeSet (G : SimpleGraph V) :
    ∃ M : G.Subgraph, MaximalFor IsMatching (fun N ↦ #N.edgeSet) M := by
  have hb : (⊥ : G.Subgraph).IsMatching := by simp [IsMatching]
  obtain ⟨M, -, hm⟩ := hb.exists_le_maximal
  rcases M.edgeSet.finite_or_infinite with hf | hi
  · have : Finite M.verts := by
      rw [← mk_lt_aleph0_iff, hm.prop.cardinalMk_verts]
      exact mul_lt_aleph0 (by simp) hf.mk_lt_aleph0
    refine Set.Finite.exists_maximalFor' (fun N : G.Subgraph ↦ #N.edgeSet)
      {N | N.IsMatching} ?_ ⟨M, hm.prop⟩
    -- Each possible size occurs among subsets of the finite vertex cover.
    apply (Set.finite_range (fun s : Set M.verts ↦ #s)).subset
    rintro - ⟨N, hN, rfl⟩
    have hcov := isVertexCover_of_maximal_isMatching hm
    obtain ⟨e⟩ := (le_def _ _).mp (IsMatching.cardinalMk_edgeSet_le_of_isVertexCover hN hcov)
    exact ⟨Set.range e, mk_range_eq e e.injective⟩
  · exact ⟨M, maximalFor_edgeSet_of_infinite_maximal_isMatching hm hi⟩

end SimpleGraph.Subgraph
