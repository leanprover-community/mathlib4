/-
Copyright (c) 2026 Justin Lai. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justin Lai
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Acyclic
public import Mathlib.Combinatorics.SimpleGraph.CompleteMultipartite

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Star Graphs

## Main definitions

* `SimpleGraph.starGraph r` is the star graph on V centered at r. Every non-center vertex is
  adjacent to r.

## Main statements

* `SimpleGraph.isTree_starGraph` proves the star graph is a tree.

## Tags

star graph
-/

@[expose] public section

namespace SimpleGraph

variable {V W : Type*} {G : SimpleGraph V} (r : V)

/-- The star graph on `V` centered at `r`: every non-center vertex is adjacent to `r`. -/
def starGraph (r : V) : SimpleGraph V :=
  .fromRel fun v _ ↦ v = r

instance [DecidableEq V] (r : V) : DecidableRel (starGraph r).Adj :=
  inferInstanceAs (DecidableRel fun x y ↦ x ≠ y ∧ (x = r ∨ y = r))

@[simp, grind =]
lemma starGraph_adj {r x y : V} : (starGraph r).Adj x y ↔ x ≠ y ∧ (x = r ∨ y = r) := by
  simp [starGraph, fromRel]

@[simp]
lemma isUniversal_starGraph_self {r : V} : (starGraph r).IsUniversal r := by
  intro _ _
  simpa

theorem starGraph_le_iff {r : V} : starGraph r ≤ G ↔ G.IsUniversal r := by
  refine ⟨fun h u hne ↦ h <| by simpa, fun h a b hadj ↦ ?_⟩
  grind [IsUniversal, Adj.symm]

/-- On (starGraph r), r is adjacent to v iff v ≠ r. -/
lemma starGraph_adj_center_iff {r v : V} : (starGraph r).Adj r v ↔ r ≠ v := by simp

lemma starGraph_center_adj {r v : V} (h : r ≠ v) : (starGraph r).Adj r v :=
  starGraph_adj_center_iff.mpr h

lemma starGraph_center_adj' {r v : V} (h : r ≠ v) : (starGraph r).Adj v r :=
  (starGraph_center_adj h).symm

lemma connected_starGraph (r : V) : (starGraph r).Connected :=
  .of_isUniversal isUniversal_starGraph_self

lemma isAcyclic_starGraph (r : V) : (starGraph r).IsAcyclic := by
  refine isAcyclic_iff_forall_adj_isBridge.mpr fun v w hadj ↦ ?_
  rw [starGraph_adj] at hadj
  wlog! h : v = r
  · rw [Sym2.eq_swap]
    exact this r w v ⟨hadj.1.symm, hadj.2.symm⟩ (hadj.2.resolve_left h)
  · subst h
    apply not_reachable_of_neighborSet_right_eq_empty hadj.1
    ext x
    aesop

lemma isTree_starGraph (r : V) : (starGraph r).IsTree :=
  ⟨connected_starGraph r, isAcyclic_starGraph r⟩

/-- Bicoloring of a star graph -/
def Coloring.starGraphBool [DecidableEq V] : (starGraph r).Coloring Bool where
  toFun v := v = r
  map_rel' := by grind [top_adj]

theorem IsBipartite.starGraph : (starGraph r).IsBipartite := by
  classical
  simpa using Coloring.starGraphBool r |>.colorable

theorem IsBipartiteWith.starGraph : (starGraph r).IsBipartiteWith {r} {r}ᶜ := by
  grind [IsBipartiteWith]

theorem IsCompleteBetween.starGraph : (starGraph r).IsCompleteBetween {r} {r}ᶜ := by
  grind [IsCompleteBetween]

theorem IsCompleteMultipartite.starGraph : (starGraph r).IsCompleteMultipartite := by
  grind [IsCompleteMultipartite, isTrans_def]

/-- Every non-center vertex of a starGraph has degree one. -/
lemma degree_starGraph_of_ne_center [Fintype V] [DecidableEq V] {r v : V} (h : v ≠ r) :
    (starGraph r).degree v = 1 :=
  degree_eq_one_iff_existsUnique_adj.mpr ⟨r, by simp [h], by grind⟩

/-- The center vertex of a starGraph has degree (card V) - 1. -/
lemma degree_starGraph_center [Fintype V] [DecidableEq V] {r : V} :
    (starGraph r).degree r = Fintype.card V - 1 := by
  simp

theorem cliqueFree_starGraph_three (r : V) : starGraph r |>.CliqueFree 3 :=
  isAcyclic_starGraph r |>.cliqueFree_three

theorem eq_starGraph_of_isUniversal_of_cliqueFree_three {v : V} (hv : G.IsUniversal v)
    (h3 : G.CliqueFree 3) : G = starGraph v := by
  by_contra! hne
  have := hne.lt_of_le' <| starGraph_le_iff.mpr hv
  obtain ⟨⟨a, b⟩, he, he'⟩ := Set.exists_of_ssubset <| edgeSet_strict_mono this
  classical
  refine h3 {v, a, b} <| is3Clique_triple_iff.mpr ⟨hv ?_, hv ?_, he⟩ <;>
    intro rfl <;> simp [he.ne] at he'

theorem IsUniversal.isAcyclic_iff_cliqueFree_three {v : V} (hv : G.IsUniversal v) :
    G.IsAcyclic ↔ G.CliqueFree 3 where
  mp := IsAcyclic.cliqueFree_three
  mpr h3 := eq_starGraph_of_isUniversal_of_cliqueFree_three hv h3 ▸ isAcyclic_starGraph v

@[simp]
theorem maxDegree_starGraph [Fintype V] [DecidableEq V] (r : V) :
    (starGraph r).maxDegree = Fintype.card V - 1 :=
  have : Nonempty V := ⟨r⟩
  degree_le_maxDegree _ r |>.trans_eq' degree_starGraph_center |>.antisymm' <|
    Nat.le_sub_one_of_lt <| maxDegree_lt_card_verts _

/-- An equivalence of vertex types lifts to an isomorphism of star graphs. -/
@[simps toEquiv]
def starGraphIsoOfEquiv (f : V ≃ W) (v : V) : starGraph v ≃g starGraph (f v) where
  __ := f
  map_rel_iff' := by grind [f.injective]

@[simp]
theorem toEquiv_starGraphIsoOfEquiv (f : V ≃ W) (v : V) : starGraphIsoOfEquiv f v = f :=
  rfl

@[simp]
theorem coe_starGraphIsoOfEquiv (f : V ≃ W) (v : V) : ⇑(starGraphIsoOfEquiv f v) = f :=
  rfl

/-- An embedding between vertex types lifts to an embedding between star graphs. -/
@[simps toEmbedding]
def starGraphEmbeddingOfEmbedding (f : V ↪ W) (v : V) : starGraph v ↪g starGraph (f v) where
  __ := f
  map_rel_iff' := by simp

@[simp]
theorem coe_starGraphEmbeddingOfEmbedding (f : V ↪ W) (v : V) :
    ⇑(starGraphEmbeddingOfEmbedding f v) = f :=
  rfl

@[simp]
theorem toEmbedding_starGraphIsoOfEquiv (f : V ≃ W) (v : V) :
    (starGraphIsoOfEquiv f v).toEmbedding = starGraphEmbeddingOfEmbedding f.toEmbedding v :=
  rfl

@[simp]
theorem starGraph_isIndContained_starGraph {v : V} {w : W} :
    starGraph v ⊴ starGraph w ↔ Nonempty (V ↪ W) := by
  classical
  exact ⟨(⟨·.some.toEmbedding⟩), fun ⟨f⟩ ↦ ⟨f.trans <| Equiv.swap w (f v), by dsimp; grind⟩⟩

@[simp]
theorem starGraph_isContained_starGraph {v : V} {w : W} :
    starGraph v ⊑ starGraph w ↔ Nonempty (V ↪ W) :=
  ⟨(⟨·.some.toEmbedding⟩), (starGraph_isIndContained_starGraph.mpr · |>.isContained)⟩

@[simp]
theorem nonempty_starGraph_iso_starGraph {v : V} {w : W} :
    Nonempty (starGraph v ≃g starGraph w) ↔ Nonempty (V ≃ W) := by
  classical
  exact ⟨(⟨·.some⟩), fun ⟨f⟩ ↦ ⟨f.trans <| .swap w (f v), by grind [f.injective]⟩⟩

variable (G) in
/-- There's a copy of the star graph centered at every vertex. -/
@[simps toHom]
def starGraphCopyNeighborSet (v : V) : Copy (starGraph (none : Option (G.neighborSet v))) G where
  toHom.toFun
  | none => v
  | some u => u
  toHom.map_rel' := by grind [mem_neighborSet, adj_symm]
  injective' _ := by grind [RelHom.coeFn_mk, notMem_neighborSet_self]

variable (G) in
@[simp]
theorem coe_starGraphCopyNeighborSet (v : V) :
    ⇑(G.starGraphCopyNeighborSet v) = (·.map (↑) |>.getD v) := by
  ext u
  cases u <;> rfl

theorem starGraph_isContained_of_card_le_degree_add_one [Finite W] (r : W) {v : V}
    [Fintype (G.neighborSet v)] (h : Nat.card W ≤ G.degree v + 1) : starGraph r ⊑ G := by
  refine (G.starGraphCopyNeighborSet v).isContained.trans' (starGraph_isContained_starGraph.mpr ?_)
  have := Fintype.ofFinite W
  exact Function.Embedding.nonempty_of_card_le <| by simpa using h

theorem starGraph_isContained_iff_card_le_maxDegree_add_one [Nonempty V] [Fintype V] [Finite W]
    [DecidableRel G.Adj] {r : W} : starGraph r ⊑ G ↔ Nat.card W ≤ G.maxDegree + 1 := by
  have ⟨v, hv⟩ := G.exists_maximal_degree_vertex
  refine ⟨fun h ↦ ?_, (G.starGraph_isContained_of_card_le_degree_add_one r <| hv ▸ ·)⟩
  classical
  have := Fintype.ofFinite W
  grw [Nat.card_eq_fintype_card, ← h.maxDegree_mono, maxDegree_starGraph, ← le_tsub_add]

theorem starGraph_inl_unitMk : starGraph (.inl ()) = completeBipartiteGraph Unit V := by
  grind

theorem starGraph_inr_unitMk : starGraph (.inr ()) = completeBipartiteGraph V Unit := by
  grind

end SimpleGraph
