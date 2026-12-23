/-
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta, Ivan Renison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta, Ivan Renison
-/

module

public import Mathlib.Combinatorics.SimpleGraph.Clique

/-!
# Graph independent sets

This file defines independent sets in simple graphs.
An independent set is a set of vertices that are pairwise not adjacent.

## Main declarations

* `SimpleGraph.IsIndepSet`: Predicate for a set of vertices to be a independent set.
* `SimpleGraph.IsNIndepSet`: Predicate for a set of vertices to be an `n`-independent set.
* `SimpleGraph.IndepSetFinset`: Finset of `n`-independent sets in a graph.
* `SimpleGraph.IndepSetFree`: Predicate for a graph to have no `n`-independent sets.

-/

@[expose] public section

open Finset

namespace SimpleGraph

variable {α β : Type*} (G H : SimpleGraph α)

/-! ### Independent sets -/

section IndepSet

variable {s t : Set α}

/-- An independent set in a graph is a set of vertices that are pairwise not adjacent. -/
@[wikidata Q1060343]
abbrev IsIndepSet (s : Set α) : Prop :=
  s.Pairwise (fun v w ↦ ¬G.Adj v w)

theorem isIndepSet_iff : G.IsIndepSet s ↔ s.Pairwise (fun v w ↦ ¬G.Adj v w) :=
  .rfl

/-- An independent set is a clique in the complement graph and vice versa. -/
@[simp] theorem isClique_compl : Gᶜ.IsClique s ↔ G.IsIndepSet s := by
  rw [isIndepSet_iff, isClique_iff]; repeat rw [Set.Pairwise]
  simp_all [compl_adj]

/-- An independent set in the complement graph is a clique and vice versa. -/
@[simp] theorem isIndepSet_compl : Gᶜ.IsIndepSet s ↔ G.IsClique s := by
  rw [isIndepSet_iff, isClique_iff]; repeat rw [Set.Pairwise]
  simp [compl_adj]

lemma not_isIndepSet_iff : ¬G.IsIndepSet s ↔ ∃ (v w : s), v ≠ w ∧ G.Adj v w := by
  aesop (add simp [Set.Pairwise])

variable {G} in
@[simp]
theorem induce_eq_bot : G.induce s = ⊥ ↔ G.IsIndepSet s := by
  rw [isIndepSet_iff]
  refine ⟨fun h u hu v hv hne ↦ ?_, fun h ↦ ?_⟩
  · simp [← induce_adj (u := ⟨u, hu⟩) (v := ⟨v, hv⟩), h]
  · ext ⟨v, hv⟩ ⟨w, hw⟩
    by_cases hne : v = w
    · simp [hne]
    simpa using h hv hw hne

theorem isIndepSet_iff_isAntichain_adj : G.IsIndepSet s ↔ IsAntichain G.Adj s :=
  .rfl

instance [DecidableEq α] [DecidableRel G.Adj] {s : Finset α} : Decidable (G.IsIndepSet s) :=
  decidable_of_iff' _ G.isIndepSet_iff

variable {G H} {a b : α}

lemma isIndepSet_empty : G.IsIndepSet ∅ :=
  Set.pairwise_empty _

lemma isIndepSet_singleton (a : α) : G.IsIndepSet {a} := Set.pairwise_singleton a _

lemma IsIndepSet.of_subsingleton (hs : s.Subsingleton) : G.IsIndepSet s := hs.pairwise _

lemma isIndepSet_pair : G.IsIndepSet {a, b} ↔ ¬G.Adj a b := by
  simp [← isClique_compl]
  grind

@[simp]
lemma isIndepSet_insert : G.IsIndepSet (insert a s) ↔ G.IsIndepSet s ∧ ∀ b ∈ s, ¬G.Adj a b := by
  simp [← isClique_compl]
  grind

lemma IsIndepSet.insert (hs : G.IsIndepSet s) (h : ∀ b ∈ s, ¬G.Adj a b) :
    G.IsIndepSet (insert a s) :=
  isIndepSet_insert.mpr ⟨hs, h⟩

@[gcongr]
theorem IsIndepSet.subset (h : t ⊆ s) : G.IsIndepSet s → G.IsIndepSet t := Set.Pairwise.mono h

variable (s) in
@[simp]
protected theorem IsIndepSet.bot : (⊥ : SimpleGraph α).IsIndepSet s :=
  induce_eq_bot.mp rfl

@[simp]
theorem isIndepSet_top_iff : (⊤ : SimpleGraph α).IsIndepSet s ↔ s.Subsingleton := by
  simp [← isClique_compl]

alias ⟨IsIndepSet.subsingleton, _⟩ := isIndepSet_top_iff

@[simp]
theorem isIndepSet_univ : G.IsIndepSet .univ ↔ G = ⊥ := by
  simp [← isClique_compl]

protected theorem IsIndepSet.map (h : G.IsIndepSet s) {f : α ↪ β} :
    (G.map f).IsIndepSet (f '' s) := by
  rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
  grind [h ha hb]

theorem IsIndepSet.inter_left (hs : G.IsIndepSet s) (t : Set α) : G.IsIndepSet <| s ∩ t :=
  Set.Pairwise.inter_left hs t

theorem IsIndepSet.inter_right (hs : G.IsIndepSet s) (t : Set α) : G.IsIndepSet <| t ∩ s :=
  Set.Pairwise.inter_right hs t

theorem isIndepSet_sUnion {S : Set (Set α)} (hd : DirectedOn (· ⊆ ·) S) :
    G.IsIndepSet (⋃₀ S) ↔ ∀ s ∈ S, G.IsIndepSet s :=
  Set.pairwise_sUnion hd

theorem isIndepSet_iUnion {ι : Type*} {s : ι → Set α} (hd : Directed (· ⊆ ·) s) :
    G.IsIndepSet (⋃ i, s i) ↔ ∀ i, G.IsIndepSet (s i) :=
  Set.pairwise_iUnion hd

@[simp]
theorem isIndepSetinduce_iff {f : α ↪ β} : (G.map f).IsIndepSet (f '' s) ↔ G.IsIndepSet s := by
  simp [Set.Pairwise]
  grind

theorem IsIndepSet.of_sup_edge {v w : α} (hc : (G ⊔ edge v w).IsIndepSet s) : G.IsIndepSet s := by
  simp [isIndepSet_iff, Set.Pairwise] at hc ⊢
  grind


protected theorem IsIndepSet.preimage {G' : SimpleGraph β} {F : Type*} [FunLike F α β]
    [HomClass F G G'] {t : Set β} (f : F) (h : G'.IsIndepSet t) :
    G.IsIndepSet (f ⁻¹' t) := by
  intro u hu v hv _ hadj
  have hadj' := map_rel f hadj
  exact h hu hv hadj'.ne hadj'

theorem Embedding.isIndepSet_image {G' : SimpleGraph β} {f : G ↪g G'} :
    G'.IsIndepSet (f '' s) ↔ G.IsIndepSet s := by
  simp only [← isClique_compl]
  let f' : Gᶜ ↪g G'ᶜ := Embedding.complEquiv f
  exact f'.isClique_image

theorem Iso.isIndepSet_image {G' : SimpleGraph β} {f : G ≃g G'} :
    G'.IsIndepSet (f '' s) ↔ G.IsIndepSet s :=
  f.toEmbedding.isIndepSet_image

/-- If `s` is an independent set, its complement meets every edge of `G`. -/
lemma IsIndepSet.nonempty_mem_compl_mem_edge {s : Set α} (indA : G.IsIndepSet s) {e}
    (he : e ∈ G.edgeSet) : { b ∈ sᶜ | b ∈ e }.Nonempty := by
  obtain ⟨v, w⟩ := e
  by_contra! c
  refine indA ?_ ?_ he.ne he
  · exact Set.not_notMem.mp <| not_and'.mp (c ▸ Set.notMem_empty v) <| Sym2.mem_mk_left ..
  · exact Set.not_notMem.mp <| not_and'.mp (c ▸ Set.notMem_empty w) <| Sym2.mem_mk_right ..

/-- The neighbors of a vertex `v` form an independent set in a triangle free graph `G`. -/
theorem isIndepSet_neighborSet_of_triangleFree (h : G.CliqueFree 3) (v : α) :
    G.IsIndepSet (G.neighborSet v) := by
  classical
  by_contra nind
  rw [IsIndepSet, Set.Pairwise] at nind
  push Not at nind
  simp_rw [mem_neighborSet] at nind
  obtain ⟨j, avj, k, avk, _, ajk⟩ := nind
  exact h {v, j, k} (is3Clique_triple_iff.mpr (by simp [avj, avk, ajk]))

variable (G) in
set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- The embedding of an independent set of an induced subgraph of the subgraph `G` is an independent
set in `G` and vice versa. -/
theorem isIndepSet_induce {F : Set α} {s : Set F} :
    ((⊤ : Subgraph G).induce F).coe.IsIndepSet s ↔ G.IsIndepSet (Subtype.val '' s) := by
  simp [Set.Pairwise]

end IndepSet

/-! ### N-Independent sets -/

section NIndepSet

variable {n : ℕ} {s : Finset α}

/-- An `n`-independent set in a graph is a set of `n` vertices which are pairwise nonadjacent. -/
@[mk_iff]
structure IsNIndepSet (n : ℕ) (s : Finset α) : Prop where
  isIndepSet : G.IsIndepSet s
  card_eq : s.card = n

/-- An `n`-independent set is an `n`-clique in the complement graph and vice versa. -/
@[simp] theorem isNClique_compl : Gᶜ.IsNClique n s ↔ G.IsNIndepSet n s := by
  rw [isNIndepSet_iff]
  simp [isNClique_iff]

/-- An `n`-independent set in the complement graph is an `n`-clique and vice versa. -/
@[simp] theorem isNIndepSet_compl : Gᶜ.IsNIndepSet n s ↔ G.IsNClique n s := by
  rw [isNClique_iff]
  simp [isNIndepSet_iff]

instance [DecidableEq α] [DecidableRel G.Adj] {n : ℕ} {s : Finset α} :
    Decidable (G.IsNIndepSet n s) :=
  decidable_of_iff' _ (G.isNIndepSet_iff n s)

set_option backward.isDefEq.respectTransparency false in
/-- The embedding of an `n`-independent set of an induced subgraph of the subgraph `G` is an
`n`-independent set in `G` and vice versa. -/
theorem isNIndepSet_induce {F : Set α} {s : Finset { x // x ∈ F }} {n : ℕ} :
    ((⊤ : Subgraph G).induce F).coe.IsNIndepSet n ↑s ↔
    G.IsNIndepSet n (Finset.map ⟨Subtype.val, Subtype.val_injective⟩ s) := by
  simp [isNIndepSet_iff, (isIndepSet_induce)]

end NIndepSet

/-! ### Graphs without independent sets -/

section IndepSetFree

variable {n : ℕ}

/-- `G.IndepSetFree n` means that `G` has no `n`-independent sets. -/
def IndepSetFree (n : ℕ) : Prop :=
  ∀ t, ¬G.IsNIndepSet n t

/-- A graph is `n`-independent set free iff its complement is `n`-clique free. -/
@[simp] theorem cliqueFree_compl : Gᶜ.CliqueFree n ↔ G.IndepSetFree n := by
  simp [IndepSetFree, CliqueFree]

/-- A graph's complement is `n`-independent set free iff it is `n`-clique free. -/
@[simp] theorem indepSetFree_compl : Gᶜ.IndepSetFree n ↔ G.CliqueFree n := by
  simp [IndepSetFree, CliqueFree]

/-- `G.IndepSetFreeOn s n` means that `G` has no `n`-independent sets contained in `s`. -/
def IndepSetFreeOn (G : SimpleGraph α) (s : Set α) (n : ℕ) : Prop :=
  ∀ ⦃t⦄, ↑t ⊆ s → ¬G.IsNIndepSet n t

end IndepSetFree

/-! ### Set of independent sets -/

section IndepSetSet

variable {n : ℕ} {s : Finset α}

/-- The `n`-independent sets in a graph as a set. -/
def indepSetSet (n : ℕ) : Set (Finset α) :=
  { s | G.IsNIndepSet n s }

variable {G}

@[simp]
theorem mem_indepSetSet_iff : s ∈ G.indepSetSet n ↔ G.IsNIndepSet n s :=
  Iff.rfl

end IndepSetSet

/-! ### Independence Number -/

section IndepNumber

variable {α : Type*} {G : SimpleGraph α}

/-- The maximal number of vertices of an independent set in a graph `G`. -/
noncomputable def indepNum (G : SimpleGraph α) : ℕ := sSup {n | ∃ s, G.IsNIndepSet n s}

@[simp] lemma cliqueNum_compl : Gᶜ.cliqueNum = G.indepNum := by
  simp [indepNum, cliqueNum]

@[simp] lemma indepNum_compl : Gᶜ.indepNum = G.cliqueNum := by
  simp [indepNum, cliqueNum]

theorem IsIndepSet.card_le_indepNum
    [Finite α] {t : Finset α} (tc : G.IsIndepSet t) : #t ≤ G.indepNum := by
  rw [← isClique_compl] at tc
  simp_rw [indepNum, ← isNClique_compl]
  exact tc.card_le_cliqueNum

lemma exists_isNIndepSet_indepNum : ∃ s, G.IsNIndepSet G.indepNum s := by
  simp_rw [indepNum, ← isNClique_compl]
  exact exists_isNClique_cliqueNum

/-- An independent set in a graph `G` such that there is no independent set with more vertices. -/
-- TODO: replace with `MaximalFor (G.IsIndepSet ∘ (↑)) card s`
@[mk_iff]
structure IsMaximumIndepSet [Finite α] (G : SimpleGraph α) (s : Finset α) : Prop where
  isIndepSet : G.IsIndepSet s
  maximum : ∀ t : Finset α, G.IsIndepSet t → #t ≤ #s

@[simp] lemma isMaximumClique_compl [Finite α] (s : Finset α) :
    Gᶜ.IsMaximumClique s ↔ G.IsMaximumIndepSet s := by
  simp [isMaximumIndepSet_iff, isMaximumClique_iff]

@[simp] lemma isMaximumIndepSet_compl [Finite α] (s : Finset α) :
    Gᶜ.IsMaximumIndepSet s ↔ G.IsMaximumClique s := by
  simp [isMaximumIndepSet_iff, isMaximumClique_iff]

/-- An independent set in a graph `G` that cannot be extended by adding more vertices. -/
theorem isMaximalIndepSet_iff {s : Set α} :
    Maximal G.IsIndepSet s ↔ G.IsIndepSet s ∧ ∀ t : Set α, G.IsIndepSet t → s ⊆ t → t ⊆ s :=
  Iff.rfl

@[simp] lemma isMaximalClique_compl (s : Finset α) :
    Maximal Gᶜ.IsClique s ↔ Maximal G.IsIndepSet s := by
  simp [isMaximalIndepSet_iff, isMaximalClique_iff]

@[simp] lemma isMaximalIndepSet_compl (s : Finset α) :
    Maximal Gᶜ.IsIndepSet s ↔ Maximal G.IsClique s := by
  simp [isMaximalIndepSet_iff, isMaximalClique_iff]

lemma IsMaximumIndepSet.isMaximalIndepSet
    [Finite α] (s : Finset α) (M : G.IsMaximumIndepSet s) : Maximal G.IsIndepSet s := by
  rw [← isMaximalClique_compl]
  rw [← isMaximumClique_compl] at M
  exact IsMaximumClique.isMaximalClique s M

theorem maximumIndepSet_card_eq_indepNum
    [Finite α] (t : Finset α) (tmc : G.IsMaximumIndepSet t) : #t = G.indepNum := by
  rw [← isMaximumClique_compl] at tmc
  simp_rw [indepNum, ← isNClique_compl]
  exact Gᶜ.maximumClique_card_eq_cliqueNum t tmc

lemma maximumIndepSet_exists [Finite α] : ∃ (s : Finset α), G.IsMaximumIndepSet s := by
  simp [← isMaximumClique_compl, maximumClique_exists]

end IndepNumber

/-! ### Finset of independent sets -/

section IndepSetFinset

variable [Fintype α] [DecidableEq α] [DecidableRel G.Adj] {n : ℕ} {s : Finset α}

/-- The `n`-independent sets in a graph as a finset. -/
def indepSetFinset (n : ℕ) : Finset (Finset α) := {s | G.IsNIndepSet n s}

variable {G} in
@[simp]
theorem mem_indepSetFinset_iff : s ∈ G.indepSetFinset n ↔ G.IsNIndepSet n s :=
  mem_filter.trans <| and_iff_right <| mem_univ _

end IndepSetFinset

end SimpleGraph
