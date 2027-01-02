/-
Copyright (c) 2021 Hunter Monroe. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hunter Monroe, Kyle Miller
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Dart

import Mathlib.Data.FunLike.Fintype

/-!
# Maps between graphs

This file defines two functions and three structures relating graphs.
The structures directly correspond to the classification of functions as
injective, surjective and bijective, and have corresponding notation.

## Main definitions

* `SimpleGraph.map`: the graph obtained by pushing the adjacency relation through
  an injective function between vertex types.
* `SimpleGraph.comap`: the graph obtained by pulling the adjacency relation behind
  an arbitrary function between vertex types.
* `SimpleGraph.induce`: the subgraph induced by the given vertex set, a wrapper around `comap`.
* `SimpleGraph.spanningCoe`: the supergraph without any additional edges, a wrapper around `map`.
* `SimpleGraph.Hom`, `G →g H`: a graph homomorphism from `G` to `H`.
* `SimpleGraph.Embedding`, `G ↪g H`: a graph embedding of `G` in `H`.
* `SimpleGraph.Iso`, `G ≃g H`: a graph isomorphism between `G` and `H`.

Note that a graph embedding is a stronger notion than an injective graph homomorphism,
since its image is an induced subgraph.

## Implementation notes

Morphisms of graphs are abbreviations for `RelHom`, `RelEmbedding` and `RelIso`.
To make use of pre-existing simp lemmas, definitions involving morphisms are
abbreviations as well.

## TODO

* Add `SimpleGraph.EmbeddingClass` analogous to `SimpleGraph.HomClass`.

-/

@[expose] public section

open Function

namespace SimpleGraph

variable {V W X Y : Type*} (G : SimpleGraph V) (G' : SimpleGraph W) {u v : V}

/-! ## Map and comap -/

/-- Given a function, there is a covariant induced map on graphs by pushing forward
the adjacency relation.

This is injective when the function is (see `SimpleGraph.map_injective`). -/
protected def map (f : V → W) (G : SimpleGraph V) : SimpleGraph W where
  Adj := Ne ⊓ Relation.Map G.Adj f f
  symm.symm a b := by aesop (add norm unfold Relation.Map) (add forward safe Adj.symm)

instance instDecidableMapAdj [DecidableEq W] {f : V → W} {a b}
    [Decidable (Relation.Map G.Adj f f a b)] : Decidable ((G.map f).Adj a b) :=
  inferInstanceAs <| Decidable (_ ∧ _)

@[grind =]
theorem map_adj' (f : V → W) (G : SimpleGraph V) (u v : W) :
    (G.map f).Adj u v ↔ u ≠ v ∧ ∃ u' v' : V, G.Adj u' v' ∧ f u' = u ∧ f v' = v :=
  Iff.rfl

@[simp]
theorem map_adj (f : V ↪ W) (G : SimpleGraph V) (u v : W) :
    (G.map f).Adj u v ↔ ∃ u' v' : V, G.Adj u' v' ∧ f u' = u ∧ f v' = v := by
  grind

theorem edgeSet_map (f : V ↪ W) (G : SimpleGraph V) :
    (G.map f).edgeSet = f.sym2Map '' G.edgeSet := by
  ext v
  induction v
  rw [mem_edgeSet, map_adj, Set.mem_image]
  constructor
  · intro ⟨a, b, hadj, ha, hb⟩
    use s(a, b), hadj
    rw [Embedding.sym2Map_apply, Sym2.map_mk, ha, hb]
  · intro ⟨e, hadj, he⟩
    induction e
    rw [Embedding.sym2Map_apply, Sym2.map_mk, Sym2.eq_iff] at he
    exact he.elim (fun ⟨h, h'⟩ ↦ ⟨_, _, hadj, h, h'⟩) (fun ⟨h', h⟩ ↦ ⟨_, _, hadj.symm, h, h'⟩)

@[simp]
theorem neighborSet_map (f : V ↪ W) (v : V) :
    (G.map f).neighborSet (f v) = f '' G.neighborSet v := by
  refine Set.ext fun u ↦ ⟨?_, ?_⟩
  · exact fun ⟨hne, v', u', hadj, hv, hu⟩ ↦ ⟨u', f.injective hv ▸ hadj, hu⟩
  · exact fun ⟨u', hadj, hu⟩ ↦ ⟨hu ▸ f.injective.ne hadj.ne, v, u', hadj, rfl, hu⟩

lemma map_adj_apply {G : SimpleGraph V} {f : V ↪ W} {a b : V} :
    (G.map f).Adj (f a) (f b) ↔ G.Adj a b := by simp

variable {G} in
theorem map_adj_apply' {f : V → W} (hadj : G.Adj u v) (hne : f u ≠ f v) :
    (G.map f).Adj (f u) (f v) :=
  ⟨hne, u, v, hadj, rfl, rfl⟩

@[gcongr]
theorem map_monotone (f : V → W) : Monotone (SimpleGraph.map f) := by
  rintro G G' h z1 z2 ⟨huv, u, v, ha, rfl, rfl⟩
  exact ⟨huv, _, _, h ha, rfl, rfl⟩

@[simp] lemma map_id : G.map id = G := by
  grind

@[simp] lemma map_map (f : V → W) (g : W → X) : (G.map f).map g = G.map (g ∘ f) := by
  grind

theorem support_map (f : V ↪ W) (G : SimpleGraph V) :
    (G.map f).support = f '' G.support := by
  ext; simp [mem_support]

theorem support_map_subset (f : V → W) (G : SimpleGraph V) :
    (G.map f).support ⊆ f '' G.support :=
  fun _ ⟨_, _, u, v, hadj, hu, _⟩ ↦ ⟨u, ⟨v, hadj⟩, hu⟩

@[simp]
theorem map_top {f : V → W} (hf : f.Surjective) : SimpleGraph.map f ⊤ = ⊤ := by
  ext u v
  exact ⟨And.left, fun h ↦ ⟨h, Relation.le_map_of_onFun_le hf (fun _ _ ↦ ne_of_apply_ne f) u v h⟩⟩

@[simp]
theorem map_bot (f : V → W) : SimpleGraph.map f ⊥ = ⊥ := by
  ext
  simp [map_adj']

/--
Given a function, there is a contravariant induced map on graphs by pulling back the
adjacency relation.
This is one of the ways of creating induced graphs. See `SimpleGraph.induce` for a wrapper.

This is surjective when `f` is injective (see `SimpleGraph.comap_surjective`).
-/
protected def comap (f : V → W) (G : SimpleGraph W) : SimpleGraph V where
  Adj u v := G.Adj (f u) (f v)
  symm.symm _ _ h := h.symm

@[simp] lemma comap_adj {G : SimpleGraph W} {f : V → W} :
    (G.comap f).Adj u v ↔ G.Adj (f u) (f v) := Iff.rfl

@[simp] lemma comap_id {G : SimpleGraph V} : G.comap id = G := SimpleGraph.ext rfl

@[simp] lemma comap_comap {G : SimpleGraph X} (f : V → W) (g : W → X) :
    (G.comap g).comap f = G.comap (g ∘ f) := rfl

theorem support_comap_subset (f : V → W) (G : SimpleGraph W) :
    (G.comap f).support ⊆ f ⁻¹' G.support :=
  fun _ ⟨v, h⟩ ↦ ⟨f v, h⟩

instance instDecidableComapAdj (f : V → W) (G : SimpleGraph W) [DecidableRel G.Adj] :
    DecidableRel (G.comap f).Adj := fun _ _ ↦ ‹DecidableRel G.Adj› _ _

lemma comap_symm (G : SimpleGraph V) (e : V ≃ W) :
    G.comap e.symm.toEmbedding = G.map e.toEmbedding := by
  ext; simp only [← Equiv.eq_symm_apply, comap_adj, map_adj, Equiv.toEmbedding_apply,
    exists_eq_right_right, exists_eq_right]

lemma map_symm (G : SimpleGraph W) (e : V ≃ W) :
    G.map e.symm.toEmbedding = G.comap e.toEmbedding := by rw [← comap_symm, e.symm_symm]

@[gcongr]
theorem comap_monotone (f : V ↪ W) : Monotone (SimpleGraph.comap f) :=
  fun _ _ h _ _ ha ↦ h ha

@[simp]
theorem edgeSet_comap (f : W → V) : (G.comap f).edgeSet = Sym2.map f ⁻¹' G.edgeSet := by
  simp [Set.ext_iff, Sym2.forall]

@[simp] lemma comap_bot (f : V → W) : (emptyGraph W).comap f = emptyGraph V := rfl

@[simp]
lemma comap_top {f : V → W} (hf : f.Injective) : (completeGraph W).comap f = completeGraph V := by
  ext; simp [hf.eq_iff]

@[simp]
theorem comap_map_eq (f : V ↪ W) (G : SimpleGraph V) : (G.map f).comap f = G := by
  ext
  simp

theorem leftInverse_comap_map (f : V ↪ W) :
    Function.LeftInverse (SimpleGraph.comap f) (SimpleGraph.map f) :=
  comap_map_eq f

theorem map_injective (f : V ↪ W) : Function.Injective (SimpleGraph.map f) :=
  (leftInverse_comap_map f).injective

theorem comap_surjective (f : V ↪ W) : Function.Surjective (SimpleGraph.comap f) :=
  (leftInverse_comap_map f).surjective

variable {G G'} in
theorem map_le_of_le_comap {f : V → W} (h : G ≤ G'.comap f) : G.map f ≤ G' := by
  rintro - - ⟨-, u, v, ha, rfl, rfl⟩
  exact h ha

variable {G G'} in
theorem map_le_iff_le_comap {f : V ↪ W} : G.map f ≤ G' ↔ G ≤ G'.comap f :=
  ⟨fun h _ _ ha => h ⟨f.injective.ne ha.ne, _, _, ha, rfl, rfl⟩, map_le_of_le_comap⟩

theorem comap_le_of_le_map (f : V ↪ W) {G : SimpleGraph V} {G' : SimpleGraph W} (h : G' ≤ G.map f) :
    G'.comap f ≤ G := by
  intro u v hadj
  simpa using h hadj

theorem le_map_of_comap_le {f : V → W} (hf : f.Surjective) {G : SimpleGraph V} {G' : SimpleGraph W}
    (h : G'.comap f ≤ G) : G' ≤ G.map f := by
  intro u v hadj
  obtain ⟨u, rfl⟩ := hf u
  obtain ⟨v, rfl⟩ := hf v
  exact ⟨hadj.ne, u, v, h hadj, rfl, rfl⟩

theorem le_map_iff_comap_le {f : V → W} (hf : f.Bijective) {G : SimpleGraph V}
    {G' : SimpleGraph W} : G'.comap f ≤ G ↔ G' ≤ G.map f :=
  ⟨le_map_of_comap_le hf.surjective, comap_le_of_le_map ⟨f, hf.injective⟩⟩

theorem map_comap_le (f : V → W) (G : SimpleGraph W) : (G.comap f).map f ≤ G :=
  map_le_of_le_comap le_rfl

theorem map_comap_eq_inf (f : W → V) : (G.comap f).map f = G ⊓ SimpleGraph.map f ⊤ := by
  ext u v
  grind [comap_adj, inf_adj, top_adj]

theorem map_comap_eq {f : V → W} (hf : f.Surjective) (G : SimpleGraph W) :
    (G.comap f).map f = G := by
  simp [map_comap_eq_inf, hf]

theorem leftInverse_map_comap {f : V → W} (hf : f.Surjective) :
    (SimpleGraph.map f).LeftInverse (SimpleGraph.comap f) :=
  map_comap_eq hf

theorem comap_injective {f : V → W} (hf : f.Surjective) : (SimpleGraph.comap f).Injective :=
  leftInverse_map_comap hf |>.injective

theorem map_surjective {f : V → W} (hf : f.Surjective) : (SimpleGraph.map f).Surjective :=
  leftInverse_map_comap hf |>.surjective

theorem comap_bijective {f : V → W} (hf : f.Bijective) : (SimpleGraph.comap f).Bijective :=
  ⟨comap_injective hf.surjective, comap_surjective ⟨f, hf.injective⟩⟩

theorem map_bijective {f : V → W} (hf : f.Bijective) : (SimpleGraph.map f).Bijective :=
  ⟨map_injective ⟨f, hf.injective⟩, map_surjective hf.surjective⟩

lemma le_comap_of_subsingleton (f : V → W) [Subsingleton V] : G ≤ G'.comap f := by
  intro v w; simp [Subsingleton.elim v w]

lemma map_le_of_subsingleton (f : V ↪ W) [Subsingleton V] : G.map f ≤ G' := by
  rw [map_le_iff_le_comap]; apply le_comap_of_subsingleton

instance [Fintype V] : Fintype (SimpleGraph V) :=
  Fintype.truncFinBijection V |>.recOnSubsingleton
    fun ⟨_, hf⟩ ↦ fintypeOfDecidableEq.ofBijective _ <| map_bijective hf

/-- Given a family of vertex types indexed by `ι`, pulling back from `⊤ : SimpleGraph ι`
yields the complete multipartite graph on the family.
Two vertices are adjacent if and only if their indices are not equal. -/
abbrev completeMultipartiteGraph {ι : Type*} (V : ι → Type*) : SimpleGraph (Σ i, V i) :=
  .comap Sigma.fst ⊤

/--
Equivalent types have equivalent simple graphs.

See `equivOfBijective` to lift a bijection instead of an `Equiv`.
-/
@[simps apply]
protected def _root_.Equiv.simpleGraph (e : V ≃ W) : SimpleGraph V ≃ SimpleGraph W where
  toFun := .comap e.symm
  invFun := .comap e
  left_inv _ := by simp
  right_inv _ := by simp

@[simp] lemma _root_.Equiv.simpleGraph_refl : (Equiv.refl V).simpleGraph = Equiv.refl _ := by
  ext; rfl

@[simp] lemma _root_.Equiv.simpleGraph_trans (e₁ : V ≃ W) (e₂ : W ≃ X) :
    (e₁.trans e₂).simpleGraph = e₁.simpleGraph.trans e₂.simpleGraph := rfl

@[simp]
lemma _root_.Equiv.symm_simpleGraph (e : V ≃ W) : e.simpleGraph.symm = e.symm.simpleGraph := rfl

/--
A bijective function between vertex types induces an equivalence between simple graphs on them.

See `Equiv.simpleGraph` to lift an `Equiv` instead of a bijective function.
-/
def equivOfBijective (f : V → W) (hf : f.Bijective) : SimpleGraph V ≃ SimpleGraph W where
  toFun := .map f
  invFun := .comap f
  left_inv := leftInverse_comap_map ⟨f, hf.injective⟩
  right_inv := leftInverse_map_comap hf.surjective

@[simp]
theorem coe_equivOfBijective {f : V → W} (hf : f.Bijective) :
    equivOfBijective f hf = SimpleGraph.map f :=
  rfl

@[simp]
theorem coe_symm_equivOfBijective {f : V → W} (hf : f.Bijective) :
    (equivOfBijective f hf).symm = SimpleGraph.comap f :=
  rfl

@[simp]
theorem equivOfBijective_id :
    equivOfBijective id Function.bijective_id = .refl (SimpleGraph V) := by
  ext
  simp

@[simp]
theorem equivOfBijective_trans {U V W : Type*} {g : U → V} {f : V → W} (hg : g.Bijective)
    (hf : f.Bijective) :
    equivOfBijective _ (hf.comp hg) = (equivOfBijective g hg).trans (equivOfBijective f hf) := by
  ext
  simp

/-! ## Induced graphs -/

/- Given a set `s` of vertices, we can restrict a graph to those vertices by restricting its
adjacency relation. This gives a map between `SimpleGraph V` and `SimpleGraph s`.

There is also a notion of induced subgraphs (see `SimpleGraph.Subgraph.induce`). -/
/-- Restrict a graph to the vertices in the set `s`, deleting all edges incident to vertices
outside the set. This is a wrapper around `SimpleGraph.comap`. -/
abbrev induce (s : Set V) (G : SimpleGraph V) : SimpleGraph s :=
  G.comap (Function.Embedding.subtype _)

variable {G} in
lemma induce_adj {s : Set V} {u v : s} : (G.induce s).Adj u v ↔ G.Adj u v := .rfl

@[simp] lemma induce_top (s : Set V) : (completeGraph V).induce s = completeGraph s :=
  comap_top Subtype.val_injective

lemma induce_bot (s : Set V) : (⊥ : SimpleGraph V).induce s = ⊥ := by
  dsimp

lemma support_induce_subset_coe_preimage (s : Set V) : (G.induce s).support ⊆ (↑) ⁻¹' s :=
  fun v _ ↦ v.prop

lemma support_induce_subset_coe_preimage_support (s : Set V) :
    (G.induce s).support ⊆ (↑) ⁻¹' G.support :=
  fun _ ⟨v, hadj⟩ ↦ ⟨v, hadj⟩

theorem edgeSet_induce (s : Set V) : (G.induce s).edgeSet = Sym2.map (↑) ⁻¹' G.edgeSet :=
  G.edgeSet_comap _

@[simp] lemma induce_singleton_eq_top (v : V) : G.induce {v} = ⊤ := by
  rw [eq_top_iff]; apply le_comap_of_subsingleton

/-- Given a graph on a set of vertices, we can make it be a `SimpleGraph V` by
adding in the remaining vertices without adding in any additional edges.
This is a wrapper around `SimpleGraph.map`. -/
abbrev spanningCoe {s : Set V} (G : SimpleGraph s) : SimpleGraph V :=
  G.map (Function.Embedding.subtype _)

@[simp]
theorem support_spanningCoe {s : Set V} (G : SimpleGraph s) :
    G.spanningCoe.support = (↑) '' G.support :=
  G.support_map _

theorem induce_spanningCoe {s : Set V} {G : SimpleGraph s} : G.spanningCoe.induce s = G :=
  comap_map_eq _ _

theorem spanningCoe_induce_le (s : Set V) : (G.induce s).spanningCoe ≤ G :=
  map_comap_le _ _

variable {G} in
@[simp]
theorem le_spanningCoe_top_coe {s : Set V} :
    G ≤ (⊤ : SimpleGraph s).spanningCoe ↔ G.support ⊆ s := by
  refine ⟨fun h v hv ↦ ?_, fun h u v hadj ↦ ?_⟩
  · obtain ⟨-, hne, u, v, hadj, rfl, rfl⟩ := support_mono h hv
    exact u.prop
  · simp [hadj.ne, h hadj.mem_support_left, h hadj.mem_support_right]

variable {G} in
@[simp]
theorem spanningCoe_induce_eq_self {s : Set V} : (G.induce s).spanningCoe = G ↔ G.support ⊆ s := by
  refine ⟨fun h v hv ↦ ?_, fun h ↦ le_antisymm (G.spanningCoe_induce_le s) fun u v hadj ↦ ?_⟩
  · obtain ⟨-, hne, u, v, hadj, rfl, rfl⟩ := support_mono h.ge hv
    exact u.prop
  · exact ⟨hadj.ne, ⟨u, h hadj.left_mem_support⟩, ⟨v, h hadj.right_mem_support⟩, hadj, rfl, rfl⟩

@[simp]
theorem spanningCoe_induce_support : (G.induce G.support).spanningCoe = G :=
  spanningCoe_induce_eq_self.mpr .rfl

@[simp]
theorem spanningCoe_induce_univ : (G.induce .univ).spanningCoe = G :=
  spanningCoe_induce_eq_self.mpr G.support.subset_univ

theorem spanningCoe_induce_eq_inf (s : Set V) :
    (G.induce s).spanningCoe = G ⊓ (⊤ : SimpleGraph s).spanningCoe :=
  G.map_comap_eq_inf _

theorem spanningCoe_bot (s : Set V) : (⊥ : SimpleGraph s).spanningCoe = ⊥ :=
  map_bot _

open Set.Notation in
theorem IsCompleteBetween.induce {s t : Set V} (h : G.IsCompleteBetween s t) (u : Set V) :
    (G.induce u).IsCompleteBetween (u ↓∩ s) (u ↓∩ t) := by
  intro _ hs _ ht
  rw [comap_adj, Embedding.coe_subtype]
  exact h hs ht

/-! ## Homomorphisms, embeddings and isomorphisms -/

/-- A graph homomorphism is a map on vertex sets that respects adjacency relations.

The notation `G →g G'` represents the type of graph homomorphisms. -/
abbrev Hom :=
  RelHom G.Adj G'.Adj

/-- A graph embedding is an embedding `f` such that for vertices `v w : V`,
`G'.Adj (f v) (f w) ↔ G.Adj v w`. Its image is an induced subgraph of G'.

The notation `G ↪g G'` represents the type of graph embeddings. -/
abbrev Embedding :=
  RelEmbedding G.Adj G'.Adj

/-- A graph isomorphism is a bijective map on vertex sets that respects adjacency relations.

The notation `G ≃g G'` represents the type of graph isomorphisms.
-/
abbrev Iso :=
  RelIso G.Adj G'.Adj

@[inherit_doc] infixl:50 " →g " => Hom
@[inherit_doc] infixl:50 " ↪g " => Embedding
@[inherit_doc] infixl:50 " ≃g " => Iso

/-- `HomClass F G H` asserts that `F` is a type of adjacency-preserving morphism. -/
abbrev HomClass (F : Type*) (G : SimpleGraph V) (H : SimpleGraph W) [FunLike F V W] :=
  RelHomClass F G.Adj H.Adj

namespace Hom

variable {G G'} {G₁ G₂ : SimpleGraph V} {H : SimpleGraph W} (f : G →g G')

/-- The identity homomorphism from a graph to itself. -/
protected abbrev id : G →g G :=
  RelHom.id _

@[simp, norm_cast] lemma coe_id : ⇑(Hom.id : G →g G) = id := rfl

instance [IsEmpty (V → W)] : IsEmpty (G →g H) := DFunLike.coe.isEmpty

instance [Subsingleton (V → W)] : Subsingleton (G →g H) := DFunLike.coe_injective.subsingleton

instance [IsEmpty V] : Unique (G →g H) where
  default := ⟨isEmptyElim, fun {a} ↦ isEmptyElim a⟩
  uniq _ := Subsingleton.elim _ _

instance [Finite V] [Finite W] : Finite (G →g H) := DFunLike.finite _

theorem map_adj {v w : V} (h : G.Adj v w) : G'.Adj (f v) (f w) :=
  f.map_rel' h

theorem map_mem_edgeSet {e : Sym2 V} (h : e ∈ G.edgeSet) : e.map f ∈ G'.edgeSet :=
  Sym2.ind (fun _ _ => f.map_rel') e h

theorem subset_preimage_edgeSet : G.edgeSet ⊆ Sym2.map f ⁻¹' G'.edgeSet :=
  fun _ ↦ f.map_mem_edgeSet

theorem image_edgeSet_subset : Sym2.map f '' G.edgeSet ⊆ G'.edgeSet :=
  Set.image_subset_iff.mpr f.subset_preimage_edgeSet

theorem apply_mem_neighborSet {v w : V} (h : w ∈ G.neighborSet v) : f w ∈ G'.neighborSet (f v) :=
  map_adj f h

variable (v) in
theorem subset_preimage_neighborSet : G.neighborSet v ⊆ f ⁻¹' G'.neighborSet (f v) :=
  fun _ ↦ f.apply_mem_neighborSet

variable (v) in
theorem image_neighborSet_subset : f '' G.neighborSet v ⊆ G'.neighborSet (f v) :=
  Set.image_subset_iff.mpr <| f.subset_preimage_neighborSet v

/-- The map between edge sets induced by a homomorphism.
The underlying map on edges is given by `Sym2.map`. -/
@[simps]
def mapEdgeSet (e : G.edgeSet) : G'.edgeSet :=
  ⟨Sym2.map f e, f.map_mem_edgeSet e.property⟩

/-- The map between neighbor sets induced by a homomorphism. -/
@[simps]
def mapNeighborSet (v : V) (w : G.neighborSet v) : G'.neighborSet (f v) :=
  ⟨f w, f.apply_mem_neighborSet w.property⟩

/-- The map between darts induced by a homomorphism. -/
def mapDart (d : G.Dart) : G'.Dart :=
  ⟨d.toProd.map f f, f.map_adj d.adj⟩

@[simp]
theorem mapDart_apply (d : G.Dart) : f.mapDart d = ⟨d.toProd.map f f, f.map_adj d.adj⟩ :=
  rfl

/-- The graph homomorphism from a smaller graph to a bigger one. -/
@[implicit_reducible]
def ofLE (h : G₁ ≤ G₂) : G₁ →g G₂ := ⟨id, @h⟩

@[simp, norm_cast] lemma coe_ofLE (h : G₁ ≤ G₂) : ⇑(ofLE h) = id := rfl

lemma ofLE_apply (h : G₁ ≤ G₂) (v : V) : ofLE h v = v := rfl

theorem mapEdgeSet.injective (hinj : Function.Injective f) : Function.Injective f.mapEdgeSet := by
  rintro ⟨e₁, h₁⟩ ⟨e₂, h₂⟩
  dsimp [Hom.mapEdgeSet]
  repeat rw [Subtype.mk_eq_mk]
  apply Sym2.map.injective hinj

/-- Every graph homomorphism from a complete graph is injective. -/
theorem injective_of_top_hom (f : (⊤ : SimpleGraph V) →g G') : Function.Injective f := by
  intro v w h
  contrapose! h
  exact G'.ne_of_adj (map_adj _ ((top_adj _ _).mpr h))

/-- A function `f` that is injective on adjacent vertices in a graph `G`
(equivalently `f` is a valid `W`-coloring of `G`, or `G ≤ comap ⊤ f`)
is a homomorphism from `G` to the mapped graph. -/
@[simps]
protected def map (f : V → W) (G : SimpleGraph V) (h : ∀ {u v}, G.Adj u v → f u ≠ f v) :
    G →g G.map f where
  toFun := f
  map_rel' {u v} hadj := ⟨h hadj, u, v, hadj, rfl, rfl⟩

/-- There is a homomorphism to a graph from a comapped graph.
When the function is injective, this is an embedding (see `SimpleGraph.Embedding.comap`). -/
@[simps]
protected def comap (f : V → W) (G : SimpleGraph W) : G.comap f →g G where
  toFun := f
  map_rel' := by simp

theorem le_comap (f : H →g G) : H ≤ G.comap f :=
  fun _ _ ↦ f.map_adj

@[grind .]
theorem map_le (f : H →g G) : H.map f ≤ G :=
  map_le_of_le_comap f.le_comap

theorem nonempty_hom_iff_exists_le_comap : Nonempty (H →g G) ↔ ∃ f, H ≤ G.comap f :=
  ⟨fun ⟨f⟩ ↦ ⟨f, f.le_comap⟩, fun ⟨f, h⟩ ↦ ⟨f, (h ·)⟩⟩

variable {G'' : SimpleGraph X} {G''' : SimpleGraph Y}

/-- Composition of graph homomorphisms. -/
abbrev comp (f' : G' →g G'') (f : G →g G') : G →g G'' :=
  RelHom.comp f' f

@[simp]
theorem coe_comp (f' : G' →g G'') (f : G →g G') : ⇑(f'.comp f) = f' ∘ f :=
  rfl

theorem comp_assoc (f : G'' →g G''') (g : G' →g G'') (h : G →g G') :
    f.comp (g.comp h) = (f.comp g).comp h := rfl

theorem comp_id (f : G →g G') : f.comp .id = f := rfl

theorem id_comp (f : G →g G') : .comp .id f = f := rfl

@[simp]
theorem comp_comap_ofLE (f : H →g G) : .comp (.comap f G) (.ofLE f.le_comap) = f :=
  rfl

end Hom

namespace Embedding

variable {G G'} {H : SimpleGraph W} (f : G ↪g G')

/-- The identity embedding from a graph to itself. -/
abbrev refl : G ↪g G :=
  RelEmbedding.refl _

/-- An embedding of graphs gives rise to a homomorphism of graphs. -/
abbrev toHom : G →g G' :=
  f.toRelHom

lemma coe_toHom (f : G ↪g H) : ⇑f.toHom = f := rfl

@[simp] theorem map_adj_iff {v w : V} : G'.Adj (f v) (f w) ↔ G.Adj v w :=
  f.map_rel_iff

theorem map_mem_edgeSet_iff {e : Sym2 V} : e.map f ∈ G'.edgeSet ↔ e ∈ G.edgeSet :=
  Sym2.ind (fun _ _ => f.map_adj_iff) e

@[simp]
theorem preimage_edgeSet : Sym2.map f ⁻¹' G'.edgeSet = G.edgeSet :=
  Set.ext fun _ ↦ map_mem_edgeSet_iff f

theorem apply_mem_neighborSet_iff {v w : V} : f w ∈ G'.neighborSet (f v) ↔ w ∈ G.neighborSet v :=
  map_adj_iff f

variable (v) in
@[simp]
theorem preimage_neighborSet : f ⁻¹' G'.neighborSet (f v) = G.neighborSet v :=
  Set.ext fun _ ↦ apply_mem_neighborSet_iff f

/-- A graph embedding induces an embedding of edge sets. -/
@[simps]
def mapEdgeSet : G.edgeSet ↪ G'.edgeSet where
  toFun := Hom.mapEdgeSet f
  inj' := Hom.mapEdgeSet.injective f.toRelHom f.injective

/-- A graph embedding induces an embedding of neighbor sets. -/
@[simps]
def mapNeighborSet (v : V) : G.neighborSet v ↪ G'.neighborSet (f v) where
  toFun w := ⟨f w, f.apply_mem_neighborSet_iff.mpr w.property⟩
  inj' := by
    rintro ⟨w₁, h₁⟩ ⟨w₂, h₂⟩ h
    rw [Subtype.mk_eq_mk] at h ⊢
    exact f.inj' h

/-- A graph embedding induces a graph isomorphism between its domain and its range -/
noncomputable def isoInduceRange : G ≃g G'.induce (Set.range f) where
  __ := Equiv.ofInjective f f.injective
  map_rel_iff' := by simp

/-- Given an injective function, there is an embedding from the comapped graph into the original
graph. -/
-- Porting note: `@[simps]` does not work here since `f` is not a constructor application.
-- `@[simps toEmbedding]` could work, but Floris suggested writing `comap_apply` for now.
protected def comap (f : V ↪ W) (G : SimpleGraph W) : G.comap f ↪g G where
  __ := f
  map_rel_iff' := by simp

@[simp]
theorem comap_apply (f : V ↪ W) (G : SimpleGraph W) (v : V) :
    SimpleGraph.Embedding.comap f G v = f v := rfl

theorem comap_eq (f : H ↪g G) : G.comap f = H := by
  ext
  exact f.map_adj_iff

/-- Given an injective function, there is an embedding from a graph into the mapped graph. -/
-- Porting note: `@[simps]` does not work here since `f` is not a constructor application.
-- `@[simps toEmbedding]` could work, but Floris suggested writing `map_apply` for now.
protected def map (f : V ↪ W) (G : SimpleGraph V) : G ↪g G.map f where
  __ := f
  map_rel_iff' := by simp

@[simp]
theorem map_apply (f : V ↪ W) (G : SimpleGraph V) (v : V) : Embedding.map f G v = f v :=
  rfl

/--
Induced graphs embed in the original graph.

Note that if `G.induce s = ⊤` (i.e., if `s` is a clique) then this gives the embedding of a
complete graph.
-/
protected abbrev induce (s : Set V) : G.induce s ↪g G :=
  .comap (.subtype _) G

/-- Graphs on a set of vertices embed in their `spanningCoe`. -/
protected abbrev spanningCoe {s : Set V} (G : SimpleGraph s) : G ↪g G.spanningCoe :=
  .map (.subtype _) G

/-- Embeddings of types induce embeddings of complete graphs on those types. -/
protected def completeGraph {α β : Type*} (f : α ↪ β) : completeGraph α ↪g completeGraph β where
  __ := f
  map_rel_iff' := by simp

@[simp] lemma coe_completeGraph {α β : Type*} (f : α ↪ β) : ⇑(Embedding.completeGraph f) = f := rfl

variable {G'' : SimpleGraph X} {G''' : SimpleGraph Y}

/-- Composition of graph embeddings. -/
abbrev comp (f' : G' ↪g G'') (f : G ↪g G') : G ↪g G'' :=
  f.trans f'

theorem coe_comp (f' : G' ↪g G'') (f : G ↪g G') : ⇑(f'.comp f) = f' ∘ f :=
  rfl

theorem comp_assoc (f : G'' ↪g G''') (g : G' ↪g G'') (h : G ↪g G') :
    f.comp (g.comp h) = (f.comp g).comp h := rfl

theorem comp_refl (f : G ↪g G') : f.comp .refl = f := rfl

theorem refl_comp (f : G ↪g G') : .comp .refl f = f := rfl

/-- Graph embeddings from `G` to `H` are the same thing as graph embeddings from `Gᶜ` to `Hᶜ`. -/
def complEquiv : G ↪g H ≃ Gᶜ ↪g Hᶜ where
  toFun f := ⟨f.toEmbedding, by simp⟩
  invFun f := ⟨f.toEmbedding, fun {v w} ↦ by
    obtain rfl | hvw := eq_or_ne v w
    · simp
    · simpa [hvw, not_iff_not] using f.map_adj_iff (v := v) (w := w)⟩

/-- A graph embedding maps an induced subgraph of the domain to an isomorphic induced subgraph of
the codomain. -/
def induceEmb {s : Set V} {t : Set W} (f : G ↪g G') (hfst : s.MapsTo f t) :
    G.induce s ↪g G'.induce t where
  toFun := Set.MapsTo.restrict f s t hfst
  inj' := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    simp [Set.MapsTo.restrict, Subtype.map]
  map_rel_iff' {u v} := by simp [Set.MapsTo.restrict, Subtype.map]

end Embedding

section induceIso

variable {G G'}

/-- Two homomorphisms between graphs induce a bijection between their induced subgraphs if they are
  inverses of each other in the corresponding sets. -/
def induceCongr (s : Set V) (t : Set W) (f : G →g G') (g : G' →g G)
    (hf : Set.MapsTo f s t) (hg : Set.MapsTo g t s) (hfg : Set.InvOn g f s t) :
    G.induce s ≃g G'.induce t where
  toFun := hf.restrict
  invFun := hg.restrict
  left_inv v := hf.restrict_restrict_of_invOn hg hfg v
  right_inv w := hg.restrict_restrict_of_invOn hf hfg.symm w
  map_rel_iff' {u v} := by
    simp only [Equiv.coe_fn_mk, comap_adj, Embedding.subtype_apply, Set.MapsTo.val_restrict_apply]
    constructor
    · intro hadj
      exact hfg.left u.prop ▸ hfg.left v.prop ▸ g.map_rel hadj
    · exact f.map_adj

@[simp]
theorem induceCongr_symm (s : Set V) (t : Set W) (f : G →g G') (g : G' →g G)
    (hf : Set.MapsTo f s t) (hg : Set.MapsTo g t s) (hfg : Set.InvOn g f s t) :
    (induceCongr t s g f hg hf hfg.symm).symm = induceCongr s t f g hf hg hfg := rfl

/-- A graph embedding maps an induced subgraph of the domain to an isomorphic induced subgraph of
the codomain. -/
noncomputable def Embedding.induceIso (s : Set V) (t : Set W) (f : G ↪g G') (hfst : s.BijOn f t) :
    G.induce s ≃g G'.induce t where
  __ := Set.BijOn.equiv f hfst
  map_rel_iff' := by
    intro u v
    simp only [induce_adj]
    exact f.map_adj_iff

end induceIso

section induceHom

variable {G G'} {G'' : SimpleGraph X} {s : Set V} {t : Set W} {r : Set X}
         (φ : G →g G') (φst : Set.MapsTo φ s t) (ψ : G' →g G'') (ψtr : Set.MapsTo ψ t r)

/-- The restriction of a morphism of graphs to induced subgraphs. -/
def induceHom : G.induce s →g G'.induce t where
  toFun := Set.MapsTo.restrict φ s t φst
  map_rel' := φ.map_rel'

@[simp, norm_cast] lemma coe_induceHom : ⇑(induceHom φ φst) = Set.MapsTo.restrict φ s t φst :=
  rfl

@[simp] lemma induceHom_id (G : SimpleGraph V) (s) :
    induceHom (Hom.id : G →g G) (Set.mapsTo_id s) = Hom.id := by
  ext x
  rfl

@[simp] lemma induceHom_comp :
    (induceHom ψ ψtr).comp (induceHom φ φst) = induceHom (ψ.comp φ) (ψtr.comp φst) := by
  ext x
  rfl

lemma induceHom_injective (hi : Set.InjOn φ s) :
    Function.Injective (induceHom φ φst) := by
  simpa [Set.MapsTo.restrict_inj]

end induceHom

section induceHomLE
variable {s s' : Set V} (h : s ≤ s')

/-- Given an inclusion of vertex subsets, the induced embedding on induced graphs.
This is not an abbreviation for `induceHom` since we get an embedding in this case. -/
def induceHomOfLE (h : s ≤ s') : G.induce s ↪g G.induce s' where
  toEmbedding := Set.embeddingOfSubset s s' h
  map_rel_iff' := by simp

@[simp] lemma induceHomOfLE_apply (v : s) : (G.induceHomOfLE h) v = Set.inclusion h v := rfl

set_option backward.isDefEq.respectTransparency false in
@[simp] lemma induceHomOfLE_toHom :
    (G.induceHomOfLE h).toHom = induceHom (.id : G →g G) ((Set.mapsTo_id s).mono_right h) := by
  ext; simp

end induceHomLE

namespace Iso

variable {G G'} (f : G ≃g G')

/-- The identity isomorphism of a graph with itself. -/
abbrev refl : G ≃g G :=
  RelIso.refl _

/-- An isomorphism of graphs gives rise to an embedding of graphs. -/
abbrev toEmbedding : G ↪g G' :=
  f.toRelEmbedding

/-- An isomorphism of graphs gives rise to a homomorphism of graphs. -/
abbrev toHom : G →g G' :=
  f.toEmbedding.toHom

/-- The inverse of a graph isomorphism. -/
abbrev symm : G' ≃g G :=
  RelIso.symm f

theorem map_adj_iff {v w : V} : G'.Adj (f v) (f w) ↔ G.Adj v w :=
  f.map_rel_iff

theorem map_mem_edgeSet_iff {e : Sym2 V} : e.map f ∈ G'.edgeSet ↔ e ∈ G.edgeSet :=
  Sym2.ind (fun _ _ => f.map_adj_iff) e

theorem image_edgeSet : Sym2.map f '' G.edgeSet = G'.edgeSet := by
  apply (Set.eq_preimage_iff_image_eq <| Sym2.map.bijective f.bijective).mp
  exact f.toEmbedding.preimage_edgeSet.symm

theorem apply_mem_neighborSet_iff {v w : V} : f w ∈ G'.neighborSet (f v) ↔ w ∈ G.neighborSet v :=
  map_adj_iff f

theorem image_neighborSet : f '' G.neighborSet v = G'.neighborSet (f v) :=
  (f.eq_preimage_iff_image_eq ..).mp (f.toEmbedding.preimage_neighborSet v).symm

@[simp]
theorem symm_toHom_comp_toHom : f.symm.toHom.comp f.toHom = Hom.id := by
  ext v
  simp only [RelHom.comp_apply, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding,
    RelIso.symm_apply_apply, RelHom.id_apply]

@[simp]
theorem toHom_comp_symm_toHom : f.toHom.comp f.symm.toHom = Hom.id := by
  ext v
  simp only [RelHom.comp_apply, RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding,
    RelIso.apply_symm_apply, RelHom.id_apply]

/-- An isomorphism of graphs induces an equivalence of edge sets. -/
@[simps]
def mapEdgeSet : G.edgeSet ≃ G'.edgeSet where
  toFun := Hom.mapEdgeSet f
  invFun := Hom.mapEdgeSet f.symm
  left_inv := by
    rintro ⟨e, h⟩
    simp only [Hom.mapEdgeSet, RelEmbedding.toRelHom, Sym2.map_map, comp_apply, Subtype.mk.injEq]
    convert! congr($Sym2.map_id e)
    exact RelIso.symm_apply_apply _ _
  right_inv := by
    rintro ⟨e, h⟩
    simp only [Hom.mapEdgeSet, RelEmbedding.toRelHom, Sym2.map_map, comp_apply, Subtype.mk.injEq]
    convert! congr($Sym2.map_id e)
    exact RelIso.apply_symm_apply _ _

/-- A graph isomorphism induces an equivalence of neighbor sets. -/
@[simps]
def mapNeighborSet (v : V) : G.neighborSet v ≃ G'.neighborSet (f v) where
  toFun w := ⟨f w, f.apply_mem_neighborSet_iff.mpr w.property⟩
  invFun w :=
    ⟨f.symm w, by
      simpa [RelIso.symm_apply_apply] using f.symm.apply_mem_neighborSet_iff.mpr w.property⟩
  left_inv w := by simp
  right_inv w := by simp

include f in
theorem card_eq [Fintype V] [Fintype W] : Fintype.card V = Fintype.card W := by
  rw [← Fintype.ofEquiv_card f.toEquiv]
  convert rfl

/-- Given a bijection, there is an embedding from the comapped graph into the original
graph. -/
-- Porting note: `@[simps]` does not work here anymore since `f` is not a constructor application.
-- `@[simps toEmbedding]` could work, but Floris suggested writing `comap_apply` for now.
protected def comap (f : V ≃ W) (G : SimpleGraph W) : G.comap f ≃g G where
  __ := f
  map_rel_iff' := by simp

@[simp]
lemma comap_apply (f : V ≃ W) (G : SimpleGraph W) (v : V) : Iso.comap f G v = f v := rfl

-- Porting note: `@[simps]` does not work here anymore since `f` is not a constructor application.
-- `@[simps toEmbedding]` could work, but Floris suggested writing `map_apply` for now.
@[simp]
lemma comap_symm_apply (f : V ≃ W) (G : SimpleGraph W) (w : W) :
    (Iso.comap f G).symm w = f.symm w := rfl

/-- Given a bijective function, there is an isomorphism from a graph into the mapped graph. -/
protected def map (f : V ≃ W) (G : SimpleGraph V) : G ≃g G.map f where
  __ := f
  map_rel_iff' := by aesop (add simp map_adj')

@[simp]
lemma map_apply (f : V ≃ W) (G : SimpleGraph V) (v : V) : Iso.map f G v = f v := rfl

@[simp]
lemma map_symm_apply (f : V ≃ W) (G : SimpleGraph V) (w : W) :
    (Iso.map f G).symm w = f.symm w := rfl

/-- Equivalences of types induce isomorphisms of complete graphs on those types. -/
protected def completeGraph {α β : Type*} (f : α ≃ β) : completeGraph α ≃g completeGraph β where
  __ := f
  map_rel_iff' := by simp

theorem toEmbedding_completeGraph {α β : Type*} (f : α ≃ β) :
    (Iso.completeGraph f).toEmbedding = Embedding.completeGraph f.toEmbedding :=
  rfl

variable {G'' : SimpleGraph X} {G''' : SimpleGraph Y}

/-- Equivalence of homomorphisms induced by isomorphisms of graphs. -/
abbrev homCongr (f' : G'' ≃g G''') : G →g G'' ≃ G' →g G''' := RelIso.relHomCongr f f'

/-- Composition of graph isomorphisms. -/
abbrev comp (f' : G' ≃g G'') (f : G ≃g G') : G ≃g G'' :=
  f.trans f'

@[simp]
theorem coe_comp (f' : G' ≃g G'') (f : G ≃g G') : ⇑(f'.comp f) = f' ∘ f :=
  rfl

theorem comp_assoc (f : G'' ≃g G''') (g : G' ≃g G'') (h : G ≃g G') :
    f.comp (g.comp h) = (f.comp g).comp h := rfl

theorem comp_refl (f : G ≃g G') : f.comp .refl = f := rfl

theorem refl_comp (f : G ≃g G') : .comp .refl f = f := rfl

section induce

variable {s : Set V} {t : Set W} {r : Set X}
         (φ : G ≃g G') (φst : Set.BijOn φ s t) (ψ : G' ≃g G'') (ψtr : Set.BijOn ψ t r)

/-- The restriction of an isomorphism of graphs to induced subgraphs. -/
protected def induce : G.induce s ≃g G'.induce t where
  toFun v := ⟨φ v.val, φst.mapsTo v.property⟩
  invFun w := ⟨φ.symm w.val, (φ.bijOn_symm.mpr φst).mapsTo w.property⟩
  left_inv v := by simp
  right_inv w := by simp
  map_rel_iff' := by simp [map_adj_iff φ]

@[simp, norm_cast]
protected lemma coe_induce :
    ⇑(φ.induce φst) = φst.mapsTo.restrict φ s t := rfl

@[simp]
protected lemma induce_refl (G : SimpleGraph V) (s : Set V) :
    (.refl : G ≃g G).induce (Set.bijOn_id s) = .refl := rfl

@[simp]
protected lemma induce_comp_induce :
    (ψ.induce ψtr).comp (φ.induce φst) = (ψ.comp φ).induce (ψtr.comp φst) := by
  rfl

end induce

end Iso

theorem neighborSet_comap (f : V → W) (v : V) :
    (G'.comap f).neighborSet v = f ⁻¹' G'.neighborSet (f v) :=
  rfl

theorem neighborSet_induce (s : Set V) (v : s) :
    (G.induce s).neighborSet v = (↑) ⁻¹' G.neighborSet v :=
  G.neighborSet_comap _ v

theorem neighborSet_map_equiv (e : V ≃ W) (w : W) :
    (G.map e).neighborSet w = e.symm ⁻¹' G.neighborSet (e.symm w) :=
  Iso.map e G |>.symm.toEmbedding.preimage_neighborSet w |>.symm

/-- The graph induced on `Set.univ` is isomorphic to the original graph. -/
@[simps!]
def induceUnivIso (G : SimpleGraph V) : G.induce Set.univ ≃g G where
  toEquiv := Equiv.Set.univ V
  map_rel_iff' := by simp only [Equiv.Set.univ, Equiv.coe_fn_mk, comap_adj, Embedding.coe_subtype,
                                implies_true]

/-- The isomorphism between `completeBipartiteGraph V₁ W₁` and
`completeBipartiteGraph V₂ W₂` where `V₁ ≃ V₂` and `W₁ ≃ W₂`. -/
@[simps!]
def completeBipartiteGraphCongr {V₁ V₂ W₁ W₂ : Type*} (hV : V₁ ≃ V₂) (hW : W₁ ≃ W₂) :
    completeBipartiteGraph V₁ W₁ ≃g completeBipartiteGraph V₂ W₂ where
  __ := hV.sumCongr hW
  map_rel_iff' := by simp

section Finite

variable [Fintype V] {n : ℕ}

/-- Given a graph over a finite vertex type `V` and a proof `hc` that `Fintype.card V = n`,
`G.overFin n` is an isomorphic (as shown in `overFinIso`) graph over `Fin n`. -/
noncomputable def overFin (hc : Fintype.card V = n) : SimpleGraph (Fin n) :=
  G.comap (Fintype.equivFinOfCardEq hc).symm

/-- The isomorphism between `G` and `G.overFin hc`. -/
noncomputable def overFinIso (hc : Fintype.card V = n) : G ≃g G.overFin hc :=
  .symm <| .comap ..

end Finite

end SimpleGraph
