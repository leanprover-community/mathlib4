/-
Copyright (c) 2021 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Operations
public import Mathlib.Combinatorics.SimpleGraph.Paths

/-!
# Connectivity of simple graphs

## Main definitions

* `SimpleGraph.Reachable` for the relation of whether there exists
  a walk between a given pair of vertices
* `SimpleGraph.Preconnected` and `SimpleGraph.Connected` are predicates
  on simple graphs for whether every vertex can be reached from every other,
  and in the latter case, whether the vertex type is nonempty.

* `SimpleGraph.ConnectedComponent` is the type of connected components of
  a given graph.
* `SimpleGraph.IsBridge` for whether an edge is a bridge edge

## Main statements

* `SimpleGraph.isBridge_iff_forall_cycle_notMem` characterizes bridges as the edges not
  contained in any cycle.

## Tags

trails, paths, cycles, bridge edges
-/

@[expose] public section

open Function

universe u v w

namespace SimpleGraph

variable {V : Type u} {V' : Type v} {V'' : Type w}
variable (G : SimpleGraph V) (G' : SimpleGraph V') (G'' : SimpleGraph V'')

/-! ## `Reachable` and `Connected` -/

/-- Two vertices are _reachable_ if there is a walk between them.
This is equivalent to `Relation.ReflTransGen` of `G.Adj`.
See `SimpleGraph.reachable_iff_reflTransGen`. -/
def Reachable (u v : V) : Prop := Nonempty (G.Walk u v)

variable {G}

theorem reachable_iff_nonempty_univ {u v : V} :
    G.Reachable u v ↔ (Set.univ : Set (G.Walk u v)).Nonempty :=
  Set.nonempty_iff_univ_nonempty

lemma not_reachable_iff_isEmpty_walk {u v : V} : ¬G.Reachable u v ↔ IsEmpty (G.Walk u v) :=
  not_nonempty_iff

protected theorem Reachable.elim {p : Prop} {u v : V} (h : G.Reachable u v)
    (hp : G.Walk u v → p) : p :=
  Nonempty.elim h hp

protected theorem Reachable.elim_path {p : Prop} {u v : V} (h : G.Reachable u v)
    (hp : G.Path u v → p) : p := by classical exact h.elim fun q => hp q.toPath

protected theorem Walk.reachable {G : SimpleGraph V} {u v : V} (p : G.Walk u v) : G.Reachable u v :=
  ⟨p⟩

protected theorem Adj.reachable {u v : V} (h : G.Adj u v) : G.Reachable u v :=
  h.toWalk.reachable

theorem adj_le_reachable (G : SimpleGraph V) : G.Adj ≤ G.Reachable :=
  fun _ _ ↦ Adj.reachable

@[refl]
protected theorem Reachable.refl (u : V) : G.Reachable u u := ⟨Walk.nil⟩

@[simp] protected theorem Reachable.rfl {u : V} : G.Reachable u u := Reachable.refl _

@[symm]
protected theorem Reachable.symm {u v : V} (huv : G.Reachable u v) : G.Reachable v u :=
  huv.elim fun p => ⟨p.reverse⟩

theorem reachable_comm {u v : V} : G.Reachable u v ↔ G.Reachable v u :=
  ⟨Reachable.symm, Reachable.symm⟩

@[trans]
protected theorem Reachable.trans {u v w : V} (huv : G.Reachable u v) (hvw : G.Reachable v w) :
    G.Reachable u w :=
  huv.elim fun puv => hvw.elim fun pvw => ⟨puv.append pvw⟩

theorem reachable_iff_reflTransGen (u v : V) :
    G.Reachable u v ↔ Relation.ReflTransGen G.Adj u v := by
  constructor
  · rintro ⟨h⟩
    induction h with
    | nil => rfl
    | cons h' _ ih => exact (Relation.ReflTransGen.single h').trans ih
  · intro h
    induction h with
    | refl => rfl
    | tail _ ha hr => exact Reachable.trans hr ⟨Walk.cons ha Walk.nil⟩

theorem reachable_eq_reflTransGen : G.Reachable = Relation.ReflTransGen G.Adj := by
  ext
  exact reachable_iff_reflTransGen ..

theorem reachable_fromEdgeSet_eq_reflTransGen_toRel {s : Set (Sym2 V)} :
    (fromEdgeSet s).Reachable = Relation.ReflTransGen (Sym2.ToRel s) := by
  rw [reachable_eq_reflTransGen, ← Relation.transGen_reflGen, ← Relation.transGen_reflGen]
  congr 1
  ext
  simpa [Relation.reflGen_iff] using by tauto

theorem reachable_fromEdgeSet_fromRel_eq_reflTransGen {r : V → V → Prop} (sym : Std.Symm r) :
    (fromEdgeSet <| Sym2.fromRel sym).Reachable = Relation.ReflTransGen r :=
  reachable_fromEdgeSet_eq_reflTransGen_toRel

theorem reachable_fromRel_eq_reflTransGen {r : V → V → Prop} [Std.Symm r] :
    (fromRel r).Reachable = Relation.ReflTransGen r := by
  rw [reachable_eq_reflTransGen, ← Relation.reflTransGen_reflGen,
    ← Relation.reflTransGen_reflGen (r := r)]
  congr 1
  ext a b
  simp only [Relation.reflGen_iff, fromRel_adj, Std.Symm.iff (r := r) b a]
  tauto

protected theorem Reachable.map {u v : V} {G : SimpleGraph V} {G' : SimpleGraph V'} (f : G →g G')
    (h : G.Reachable u v) : G'.Reachable (f u) (f v) :=
  h.elim fun p => ⟨p.map f⟩

@[gcongr, mono]
protected lemma Reachable.mono {u v : V} {G G' : SimpleGraph V}
    (h : G ≤ G') (Guv : G.Reachable u v) : G'.Reachable u v := Guv.map (.ofLE h)

@[gcongr, mono]
theorem Reachable.mono' {G G' : SimpleGraph V} (h : G ≤ G') : G.Reachable ≤ G'.Reachable :=
  fun _ _ ↦ Reachable.mono h

/-- If `G` connects `u` to a vertex outside its `H`-component, some edge of `G` leaves
that component. -/
lemma Reachable.exists_adj_of_not_reachable {H : SimpleGraph V} {u v : V}
    (h : G.Reachable u v) (hn : ¬ H.Reachable u v) :
    ∃ x y, H.Reachable u x ∧ G.Adj x y ∧ ¬ H.Reachable x y := by
  obtain ⟨d, -, hx, hy⟩ := h.some.exists_boundary_dart {z | H.Reachable u z} Reachable.rfl hn
  exact ⟨_, _, hx, d.adj, fun hxy ↦ hy (Reachable.trans hx hxy)⟩

theorem Reachable.exists_isPath {u v} (hr : G.Reachable u v) : ∃ p : G.Walk u v, p.IsPath := by
  classical
  obtain ⟨W⟩ := hr
  exact ⟨_, Path.isPath W.toPath⟩

theorem Iso.reachable_iff {G : SimpleGraph V} {G' : SimpleGraph V'} {φ : G ≃g G'} {u v : V} :
    G'.Reachable (φ u) (φ v) ↔ G.Reachable u v :=
  ⟨fun r => φ.left_inv u ▸ φ.left_inv v ▸ r.map φ.symm.toHom, Reachable.map φ.toHom⟩

theorem Iso.symm_apply_reachable {G : SimpleGraph V} {G' : SimpleGraph V'} {φ : G ≃g G'} {u : V}
    {v : V'} : G.Reachable (φ.symm v) u ↔ G'.Reachable v (φ u) := by
  rw [← Iso.reachable_iff, RelIso.apply_symm_apply]

lemma Reachable.mem_subgraphVerts {u v} {H : G.Subgraph} (hr : G.Reachable u v)
    (h : ∀ v ∈ H.verts, ∀ w, G.Adj v w → H.Adj v w)
    (hu : u ∈ H.verts) : v ∈ H.verts := by
  let rec aux {v' : V} (hv' : v' ∈ H.verts) (p : G.Walk v' v) : v ∈ H.verts := by
    by_cases hnp : p.Nil
    · exact hnp.eq ▸ hv'
    exact aux (H.edge_vert (h _ hv' _ (Walk.adj_snd hnp)).symm) p.tail
  termination_by p.length
  decreasing_by {
    rw [← Walk.length_tail_add_one hnp]
    lia
  }
  exact aux hu hr.some

lemma Walk.reachable_of_mem_support {u v x y} {w : G.Walk u v} (hx : x ∈ w.support)
    (hy : y ∈ w.support) : G.Reachable x y := by
  induction w generalizing x y with
  | nil => simp_all
  | cons hadj w ih =>
    grind [w.start_mem_support, Adj.reachable, Adj.symm, Reachable.trans]

variable (G)

instance : IsEquiv V G.Reachable where
  refl := .refl
  symm _ _ := .symm
  trans _ _ _ := .trans

@[deprecated Equivalence.of_isEquiv +typeChanged (since := "2026-09-09")]
theorem reachable_is_equivalence : Equivalence G.Reachable :=
  .of_isEquiv G.Reachable

/-- Distinct vertices are not reachable in the empty graph. -/
@[simp]
lemma reachable_bot {u v : V} : (⊥ : SimpleGraph V).Reachable u v ↔ u = v :=
  ⟨fun h ↦ h.elim fun p ↦ match p with | .nil => rfl, fun h ↦ h ▸ .rfl⟩

@[simp] lemma reachable_top {u v : V} : (completeGraph V).Reachable u v := by
  obtain rfl | huv := eq_or_ne u v
  · simp
  · exact ⟨.cons huv .nil⟩

@[nontriviality]
lemma Reachable.of_subsingleton {G : SimpleGraph V} [Subsingleton V] {u v : V} :
    G.Reachable u v := by
  rw [Subsingleton.allEq u v]

lemma Reachable.nonempty_neighborSet_left {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hreach : G.Reachable u v) : (G.neighborSet u).Nonempty := by
  obtain ⟨- | @⟨u, x, v, hadj, w'⟩⟩ := hreach
  · contradiction
  · exact ⟨x, hadj⟩

lemma Reachable.nonempty_neighborSet_right {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hreach : G.Reachable u v) : (G.neighborSet v).Nonempty :=
  hreach.symm.nonempty_neighborSet_left huv.symm

lemma Reachable.degree_pos_left {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet u)]
    (huv : u ≠ v) (hreach : G.Reachable u v) : 0 < G.degree u :=
  degree_pos_iff_nonempty.mpr (hreach.nonempty_neighborSet_left huv)

lemma Reachable.degree_pos_right {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet v)]
    (huv : u ≠ v) (hreach : G.Reachable u v) : 0 < G.degree v :=
  hreach.symm.degree_pos_left huv.symm

lemma Reachable.of_isUniversal {G : SimpleGraph V} {u : V} (v : V) (h : G.IsUniversal u) :
    G.Reachable u v := by
  by_cases! h' : u = v
  · exact h' ▸ Reachable.rfl
  · exact (h h').reachable

lemma not_reachable_of_neighborSet_left_eq_empty {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hu : G.neighborSet u = ∅) : ¬G.Reachable u v :=
  (Reachable.nonempty_neighborSet_left huv).mt (Set.not_nonempty_iff_eq_empty.mpr hu)

lemma not_reachable_of_neighborSet_right_eq_empty {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hv : G.neighborSet v = ∅) : ¬G.Reachable u v :=
  fun r ↦ not_reachable_of_neighborSet_left_eq_empty huv.symm hv r.symm

lemma not_reachable_of_left_degree_zero {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet u)]
    (huv : u ≠ v) (hu : G.degree u = 0) : ¬G.Reachable u v :=
  (Reachable.degree_pos_left huv).mt (by simp [hu])

lemma not_reachable_of_right_degree_zero {G : SimpleGraph V} {u v : V} [Fintype (G.neighborSet v)]
    (huv : u ≠ v) (hu : G.degree v = 0) : ¬G.Reachable u v := by
  rw [reachable_comm]
  exact not_reachable_of_left_degree_zero huv.symm hu

/-- The equivalence relation on vertices given by `SimpleGraph.Reachable`. -/
@[instance_reducible]
def reachableSetoid : Setoid V := Setoid.mk _ <| .of_isEquiv G.Reachable

/-- A graph is preconnected if every pair of vertices is reachable from one another. -/
def Preconnected : Prop := ∀ u v : V, G.Reachable u v

theorem Preconnected.map {G : SimpleGraph V} {H : SimpleGraph V'} (f : G →g H) (hf : Surjective f)
    (hG : G.Preconnected) : H.Preconnected :=
  hf.forall₂.2 fun _ _ => Nonempty.map (Walk.map _) <| hG _ _

@[gcongr, mono]
protected lemma Preconnected.mono {G G' : SimpleGraph V} (h : G ≤ G') (hG : G.Preconnected) :
    G'.Preconnected := fun u v => (hG u v).mono h

lemma preconnected_iff_reachable_eq_top : G.Preconnected ↔ G.Reachable = ⊤ := by
  aesop (add simp Preconnected)

lemma preconnected_bot_iff_subsingleton : (⊥ : SimpleGraph V).Preconnected ↔ Subsingleton V := by
  refine ⟨fun h ↦ ?_, fun h ↦ by simp [Preconnected]⟩
  contrapose! h
  simp [nontrivial_iff.mp h, Preconnected, reachable_bot]

lemma preconnected_bot [Subsingleton V] : (⊥ : SimpleGraph V).Preconnected :=
  preconnected_bot_iff_subsingleton.mpr ‹_›

lemma not_preconnected_bot [Nontrivial V] : ¬(⊥ : SimpleGraph V).Preconnected :=
  preconnected_bot_iff_subsingleton.not.mpr <| not_subsingleton_iff_nontrivial.mpr ‹_›

@[simp] lemma preconnected_top : (⊤ : SimpleGraph V).Preconnected := fun x y => by
  if h : x = y then rw [h] else exact Adj.reachable h

@[nontriviality]
lemma Preconnected.of_subsingleton {G : SimpleGraph V} [Subsingleton V] : G.Preconnected :=
  fun _ _ ↦ .of_subsingleton

theorem Iso.preconnected_iff {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) :
    G.Preconnected ↔ H.Preconnected :=
  ⟨Preconnected.map e.toHom e.toEquiv.surjective,
    Preconnected.map e.symm.toHom e.symm.toEquiv.surjective⟩

@[simp]
lemma Preconnected.support_eq_univ [Nontrivial V] {G : SimpleGraph V}
    (h : G.Preconnected) : G.support = Set.univ := by
  simp only [Set.eq_univ_iff_forall]
  intro v
  obtain ⟨w, hw⟩ := exists_ne v
  obtain ⟨p⟩ := h v w
  cases p with
  | nil => contradiction
  | @cons _ w => exact ⟨w, ‹_›⟩

@[simp]
lemma Preconnected.not_isIsolated [Nontrivial V] {G : SimpleGraph V} (hG : G.Preconnected) (v : V) :
    ¬ G.IsIsolated v := by simp [← mem_support_iff_not_isIsolated, hG]

lemma Preconnected.degree_pos_of_nontrivial [Nontrivial V] {G : SimpleGraph V} (h : G.Preconnected)
    (v : V) [Fintype (G.neighborSet v)] : 0 < G.degree v := by
  simp [degree_pos_iff_mem_support, h.support_eq_univ]

lemma Preconnected.minDegree_pos_of_nontrivial [Nontrivial V] [Fintype V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (h : G.Preconnected) : 0 < G.minDegree := by
  obtain ⟨v, hv⟩ := G.exists_minimal_degree_vertex
  rw [hv]
  exact h.degree_pos_of_nontrivial v

lemma adj_of_mem_walk_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : ¬p.Nil) {x : V}
    (hx : x ∈ p.support) : ∃ y ∈ p.support, G.Adj x y := by
  induction p with grind [Walk.nil_iff_support_eq, Walk.cons_tail_support, adj_comm]

lemma mem_support_of_mem_walk_support {G : SimpleGraph V} {u v : V} (p : G.Walk u v) (hp : ¬p.Nil)
    {w : V} (hw : w ∈ p.support) : w ∈ G.support := by
  obtain ⟨y, hy⟩ := adj_of_mem_walk_support p hp hw
  exact (mem_support G).mpr ⟨y, hy.right⟩

lemma mem_support_of_reachable {G : SimpleGraph V} {u v : V} (huv : u ≠ v) (h : G.Reachable u v) :
    u ∈ G.support := by
  let p : G.Walk u v := Classical.choice h
  have hp : ¬p.Nil := Walk.not_nil_of_ne huv
  exact mem_support_of_mem_walk_support p hp p.start_mem_support

theorem Preconnected.exists_isPath {G : SimpleGraph V} (h : G.Preconnected) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath :=
  (h u v).exists_isPath

variable {G} in
theorem Preconnected.finite_dart_iff_finite (h : G.Preconnected) : Finite G.Dart ↔ Finite V := by
  refine ⟨fun hfin ↦ ?_, fun _ ↦ inferInstance⟩
  nontriviality V
  exact finite_dart_iff_finite_of_support_eq_univ h.support_eq_univ |>.mp hfin

variable {G} in
theorem Preconnected.infinite_dart_iff_infinite (h : G.Preconnected) :
    Infinite G.Dart ↔ Infinite V := by
  contrapose!
  exact h.finite_dart_iff_finite

variable {G} in
theorem Preconnected.finite_support_iff_finite (h : G.Preconnected) :
    G.support.Finite ↔ Finite V := by
  refine ⟨fun hfin ↦ ?_, fun _ ↦ G.support.toFinite⟩
  nontriviality V
  rwa [h.support_eq_univ, Set.finite_univ_iff] at hfin

variable {G} in
theorem Preconnected.infinite_support_iff_infinite (h : G.Preconnected) :
    G.support.Infinite ↔ Infinite V := by
  contrapose!
  exact h.finite_support_iff_finite

variable {G} in
theorem Preconnected.finite_edgeSet_iff_finite (h : G.Preconnected) :
    G.edgeSet.Finite ↔ Finite V := by
  refine ⟨fun hfin ↦ ?_, fun _ ↦ G.edgeSet.toFinite⟩
  nontriviality V
  rwa [finite_edgeSet_iff_finite_support, h.finite_support_iff_finite] at hfin

variable {G} in
theorem Preconnected.infinite_edgeSet_iff_infinite (h : G.Preconnected) :
    G.edgeSet.Infinite ↔ Infinite V := by
  contrapose!
  exact h.finite_edgeSet_iff_finite

/--
A graph is connected if it's preconnected and contains at least one vertex.
This follows the convention observed by mathlib that something is connected iff it has
exactly one connected component.

There is a `CoeFun` instance so that `h u v` can be used instead of `h.Preconnected u v`.
-/
@[mk_iff]
structure Connected : Prop where
  protected preconnected : G.Preconnected
  protected [nonempty : Nonempty V]

lemma connected_iff_exists_forall_reachable : G.Connected ↔ ∃ v, ∀ w, G.Reachable v w := by
  rw [connected_iff]
  constructor
  · rintro ⟨hp, ⟨v⟩⟩
    exact ⟨v, fun w => hp v w⟩
  · rintro ⟨v, h⟩
    exact ⟨fun u w => (h u).symm.trans (h w), ⟨v⟩⟩

instance : CoeFun G.Connected fun _ => ∀ u v : V, G.Reachable u v := ⟨fun h => h.preconnected⟩

theorem Connected.map {G : SimpleGraph V} {H : SimpleGraph V'} (f : G →g H) (hf : Surjective f)
    (hG : G.Connected) : H.Connected :=
  haveI := hG.nonempty.map f
  ⟨hG.preconnected.map f hf⟩

@[gcongr, mono]
protected lemma Connected.mono {G G' : SimpleGraph V} (h : G ≤ G')
    (hG : G.Connected) : G'.Connected where
  preconnected := hG.preconnected.mono h
  nonempty := hG.nonempty

theorem Connected.exists_isPath {G : SimpleGraph V} (h : G.Connected) (u v : V) :
    ∃ p : G.Walk u v, p.IsPath :=
  (h u v).exists_isPath

lemma connected_bot_iff : (⊥ : SimpleGraph V).Connected ↔ Subsingleton V ∧ Nonempty V := by
  simp [preconnected_bot_iff_subsingleton, connected_iff]

lemma not_connected_bot [Nontrivial V] : ¬(⊥ : SimpleGraph V).Connected := by
  simp [not_preconnected_bot, connected_iff]

lemma connected_top_iff : (completeGraph V).Connected ↔ Nonempty V := by simp [connected_iff]

@[simp] lemma connected_top [Nonempty V] : (completeGraph V).Connected := by rwa [connected_top_iff]

@[nontriviality]
lemma Connected.of_subsingleton {G : SimpleGraph V} [Nonempty V] [Subsingleton V] :
    G.Connected :=
  ⟨.of_subsingleton⟩

theorem Iso.connected_iff {G : SimpleGraph V} {H : SimpleGraph V'} (e : G ≃g H) :
    G.Connected ↔ H.Connected :=
  ⟨Connected.map e.toHom e.toEquiv.surjective, Connected.map e.symm.toHom e.symm.toEquiv.surjective⟩

lemma reachable_or_compl_adj (u v : V) : G.Reachable u v ∨ Gᶜ.Adj u v :=
  or_iff_not_imp_left.mpr fun huv ↦ ⟨fun heq ↦ huv <| heq ▸ Reachable.rfl, mt Adj.reachable huv⟩

theorem reachable_or_reachable_compl (u v w : V) : G.Reachable u v ∨ Gᶜ.Reachable u w := by
  refine or_iff_not_imp_left.mpr fun huv ↦ ?_
  by_cases huw : G.Reachable u w
  · have huv' := G.reachable_or_compl_adj .. |>.resolve_left huv
    have hvw' := G.reachable_or_compl_adj .. |>.resolve_left fun hvw ↦ huv <| huw.trans hvw.symm
    exact huv'.reachable.trans hvw'.reachable
  exact G.reachable_or_compl_adj .. |>.resolve_left huw |>.reachable

theorem connected_or_preconnected_compl : G.Connected ∨ Gᶜ.Preconnected := by
  rw [or_iff_not_imp_left, G.connected_iff_exists_forall_reachable]
  intro h u v
  push Not at h
  have ⟨w, huw⟩ := h u
  exact reachable_or_reachable_compl .. |>.resolve_left huw

theorem connected_or_connected_compl [Nonempty V] : G.Connected ∨ Gᶜ.Connected :=
  G.connected_or_preconnected_compl.elim .inl (.inr ⟨·⟩)

variable {G v} in
lemma Connected.of_isUniversal (h : G.IsUniversal v) : G.Connected := by
  refine connected_iff _ |>.mpr ⟨fun u w ↦ ?_, ⟨v⟩⟩
  exact (Reachable.of_isUniversal u h).symm.trans (Reachable.of_isUniversal w h)

/-- The quotient of `V` by the `SimpleGraph.Reachable` relation gives the connected
components of a graph. -/
def ConnectedComponent := Quot G.Reachable

/-- Gives the connected component containing a particular vertex. -/
def connectedComponentMk (v : V) : G.ConnectedComponent := Quot.mk G.Reachable v

variable {G G' G''}

namespace ConnectedComponent

@[simps]
instance inhabited [Inhabited V] : Inhabited G.ConnectedComponent :=
  ⟨G.connectedComponentMk default⟩

instance isEmpty [IsEmpty V] : IsEmpty G.ConnectedComponent := Quot.instIsEmpty
instance [Subsingleton V] : Subsingleton G.ConnectedComponent := Quot.Subsingleton
instance [Unique V] : Unique G.ConnectedComponent := Quot.instUnique
instance [Nonempty V] : Nonempty G.ConnectedComponent := Nonempty.map G.connectedComponentMk ‹_›
instance [Finite V] : Finite G.ConnectedComponent := Quot.finite _

@[elab_as_elim]
protected theorem ind {β : G.ConnectedComponent → Prop}
    (h : ∀ v : V, β (G.connectedComponentMk v)) (c : G.ConnectedComponent) : β c :=
  Quot.ind h c

@[elab_as_elim]
protected theorem ind₂ {β : G.ConnectedComponent → G.ConnectedComponent → Prop}
    (h : ∀ v w : V, β (G.connectedComponentMk v) (G.connectedComponentMk w))
    (c d : G.ConnectedComponent) : β c d :=
  Quot.induction_on₂ c d h

protected theorem sound {v w : V} :
    G.Reachable v w → G.connectedComponentMk v = G.connectedComponentMk w :=
  Quot.sound

protected theorem exact {v w : V} :
    G.connectedComponentMk v = G.connectedComponentMk w → G.Reachable v w :=
  @Quotient.exact _ G.reachableSetoid _ _

@[simp]
protected theorem eq {v w : V} :
    G.connectedComponentMk v = G.connectedComponentMk w ↔ G.Reachable v w :=
  @Quotient.eq' _ G.reachableSetoid _ _

theorem connectedComponentMk_eq_of_adj {v w : V} (a : G.Adj v w) :
    G.connectedComponentMk v = G.connectedComponentMk w :=
  ConnectedComponent.sound a.reachable

/-- The `ConnectedComponent` specialization of `Quot.lift`. Provides the stronger
assumption that the vertices are connected by a path. -/
protected def lift {β : Sort*} (f : V → β)
    (h : ∀ (v w : V) (p : G.Walk v w), p.IsPath → f v = f w) : G.ConnectedComponent → β :=
  Quot.lift f fun v w (h' : G.Reachable v w) => h'.elim_path fun hp => h v w hp hp.property

@[simp]
protected theorem lift_mk {β : Sort*} {f : V → β}
    {h : ∀ (v w : V) (p : G.Walk v w), p.IsPath → f v = f w} {v : V} :
    ConnectedComponent.lift f h (G.connectedComponentMk v) = f v :=
  rfl

protected theorem «exists» {p : G.ConnectedComponent → Prop} :
    (∃ c : G.ConnectedComponent, p c) ↔ ∃ v, p (G.connectedComponentMk v) :=
  Quot.mk_surjective.exists

protected theorem «forall» {p : G.ConnectedComponent → Prop} :
    (∀ c : G.ConnectedComponent, p c) ↔ ∀ v, p (G.connectedComponentMk v) :=
  Quot.mk_surjective.forall

theorem _root_.SimpleGraph.nonempty_connectedComponent_iff :
    Nonempty G.ConnectedComponent ↔ Nonempty V :=
  nonempty_quotient_iff G.reachableSetoid

theorem _root_.SimpleGraph.isEmpty_connectedComponent_iff :
    IsEmpty G.ConnectedComponent ↔ IsEmpty V := by
  contrapose!
  exact nonempty_connectedComponent_iff

theorem _root_.SimpleGraph.subsingleton_connectedComponent_iff :
    Subsingleton G.ConnectedComponent ↔ G.Preconnected := by
  have : G.ConnectedComponent = Quotient G.reachableSetoid := rfl
  simp [preconnected_iff_reachable_eq_top, this, reachableSetoid]

alias ⟨_, _root_.SimpleGraph.Preconnected.subsingleton_connectedComponent⟩ :=
  subsingleton_connectedComponent_iff

theorem _root_.SimpleGraph.card_connectedComponent_eq_one_iff :
    Nat.card G.ConnectedComponent = 1 ↔ G.Connected := by
  have : G.ConnectedComponent = Quotient G.reachableSetoid := rfl
  rw [Nat.card_eq_one_iff_unique, subsingleton_connectedComponent_iff, this, nonempty_quotient_iff,
    connected_iff]

/-- This is `Quot.recOn` specialized to connected components.
For convenience, it strengthens the assumptions in the hypothesis
to provide a path between the vertices. -/
@[elab_as_elim]
def recOn
    {motive : G.ConnectedComponent → Sort*}
    (c : G.ConnectedComponent)
    (f : (v : V) → motive (G.connectedComponentMk v))
    (h : ∀ (u v : V) (p : G.Walk u v) (_ : p.IsPath),
      ConnectedComponent.sound p.reachable ▸ f u = f v) :
    motive c :=
  Quot.recOn c f fun u v r => r.elim_path fun p => h u v p p.property

/-- The map on connected components induced by a graph homomorphism. -/
def map (φ : G →g G') (C : G.ConnectedComponent) : G'.ConnectedComponent :=
  C.lift (fun v => G'.connectedComponentMk (φ v)) fun _ _ p _ =>
    ConnectedComponent.eq.mpr (p.map φ).reachable

@[simp]
theorem map_mk (φ : G →g G') (v : V) :
    (G.connectedComponentMk v).map φ = G'.connectedComponentMk (φ v) :=
  rfl

@[simp]
theorem map_id (C : ConnectedComponent G) : C.map Hom.id = C := C.ind (fun _ => rfl)

@[simp]
theorem map_comp (C : G.ConnectedComponent) (φ : G →g G') (ψ : G' →g G'') :
    (C.map φ).map ψ = C.map (ψ.comp φ) :=
  C.ind (fun _ => rfl)

@[simp]
theorem surjective_map_ofLE {G' : SimpleGraph V} (h : G ≤ G') : (map <| Hom.ofLE h).Surjective :=
  Quot.ind fun v ↦ ⟨G.connectedComponentMk v, rfl⟩

variable {φ : G ≃g G'} {v : V} {v' : V'}

@[simp]
theorem iso_image_comp_eq_map_iff_eq_comp {C : G.ConnectedComponent} :
    G'.connectedComponentMk (φ v) = C.map ↑(↑φ : G ↪g G') ↔ G.connectedComponentMk v = C := by
  refine C.ind fun u => ?_
  simp only [Iso.reachable_iff, ConnectedComponent.map_mk, RelEmbedding.coe_toRelHom,
    RelIso.coe_toRelEmbedding, ConnectedComponent.eq]

@[simp]
theorem iso_inv_image_comp_eq_iff_eq_map {C : G.ConnectedComponent} :
    G.connectedComponentMk (φ.symm v') = C ↔ G'.connectedComponentMk v' = C.map φ := by
  refine C.ind fun u => ?_
  simp only [Iso.symm_apply_reachable, ConnectedComponent.eq, ConnectedComponent.map_mk,
    RelEmbedding.coe_toRelHom, RelIso.coe_toRelEmbedding]

end ConnectedComponent

namespace Iso

/-- An isomorphism of graphs induces a bijection of connected components. -/
@[simps]
def connectedComponentEquiv (φ : G ≃g G') : G.ConnectedComponent ≃ G'.ConnectedComponent where
  toFun := ConnectedComponent.map φ
  invFun := ConnectedComponent.map φ.symm
  left_inv C := C.ind fun v => congr(G.connectedComponentMk $(φ.left_inv v))
  right_inv C := C.ind fun v => congr(G'.connectedComponentMk $(φ.right_inv v))

@[simp]
theorem connectedComponentEquiv_refl :
    (Iso.refl : G ≃g G).connectedComponentEquiv = Equiv.refl _ := by
  ext ⟨v⟩
  rfl

@[simp]
theorem connectedComponentEquiv_symm (φ : G ≃g G') :
    φ.symm.connectedComponentEquiv = φ.connectedComponentEquiv.symm := by
  ext ⟨_⟩
  rfl

@[simp]
theorem connectedComponentEquiv_trans (φ : G ≃g G') (φ' : G' ≃g G'') :
    connectedComponentEquiv (φ.trans φ') =
    φ.connectedComponentEquiv.trans φ'.connectedComponentEquiv := by
  ext ⟨_⟩
  rfl

end Iso

namespace ConnectedComponent

/-- The set of vertices in a connected component of a graph. -/
def supp (C : G.ConnectedComponent) :=
  { v | G.connectedComponentMk v = C }

@[ext]
theorem supp_injective :
    Function.Injective (ConnectedComponent.supp : G.ConnectedComponent → Set V) := by
  refine ConnectedComponent.ind₂ ?_
  simp only [ConnectedComponent.supp, Set.ext_iff, ConnectedComponent.eq, Set.mem_ofPred_eq]
  intro v w h
  rw [reachable_comm, h]

@[simp]
theorem supp_inj {C D : G.ConnectedComponent} : C.supp = D.supp ↔ C = D :=
  ConnectedComponent.supp_injective.eq_iff

instance : SetLike G.ConnectedComponent V where
  coe := ConnectedComponent.supp
  coe_injective := ConnectedComponent.supp_injective

@[simp]
theorem mem_supp_iff (C : G.ConnectedComponent) (v : V) :
    v ∈ C.supp ↔ G.connectedComponentMk v = C :=
  Iff.rfl

lemma mem_supp_congr_adj {v w : V} (c : G.ConnectedComponent) (hadj : G.Adj v w) :
    v ∈ c.supp ↔ w ∈ c.supp := by
  simp only [ConnectedComponent.mem_supp_iff] at *
  constructor <;> intro h <;> simp only [← h] <;> apply connectedComponentMk_eq_of_adj
  · exact hadj.symm
  · exact hadj

@[simp]
theorem encard_supp (C : G.ConnectedComponent) : C.supp.encard = ENat.card C :=
  rfl

@[simp]
theorem ncard_supp (C : G.ConnectedComponent) : C.supp.ncard = Nat.card C :=
  rfl

theorem connectedComponentMk_mem {v : V} : v ∈ G.connectedComponentMk v :=
  rfl

theorem nonempty_supp (C : G.ConnectedComponent) : C.supp.Nonempty := C.exists_rep

/-- The equivalence between connected components, induced by an isomorphism of graphs,
itself defines an equivalence on the supports of each connected component.
-/
def isoEquivSupp (φ : G ≃g G') (C : G.ConnectedComponent) :
    C.supp ≃ (φ.connectedComponentEquiv C).supp where
  toFun v := ⟨φ v, ConnectedComponent.iso_image_comp_eq_map_iff_eq_comp.mpr v.prop⟩
  invFun v' := ⟨φ.symm v', ConnectedComponent.iso_inv_image_comp_eq_iff_eq_map.mpr v'.prop⟩
  left_inv v := Subtype.ext (φ.toEquiv.left_inv ↑v)
  right_inv v := Subtype.ext (φ.toEquiv.right_inv ↑v)

lemma mem_coe_supp_of_adj {v w : V} {H : Subgraph G} {c : ConnectedComponent H.coe}
    (hv : v ∈ (↑) '' (c : Set H.verts)) (hw : w ∈ H.verts)
    (hadj : H.Adj v w) : w ∈ (↑) '' (c : Set H.verts) := by
  obtain ⟨_, h⟩ := hv
  use ⟨w, hw⟩
  rw [← (mem_supp_iff _ _).mp h.1]
  exact ⟨connectedComponentMk_eq_of_adj <| Subgraph.Adj.coe <| h.2 ▸ hadj.symm, rfl⟩

lemma eq_of_common_vertex {v : V} {c c' : ConnectedComponent G} (hc : v ∈ c.supp)
    (hc' : v ∈ c'.supp) : c = c' := by
  simp only [mem_supp_iff] at *
  rw [← hc, ← hc']

lemma connectedComponentMk_supp_subset_supp {G'} {v : V} (h : G ≤ G') (c' : G'.ConnectedComponent)
    (hc' : v ∈ c'.supp) : (G.connectedComponentMk v).supp ⊆ c'.supp := by
  intro v' hv'
  simp only [mem_supp_iff, ConnectedComponent.eq] at hv' ⊢
  rw [ConnectedComponent.sound (hv'.mono h)]
  exact hc'

lemma biUnion_supp_eq_supp {G G' : SimpleGraph V} (h : G ≤ G') (c' : ConnectedComponent G') :
    ⋃ (c : ConnectedComponent G) (_ : c.supp ⊆ c'.supp), c.supp = c'.supp := by
  ext v
  simp_rw [Set.mem_iUnion]
  refine ⟨fun ⟨_, ⟨hi, hi'⟩⟩ ↦ hi hi', ?_⟩
  intro hv
  use G.connectedComponentMk v
  use c'.connectedComponentMk_supp_subset_supp h hv
  simp only [mem_supp_iff]

lemma top_supp_eq_univ (c : ConnectedComponent (⊤ : SimpleGraph V)) :
    c.supp = (Set.univ : Set V) := by
  obtain ⟨w, rfl⟩ := c.exists_rep
  ext v
  simpa [-ConnectedComponent.eq] using! ConnectedComponent.sound (G := ⊤)

lemma reachable_of_mem_supp {G : SimpleGraph V} (C : G.ConnectedComponent) {u v : V}
    (hu : u ∈ C.supp) (hv : v ∈ C.supp) : G.Reachable u v := by
  rw [mem_supp_iff] at hu hv
  exact ConnectedComponent.exact (hv ▸ hu)

lemma mem_supp_of_adj_mem_supp {G : SimpleGraph V} (C : G.ConnectedComponent) {u v : V}
    (hu : u ∈ C.supp) (hadj : G.Adj u v) : v ∈ C.supp := (mem_supp_congr_adj C hadj).mp hu

/--
Given a connected component `C` of a simple graph `G`, produce the induced graph on `C`.
The declaration `connected_toSimpleGraph` shows it is connected, and `toSimpleGraphHom`
provides the homomorphism back to `G`.
-/
def toSimpleGraph {G : SimpleGraph V} (C : G.ConnectedComponent) : SimpleGraph C := G.induce C.supp

/-- Homomorphism from a connected component graph to the original graph. -/
def toSimpleGraphHom {G : SimpleGraph V} (C : G.ConnectedComponent) : C.toSimpleGraph →g G where
  toFun u := u.val
  map_rel' := id

@[deprecated (since := "2026-12-21")]
alias toSimpleGraph_hom := toSimpleGraphHom

lemma toSimpleGraphHom_apply {G : SimpleGraph V} (C : G.ConnectedComponent) (u : C) :
    C.toSimpleGraphHom u = u.val := rfl

@[deprecated (since := "2026-12-21")]
alias toSimpleGraph_hom_apply := toSimpleGraphHom_apply

lemma toSimpleGraph_adj {G : SimpleGraph V} (C : G.ConnectedComponent) {u v : V} (hu : u ∈ C)
    (hv : v ∈ C) : C.toSimpleGraph.Adj ⟨u, hu⟩ ⟨v, hv⟩ ↔ G.Adj u v := by
  simp [toSimpleGraph]

lemma adj_spanningCoe_toSimpleGraph {v w : V} (C : G.ConnectedComponent) :
    C.toSimpleGraph.spanningCoe.Adj v w ↔ v ∈ C.supp ∧ G.Adj v w := by
  apply Iff.intro
  · intro h
    simp_all only [map_adj, SetLike.coe_sort_coe, Subtype.exists, mem_supp_iff]
    obtain ⟨_, a, _, _, h₁, rfl, rfl⟩ := h
    exact ⟨a, h₁⟩
  · simp only [toSimpleGraph, map_adj, comap_adj, Embedding.subtype_apply, Subtype.exists,
      exists_and_left, and_imp]
    intro h hadj
    exact ⟨v, h, w, hadj, rfl, (C.mem_supp_congr_adj hadj).mp h, rfl⟩

/-- Get the walk between two vertices in a connected component from a walk in the original graph.
This is used in `reachable_toSimpleGraph`. -/
private def walk_toSimpleGraph {G : SimpleGraph V} (C : G.ConnectedComponent) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) (p : G.Walk u v) : C.toSimpleGraph.Walk ⟨u, hu⟩ ⟨v, hv⟩ := by
  cases p with
  | nil => exact Walk.nil
  | @cons v w u h p =>
    have hw : w ∈ C := C.mem_supp_of_adj_mem_supp hu h
    have h' : C.toSimpleGraph.Adj ⟨u, hu⟩ ⟨w, hw⟩ := h
    exact Walk.cons h' (C.walk_toSimpleGraph hw hv p)

/-- There is a walk between every pair of vertices in a connected component. -/
lemma reachable_toSimpleGraph {G : SimpleGraph V} (C : G.ConnectedComponent) {u v : V}
    (hu : u ∈ C) (hv : v ∈ C) : C.toSimpleGraph.Reachable ⟨u, hu⟩ ⟨v, hv⟩ :=
  Walk.reachable (C.walk_toSimpleGraph hu hv (C.reachable_of_mem_supp hu hv).some)

lemma connected_toSimpleGraph (C : ConnectedComponent G) : (C.toSimpleGraph).Connected where
  preconnected := by
    intro ⟨u, hu⟩ ⟨v, hv⟩
    exact C.reachable_toSimpleGraph hu hv
  nonempty := ⟨C.out, C.out_eq⟩

theorem maximal_connected_induce_supp (C : G.ConnectedComponent) :
    Maximal (G.induce · |>.Connected) C.supp := by
  refine C.ind fun v ↦ ?_
  refine ⟨connected_toSimpleGraph _, fun s hconn hle u hu ↦ ConnectedComponent.sound ?_⟩
  exact hconn.preconnected ⟨u, hu⟩ ⟨v, hle rfl⟩ |>.map <| Embedding.induce s |>.toHom

theorem maximal_connected_induce_iff (s : Set V) :
    Maximal (G.induce · |>.Connected) s ↔ ∃ C : G.ConnectedComponent, C.supp = s := by
  refine ⟨fun ⟨hconn, h⟩ ↦ ?_, fun ⟨C, h⟩ ↦ ?_⟩
  · have ⟨v, hv⟩ := hconn.nonempty
    suffices s ≤ (G.connectedComponentMk v).supp from
      ⟨G.connectedComponentMk v, le_antisymm (h (connected_toSimpleGraph _) this) this⟩
    exact fun u hu ↦ ConnectedComponent.sound <|
      hconn.preconnected ⟨u, hu⟩ ⟨v, hv⟩ |>.map <| Embedding.induce s |>.toHom
  · exact h ▸ maximal_connected_induce_supp _

end ConnectedComponent

variable (G) in
/-- The vertices of a graph are partitioned among its connected components. -/
@[simps!]
def verticesEquivSigmaConnectedComponent : V ≃ Σ c : G.ConnectedComponent, c :=
  .symm <| .sigmaFiberEquiv G.connectedComponentMk

variable (G) in
/-- The edges of a graph are partitioned among its connected components. -/
@[simps!]
def edgeSetEquivSigmaConnectedComponent :
    G.edgeSet ≃ Σ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet :=
  .sigmaQuotFromRel G.symm <| .ofLE fun _ _ ↦ Adj.reachable

variable (G) in
theorem sum_connectedComponent_ncard_supp [Finite V] [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, c.supp.ncard = Nat.card V := by
  simp [Nat.card_congr G.verticesEquivSigmaConnectedComponent, Nat.card_sigma]

variable (G) in
theorem sum_connectedComponent_ncard_edgeSet [Finite V] [Fintype G.ConnectedComponent] :
    ∑ c : G.ConnectedComponent, c.toSimpleGraph.edgeSet.ncard = G.edgeSet.ncard := by
  simpa [Nat.card_sigma] using Nat.card_congr G.edgeSetEquivSigmaConnectedComponent.symm

/-- Given graph homomorphisms from each connected component of `G` to `H`, this is the graph
homomorphism from `G` to `H`. -/
@[simps]
def homOfConnectedComponents (G : SimpleGraph V) {H : SimpleGraph V'}
    (C : (c : G.ConnectedComponent) → c.toSimpleGraph →g H) : G →g H where
  toFun := fun x ↦ (C (G.connectedComponentMk x)) ⟨x, ConnectedComponent.connectedComponentMk_mem⟩
  map_rel' := fun hab ↦ by
    have h : (G.connectedComponentMk _).toSimpleGraph.Adj ⟨_, rfl⟩
        ⟨_, ((G.connectedComponentMk _).mem_supp_congr_adj hab).1 rfl⟩ := by simpa using! hab
    convert (C (G.connectedComponentMk _)).map_rel h using 3 <;>
      rw [ConnectedComponent.connectedComponentMk_eq_of_adj hab]

-- TODO: Extract as lemma about general equivalence relation
lemma pairwise_disjoint_supp_connectedComponent (G : SimpleGraph V) :
    Pairwise fun c c' : ConnectedComponent G ↦ Disjoint c.supp c'.supp := by
  simp_rw [Set.disjoint_left]
  intro _ _ h a hsx hsy
  rw [ConnectedComponent.mem_supp_iff] at hsx hsy
  rw [hsx] at hsy
  exact h hsy

-- TODO: Extract as lemma about general equivalence relation
lemma iUnion_connectedComponentSupp (G : SimpleGraph V) :
    ⋃ c : G.ConnectedComponent, c.supp = Set.univ := by
  refine Set.eq_univ_of_forall fun v ↦ ⟨G.connectedComponentMk v, ?_⟩
  simp only [Set.mem_range, SetLike.mem_coe]
  exact ⟨⟨G.connectedComponentMk v, rfl⟩, rfl⟩

theorem Preconnected.set_univ_walk_nonempty (hconn : G.Preconnected) (u v : V) :
    (Set.univ : Set (G.Walk u v)).Nonempty := by
  rw [← Set.nonempty_iff_univ_nonempty]
  exact hconn u v

theorem Connected.set_univ_walk_nonempty (hconn : G.Connected) (u v : V) :
    (Set.univ : Set (G.Walk u v)).Nonempty :=
  hconn.preconnected.set_univ_walk_nonempty u v

lemma Preconnected.exists_adj_of_nontrivial [Nontrivial V] {G : SimpleGraph V} (h : G.Preconnected)
    (v : V) : ∃ u, G.Adj v u := by
  have ⟨u, huv⟩ := exists_ne v
  have ⟨w⟩ := h v u
  exact ⟨_, w.adj_snd <| w.not_nil_of_ne huv.symm⟩

/-- Inserting the edge from `s` to `t` connects a path ending at `s` to one starting at `t`. -/
lemma Reachable.sup_edge {G : SimpleGraph V} {s t u v : V}
    (hus : G.Reachable u s) (htv : G.Reachable t v) : (G ⊔ edge s t).Reachable u v := by
  obtain rfl | hst := (edge_le_iff (G ⊔ edge s t)).mp le_sup_right
  · exact (hus.trans htv).mono le_sup_left
  · exact (hus.mono le_sup_left).trans (hst.reachable.trans (htv.mono le_sup_left))

/-- After inserting `edge s t`, two vertices are reachable if and only if they were already
reachable or old paths join them across the new edge in either direction. -/
theorem reachable_sup_edge_iff (G : SimpleGraph V) {s t u v : V} :
    (G ⊔ edge s t).Reachable u v ↔ G.Reachable u v ∨
      G.Reachable u s ∧ G.Reachable t v ∨ G.Reachable u t ∧ G.Reachable s v := by
  refine ⟨fun h ↦ ?_, ?_⟩
  -- If the old components differ, the inserted edge must leave each of them.
  · have from_u := h.exists_adj_of_not_reachable (H := G)
    have from_v := h.symm.exists_adj_of_not_reachable (H := G)
    grind only [sup_adj, edge_adj, =_ ConnectedComponent.eq, → Adj.reachable]
  · grind only [← Reachable.sup_edge, → Reachable.mono, → Reachable.symm, le_sup_left]

/-- Inserting an edge preserves reachability iff its endpoints are already connected. -/
theorem reachable_sup_edge_eq_iff (G : SimpleGraph V) (s t : V) :
    (G ⊔ edge s t).Reachable = G.Reachable ↔ G.Reachable s t := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← h]
    exact Reachable.rfl.sup_edge .rfl
  · ext x y
    rw [reachable_sup_edge_iff]
    grind only [→ Reachable.trans, → Reachable.symm]

/-! ### Bridge edges -/

section BridgeEdges
variable {u v : V} {e : Sym2 V}

/-- An edge of a graph is a _bridge_ if without it, its incident vertices
are not reachable from one another. -/
def IsBridge (G : SimpleGraph V) (e : Sym2 V) : Prop :=
  Sym2.lift ⟨fun v w ↦ ¬ (G.deleteEdges {e}).Reachable v w, by simp [reachable_comm]⟩ e

theorem isBridge_iff {u v : V} :
    G.IsBridge s(u, v) ↔ ¬ (G.deleteEdges {s(u, v)}).Reachable u v := .rfl

@[simp] lemma IsBridge.of_not_reachable (huv : ¬ G.Reachable u v) :
    G.IsBridge s(u, v) := fun h ↦ huv <| h.mono <| deleteEdges_le _

theorem IsBridge.reachable_iff_adj (h : G.IsBridge s(u, v)) : G.Reachable u v ↔ G.Adj u v := by
  refine ⟨fun hreach ↦ G.mem_edgeSet.mp ?_, Adj.reachable⟩
  have : G.deleteEdges {s(u, v)} < G := deleteEdges_le _ |>.lt_of_ne <| by grind [isBridge_iff]
  grind [edgeSet_strict_mono this, edgeSet_deleteEdges]

lemma IsBridge.nontrivial {e : Sym2 V} (he : G.IsBridge e) : Nontrivial V := by
  cases e with | mk u v => exact ⟨u, v, by rintro rfl; simp [IsBridge] at he⟩

theorem reachable_deleteEdges_iff_exists_walk {v w v' w' : V} :
    (G.deleteEdges {s(v, w)}).Reachable v' w' ↔ ∃ p : G.Walk v' w', s(v, w) ∉ p.edges := by
  constructor
  · rintro ⟨p⟩
    use p.map (.ofLE (by simp))
    simp_rw [Walk.edges_map, List.mem_map, Hom.ofLE_apply, Sym2.map_id', id]
    rintro ⟨e, h, rfl⟩
    simpa using p.edges_subset_edgeSet h
  · rintro ⟨p, h⟩
    refine ⟨p.transfer _ fun e ep => ?_⟩
    rw [edgeSet_deleteEdges]
    exact ⟨p.edges_subset_edgeSet ep, fun h' => h (h' ▸ ep)⟩

theorem isBridge_iff_forall_walk_mem_edges {v w : V} :
    G.IsBridge s(v, w) ↔ ∀ p : G.Walk v w, s(v, w) ∈ p.edges := by
  rw [isBridge_iff, reachable_deleteEdges_iff_exists_walk, not_exists_not]

@[deprecated (since := "2026-06-04")]
alias isBridge_iff_adj_and_forall_walk_mem_edges := isBridge_iff_forall_walk_mem_edges

theorem reachable_deleteEdges_iff_exists_cycle.aux [DecidableEq V] {u v w : V}
    (hb : ∀ p : G.Walk v w, s(v, w) ∈ p.edges) (c : G.Walk u u) (hc : c.IsTrail)
    (he : s(v, w) ∈ c.edges)
    (hw : w ∈ (c.takeUntil v (c.fst_mem_support_of_mem_edges he)).support) : False := by
  have hv := c.fst_mem_support_of_mem_edges he
  -- decompose c into
  --      puw     pwv     pvu
  --   u ----> w ----> v ----> u
  let puw := (c.takeUntil v hv).takeUntil w hw
  let pwv := (c.takeUntil v hv).dropUntil w hw
  let pvu := c.dropUntil v hv
  have : c = (puw.append pwv).append pvu := by simp [puw, pwv, pvu]
  -- We have two walks from v to w
  --      pvu     puw
  --   v ----> u ----> w
  --   |               ^
  --    `-------------'
  --      pwv.reverse
  -- so they both contain the edge s(v, w), but that's a contradiction since c is a trail.
  have hbq := hb (pvu.append puw)
  have hpq' := hb pwv.reverse
  rw [Walk.edges_reverse, List.mem_reverse] at hpq'
  rw [Walk.isTrail_def, this, Walk.edges_append, Walk.edges_append, List.nodup_append_comm,
    ← List.append_assoc, ← Walk.edges_append] at hc
  exact List.disjoint_of_nodup_append hc hbq hpq'

theorem adj_and_reachable_delete_edges_iff_exists_cycle {v w : V} :
    G.Adj v w ∧ (G.deleteEdges {s(v, w)}).Reachable v w ↔
      ∃ (u : V) (p : G.Walk u u), p.IsCycle ∧ s(v, w) ∈ p.edges := by
  classical
  rw [reachable_deleteEdges_iff_exists_walk]
  constructor
  · rintro ⟨h, p, hp⟩
    refine ⟨w, Walk.cons h.symm p.toPath, ?_, ?_⟩
    · apply Path.cons_isCycle
      rw [Sym2.eq_swap]
      intro h
      cases hp (Walk.edges_toPath_subset_edges p h)
    · simp
  · rintro ⟨u, c, hc, he⟩
    refine ⟨c.adj_of_mem_edges he, ?_⟩
    by_contra! hb
    have hb' : ∀ p : G.Walk w v, s(w, v) ∈ p.edges := by
      intro p
      simpa [Sym2.eq_swap] using hb p.reverse
    have hvc : v ∈ c.support := Walk.fst_mem_support_of_mem_edges c he
    refine reachable_deleteEdges_iff_exists_cycle.aux hb' (c.rotate v hvc) (hc.isTrail.rotate hvc)
      ?_ (Walk.start_mem_support _)
    rwa [(c.rotate_edges v hvc).mem_iff, Sym2.eq_swap]

theorem isBridge_iff_forall_cycle_notMem {e : Sym2 V} (he : e ∈ G.edgeSet) :
    G.IsBridge e ↔ ∀ ⦃u : V⦄ (p : G.Walk u u), p.IsCycle → e ∉ p.edges := by
  obtain ⟨v, w⟩ := e
  contrapose
  simp_all [isBridge_iff, ← adj_and_reachable_delete_edges_iff_exists_cycle]

@[deprecated (since := "2026-06-04")]
alias isBridge_iff_adj_and_forall_cycle_notMem := isBridge_iff_forall_cycle_notMem

lemma IsBridge.notMem_edges_of_isCycle {e : Sym2 V} {u : V} {p : G.Walk u u}
    (he : G.IsBridge e) (hp : p.IsCycle) : e ∉ p.edges :=
  fun hep ↦ (isBridge_iff_forall_cycle_notMem <| p.edges_subset_edgeSet hep).mp he _ hp hep

@[deprecated (since := "2026-06-04")]
alias isBridge_iff_mem_and_forall_cycle_notMem := isBridge_iff_forall_cycle_notMem

/-- Deleting a non-bridge edge preserves reachability. -/
theorem Reachable.reachable_deleteEdges_of_not_isBridge (he : ¬G.IsBridge e) (h : G.Reachable u v) :
    (G.deleteEdges {e}).Reachable u v := by
  obtain ⟨a, b⟩ := e
  rw [← (reachable_sup_edge_eq_iff _ a b).2 (isBridge_iff.not_left.mp he)]
  exact h.mono le_sdiff_sup

/-- Deleting a non-bridge edge from a connected graph preserves connectedness. -/
theorem Preconnected.connected_deleteEdges_of_not_isBridge (hG : G.Preconnected)
    (he : ¬G.IsBridge e) : (G.deleteEdges {e}).Connected where
  preconnected := (hG · · |>.reachable_deleteEdges_of_not_isBridge he)
  nonempty := e.ind fun v _ ↦ ⟨v⟩

@[deprecated (since := "2026-08-22")]
alias Connected.connected_delete_edge_of_not_isBridge :=
  Preconnected.connected_deleteEdges_of_not_isBridge

theorem IsBridge.anti {G' : SimpleGraph V} {e : Sym2 V} (hG : G ≤ G') (h : G'.IsBridge e) :
    G.IsBridge e := by obtain ⟨a, b⟩ := e; rw [isBridge_iff] at ⊢ h; grw [hG]; assumption

@[simp] lemma isBridge_sup_edge : (G ⊔ edge u v).IsBridge s(u, v) ↔ G.IsBridge s(u, v) := by
  simp [isBridge_iff, deleteEdges_sup]

@[simp] lemma isBridge_deleteEdges_singleton {e : Sym2 V} :
    (G.deleteEdges {e}).IsBridge e ↔ G.IsBridge e := by
  induction e with | mk u v => simp [isBridge_iff]

@[deprecated "Use `isBridge_sup_edge` and `IsBridge.of_not_reachable`" (since := "2026-06-04")]
theorem IsBridge.sup_edge_of_not_reachable {u v : V} (h : ¬G.Reachable u v) :
    (G ⊔ edge u v).IsBridge s(u, v) := isBridge_sup_edge.mpr (of_not_reachable h)

/-- Connecting two unreachable vertices by an edge preserves existing bridges,
provided the bridge is already an edge. -/
theorem IsBridge.sup_edge_of_not_reachable_of_isBridge {u v : V} {e : Sym2 V}
    (h : ¬G.Reachable u v) (hb : G.IsBridge e) (he : e ∈ G.edgeSet) :
    (G ⊔ edge u v).IsBridge e := by
  refine (isBridge_iff_forall_cycle_notMem (edgeSet_mono le_sup_left he)).mpr ?_
  refine fun w p hp hpe ↦ (isBridge_iff_forall_cycle_notMem he).mp hb
    (p.transfer G fun e' he' ↦ ?_) (hp.transfer _) (Walk.edges_transfer p _ ▸ hpe)
  refine edgeSet_sup .. ▸ Walk.edges_subset_edgeSet _ he' |>.elim id fun h' ↦ h ?_ |>.elim
  exact .mono (sdiff_le_iff'.mpr le_rfl) <|
    adj_and_reachable_delete_edges_iff_exists_cycle.mpr ⟨_, p, by simp_all⟩ |>.right

end BridgeEdges

/-!
### 2-reachability

In this section, we prove results about 2-connected components of a graph, but without naming them.
-/

namespace Walk
variable {u v x y : V} {w : G.Walk u v}

/-- A walk between two vertices separated by a set of edges must go through one of those edges. -/
lemma exists_mem_edges_of_not_reachable_deleteEdges (w : G.Walk u v) {s : Set (Sym2 V)}
    (huv : ¬ (G.deleteEdges s).Reachable u v) : ∃ e ∈ s, e ∈ w.edges := by
  contrapose! huv; exact ⟨w.toDeleteEdges _ fun _ ↦ imp_not_comm.1 <| huv _⟩

/-- A walk between two vertices separated by an edge must go through that edge. -/
lemma mem_edges_of_not_reachable_deleteEdges (w : G.Walk u v) {e : Sym2 V}
    (huv : ¬ (G.deleteEdges {e}).Reachable u v) : e ∈ w.edges := by
  simpa using w.exists_mem_edges_of_not_reachable_deleteEdges huv

/-- A trail doesn't go through an edge that disconnects one of its endpoints from the endpoints of
the trail. -/
lemma IsTrail.notMem_edges_of_not_reachable (hw : w.IsTrail)
    (huy : ¬ (G.deleteEdges {s(x, y)}).Reachable u y)
    (hvy : ¬ (G.deleteEdges {s(x, y)}).Reachable v y) : s(x, y) ∉ w.edges := by
  classical
  exact fun hxy ↦ hw.disjoint_edges_takeUntil_dropUntil (w.snd_mem_support_of_mem_edges hxy)
    ((w.takeUntil y _).mem_edges_of_not_reachable_deleteEdges huy)
    (by simpa using (w.dropUntil y _).reverse.mem_edges_of_not_reachable_deleteEdges hvy)

@[deprecated (since := "2026-09-28")]
alias IsTrail.not_mem_edges_of_not_reachable := IsTrail.notMem_edges_of_not_reachable

/-- A trail doesn't go through a vertex that is disconnected from its endpoints by an edge. -/
lemma IsTrail.notMem_support_of_not_reachable (hw : w.IsTrail)
    (huy : ¬ (G.deleteEdges {s(x, y)}).Reachable u y)
    (hvy : ¬ (G.deleteEdges {s(x, y)}).Reachable v y) : y ∉ w.support := by
  classical
  exact fun hy ↦ hw.notMem_edges_of_not_reachable huy hvy <| w.edges_takeUntil_subset_edges hy <|
    mem_edges_of_not_reachable_deleteEdges (w.takeUntil y hy) huy

@[deprecated (since := "2026-09-28")]
alias IsTrail.not_mem_support_of_not_reachable := IsTrail.notMem_support_of_not_reachable

/-- A trail doesn't go through any leaf vertex, except possibly at its endpoints. -/
lemma IsTrail.notMem_support_of_subsingleton_neighborSet (hw : w.IsTrail) (hxu : x ≠ u)
    (hxv : x ≠ v) (hx : (G.neighborSet x).Subsingleton) : x ∉ w.support := by
  rintro hxw
  obtain ⟨y, -, hxy⟩ := adj_of_mem_walk_support w (by rintro ⟨⟩; simp_all) hxw
  refine hw.notMem_support_of_not_reachable (x := y) ?_ ?_ hxw
  all_goals
    rintro ⟨p⟩
    obtain ⟨hx₂, -, hy₂⟩ : G.Adj x p.penultimate ∧ _ ∧ ¬p.penultimate = y := by
      simpa using p.reverse.adj_snd (not_nil_of_ne ‹_›)
    exact hy₂ <| hx hx₂ hxy

@[deprecated (since := "2026-09-28")]
alias IsTrail.not_mem_support_of_subsingleton_neighborSet :=
  IsTrail.notMem_support_of_subsingleton_neighborSet

end Walk

/-- Removing leaves from a connected graph keeps it connected. -/
lemma Preconnected.induce_of_degree_eq_one (hG : G.Preconnected) {s : Set V}
    (hs : ∀ v ∉ s, (G.neighborSet v).Subsingleton) : (G.induce s).Preconnected := by
  rintro ⟨u, hu⟩ ⟨v, hv⟩
  obtain ⟨p, hp⟩ := hG.exists_isPath u v
  constructor
  convert p.induce s _
  rintro w hwp
  by_contra hws
  exact hp.notMem_support_of_subsingleton_neighborSet (by grind) (by grind) (hs _ hws) hwp

/-- The graph resulting from removing a vertex of degree one from a connected graph is connected. -/
lemma Connected.induce_compl_singleton_of_degree_eq_one (hconn : G.Connected) {v : V}
    [Fintype ↑(G.neighborSet v)] (hdeg : G.degree v = 1) : (G.induce {v}ᶜ).Connected := by
  have : Nontrivial V := nontrivial_of_degree_ne_zero <| ne_zero_of_eq_one hdeg
  have := Set.nonempty_compl_of_nontrivial v |>.to_subtype
  refine ⟨hconn.preconnected.induce_of_degree_eq_one ?_⟩
  simp [← Set.ncard_le_one_iff_subsingleton, hdeg]

end SimpleGraph
