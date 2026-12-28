/-
Copyright (c) 2022 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller, Snir Broshi
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Walk.Chord

/-!
# Trails and Eulerian trails

This module contains additional theory about trails, including Eulerian trails (also known
as Eulerian circuits).

## Main definitions

* `SimpleGraph.Walk.IsEulerian` is the predicate that a trail is an Eulerian trail.
* `SimpleGraph.Walk.IsTrail.even_countP_edges_iff` gives a condition on the number of edges
  in a trail that can be incident to a given vertex.
* `SimpleGraph.Walk.IsEulerian.even_degree_iff` gives a condition on the degrees of vertices
  when there exists an Eulerian trail.
* `SimpleGraph.Walk.IsEulerian.card_odd_degree` gives the possible numbers of odd-degree
  vertices when there exists an Eulerian trail.

## TODO

* Prove that there exists an Eulerian trail when the conclusion to
  `SimpleGraph.Walk.IsEulerian.card_odd_degree` holds.

## Tags

Eulerian trails
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G : SimpleGraph V} {u v w : V} {p : G.Walk u v}

namespace Walk

/-- The edges of a trail as a finset, since each edge in a trail appears exactly once. -/
abbrev IsTrail.edgesFinset (h : p.IsTrail) : Finset (Sym2 V) :=
  ⟨p.edges, Multiset.coe_nodup.mpr h.edges_nodup⟩

variable [DecidableEq V]

theorem IsTrail.even_countP_edges_iff (ht : p.IsTrail) (x : V) :
    Even (p.edges.countP fun e ↦ x ∈ e) ↔ u ≠ v → x ≠ u ∧ x ≠ v := by
  induction p with
  | nil => simp
  | cons huv p ih => grind [isTrail_cons, edges_cons, G.irrefl]

/-- An _Eulerian trail_ (also known as an "Eulerian path") is a walk
`p` that visits every edge exactly once.  The lemma `IsEulerian.isTrail` shows
that these are trails.

Combine with `p.IsCircuit` to get an Eulerian circuit (also known as an "Eulerian cycle"). -/
def IsEulerian (p : G.Walk u v) : Prop :=
  ∀ e, e ∈ G.edgeSet → p.edges.count e = 1

theorem IsEulerian.isTrail (h : p.IsEulerian) : p.IsTrail := by
  rw [isTrail_def, List.nodup_iff_count_eq_one]
  exact (h · <| p.edges_subset_edgeSet ·)

theorem IsEulerian.mem_edges_iff (h : p.IsEulerian) {e : Sym2 V} : e ∈ p.edges ↔ e ∈ G.edgeSet :=
  ⟨fun h ↦ p.edges_subset_edgeSet h, fun he ↦ by simpa using (h e he).ge⟩

/-- The edge set of an Eulerian graph is finite. -/
@[instance_reducible]
def IsEulerian.fintypeEdgeSet (h : p.IsEulerian) : Fintype G.edgeSet :=
  .ofFinset h.isTrail.edgesFinset <| by simp [h.mem_edges_iff]

theorem IsTrail.isEulerian_of_forall_mem (h : p.IsTrail) (hc : ∀ e, e ∈ G.edgeSet → e ∈ p.edges) :
    p.IsEulerian :=
  (List.count_eq_one_of_mem h.edges_nodup <| hc · ·)

theorem isEulerian_iff (p : G.Walk u v) :
    p.IsEulerian ↔ p.IsTrail ∧ ∀ e, e ∈ G.edgeSet → e ∈ p.edges where
  mp h := ⟨h.isTrail, fun _ ↦ h.mem_edges_iff.mpr⟩
  mpr := fun ⟨h, hl⟩ ↦ h.isEulerian_of_forall_mem hl

theorem isEulerian_iff_isTrail_and_edgeSet_eq :
    p.IsEulerian ↔ p.IsTrail ∧ p.edgeSet = G.edgeSet := by
  rw [isEulerian_iff, and_congr_right_iff]
  exact fun _ ↦ ⟨(Set.Subset.antisymm p.edges_subset_edgeSet ·), fun h ↦ by simp [← h]⟩

theorem isEulerian_iff_isTrail_and_length_eq_encard_edgeSet :
    p.IsEulerian ↔ p.IsTrail ∧ p.length = G.edgeSet.encard := by
  rw [isEulerian_iff_isTrail_and_edgeSet_eq, and_congr_right_iff, ← length_edges]
  intro hp
  rw [← hp.edges_nodup.dedup, ← List.card_toFinset, ← Set.ncard_coe_finset, List.coe_toFinset,
    p.edges.finite_toSet.cast_ncard_eq, ← edgeSet]
  refine ⟨congrArg _, fun h ↦ ?_⟩
  exact p.edges.finite_toSet.eq_of_subset_of_encard_le p.edges_subset_edgeSet h.symm.le

theorem IsTrail.isEulerian_iff (hp : p.IsTrail) : p.IsEulerian ↔ p.edgeSet = G.edgeSet := by
  simp [isEulerian_iff_isTrail_and_edgeSet_eq, hp]

theorem IsEulerian.edgeSet_eq (h : p.IsEulerian) : p.edgeSet = G.edgeSet := by
  rwa [← h.isTrail.isEulerian_iff]

theorem IsEulerian.finite_edgeSet (h : p.IsEulerian) : G.edgeSet.Finite :=
  h.edgeSet_eq ▸ p.edges.finite_toSet

theorem IsEulerian.length_eq_ncard_edgeSet (h : p.IsEulerian) : p.length = G.edgeSet.ncard := by
  rw [← h.isTrail.ncard_edgeSet, h.edgeSet_eq]

theorem IsEulerian.edgesFinset_eq [Fintype G.edgeSet] (h : p.IsEulerian) :
    h.isTrail.edgesFinset = G.edgeFinset := by
  ext e
  simp [h.mem_edges_iff]

theorem IsEulerian.mem_support_of_not_isIsolated (hp : p.IsEulerian) (hw : ¬G.IsIsolated w) :
    w ∈ p.support :=
  have ⟨_, hadj⟩ := exists_adj_iff_not_isIsolated.mpr hw
  p.fst_mem_support_of_mem_edges <| hp.mem_edges_iff.mpr hadj

theorem IsEulerian.mem_support_of_preconnected (hp : p.IsEulerian) (h : G.Preconnected) :
    w ∈ p.support := by
  nontriviality V using Subsingleton.elim w u
  exact hp.mem_support_of_not_isIsolated <| h.not_isIsolated w

theorem IsEulerian.nil_iff (hp : p.IsEulerian) : p.Nil ↔ G = ⊥ := by
  simp [← edgeSet_eq_empty, hp.edgeSet_eq]

theorem IsEulerian.of_bot (p : Walk ⊥ u v) : p.IsEulerian := by
  intro e h
  simp at h

@[deprecated (since := "2026-10-25")] alias isEulerian_of_bot := IsEulerian.of_bot

theorem IsEulerian.isCircuit_iff {p : G.Walk v v} (h : p.IsEulerian) : p.IsCircuit ↔ G ≠ ⊥ := by
  simp [isCircuit_def, h.isTrail, h.nil_iff]

@[simp]
theorem isEulerian_rotate {p : G.Walk u u} (hv : v ∈ p.support) :
    (p.rotate v hv).IsEulerian ↔ p.IsEulerian := by
  simp_rw [IsEulerian, p.rotate_edges v hv |>.perm.count_eq]

protected alias ⟨_, IsEulerian.rotate⟩ := isEulerian_rotate

/-- The support of a non-nil Eulerian trail equals the support of the graph. -/
theorem IsEulerian.mem_support_iff (hp : p.IsEulerian) (hnil : ¬p.Nil) :
    w ∈ p.support ↔ ¬G.IsIsolated w :=
  ⟨fun hwp hw ↦ hnil <| p.nil_of_isIsolated_of_mem_support hw hwp, hp.mem_support_of_not_isIsolated⟩

theorem IsEulerian.connected_of_forall_not_isIsolated (hp : p.IsEulerian)
    (hG : ∀ v, ¬G.IsIsolated v) : G.Connected where
  preconnected a b := by
    apply reachable_of_mem_support <;> apply hp.mem_support_of_not_isIsolated <;> apply hG
  nonempty := ⟨u⟩

theorem IsEulerian.connected_iff_forall_not_isIsolated [Nontrivial V] (h : p.IsEulerian) :
    G.Connected ↔ ∀ v, ¬G.IsIsolated v :=
  ⟨(·.preconnected.not_isIsolated), connected_of_forall_not_isIsolated h⟩

theorem IsEulerian.isChordless {u v : V} {p : G.Walk u v} (hp : p.IsEulerian) : p.IsChordless :=
  fun _ ⟨hadj, hnmem, _⟩ ↦ hnmem <| hp.mem_edges_iff.mpr hadj

theorem IsEulerian.even_degree_iff (ht : p.IsEulerian) [Fintype (G.neighborSet w)] :
    Even (G.degree w) ↔ u ≠ v → w ≠ u ∧ w ≠ v := by
  have := ht.fintypeEdgeSet
  rw [← ht.isTrail.even_countP_edges_iff, ← Multiset.coe_countP, Multiset.countP_eq_card_filter,
    ← card_incidenceFinset_eq_degree, incidenceFinset_eq_filter, ← ht.edgesFinset_eq]
  simp [Finset.card_def]

theorem IsEulerian.card_filter_odd_degree [Fintype V] [DecidableRel G.Adj] (ht : p.IsEulerian) {s}
    (h : s = ({ v | Odd (G.degree v) } : Finset V)) : s.card = 0 ∨ s.card = 2 := by
  subst s
  simp_rw [← Nat.not_even_iff_odd, ht.even_degree_iff]
  obtain rfl | hn := eq_or_ne u v
  · simp
  · grind [Finset.card_pair hn, congrArg Finset.card]

theorem IsEulerian.card_odd_degree [Fintype V] [DecidableRel G.Adj] (ht : p.IsEulerian) :
    Fintype.card { v | Odd (G.degree v) } = 0 ∨ Fintype.card { v | Odd (G.degree v) } = 2 := by
  rw [← Set.toFinset_card]
  apply ht.card_filter_odd_degree
  simp

/-- Label edges by the parity of their first position, starting with `true`.
The value on edges outside the walk is immaterial. This labeling need not be proper. -/
def alternatingLabel (p : G.Walk u v) (e : Sym2 V) : Bool :=
  decide (Even (p.edges.idxOf e))

/-- On a trail each position determines the label of its edge. -/
theorem IsTrail.alternatingLabel_getElem (hp : p.IsTrail) (i : ℕ) (hi : i < p.edges.length) :
    p.alternatingLabel p.edges[i] = decide (Even i) := by
  rw [alternatingLabel, hp.edges_nodup.idxOf_getElem i hi]

/-- Signed incidence counts cancel at each internal visit to a vertex. -/
theorem IsTrail.sum_alternatingLabel (hp : p.IsTrail) (x : V) :
    (∑ e ∈ p.edges.toFinset, if x ∈ e then
      (if p.alternatingLabel e then (1 : ℤ) else -1) else 0) =
    (if x = u then 1 else 0) - (if x = v then if Even p.length then 1 else -1 else 0) := by
  induction p with
  | nil => simp
  | @cons a b d hab q ih =>
    obtain ⟨hq, hn⟩ := (isTrail_cons _ _).mp hp
    rw [edges_cons, List.toFinset_cons, Finset.sum_insert (by simpa using hn)]
    -- Removing the first edge reverses every remaining label.
    have flip (e : Sym2 V) (he : e ∈ q.edges.toFinset) :
        (cons hab q).alternatingLabel e = !q.alternatingLabel e := by
      have hne : s(a, b) ≠ e := by
        rintro rfl
        exact hn (List.mem_toFinset.mp he)
      simp only [alternatingLabel, edges_cons, List.idxOf_cons_ne _ hne, Nat.even_add_one]
      apply Bool.eq_iff_iff.mpr
      simp
    have head : (cons hab q).alternatingLabel s(a, b) = true := by
      simp [alternatingLabel]
    rw [head, Finset.sum_congr (s₂ := q.edges.toFinset) rfl
      (g := fun e ↦ -(if x ∈ e then (if q.alternatingLabel e then (1 : ℤ) else -1) else 0))
      (by
        intro e he
        rw [flip e he]
        cases q.alternatingLabel e <;> simp <;> split <;> simp),
      Finset.sum_neg_distrib, ih hq]
    simp only [length_cons, Nat.even_add_one, Sym2.mem_iff, ite_true]
    have := hab.ne
    grind

/-- The difference of the two label counts of an Eulerian walk is determined
by the endpoints and the parity of the length. -/
theorem IsEulerian.sum_alternatingLabel (hp : p.IsEulerian) (x : V)
    [Fintype (G.neighborSet x)] :
    (∑ e ∈ G.incidenceFinset x, if p.alternatingLabel e then (1 : ℤ) else -1) =
    (if x = u then 1 else 0) - (if x = v then if Even p.length then 1 else -1 else 0) := by
  have := hp.fintypeEdgeSet
  have he : G.edgeFinset = p.edges.toFinset := by
    ext e
    simp [hp.mem_edges_iff]
  rw [G.incidenceFinset_eq_filter, he, Finset.sum_filter]
  exact hp.isTrail.sum_alternatingLabel x

end Walk

variable (G) in
/-- A graph is Eulerian if it contains a closed Eulerian trail. -/
structure IsEulerian : Prop where
  exists_isEulerian' : ∃ (v : V) (p : G.Walk v v), open scoped Classical in p.IsEulerian

theorem isEulerian_iff {V : Type*} {G : SimpleGraph V} [DecidableEq V] :
    G.IsEulerian ↔ ∃ (v : V) (p : G.Walk v v), p.IsEulerian := by
  cases Subsingleton.elim ‹DecidableEq V› (Classical.decEq V)
  exact ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

protected alias ⟨IsEulerian.exists_isEulerian, IsEulerian.mk'⟩ := isEulerian_iff

protected theorem IsEulerian.elim [DecidableEq V] (hG : G.IsEulerian) {P : Prop}
    (h : ∀ {v} {p : G.Walk v v}, p.IsEulerian → P) : P :=
  have ⟨_, _, hp⟩ := hG.exists_isEulerian
  h hp

protected theorem IsEulerian.nonempty (h : G.IsEulerian) : Nonempty V :=
  h.exists_isEulerian'.nonempty

/-- A graph is Eulerian and nontrivial iff it contains an Eulerian circuit. -/
theorem isEulerian_and_ne_bot_iff [DecidableEq V] :
    G.IsEulerian ∧ G ≠ ⊥ ↔ ∃ (v : V) (p : G.Walk v v), p.IsEulerian ∧ p.IsCircuit := by
  grind [isEulerian_iff, Walk.IsEulerian.isCircuit_iff]

variable (V) in
@[simp]
protected theorem IsEulerian.bot [Nonempty V] : (⊥ : SimpleGraph V).IsEulerian :=
  ⟨Classical.arbitrary V, .nil, open scoped Classical in .of_bot .nil⟩

/-- In an Eulerian graph there exists an Eulerian circuit from any non-isolated vertex. -/
theorem IsEulerian.exists_isEulerian_of_not_isIsolated [DecidableEq V] (hG : G.IsEulerian)
    (hv : ¬G.IsIsolated v) : ∃ p : G.Walk v v, p.IsEulerian :=
  hG.elim fun hp ↦ ⟨_, hp.rotate <| hp.mem_support_of_not_isIsolated hv⟩

theorem isEulerian_iff_exists_isEulerian_of_not_isIsolated [DecidableEq V] (h : ¬G.IsIsolated v) :
    G.IsEulerian ↔ ∃ p : G.Walk v v, p.IsEulerian :=
  ⟨(·.exists_isEulerian_of_not_isIsolated h), (.mk' ⟨v, ·⟩)⟩

variable (v) in
/-- In a connected Eulerian graph there exists a closed Eulerian trail from any vertex.
Since Eulerian graphs are nonempty, it suffices to require preconnected. -/
theorem IsEulerian.exists_isEulerian_of_preconnected [DecidableEq V] (h : G.IsEulerian)
    (h' : G.Preconnected) : ∃ p : G.Walk v v, p.IsEulerian := by
  cases subsingleton_or_nontrivial V
  · exact ⟨.nil, Subsingleton.elim G ⊥ ▸ .of_bot .nil⟩
  exact h.exists_isEulerian_of_not_isIsolated <| h'.not_isIsolated v

theorem Preconnected.isEulerian_iff_exists_isEulerian [DecidableEq V] (h : G.Preconnected) :
    G.IsEulerian ↔ ∃ p : G.Walk v v, p.IsEulerian :=
  ⟨(·.exists_isEulerian_of_preconnected v h), (.mk' ⟨v, ·⟩)⟩

theorem IsEulerian.connected_of_forall_not_isIsolated (h : G.IsEulerian)
    (h' : ∀ v, ¬G.IsIsolated v) : G.Connected :=
  open scoped Classical in h.elim (·.connected_of_forall_not_isIsolated h')

theorem IsEulerian.connected_iff_forall_not_isIsolated [Nontrivial V] (h : G.IsEulerian) :
    G.Connected ↔ ∀ v, ¬G.IsIsolated v :=
  ⟨(·.preconnected.not_isIsolated), connected_of_forall_not_isIsolated h⟩

variable (v) in
theorem IsEulerian.even_degree (h : G.IsEulerian) [Fintype (G.neighborSet v)] :
    Even (G.degree v) :=
  let := Classical.decEq V
  h.elim (by simp [·.even_degree_iff])

end SimpleGraph
