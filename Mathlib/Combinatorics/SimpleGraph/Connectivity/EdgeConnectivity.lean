/-
Copyright (c) 2025 Youheng Luo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Youheng Luo
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Data.ENat.Lattice

/-!
# Edge Connectivity

This file defines k-edge-connectivity for simple graphs.

## Main definitions

* `SimpleGraph.IsEdgeReachable`: Two vertices are `k`-edge-reachable if they remain reachable after
  removing strictly fewer than `k` edges.
* `SimpleGraph.IsEdgeConnected`: A graph is `k`-edge-connected if any two vertices are
  `k`-edge-reachable.
-/

@[expose] public section

namespace SimpleGraph

variable {V : Type*} {G H : SimpleGraph V} {k l : ℕ∞} {u v w x y : V}

variable (G k u v) in
/-- Two vertices are `k`-edge-reachable if they remain reachable after removing strictly fewer than
`k` edges. -/
def IsEdgeReachable : Prop :=
  ∀ ⦃s : Set (Sym2 V)⦄, s.encard < k → (G.deleteEdges s).Reachable u v

variable (G k) in
/-- A graph is `k`-edge-connected if any two vertices are `k`-edge-reachable. -/
def IsEdgeConnected : Prop := ∀ u v, G.IsEdgeReachable k u v

theorem isEdgeConnected_iff :
    G.IsEdgeConnected k ↔ ∀ ⦃s⦄, s.encard < k → (G.deleteEdges s).Preconnected :=
  ⟨fun h _ hs u v ↦ h u v hs, fun h u v _ hs ↦ h hs u v⟩

@[refl, simp]
protected lemma IsEdgeReachable.rfl {u : V} : G.IsEdgeReachable k u u := fun _ _ ↦ .rfl

protected lemma IsEdgeReachable.refl (u : V) : G.IsEdgeReachable k u u := .rfl

@[symm]
lemma IsEdgeReachable.symm (h : G.IsEdgeReachable k u v) : G.IsEdgeReachable k v u :=
  fun _ hk ↦ (h hk).symm

lemma isEdgeReachable_comm : G.IsEdgeReachable k u v ↔ G.IsEdgeReachable k v u :=
  ⟨.symm, .symm⟩

@[trans]
lemma IsEdgeReachable.trans (h1 : G.IsEdgeReachable k u v) (h2 : G.IsEdgeReachable k v w) :
    G.IsEdgeReachable k u w := fun _ hk ↦ (h1 hk).trans (h2 hk)

instance : IsEquiv V (G.IsEdgeReachable k) where
  refl := .refl
  symm _ _ := .symm
  trans _ _ _ := .trans

@[gcongr]
lemma IsEdgeReachable.mono (hGH : G ≤ H) (h : G.IsEdgeReachable k u v) : H.IsEdgeReachable k u v :=
  fun _ hk ↦ h hk |>.mono <| deleteEdges_mono hGH

@[gcongr]
lemma IsEdgeReachable.anti (hkl : k ≤ l) (h : G.IsEdgeReachable l u v) : G.IsEdgeReachable k u v :=
  fun _ hk ↦ h <| by grw [← hkl]; exact hk

@[simp]
protected lemma IsEdgeReachable.zero : G.IsEdgeReachable 0 u v := by simp [IsEdgeReachable]

@[simp] protected lemma IsEdgeConnected.zero : G.IsEdgeConnected 0 := fun _ _ ↦ .zero

@[simp]
lemma isEdgeReachable_one : G.IsEdgeReachable 1 u v ↔ G.Reachable u v := by
  simp [IsEdgeReachable, Order.lt_one_iff]

@[simp]
lemma isEdgeConnected_one : G.IsEdgeConnected 1 ↔ G.Preconnected := by
  simp [IsEdgeConnected, Preconnected]

lemma IsEdgeReachable.reachable (hk : k ≠ 0) (huv : G.IsEdgeReachable k u v) : G.Reachable u v :=
  isEdgeReachable_one.mp (huv.anti (Order.one_le_iff_ne_zero.mpr hk))

@[nontriviality]
lemma IsEdgeReachable.of_subsingleton [Subsingleton V] : G.IsEdgeReachable k u v :=
  fun _ _ ↦ .of_subsingleton

@[nontriviality]
lemma IsEdgeConnected.of_subsingleton [Subsingleton V] : G.IsEdgeConnected k :=
  fun _ _ ↦ .of_subsingleton

lemma IsEdgeConnected.preconnected (hk : k ≠ 0) (h : G.IsEdgeConnected k) : G.Preconnected :=
  fun u v ↦ (h u v).reachable hk

lemma IsEdgeConnected.connected [Nonempty V] (hk : k ≠ 0) (h : G.IsEdgeConnected k) :
    G.Connected where
  preconnected := h.preconnected hk

lemma IsEdgeReachable.le_degree_left [Fintype (G.neighborSet u)] (h : G.IsEdgeReachable k u v)
    (huv : u ≠ v) : k ≤ G.degree u := by
  classical
  by_contra! hh
  rw [← card_incidenceSet_eq_degree, Set.coe_fintypeCard] at hh
  obtain ⟨w, -⟩ := h hh |>.exists_isPath
  simpa using w.adj_snd <| mt Walk.Nil.eq huv

@[deprecated (since := "2026-10-18")]
alias IsEdgeReachable.le_degree := IsEdgeReachable.le_degree_left

lemma IsEdgeReachable.le_degree_right [Fintype (G.neighborSet v)] (h : G.IsEdgeReachable k u v)
    (huv : u ≠ v) : k ≤ G.degree v := by
  rw [isEdgeReachable_comm] at h
  exact le_degree_left h huv.symm

variable (u) in
lemma IsEdgeConnected.le_degree [Fintype (G.neighborSet u)] [Nontrivial V]
    (h : G.IsEdgeConnected k) : k ≤ G.degree u := by
  obtain ⟨v, hv⟩ := exists_ne u
  exact (h v u).le_degree_right hv

theorem IsEdgeConnected.le_minDegree [Fintype V] [Nontrivial V] [DecidableRel G.Adj]
    (h : G.IsEdgeConnected k) : k ≤ G.minDegree := by
  cases k with
  | top => simpa using h.le_degree <| Classical.arbitrary V
  | coe k => exact mod_cast G.le_minDegree_of_forall_le_degree k <| mod_cast h.le_degree

lemma isEdgeReachable_add_one (hk : k ≠ 0) :
    G.IsEdgeReachable (k + 1) u v ↔ ∀ e, (G.deleteEdges {e}).IsEdgeReachable k u v := by
  refine ⟨fun h e s hk ↦ ?_, fun h s hs ↦ ?_⟩
  · rw [deleteEdges_deleteEdges, Set.union_comm]
    apply h
    grw [Set.encard_union_le, Set.encard_singleton]
    exact ENat.add_lt_add_iff_right ENat.one_ne_top |>.mpr hk
  obtain rfl | ⟨e, he⟩ := s.eq_empty_or_nonempty
  · simpa using (h s(u, u)).reachable hk
  · rw [← Set.insert_sdiff_self_of_mem he, Set.insert_eq, ← deleteEdges_deleteEdges]
    refine h e <| ENat.add_lt_add_iff_right ENat.one_ne_top |>.mp ?_
    rwa [Set.encard_sdiff_singleton_add_one he]

lemma isEdgeConnected_add_one (hk : k ≠ 0) :
    G.IsEdgeConnected (k + 1) ↔ ∀ e, (G.deleteEdges {e}).IsEdgeConnected k := by
  simp [IsEdgeConnected, isEdgeReachable_add_one hk, forall_comm (α := Sym2 _)]

lemma IsBridge.not_isEdgeReachable_two (huv : G.IsBridge s(u, v)) : ¬ G.IsEdgeReachable 2 u v :=
  fun hc ↦ huv <| hc <| Set.encard_singleton _ |>.trans_lt Nat.one_lt_ofNat

/--
An edge is a bridge iff its endpoints are not 2-edge-reachable.

The forward direction of this is true without assuming `u` and `v` are adjacent.
See `IsBridge.not_isEdgeReachable_two`.
-/
lemma isBridge_iff_not_isEdgeReachable_two (huv : G.Adj u v) :
    G.IsBridge s(u, v) ↔ ¬G.IsEdgeReachable 2 u v := by
  refine ⟨fun h ↦ h.not_isEdgeReachable_two, fun hc hr ↦ hc fun s hs₂ ↦ ?_⟩
  by_cases! hs₁ : s.encard ≠ (1 : ℕ)
  · apply G.isEdgeReachable_one.mpr huv.reachable
    exact lt_of_le_of_ne (ENat.lt_natCast_add_one_iff.mp hs₂) hs₁
  obtain ⟨x, rfl⟩ := s.encard_eq_one.mp hs₁
  obtain rfl | hx := eq_or_ne s(u, v) x
  · exact hr
  · exact deleteEdges_adj.mpr ⟨huv, hx⟩ |>.reachable

lemma isEdgeReachable_two : G.IsEdgeReachable 2 u v ↔ ∀ e, (G.deleteEdges {e}).Reachable u v := by
  simp [isEdgeReachable_add_one, ← one_add_one_eq_two]

/-- A graph is 2-edge-connected iff it remains preconnected after removing any edge. -/
lemma isEdgeConnected_two_iff_forall_preconnected :
    G.IsEdgeConnected 2 ↔ ∀ e, (G.deleteEdges {e}).Preconnected := by
  simp [isEdgeConnected_add_one, ← one_add_one_eq_two]

@[deprecated (since := "2026-10-01")]
alias isEdgeConnected_two := isEdgeConnected_two_iff_forall_preconnected

/-- A graph is 2-edge-connected iff it has no bridge. -/
theorem isEdgeConnected_two_iff_forall_not_isBridge : G.IsEdgeConnected 2 ↔ ∀ e, ¬G.IsBridge e := by
  rw [isEdgeConnected_two_iff_forall_preconnected]
  refine ⟨fun h ↦ Sym2.ind (h _ · · |> ·), fun h ↦ Sym2.ind fun x y ↦ ?_⟩
  have : G.Preconnected := (Not.imp_symm .of_not_reachable <| h s(·, ·))
  exact this.connected_deleteEdges_of_not_isBridge (h s(x, y)) |>.preconnected

lemma exists_adj_isEdgeReachable_two (hne : u ≠ v) (h : G.IsEdgeReachable 2 u v) :
    ∃ w : V, G.Adj u w ∧ G.IsEdgeReachable 2 u w := by
  obtain ⟨w, hw⟩ := h.reachable (by simp) |>.exists_isPath
  have : G.Adj u w.snd := Walk.adj_snd (by grind [Walk.not_nil_of_ne])
  refine ⟨w.snd, this, fun s hs ↦ ?_⟩
  by_cases! h' : s = {s(u, w.snd)}
  · subst h'
    refine Reachable.trans (h hs) <| w.tail.toDeleteEdge _ (fun hh ↦ ?_) |>.reachable.symm
    have := hw.tail.eq_snd_of_mem_edges (Sym2.eq_swap ▸ hh)
    simp only [Walk.getVert_tail, Nat.reduceAdd] at this
    simpa using hw.getVert_eq_start_iff_of_not_nil (Walk.not_nil_of_ne hne) |>.mp this.symm
  · refine Walk.reachable <| Walk.cons (deleteEdges_adj.mpr ⟨this, ?_⟩) Walk.nil
    contrapose h'
    refine (Set.subsingleton_iff_singleton h').mp ?_
    exact Set.encard_le_one_iff_subsingleton.mp (Order.le_of_lt_succ hs)

theorem isEdgeReachable_top_iff_forall_finite :
    G.IsEdgeReachable ⊤ u v ↔ ∀ ⦃s⦄, s.Finite → (G.deleteEdges s).Reachable u v := by
  simp_rw [IsEdgeReachable, Set.encard_lt_top_iff]

theorem isEdgeConnected_top_iff_forall_finite :
    G.IsEdgeConnected ⊤ ↔ ∀ ⦃s⦄, s.Finite → (G.deleteEdges s).Preconnected := by
  simp_rw [isEdgeConnected_iff, Set.encard_lt_top_iff]

theorem isEdgeReachable_top_iff_forall_nat :
    G.IsEdgeReachable ⊤ u v ↔ ∀ n : ℕ, G.IsEdgeReachable n u v := by
  refine ⟨fun h _ ↦ h.anti le_top, fun h s hlt ↦ h (s.ncard + 1) ?_⟩
  simp [← Set.encard_lt_top_iff.mp hlt |>.cast_ncard_eq, -Nat.cast_add]

theorem isEdgeConnected_top_iff_forall_nat :
    G.IsEdgeConnected ⊤ ↔ ∀ n : ℕ, G.IsEdgeConnected n := by
  simp_rw [IsEdgeConnected, isEdgeReachable_top_iff_forall_nat]
  exact ⟨fun h n u v ↦ h u v n, fun h u v n ↦ h n u v⟩

/--
The edge reachability number of a graph `G` and two vertices `u`,`v` is the largest `k` for which
`u`,`v` are `k`-edge-reachable
-/
noncomputable def edgeReachability (G : SimpleGraph V) (u v : V) : ℕ∞ :=
  ⨆ (k : ℕ∞) (_ : G.IsEdgeReachable k u v), k

/--
The edge connectivity number of a graph `G` is the largest `k` such that `G` is `k`-edge-connected.
-/
noncomputable def edgeConnectivity (G : SimpleGraph V) : ℕ∞ :=
  ⨆ (k : ℕ∞) (_ : G.IsEdgeConnected k), k

theorem IsEdgeReachable.le_edgeReachability (h : G.IsEdgeReachable k u v) :
    k ≤ G.edgeReachability u v :=
  le_iSup₂_of_le k h le_rfl

theorem IsEdgeConnected.le_edgeConnectivity (h : G.IsEdgeConnected k) : k ≤ G.edgeConnectivity :=
  le_iSup₂_of_le k h le_rfl

theorem Reachable.edgeReachability_ne_zero (h : G.Reachable u v) : G.edgeReachability u v ≠ 0 := by
  simp [← Order.one_le_iff_ne_zero, isEdgeReachable_one.mpr h |>.le_edgeReachability]

theorem Preconnected.edgeConnectivity_ne_zero (h : G.Preconnected) : G.edgeConnectivity ≠ 0 := by
  simp [← Order.one_le_iff_ne_zero, isEdgeConnected_one.mpr h |>.le_edgeConnectivity]

@[simp]
theorem edgeReachability_self : G.edgeReachability v v = ⊤ := by
  simp [edgeReachability]

theorem edgeReachability_comm : G.edgeReachability u v = G.edgeReachability v u := by
  simp [isEdgeReachable_comm, edgeReachability]

@[simp] theorem edgeReachability_eq_top : G.edgeReachability u v = ⊤ ↔ G.IsEdgeReachable ⊤ u v := by
  simp only [edgeReachability, iSup_eq_top]
  refine ⟨fun h ↦ ?_, fun h b h' ↦ ⟨⊤, by simpa [h]⟩⟩
  · rw [isEdgeReachable_top_iff_forall_nat]
    intro n
    have := h n (by simp)
    simp only [lt_iSup_iff, exists_prop] at this
    obtain ⟨p,this⟩ := this
    exact IsEdgeReachable.anti (le_of_lt this.2) this.1

@[simp]
theorem edgeReachability_eq_top_of_subsingleton [Subsingleton V] : G.edgeReachability u v = ⊤ := by
  simp [Subsingleton.elim u v]

@[simp]
theorem edgeConnectivity_eq_top_of_subsingleton [Subsingleton V] : G.edgeConnectivity = ⊤ := by
  simp [edgeConnectivity, IsEdgeConnected]

theorem edgeConnectivity_le_edgeReachability : G.edgeConnectivity ≤ G.edgeReachability u v :=
  iSup₂_le fun _ h ↦ (h u v).le_edgeReachability

theorem edgeReachability_le_degree_left [Fintype <| G.neighborSet u] (huv : u ≠ v) :
    G.edgeReachability u v ≤ G.degree u :=
  iSup₂_le fun _ hk ↦ hk.le_degree_left huv

theorem edgeReachability_le_degree_right [Fintype <| G.neighborSet v] (huv : u ≠ v) :
    G.edgeReachability u v ≤ G.degree v :=
  iSup₂_le fun _ hk ↦ hk.le_degree_right huv

theorem edgeConnectivity_le_degree [Fintype (G.neighborSet u)] [Nontrivial V] :
    G.edgeConnectivity ≤ G.degree u :=
  iSup₂_le fun _ h ↦ IsEdgeConnected.le_degree _ h

theorem edgeConnectivity_le_minDegree [Fintype V] [Nontrivial V] [DecidableRel G.Adj] :
    G.edgeConnectivity ≤ G.minDegree :=
  iSup₂_le fun _ h ↦ h.le_minDegree

/-!
### 2-reachability

In this section, we prove results about 2-connected components of a graph, but without naming them.
-/

namespace Walk
variable {w : G.Walk u v}

private lemma IsTrail.isEdgeReachable_two_of_isEdgeReachable_two_aux (hw : w.IsTrail)
    (huv : G.IsEdgeReachable 2 u v) (huy : x ∈ w.support) : G.IsEdgeReachable 2 u x := by
  classical
  contrapose huy
  obtain ⟨e, he⟩ := by simpa [isEdgeReachable_two] using huy
  have he' : ¬ (G.deleteEdges {e}).Reachable v x := fun hvy ↦
    he <| (isEdgeReachable_two.1 huv _).trans hvy
  exact fun hy ↦ hw.disjoint_edges_takeUntil_dropUntil hy
    ((w.takeUntil x _).mem_edges_of_not_reachable_deleteEdges he)
    (by simpa using (w.dropUntil x _).reverse.mem_edges_of_not_reachable_deleteEdges he')

/-- Vertices of a trail with 2-edge reachable endpoints are 2-edge reachable. -/
lemma IsTrail.isEdgeReachable_two_of_isEdgeReachable_two (hw : w.IsTrail)
    (huv : G.IsEdgeReachable 2 u v) (hx : x ∈ w.support) (hy : y ∈ w.support) :
    G.IsEdgeReachable 2 x y :=
  (hw.isEdgeReachable_two_of_isEdgeReachable_two_aux huv hx).symm.trans
    (hw.isEdgeReachable_two_of_isEdgeReachable_two_aux huv hy)

/-- Vertices of a closed trail are 2-edge reachable. -/
lemma IsTrail.isEdgeReachable_two {w : G.Walk u u} (hw : w.IsTrail) (hx : x ∈ w.support)
    (hy : y ∈ w.support) : G.IsEdgeReachable 2 x y :=
  hw.isEdgeReachable_two_of_isEdgeReachable_two .rfl hx hy

end SimpleGraph.Walk
