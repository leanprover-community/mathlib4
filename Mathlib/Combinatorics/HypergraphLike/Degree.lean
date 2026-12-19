/-
Copyright (c) 2026 Jun Kwon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jun Kwon
-/
module

public import Mathlib.Combinatorics.HypergraphLike.Basic
public import Mathlib.Data.Set.Card.Arithmetic

/-!
# Degree and order of hypergraph-like structures

* `HypergraphLike.edegree` and `HypergraphLike.eorder` count incidences at a vertex or edge in
  `ℕ∞`, with value `⊤` for infinitely many incidences.
* `HypergraphLike.degree` and `HypergraphLike.order` count these incidences in `ℕ`, with value
  zero for infinitely many incidences.

These counts include incidence multiplicity and ignore directedness. In a graph, a loop
contributes two to its vertex's degree, and each edge has order two. Unused vertex and edge labels
have degree and order zero, respectively.
-/

@[expose] public section

open Set Function

namespace HypergraphLike

variable {V I E Gr : Type*} {G : Gr} [HypergraphLike V I E G] {u u' v v' w : V} {i j : I} {e f : E}

/-! ### Extended degree and order -/

/-- The number of incidences of an edge, with value `⊤` for an infinite fiber. -/
noncomputable def eorder (G : Gr) [HypergraphLike V I E G] (e : E) : ℕ∞ := (edgeFiber G e).encard

/-- The number of incidences attached to a vertex, with value `⊤` for an infinite fiber. -/
noncomputable def edegree (G : Gr) [HypergraphLike V I E G] (v : V) : ℕ∞ := (vertexFiber G v).encard

lemma edegree_eq_zero : edegree G v = 0 ↔ incEdges G v = ∅ := by
  simp [edegree, incEdges_eq_empty]

lemma edegree_pos : 0 < edegree G v ↔ (incEdges G v).Nonempty := by
  simp [edegree, incEdges_nonempty]

@[simp]
lemma edegree_of_notMem_verts (hv : v ∉ V(G)) : edegree G v = 0 :=
  edegree_eq_zero.mpr (incEdges_of_notMem_verts hv)

lemma edegree_attach_pos [Nonempty V] (hi : i ∈ I(G)) : 0 < edegree G (attach G i) := by
  rw [edegree, encard_pos]
  exact ⟨i, mem_vertexFiber.mpr ⟨hi, rfl⟩⟩

@[grind! →]
lemma mem_verts_of_edegree_pos (h : 0 < edegree G v) : v ∈ V(G) :=
  (edegree_pos.mp h).elim fun _ he ↦ mem_verts_of_mem_incEdges he

lemma edegree_le_encard_incs : edegree G v ≤ I(G).encard := encard_mono vertexFiber_subset_incs

@[simp]
lemma edegree_lt_top_iff : edegree G v < ⊤ ↔ (vertexFiber G v).Finite := by
  rw [edegree, encard_lt_top_iff]

@[simp]
lemma edegree_eq_top_iff : edegree G v = ⊤ ↔ (vertexFiber G v).Infinite := by
  rw [edegree, encard_eq_top_iff]

lemma edegree_lt_top_of_finite (hI : I(G).Finite := by toFinite_tac) :
    edegree G v < ⊤ :=
  edegree_lt_top_iff.mpr (hI.subset vertexFiber_subset_incs)

lemma attach_surjOn_iff [Nonempty V] :
    SurjOn (attach G) I(G) V(G) ↔ ∀ v ∈ V(G), 0 < edegree G v := by
  simp only [SurjOn, subset_def, mem_image, edegree, encard_pos, nonempty_def, mem_vertexFiber]

lemma attach_image_incs_of_edegree_pos [Nonempty V] (h : ∀ v ∈ V(G), 0 < edegree G v) :
    attach G '' I(G) = V(G) :=
  (image_subset_iff.mpr fun _ hi ↦ attach_mem_verts hi).antisymm (attach_surjOn_iff.mpr h)

lemma attach_preimage_singleton_injOn [Nonempty V] (h : ∀ v ∈ V(G), 0 < edegree G v) :
    InjOn (fun v ↦ attach G ⁻¹' {v}) V(G) := by
  intro v hv w hw hvw
  obtain ⟨i, hi⟩ := encard_pos.mp <| h v hv
  have hi := (mem_vertexFiber.mp hi).2
  exact hi.symm.trans ((congrArg (fun s : Set I ↦ i ∈ s) hvw).mp hi)

lemma eorder_eq_zero : eorder G e = 0 ↔ incVerts G e = ∅ := by
  simp [eorder, incVerts_eq_empty]

lemma eorder_pos : 0 < eorder G e ↔ (incVerts G e).Nonempty := by
  simp [eorder, incVerts_nonempty]

@[simp]
lemma eorder_of_notMem_edges (he : e ∉ E(G)) : eorder G e = 0 :=
  eorder_eq_zero.mpr (incVerts_of_notMem_edges he)

lemma eorder_edgeMap_pos [Nonempty E] (hi : i ∈ I(G)) : 0 < eorder G (edgeMap G i) := by
  rw [eorder, encard_pos]
  exact ⟨i, mem_edgeFiber.mpr ⟨hi, rfl⟩⟩

@[grind! →]
lemma mem_edges_of_eorder_pos (h : 0 < eorder G e) : e ∈ E(G) :=
  (eorder_pos.mp h).elim fun _ hv ↦ mem_edges_of_mem_incVerts hv

lemma eorder_le_encard_incs : eorder G e ≤ I(G).encard :=
  encard_mono edgeFiber_subset_incs

@[simp]
lemma eorder_lt_top_iff : eorder G e < ⊤ ↔ (edgeFiber G e).Finite := by
  rw [eorder, encard_lt_top_iff]

@[simp]
lemma eorder_eq_top_iff : eorder G e = ⊤ ↔ (edgeFiber G e).Infinite := by
  rw [eorder, encard_eq_top_iff]

lemma eorder_lt_top_of_finite (hI : I(G).Finite := by toFinite_tac) :
    eorder G e < ⊤ :=
  eorder_lt_top_iff.mpr (hI.subset edgeFiber_subset_incs)

lemma edgeMap_surjOn_iff [Nonempty E] :
    SurjOn (edgeMap G) I(G) E(G) ↔ ∀ e ∈ E(G), 0 < eorder G e := by
  simp only [SurjOn, subset_def, mem_image, eorder, encard_pos, nonempty_def, mem_edgeFiber]

lemma edgeMap_image_incs_of_eorder_pos [Nonempty E] (h : ∀ e ∈ E(G), 0 < eorder G e) :
    edgeMap G '' I(G) = E(G) :=
  (image_subset_iff.mpr fun _ hi ↦ edgeMap_mem_edges hi).antisymm (edgeMap_surjOn_iff.mpr h)

lemma edgeMap_preimage_singleton_injOn [Nonempty E] (h : ∀ e ∈ E(G), 0 < eorder G e) :
    InjOn (fun e ↦ edgeMap G ⁻¹' {e}) E(G) := by
  intro e he f hf hef
  obtain ⟨i, hi⟩ := encard_pos.mp <| h e he
  have hi := (mem_edgeFiber.mp hi).2
  exact hi.symm.trans ((congrArg (fun s : Set I ↦ i ∈ s) hef).mp hi)

lemma IsLink.edegree_pos_left (h : u ~[G; e] v) : 0 < edegree G u :=
  edegree_pos.mpr ⟨e, h.mem_incEdges_left⟩

lemma IsLink.edegree_pos_right (h : u ~[G; e] v) : 0 < edegree G v :=
  edegree_pos.mpr ⟨e, h.mem_incEdges_right⟩

lemma Adj.edegree_pos_left (h : u ~[G] v) : 0 < edegree G u :=
  h.elim fun _ he ↦ he.edegree_pos_left

lemma Adj.edegree_pos_right (h : u ~[G] v) : 0 < edegree G v :=
  h.elim fun _ he ↦ he.edegree_pos_right

@[grind! .]
lemma IsLink.one_lt_eorder (h : u ~[G; e] v) : 1 < eorder G e := by
  obtain ⟨i, j, hij, hi, hj, rfl, heq, rfl, rfl⟩ := h
  rw [eorder, one_lt_encard_iff]
  refine ⟨i, j, ?_, ?_, hij⟩ <;> grind [edgeFiber]

lemma IsLink.incVerts_eq_of_eorder_eq_two (h : u ~[G; e] v) (ho : eorder G e = 2) :
    incVerts G e = {u, v} := by
  obtain ⟨a, b, hab, hf⟩ := encard_eq_two.mp ho
  have : Nonempty V := ⟨u⟩
  have : Nonempty E := ⟨e⟩
  simp only [edgeFiber, val_edgeMap', Set.ext_iff, mem_image, mem_ofPred_eq, Subtype.exists,
    exists_and_left, exists_prop, exists_eq_right_right, mem_insert_iff, mem_singleton_iff] at hf
  refine subset_antisymm (fun w hw ↦ ?_) (by grind)
  obtain ⟨i, j, hij, hi, hj, rfl, hje, rfl, rfl⟩ := isLink_iff_exists_incidence.mp h
  obtain ⟨k, hk, hki, rfl⟩ := mem_incVerts_iff_exists_incidence.mp hw
  obtain rfl | rfl : k = i ∨ k = j := (by grind) <;> simp

lemma IsLink.eq_or_eq_of_isLink_of_eorder_eq_two (h : u ~[G; e] v) (h' : u' ~[G; e] v')
    (ho : eorder G e = 2) : u = u' ∧ v = v' ∨ u = v' ∧ v = u' :=
  pair_eq_pair_iff.mp
    <| (h.incVerts_eq_of_eorder_eq_two ho).symm.trans (h'.incVerts_eq_of_eorder_eq_two ho)

lemma IsLink.right_unique_of_eorder_eq_two (h : u ~[G; e] v) (h' : u ~[G; e] w)
    (ho : eorder G e = 2) : v = w := by
  grind [h.eq_or_eq_of_isLink_of_eorder_eq_two h' ho]

grind_pattern IsLink.right_unique_of_eorder_eq_two => u ~[G; e] v, u ~[G; e] w where
  v =/= w
  guard eorder G e = 2

lemma IsLink.left_unique_of_eorder_eq_two (h : u ~[G; e] w) (h' : v ~[G; e] w)
    (ho : eorder G e = 2) : u = v := by
  grind [h.eq_or_eq_of_isLink_of_eorder_eq_two h' ho]

grind_pattern IsLink.left_unique_of_eorder_eq_two => u ~[G; e] w, v ~[G; e] w where
  u =/= v
  guard eorder G e = 2

lemma encard_incVerts_le_eorder : (incVerts G e).encard ≤ eorder G e := by
  obtain _ | _ := isEmpty_or_nonempty V
  · simp [eq_empty_of_isEmpty]
  rw [incVerts_eq_image]
  exact encard_image_le _ _

lemma encard_incEdges_le_edegree : (incEdges G v).encard ≤ edegree G v := by
  obtain _ | _ := isEmpty_or_nonempty E
  · simp [eq_empty_of_isEmpty]
  rw [incEdges_eq_image]
  exact encard_image_le _ _

lemma edegree_pos_iff_exists_mem_incVerts : 0 < edegree G v ↔ ∃ e, v ∈ incVerts G e := by
  simp only [edegree_pos, nonempty_def, mem_incEdges]

lemma edegree_eq_zero_iff_forall_notMem_incVerts : edegree G v = 0 ↔ ∀ e, v ∉ incVerts G e := by
  simp only [edegree_eq_zero, eq_empty_iff_forall_notMem, mem_incEdges]

lemma eorder_pos_iff_exists_mem_incEdges : 0 < eorder G e ↔ ∃ v, e ∈ incEdges G v := by
  simp only [eorder_pos, nonempty_def, mem_incEdges]

lemma eorder_eq_zero_iff_forall_notMem_incEdges : eorder G e = 0 ↔ ∀ v, e ∉ incEdges G v := by
  simp only [eorder_eq_zero, eq_empty_iff_forall_notMem, mem_incEdges]

lemma edegree_eq_zero_of_incs_eq_empty (hI : I(G) = ∅) : edegree G v = 0 := by
  simpa [hI] using edegree_le_encard_incs (G := G) (v := v)

lemma eorder_eq_zero_of_incs_eq_empty (hI : I(G) = ∅) : eorder G e = 0 := by
  simpa [hI] using eorder_le_encard_incs (G := G) (e := e)

/-! ### Counting incidences in `ℕ∞` -/

/-- Summing degrees over a finite vertex set counts all incidences.
For an infinite vertex set, the analogous identity uses an infinite sum (`∑'`). -/
lemma sum_edegree (G : Gr) [HypergraphLike V I E G] [Fintype V(G)] :
    ∑ v : V(G), edegree G (v : V) = I(G).encard := by
  simpa only [iUnion_subtype, biUnion_vertexFiber, edegree, finsum_eq_sum_of_fintype] using
    (encard_iUnion_of_finite (ι := V(G))
      ((pairwise_disjoint_vertexFiber G).comp_of_injective Subtype.val_injective)).symm

/-- Summing orders over a finite edge set counts all incidences.
For an infinite edge set, the analogous identity uses an infinite sum (`∑'`). -/
lemma sum_eorder (G : Gr) [HypergraphLike V I E G] [Fintype E(G)] :
    ∑ e : E(G), eorder G (e : E) = I(G).encard := by
  simpa only [iUnion_subtype, biUnion_edgeFiber, eorder, finsum_eq_sum_of_fintype] using
    (encard_iUnion_of_finite (ι := E(G))
      ((pairwise_disjoint_edgeFiber G).comp_of_injective Subtype.val_injective)).symm

/-- The degree sum equals the edge order sum when both indexing sets are finite.
For arbitrary vertex and edge sets, the analogous identity uses infinite sums (`∑'`). -/
lemma sum_edegree_eq_sum_eorder (G : Gr) [HypergraphLike V I E G] [Fintype V(G)] [Fintype E(G)] :
    ∑ v : V(G), edegree G (v : V) = ∑ e : E(G), eorder G (e : E) :=
  (sum_edegree G).trans (sum_eorder G).symm

/-! ### Natural-number degree and order -/

/-- The number of incidences of an edge. Returns zero for an infinite fiber. -/
noncomputable def order (G : Gr) [HypergraphLike V I E G] (e : E) : ℕ := (eorder G e).toNat

/-- The number of incidences attached to a vertex. Returns zero for an infinite fiber. -/
noncomputable def degree (G : Gr) [HypergraphLike V I E G] (v : V) : ℕ := (edegree G v).toNat

@[simp]
lemma toNat_eorder : (eorder G e).toNat = order G e := rfl

@[simp]
lemma toNat_edegree : (edegree G v).toNat = degree G v := rfl

lemma order_eq_ncard_edgeFiber (G : Gr) [HypergraphLike V I E G] :
    order G e = (edgeFiber G e).ncard := by
  rw [order, eorder, ncard_def]

lemma degree_eq_ncard_vertexFiber (G : Gr) [HypergraphLike V I E G] :
    degree G v = (vertexFiber G v).ncard := by
  rw [degree, edegree, ncard_def]

@[simp]
lemma natCast_order (he : (edgeFiber G e).Finite := by toFinite_tac) : order G e = eorder G e := by
  rw [order_eq_ncard_edgeFiber, eorder, he.cast_ncard_eq]

@[simp]
lemma natCast_degree (hv : (vertexFiber G v).Finite := by toFinite_tac) :
    degree G v = edegree G v := by
  rw [degree_eq_ncard_vertexFiber, edegree, hv.cast_ncard_eq]

@[simp]
lemma natCast_order_of_finite [Finite (edgeFiber G e)] : order G e = eorder G e := natCast_order

@[simp]
lemma natCast_degree_of_finite [Finite (vertexFiber G v)] : degree G v = edegree G v :=
  natCast_degree

@[simp]
lemma order_eq_zero_of_infinite (he : (edgeFiber G e).Infinite) : order G e = 0 := by
  rw [order_eq_ncard_edgeFiber, he.ncard]

@[simp]
lemma degree_eq_zero_of_infinite (hv : (vertexFiber G v).Infinite) : degree G v = 0 := by
  rw [degree_eq_ncard_vertexFiber, hv.ncard]

@[grind! →]
lemma finite_vertexFiber_of_degree_pos (h : 0 < degree G v) : (vertexFiber G v).Finite :=
  finite_of_ncard_pos ((degree_eq_ncard_vertexFiber G) ▸ h)

@[grind! →]
lemma finite_edgeFiber_of_order_pos (h : 0 < order G e) : (edgeFiber G e).Finite :=
  finite_of_ncard_pos ((order_eq_ncard_edgeFiber G) ▸ h)

@[simp]
lemma degree_eq_zero (hv : (vertexFiber G v).Finite := by toFinite_tac) :
    degree G v = 0 ↔ incEdges G v = ∅ := by
  rw [degree_eq_ncard_vertexFiber, ncard_eq_zero hv, incEdges_eq_empty]

@[simp]
lemma degree_pos (hv : (vertexFiber G v).Finite := by toFinite_tac) :
    0 < degree G v ↔ (incEdges G v).Nonempty := by
  rw [degree_eq_ncard_vertexFiber, ncard_pos hv, incEdges_nonempty]

@[simp]
lemma degree_of_notMem_verts (hv : v ∉ V(G)) : degree G v = 0 := by
  simp [degree, edegree_of_notMem_verts hv]

lemma degree_attach_pos [Nonempty V] (hi : i ∈ I(G))
    (hv : (vertexFiber G (attach G i)).Finite := by toFinite_tac) : 0 < degree G (attach G i) := by
  rw [degree_eq_ncard_vertexFiber, ncard_pos hv]
  exact ⟨i, mem_vertexFiber.mpr ⟨hi, rfl⟩⟩

@[grind! →]
lemma mem_verts_of_degree_pos (h : 0 < degree G v) : v ∈ V(G) :=
  ((degree_pos (finite_vertexFiber_of_degree_pos h)).mp h).elim
    fun _ he ↦ mem_verts_of_mem_incEdges he

lemma degree_le_ncard_incs (hI : I(G).Finite := by toFinite_tac) : degree G v ≤ I(G).ncard := by
  rw [degree_eq_ncard_vertexFiber]
  exact ncard_le_ncard vertexFiber_subset_incs hI

@[simp]
lemma order_eq_zero (he : (edgeFiber G e).Finite := by toFinite_tac) :
    order G e = 0 ↔ incVerts G e = ∅ := by
  rw [order_eq_ncard_edgeFiber, ncard_eq_zero he, incVerts_eq_empty]

@[simp]
lemma order_pos (he : (edgeFiber G e).Finite := by toFinite_tac) :
    0 < order G e ↔ (incVerts G e).Nonempty := by
  rw [order_eq_ncard_edgeFiber, ncard_pos he, incVerts_nonempty]

@[simp]
lemma order_of_notMem_edges (he : e ∉ E(G)) : order G e = 0 := by
  simp [order, eorder_of_notMem_edges he]

lemma order_edgeMap_pos [Nonempty E] (hi : i ∈ I(G))
    (he : (edgeFiber G (edgeMap G i)).Finite := by toFinite_tac) : 0 < order G (edgeMap G i) := by
  rw [order_eq_ncard_edgeFiber, ncard_pos he]
  exact ⟨i, mem_edgeFiber.mpr ⟨hi, rfl⟩⟩

@[grind! →]
lemma mem_edges_of_order_pos (h : 0 < order G e) : e ∈ E(G) :=
  ((order_pos (finite_edgeFiber_of_order_pos h)).mp h).elim fun _ hv ↦ mem_edges_of_mem_incVerts hv

lemma order_le_ncard_incs (hI : I(G).Finite := by toFinite_tac) : order G e ≤ I(G).ncard := by
  rw [order_eq_ncard_edgeFiber]
  exact ncard_le_ncard edgeFiber_subset_incs hI

lemma attach_image_incs_of_degree_pos [Nonempty V] (h : ∀ v ∈ V(G), 0 < degree G v) :
    attach G '' I(G) = V(G) := by
  apply attach_image_incs_of_edegree_pos
  intro v hv
  rw [← natCast_degree (finite_vertexFiber_of_degree_pos (h v hv))]
  simpa only [Nat.cast_zero] using ENat.natCast_lt_natCast.mpr (h v hv)

lemma attach_preimage_singleton_injOn_of_degree_pos [Nonempty V] (h : ∀ v ∈ V(G), 0 < degree G v) :
    InjOn (fun v ↦ attach G ⁻¹' {v}) V(G) := by
  apply attach_preimage_singleton_injOn
  intro v hv
  rw [← natCast_degree (finite_vertexFiber_of_degree_pos (h v hv))]
  simpa only [Nat.cast_zero] using ENat.natCast_lt_natCast.mpr (h v hv)

lemma edgeMap_image_incs_of_order_pos [Nonempty E] (h : ∀ e ∈ E(G), 0 < order G e) :
    edgeMap G '' I(G) = E(G) := by
  apply edgeMap_image_incs_of_eorder_pos
  intro e he
  rw [← natCast_order (finite_edgeFiber_of_order_pos (h e he))]
  simpa only [Nat.cast_zero] using ENat.natCast_lt_natCast.mpr (h e he)

lemma edgeMap_preimage_singleton_injOn_of_order_pos [Nonempty E]
    (h : ∀ e ∈ E(G), 0 < order G e) : InjOn (fun e ↦ edgeMap G ⁻¹' {e}) E(G) := by
  apply edgeMap_preimage_singleton_injOn
  intro e he
  rw [← natCast_order (finite_edgeFiber_of_order_pos (h e he))]
  simpa only [Nat.cast_zero] using ENat.natCast_lt_natCast.mpr (h e he)

lemma degree_pos_iff_exists_mem_incVerts (hv : (vertexFiber G v).Finite := by toFinite_tac) :
    0 < degree G v ↔ ∃ e, v ∈ incVerts G e := by
  simp only [degree_pos hv, nonempty_def, mem_incEdges]

lemma degree_eq_zero_iff_forall_notMem_incVerts (hv : (vertexFiber G v).Finite := by toFinite_tac) :
    degree G v = 0 ↔ ∀ e, v ∉ incVerts G e := by
  simp only [degree_eq_zero hv, eq_empty_iff_forall_notMem, mem_incEdges]

lemma order_pos_iff_exists_mem_incEdges (he : (edgeFiber G e).Finite := by toFinite_tac) :
    0 < order G e ↔ ∃ v, e ∈ incEdges G v := by
  simp only [order_pos he, nonempty_def, mem_incEdges]

lemma order_eq_zero_iff_forall_notMem_incEdges (he : (edgeFiber G e).Finite := by toFinite_tac) :
    order G e = 0 ↔ ∀ v, e ∉ incEdges G v := by
  simp only [order_eq_zero he, eq_empty_iff_forall_notMem, mem_incEdges]

lemma degree_eq_zero_of_incs_eq_empty (hI : I(G) = ∅) : degree G v = 0 := by
  simp [degree, edegree_eq_zero_of_incs_eq_empty hI]

lemma order_eq_zero_of_incs_eq_empty (hI : I(G) = ∅) : order G e = 0 := by
  simp [order, eorder_eq_zero_of_incs_eq_empty hI]

lemma IsLink.degree_pos_left (h : u ~[G; e] v)
    (hu : (vertexFiber G u).Finite := by toFinite_tac) : 0 < degree G u :=
  (degree_pos hu).mpr ⟨e, h.mem_incEdges_left⟩

lemma IsLink.degree_pos_right (h : u ~[G; e] v)
    (hv : (vertexFiber G v).Finite := by toFinite_tac) : 0 < degree G v :=
  (degree_pos hv).mpr ⟨e, h.mem_incEdges_right⟩

lemma Adj.degree_pos_left (h : u ~[G] v)
    (hu : (vertexFiber G u).Finite := by toFinite_tac) : 0 < degree G u :=
  h.elim fun _ he ↦ he.degree_pos_left hu

lemma Adj.degree_pos_right (h : u ~[G] v)
    (hv : (vertexFiber G v).Finite := by toFinite_tac) : 0 < degree G v :=
  h.elim fun _ he ↦ he.degree_pos_right hv

lemma IsLink.one_lt_order (h : u ~[G; e] v) (he : (edgeFiber G e).Finite := by toFinite_tac) :
    1 < order G e := by
  rw [← Nat.cast_lt (α := ℕ∞), Nat.cast_one, natCast_order he]
  exact h.one_lt_eorder

lemma IsLink.incVerts_eq_of_order_eq_two (h : u ~[G; e] v) (ho : order G e = 2) :
    incVerts G e = {u, v} :=
  h.incVerts_eq_of_eorder_eq_two <| (ENat.toNat_eq_iff (by decide)).mp ho

lemma IsLink.eq_or_eq_of_isLink_of_order_eq_two (h : u ~[G; e] v) (h' : u' ~[G; e] v')
    (ho : order G e = 2) : u = u' ∧ v = v' ∨ u = v' ∧ v = u' :=
  h.eq_or_eq_of_isLink_of_eorder_eq_two h' <| (ENat.toNat_eq_iff (by decide)).mp ho

lemma IsLink.right_unique_of_order_eq_two (h : u ~[G; e] v) (h' : u ~[G; e] w)
    (ho : order G e = 2) : v = w :=
  h.right_unique_of_eorder_eq_two h' <| (ENat.toNat_eq_iff (by decide)).mp ho

grind_pattern IsLink.right_unique_of_order_eq_two => u ~[G; e] v, u ~[G; e] w where
  v =/= w
  guard order G e = 2

lemma IsLink.left_unique_of_order_eq_two (h : u ~[G; e] w) (h' : v ~[G; e] w) (ho : order G e = 2) :
    u = v :=
  h.left_unique_of_eorder_eq_two h' <| (ENat.toNat_eq_iff (by decide)).mp ho

grind_pattern IsLink.left_unique_of_order_eq_two => u ~[G; e] w, v ~[G; e] w where
  u =/= v
  guard order G e = 2

lemma ncard_incVerts_le_order (he : (edgeFiber G e).Finite := by toFinite_tac) :
    (incVerts G e).ncard ≤ order G e := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_order he]
  exact (ncard_le_encard _).trans encard_incVerts_le_eorder

lemma ncard_incEdges_le_degree (hv : (vertexFiber G v).Finite := by toFinite_tac) :
    (incEdges G v).ncard ≤ degree G v := by
  rw [← Nat.cast_le (α := ℕ∞), natCast_degree hv]
  exact (ncard_le_encard _).trans encard_incEdges_le_edegree

/-! ### Counting incidences in `ℕ` -/

/-- Summing degrees over a finite vertex set counts all incidences, provided there are finitely
many incidences. -/
lemma sum_degree (G : Gr) [HypergraphLike V I E G] [Fintype V(G)]
    (hI : I(G).Finite := by toFinite_tac) : ∑ v : V(G), degree G (v : V) = I(G).ncard := by
  simpa only [iUnion_subtype, biUnion_vertexFiber, ← degree_eq_ncard_vertexFiber,
    finsum_eq_sum_of_fintype] using (ncard_iUnion_of_finite (ι := V(G))
      (fun _ ↦ hI.subset vertexFiber_subset_incs)
      ((pairwise_disjoint_vertexFiber G).comp_of_injective Subtype.val_injective)).symm

/-- Summing orders over a finite edge set counts all incidences when the incidence set is finite. -/
lemma sum_order (G : Gr) [HypergraphLike V I E G] [Fintype E(G)]
    (hI : I(G).Finite := by toFinite_tac) : ∑ e : E(G), order G (e : E) = I(G).ncard := by
  simpa only [iUnion_subtype, biUnion_edgeFiber, ← order_eq_ncard_edgeFiber,
    finsum_eq_sum_of_fintype] using (ncard_iUnion_of_finite (ι := E(G))
      (fun _ ↦ hI.subset edgeFiber_subset_incs)
      ((pairwise_disjoint_edgeFiber G).comp_of_injective Subtype.val_injective)).symm

/-- The degree sum equals the edge order sum when the vertex, edge, and incidence sets are finite.
-/
lemma sum_degree_eq_sum_order (G : Gr) [HypergraphLike V I E G] [Fintype V(G)] [Fintype E(G)]
    (hI : I(G).Finite := by toFinite_tac) :
    ∑ v : V(G), degree G (v : V) = ∑ e : E(G), order G (e : E) :=
  (sum_degree G hI).trans (sum_order G hI).symm

/-! ### Uniformity and regularity -/

/-- Every edge has order `k`, counting incidences with multiplicity. Every infinite incidence
count is represented by `⊤`. -/
def IsUniform (G : Gr) [HypergraphLike V I E G] (k : ℕ∞) : Prop := ∀ {e}, e ∈ E(G) → eorder G e = k

/-- Every vertex has degree `k`, counting incidences with multiplicity. Every infinite incidence
count is represented by `⊤`. -/
def IsRegular (G : Gr) [HypergraphLike V I E G] (k : ℕ∞) : Prop := ∀ {v}, v ∈ V(G) → edegree G v = k

lemma isUniform_natCast_iff {k : ℕ} :
    IsUniform G (k : ℕ∞) ↔ ∀ e ∈ E(G), (edgeFiber G e).Finite ∧ order G e = k :=
  forall₂_congr fun _ _ ↦ encard_eq_coe_iff_finite_ncard_eq

lemma isRegular_natCast_iff {k : ℕ} :
    IsRegular G (k : ℕ∞) ↔ ∀ v ∈ V(G), (vertexFiber G v).Finite ∧ degree G v = k :=
  forall₂_congr fun _ _ ↦ encard_eq_coe_iff_finite_ncard_eq

variable {k l : ℕ∞}

lemma IsUniform.eq_of_nonempty (hk : IsUniform G k) (hl : IsUniform G l) (hE : E(G).Nonempty) :
    k = l := hE.elim fun _ he ↦ (hk he).symm.trans (hl he)

lemma IsRegular.eq_of_nonempty (hk : IsRegular G k) (hl : IsRegular G l) (hV : V(G).Nonempty) :
    k = l := hV.elim fun _ hv ↦ (hk hv).symm.trans (hl hv)

lemma isUniform_of_edges_eq_empty (hE : E(G) = ∅) : IsUniform G k := by
  simp [IsUniform, hE]

lemma isRegular_of_verts_eq_empty (hV : V(G) = ∅) : IsRegular G k := by
  simp [IsRegular, hV]

@[simp]
lemma isUniform_zero : IsUniform G 0 ↔ I(G) = ∅ := by
  simp only [IsUniform, eorder, encard_eq_zero, ← iUnion_eq_empty, biUnion_edgeFiber]

@[simp]
lemma isRegular_zero : IsRegular G 0 ↔ I(G) = ∅ := by
  simp only [IsRegular, edegree, encard_eq_zero, ← iUnion_eq_empty, biUnion_vertexFiber]

lemma IsUniform.encard_incs (h : IsUniform G k) : I(G).encard = k * E(G).encard := by
  obtain hE | hE := E(G).finite_or_infinite
  · let := hE.fintype
    rw [← sum_eorder G, Finset.sum_congr rfl (fun e _ ↦ h e.property), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, coe_fintypeCard, mul_comm]
  obtain rfl | hk := eq_or_ne k 0
  · simp [isUniform_zero.mp h]
  have : Nonempty E := hE.nonempty.to_type
  rw [hE.encard_eq, ENat.mul_top hk, encard_eq_top_iff]
  exact fun hI ↦ hE (hI.of_surjOn _ (edgeMap_surjOn_iff.mpr fun e he ↦
    (h he).symm ▸ pos_iff_ne_zero.mpr hk))

lemma IsRegular.encard_incs (h : IsRegular G k) : I(G).encard = k * V(G).encard := by
  obtain hV | hV := V(G).finite_or_infinite
  · let := hV.fintype
    rw [← sum_edegree G, Finset.sum_congr rfl (fun v _ ↦ h v.property), Finset.sum_const,
      Finset.card_univ, nsmul_eq_mul, coe_fintypeCard, mul_comm]
  obtain rfl | hk := eq_or_ne k 0
  · simp [isRegular_zero.mp h]
  have : Nonempty V := hV.nonempty.to_type
  rw [hV.encard_eq, ENat.mul_top hk, encard_eq_top_iff]
  exact fun hI ↦ hV (hI.of_surjOn _ (attach_surjOn_iff.mpr fun v hv ↦
    (h hv).symm ▸ pos_iff_ne_zero.mpr hk))

lemma IsRegular.mul_encard_verts_eq (hr : IsRegular G l) (hk : IsUniform G k) :
    l * V(G).encard = k * E(G).encard :=
  hr.encard_incs.symm.trans hk.encard_incs

lemma IsUniform.ncard_incs {k : ℕ} (h : IsUniform G k) : I(G).ncard = k * E(G).ncard := by
  simpa only [ncard_def, ENat.toNat_mul, ENat.toNat_natCast] using congrArg ENat.toNat h.encard_incs

lemma IsRegular.ncard_incs {k : ℕ} (h : IsRegular G k) : I(G).ncard = k * V(G).ncard := by
  simpa only [ncard_def, ENat.toNat_mul, ENat.toNat_natCast] using congrArg ENat.toNat h.encard_incs

lemma IsRegular.mul_ncard_verts_eq {r k : ℕ} (hr : IsRegular G r) (hk : IsUniform G k) :
    r * V(G).ncard = k * E(G).ncard :=
  hr.ncard_incs.symm.trans hk.ncard_incs

end HypergraphLike
