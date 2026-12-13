/-
Copyright (c) 2020 Kyle Miller. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kyle Miller
-/
module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Data.ZMod.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Degree-sum formula and handshaking lemma

The degree-sum formula is that the sum of the degrees of the vertices in
a finite graph is equal to twice the number of edges.  The handshaking lemma,
a corollary, is that the number of odd-degree vertices is even.

## Main definitions

* `SimpleGraph.sum_degrees_eq_twice_card_edges` is the degree-sum formula.
* `SimpleGraph.even_card_odd_degree_vertices` is the handshaking lemma.
* `SimpleGraph.odd_card_odd_degree_vertices_ne` is that the number of odd-degree
  vertices different from a given odd-degree vertex is odd.
* `SimpleGraph.exists_ne_odd_degree_of_exists_odd_degree` is that the existence of an
  odd-degree vertex implies the existence of another one.

## Implementation notes

We give a combinatorial proof by using the facts that (1) the map from
darts to vertices is such that each fiber has cardinality the degree
of the corresponding vertex and that (2) the map from darts to edges is 2-to-1.

## Tags

simple graphs, sums, degree-sum formula, handshaking lemma
-/

public section

assert_not_exists Field TwoSidedIdeal

open Finset

namespace SimpleGraph

universe u

variable {V : Type u} (G : SimpleGraph V)

section DegreeSum

variable [Fintype V] [DecidableRel G.Adj]

theorem dart_fst_fiber [DecidableEq V] (v : V) :
    ({d : G.Dart | d.fst = v} : Finset _) = univ.image (G.dartOfNeighborSet v) := by
  ext d
  simp only [mem_image, true_and, mem_filter, SetCoe.exists, mem_univ]
  constructor
  · rintro rfl
    exact ⟨_, d.adj, by ext <;> rfl⟩
  · rintro ⟨e, he, rfl⟩
    rfl

theorem dart_fst_fiber_card_eq_degree [DecidableEq V] (v : V) :
    #{d : G.Dart | d.fst = v} = G.degree v := by
  simpa only [dart_fst_fiber, Finset.card_univ, card_neighborSet_eq_degree] using
    card_image_of_injective univ (G.dartOfNeighborSet_injective v)

theorem dart_card_eq_sum_degrees : Fintype.card G.Dart = ∑ v, G.degree v := by
  have := Classical.decEq V
  simp only [← card_univ, ← dart_fst_fiber_card_eq_degree]
  exact card_eq_sum_card_fiberwise (by simp)

variable {G} in
theorem Dart.edge_fiber [DecidableEq V] (d : G.Dart) :
    ({d' : G.Dart | d'.edge = d.edge} : Finset _) = {d, d.symm} :=
  Finset.ext fun d' => by simpa using dart_edge_eq_iff d' d

theorem dart_edge_fiber_card [DecidableEq V] (e : Sym2 V) (h : e ∈ G.edgeSet) :
    #{d : G.Dart | d.edge = e} = 2 := by
  obtain ⟨v, w⟩ := e
  let d : G.Dart := ⟨(v, w), h⟩
  convert! congr(card $d.edge_fiber)
  rw [card_insert_of_notMem, card_singleton]
  rw [mem_singleton]
  exact d.symm_ne.symm

theorem dart_card_eq_twice_card_edges : Fintype.card G.Dart = 2 * #G.edgeFinset := by
  classical
  rw [← card_univ]
  rw [@card_eq_sum_card_fiberwise _ _ _ Dart.edge _ G.edgeFinset fun d _h =>
      by rw [mem_coe, mem_edgeFinset]; apply Dart.edge_mem]
  rw [← mul_comm, sum_const_nat]
  intro e h
  apply G.dart_edge_fiber_card e
  rwa [← mem_edgeFinset]

/-- The degree-sum formula.  This is also known as the handshaking lemma, which might
more specifically refer to `SimpleGraph.even_card_odd_degree_vertices`. -/
theorem sum_degrees_eq_twice_card_edges : ∑ v, G.degree v = 2 * #G.edgeFinset :=
  G.dart_card_eq_sum_degrees.symm.trans G.dart_card_eq_twice_card_edges

lemma two_mul_card_edgeFinset : 2 * #G.edgeFinset = #(univ.filter fun (x, y) ↦ G.Adj x y) := by
  rw [← dart_card_eq_twice_card_edges, ← card_univ]
  refine card_bij' (fun d _ ↦ (d.fst, d.snd)) (fun xy h ↦ ⟨xy, (mem_filter.1 h).2⟩) ?_ ?_ ?_ ?_
    <;> simp

/--
The degree-sum formula only counting over the vertices that form edges.

See `SimpleGraph.sum_degrees_eq_twice_card_edges` for the general version.
-/
theorem sum_degrees_support_eq_twice_card_edges :
    ∑ v ∈ G.support, G.degree v = 2 * #G.edgeFinset := by
  classical
  simp_rw [← sum_degrees_eq_twice_card_edges,
    ← sum_add_sum_compl G.support.toFinset, left_eq_add]
  apply Finset.sum_eq_zero
  intro v hv
  rw [degree_eq_zero_iff_notMem_support]
  rwa [mem_compl, Set.mem_toFinset] at hv

variable {G} {d : ℕ}

/--
The degree-sum formula for a `d`-regular graph: the number of vertices times `d` is twice
the number of edges.
-/
theorem IsRegularOfDegree.fintypeCard_mul_eq_two_mul_card_edgeFinset
    (hd : G.IsRegularOfDegree d) : Fintype.card V * d = 2 * #G.edgeFinset := by
  simp [← sum_degrees_eq_twice_card_edges, hd.degree_eq]

theorem IsRegularOfDegree.even_fintypeCard_mul (hd : G.IsRegularOfDegree d) :
    Even (Fintype.card V * d) :=
  hd.fintypeCard_mul_eq_two_mul_card_edgeFinset ▸ even_two_mul _

/-- A regular graph of odd degree has an even number of vertices. -/
theorem IsRegularOfDegree.even_fintypeCard_of_odd (hd : G.IsRegularOfDegree d) (h : Odd d) :
    Even (Fintype.card V) :=
  (Nat.even_mul.mp hd.even_fintypeCard_mul).resolve_right (Nat.not_even_iff_odd.mpr h)

end DegreeSum

/-- The handshaking lemma.  See also `SimpleGraph.sum_degrees_eq_twice_card_edges`. -/
theorem even_card_odd_degree_vertices [Fintype V] [DecidableRel G.Adj] :
    Even #{v | Odd (G.degree v)} := by
  have h := congr(($G.sum_degrees_eq_twice_card_edges : ZMod 2))
  simp only [ZMod.natCast_self, zero_mul, Nat.cast_mul] at h
  rw [Nat.cast_sum, ← sum_filter_ne_zero] at h
  rw [sum_congr (g := fun _v ↦ (1 : ZMod 2)) rfl] at h
  · simp only [mul_one, nsmul_eq_mul, sum_const, Ne] at h
    rw [← ZMod.natCast_eq_zero_iff_even]
    convert! h
    exact ZMod.natCast_ne_zero_iff_odd.symm
  · intro v
    rw [mem_filter_univ, Ne, ZMod.natCast_eq_zero_iff_even, ZMod.natCast_eq_one_iff_odd,
      ← Nat.not_even_iff_odd]
    tauto

theorem odd_card_odd_degree_vertices_ne [Fintype V] [DecidableEq V] [DecidableRel G.Adj] (v : V)
    (h : Odd (G.degree v)) : Odd #{w | w ≠ v ∧ Odd (G.degree w)} := by
  rcases G.even_card_odd_degree_vertices with ⟨k, hg⟩
  have hk : 0 < k := by
    have hh : Finset.Nonempty {v : V | Odd (G.degree v)} := by
      use v
      rw [mem_filter_univ]
      exact h
    rwa [← card_pos, hg, ← two_mul, mul_pos_iff_of_pos_left] at hh
    exact zero_lt_two
  have hc : (fun w : V => w ≠ v ∧ Odd (G.degree w)) = fun w : V => Odd (G.degree w) ∧ w ≠ v := by
    ext w
    rw [and_comm]
  simp only [hc]
  rw [← filter_filter, filter_ne', card_erase_of_mem]
  · refine ⟨k - 1, tsub_eq_of_eq_add <| hg.trans ?_⟩
    lia
  · rwa [mem_filter_univ]

theorem exists_ne_odd_degree_of_exists_odd_degree [Fintype V] [DecidableRel G.Adj] (v : V)
    (h : Odd (G.degree v)) : ∃ w : V, w ≠ v ∧ Odd (G.degree w) := by
  have := Classical.decEq V
  rcases G.odd_card_odd_degree_vertices_ne v h with ⟨k, hg⟩
  have hg' : 0 < #{w | w ≠ v ∧ Odd (G.degree w)} := by
    rw [hg]
    apply Nat.succ_pos
  rcases card_pos.mp hg' with ⟨w, hw⟩
  rw [mem_filter_univ] at hw
  exact ⟨w, hw⟩

theorem cardinalMk_dart_eq_two_mul_cardinalMk_edgeSet :
    Cardinal.mk G.Dart = 2 * Cardinal.mk G.edgeSet := by
  rw [edgeSet, edgeSetEmbedding, OrderEmbedding.coe_ofMapLEIff]
  have := G.loopless
  rw [← Sym2.cardinalMk_prod_eq_two_mul_cardinalMk_fromRel G.symm]
  apply Cardinal.mk_congr
  exact ⟨fun d ↦ ⟨d.toProd, d.adj⟩, fun z ↦ ⟨z.val, z.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩

theorem enatCard_dart_eq_two_mul_encard_edgeSet : ENat.card G.Dart = 2 * G.edgeSet.encard := by
  simp [← ENat.card_coe_set_eq, ← Cardinal.toENat_mk, cardinalMk_dart_eq_two_mul_cardinalMk_edgeSet]

theorem natCard_dart_eq_two_mul_ncard_edgeSet : Nat.card G.Dart = 2 * G.edgeSet.ncard := by
  simp [Set.ncard_def, ← ENat.toNat_card, enatCard_dart_eq_two_mul_encard_edgeSet]

section LocallyFinite

variable {G} [G.LocallyFinite] {d : ℕ}

/--
The degree-sum formula for a `d`-regular graph of any cardinality, proved by counting darts:
every vertex starts exactly `d` darts and every edge comes from exactly two.
-/
theorem IsRegularOfDegree.cardinalMk_mul_eq_two_mul_cardinalMk_edgeSet
    (hd : G.IsRegularOfDegree d) : Cardinal.mk V * d = 2 * Cardinal.mk G.edgeSet := by
  rw [← cardinalMk_dart_eq_two_mul_cardinalMk_edgeSet, ← Cardinal.sum_const',
    Cardinal.mk_congr (α := G.Dart) (β := Σ v, G.neighborSet v) ⟨fun x ↦ ⟨x.fst, x.snd, x.adj⟩,
      fun s ↦ ⟨(s.fst, s.snd.val), s.snd.property⟩, fun _ ↦ rfl, fun _ ↦ rfl⟩,
    Cardinal.mk_sigma]
  congr! with v
  rw [Cardinal.mk_fintype, card_neighborSet_eq_degree, hd.degree_eq]

/--
The degree-sum formula for a `d`-regular graph, which need not be finite: the number of vertices
times `d` is twice the number of edges, counted in `ℕ∞`.
-/
theorem IsRegularOfDegree.enatCard_mul_eq_two_mul_encard_edgeSet (hd : G.IsRegularOfDegree d) :
    ENat.card V * d = 2 * G.edgeSet.encard := by
  simpa using congr(Cardinal.toENat $hd.cardinalMk_mul_eq_two_mul_cardinalMk_edgeSet)

/--
The degree-sum formula for a `d`-regular graph, which need not be finite: the number of vertices
times `d` is twice the number of edges. Both sides are `0` if the graph is infinite.
-/
theorem IsRegularOfDegree.natCard_mul_eq_two_mul_ncard_edgeSet (hd : G.IsRegularOfDegree d) :
    Nat.card V * d = 2 * G.edgeSet.ncard := by
  simpa [Set.ncard_def] using congr(ENat.toNat $hd.enatCard_mul_eq_two_mul_encard_edgeSet)

theorem IsRegularOfDegree.even_natCard_mul (hd : G.IsRegularOfDegree d) :
    Even (Nat.card V * d) :=
  hd.natCard_mul_eq_two_mul_ncard_edgeSet ▸ even_two_mul _

/--
A regular graph of odd degree has an even number of vertices. This holds trivially if the graph
is infinite, since then `Nat.card V = 0`.
-/
theorem IsRegularOfDegree.even_natCard_of_odd (hd : G.IsRegularOfDegree d) (h : Odd d) :
    Even (Nat.card V) :=
  (Nat.even_mul.mp hd.even_natCard_mul).resolve_right (Nat.not_even_iff_odd.mpr h)

end LocallyFinite

end SimpleGraph
