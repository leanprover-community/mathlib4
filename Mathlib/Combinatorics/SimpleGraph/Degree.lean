/-
Copyright (c) 2026 Snir Broshi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Snir Broshi
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Data.ENat.Lattice

/-!
# Degrees

## Main definitions

* `G.eDegree v`: The extended degree of `v` in `G`: the number of vertices adjacent to `v`,
  or `⊤` if there are infinitely many.
* `G.maxEDegree`: The maximum extended degree of all vertices, or `0` if there are no vertices.
* `G.minEDegree`: The minimum extended degree of all vertices, or `⊤` if there are no vertices.
-/

public section

namespace SimpleGraph

variable {V W : Type*} (G G' : SimpleGraph V) (H : SimpleGraph W) (u v : V)

/-- `G.eDegree v` is the extended degree of `v` in `G`: the number of vertices adjacent to `v`,
or `⊤` if there are infinitely many. -/
noncomputable def eDegree : ℕ∞ :=
  G.neighborSet v |>.encard

@[simp]
theorem encard_neighborSet : (G.neighborSet v).encard = G.eDegree v := by
  rfl

variable {G v} in
@[simp]
theorem eDegree_eq_zero_iff_isIsolated : G.eDegree v = 0 ↔ G.IsIsolated v := by
  simp [← encard_neighborSet]

@[simp]
alias ⟨_, IsIsolated.eDegree_eq⟩ := eDegree_eq_zero_iff_isIsolated

variable {G u v} in
theorem Adj.eDegree_ne_zero_left (h : G.Adj u v) : G.eDegree u ≠ 0 :=
  eDegree_eq_zero_iff_isIsolated.not.mpr h.not_isIsolated_left

variable {G u v} in
theorem Adj.eDegree_ne_zero_right (h : G.Adj u v) : G.eDegree v ≠ 0 :=
  h.symm.eDegree_ne_zero_left

variable {G v} in
theorem nontrivial_of_eDegree_ne_zero (h : G.eDegree v ≠ 0) : Nontrivial V :=
  nontrivial_of_not_isIsolated <| eDegree_eq_zero_iff_isIsolated.not.mp h

theorem eDegree_eq_zero_of_subsingleton [Subsingleton V] (G : SimpleGraph V) (v : V) :
    G.eDegree v = 0 := by
  simp

variable {G v} in
theorem eDegree_eq_one_iff_existsUnique_adj : G.eDegree v = 1 ↔ ∃! u, G.Adj v u := by
  simp [← encard_neighborSet, Set.encard_eq_one, Set.singleton_iff_unique_mem]

variable {G v} in
theorem eDegree_ne_top_iff_finite_neighborSet : G.eDegree v ≠ ⊤ ↔ (G.neighborSet v).Finite :=
  Set.encard_ne_top_iff

theorem eDegree_ne_top_of_finite [Finite V] (G : SimpleGraph V) (v : V) : G.eDegree v ≠ ⊤ :=
  eDegree_ne_top_iff_finite_neighborSet.mpr <| Set.toFinite _

@[simp]
theorem natCast_degree_eq_eDegree [Fintype <| G.neighborSet v] : G.degree v = G.eDegree v := by
  simp [encard_neighborSet, ← ncard_neighborSet]

variable {G v} in
theorem eDegree_eq_natCast_iff [Fintype <| G.neighborSet v] {n : ℕ} :
    G.eDegree v = n ↔ G.degree v = n := by
  simp [← natCast_degree_eq_eDegree]

@[simp]
theorem toNat_eDegree [Fintype <| G.neighborSet v] : (G.eDegree v).toNat = G.degree v := by
  simp [← natCast_degree_eq_eDegree]

theorem natCast_toNat_eDegree_eq_self :
    (G.eDegree v).toNat = G.eDegree v ↔ (G.neighborSet v).Finite := by
  simp [eDegree_ne_top_iff_finite_neighborSet]

theorem eDegree_le_card : G.eDegree v ≤ ENat.card V := by
  grw [← encard_neighborSet, Set.encard_le_card]

variable {v} in
theorem eDegree_lt_card_of_ne_top (h : G.eDegree v ≠ ⊤) : G.eDegree v < ENat.card V :=
  eDegree_ne_top_iff_finite_neighborSet.mp h |>.encard_lt_card <| G.neighborSet_ne_univ v

@[simp]
theorem encard_incidenceSet : (G.incidenceSet v).encard = G.eDegree v := by
  classical
  simp [Set.encard_congr <| G.incidenceSetEquivNeighborSet v]

theorem eDegree_le_encard_edgeSet : G.eDegree v ≤ G.edgeSet.encard := by
  grw [← encard_incidenceSet, incidenceSet_subset]

variable {G H} in
theorem Copy.eDegree_le (f : Copy G H) (v : V) : G.eDegree v ≤ H.eDegree (f v) :=
  f.mapNeighborSet v |>.encard_le

variable {G H} in
@[simp]
theorem Iso.eDegree_eq (f : G ≃g H) (v : V) : H.eDegree (f v) = G.eDegree v :=
  (Set.encard_congr <| f.mapNeighborSet v).symm

variable {G G'} in
@[gcongr]
theorem eDegree_mono (hle : G ≤ G') (v : V) : G.eDegree v ≤ G'.eDegree v :=
  Copy.ofLE G G' hle |>.eDegree_le v

@[simp]
theorem eDegree_top : eDegree ⊤ v = ENat.card V - 1 := by
  rw [← encard_neighborSet, neighborSet_top, ← Set.encard_ne_add_one v, ← Set.compl_singleton_eq]
  cases Set.encard {v}ᶜ <;> norm_cast

theorem eDegree_bot : eDegree ⊥ v = 0 := by
  simp

variable {G} in
theorem IsRegularOfDegree.eDegree_eq [G.LocallyFinite] {d : ℕ} (h : G.IsRegularOfDegree d) (v : V) :
    G.eDegree v = d :=
  eDegree_eq_natCast_iff.mpr <| h.degree_eq v

/-- The maximum extended degree of all vertices, or `0` if there are no vertices -/
noncomputable def maxEDegree : ℕ∞ :=
  ⨆ v, G.eDegree v

/-- The minimum extended degree of all vertices, or `⊤` if there are no vertices -/
noncomputable def minEDegree : ℕ∞ :=
  ⨅ v, G.eDegree v

theorem maxEDegree_eq_iSup : G.maxEDegree = ⨆ v, G.eDegree v := by
  rfl

theorem minEDegree_eq_iInf : G.minEDegree = ⨅ v, G.eDegree v := by
  rfl

variable {G} in
@[simp]
theorem maxEDegree_eq_zero_iff_eq_bot : G.maxEDegree = 0 ↔ G = ⊥ := by
  simp [maxEDegree_eq_iSup, eq_bot_iff_isIsolated]

variable {G} in
theorem minEDegree_eq_zero_iff_isIsolated : G.minEDegree = 0 ↔ ∃ v, G.IsIsolated v := by
  simp [minEDegree_eq_iInf]

variable {G} in
theorem minEDegree_eq_zero_iff_support_ne : G.minEDegree = 0 ↔ G.support ≠ .univ := by
  simp [minEDegree_eq_iInf, Set.ne_univ_iff_exists_notMem, notMem_support_iff_isIsolated]

variable {G} in
theorem maxEDegree_eq_top_iff_lt : G.maxEDegree = ⊤ ↔ ∀ n : ℕ, ∃ v, n < G.eDegree v :=
  WithTop.iSup_eq_top_iff_lt

variable {G} in
theorem maxEDegree_eq_top_iff_le : G.maxEDegree = ⊤ ↔ ∀ n : ℕ, ∃ v, n ≤ G.eDegree v :=
  WithTop.iSup_eq_top_iff_le

variable {G} in
theorem minEDegree_eq_top_iff : G.minEDegree = ⊤ ↔ ∀ v, G.eDegree v = ⊤ :=
  iInf_eq_top

theorem exists_eDegree_eq_maxEDegree [Nonempty V] (G : SimpleGraph V) (h : G.maxEDegree ≠ ⊤) :
    ∃ v, G.eDegree v = G.maxEDegree :=
  Set.range_nonempty G.eDegree |>.csSup_mem <| ENat.finite_of_sSup_lt_top h.lt_top

theorem exists_eDegree_eq_minEDegree [Nonempty V] (G : SimpleGraph V) :
    ∃ v, G.eDegree v = G.minEDegree :=
  ciInf_mem G.eDegree

theorem eDegree_le_maxEDegree : G.eDegree v ≤ G.maxEDegree :=
  le_iSup G.eDegree v

theorem minEDegree_le_eDegree : G.minEDegree ≤ G.eDegree v :=
  iInf_le G.eDegree v

variable {G v} in
theorem maxEDegree_eq_top_of_eDegree_eq_top (h : G.eDegree v = ⊤) : G.maxEDegree = ⊤ :=
  eq_top_iff.mpr <| G.eDegree_le_maxEDegree v |>.trans_eq' h

variable {G v} in
theorem minEDegree_eq_zero_of_eDegree_eq_zero (h : G.eDegree v = 0) : G.minEDegree = 0 :=
  nonpos_iff_eq_zero.mp <| G.minEDegree_le_eDegree v |>.trans_eq h

variable {G} in
theorem maxEDegree_le_of_forall_eDegree_le {n : ℕ∞} (h : ∀ v, G.eDegree v ≤ n) : G.maxEDegree ≤ n :=
  iSup_le h

variable {G} in
theorem le_minEDegree_of_forall_le_eDegree {n : ℕ∞} (h : ∀ v, n ≤ G.eDegree v) : n ≤ G.minEDegree :=
  le_iInf h

@[simp]
theorem maxEDegree_of_subsingleton [Subsingleton V] (G : SimpleGraph V) : G.maxEDegree = 0 := by
  simp [maxEDegree_eq_iSup]

@[simp]
theorem minEDegree_of_isEmpty [IsEmpty V] (G : SimpleGraph V) : G.minEDegree = ⊤ :=
  iInf_of_empty G.eDegree

@[simp]
theorem minEDegree_of_subsingleton_of_nonempty [Subsingleton V] [Nonempty V] (G : SimpleGraph V) :
    G.minEDegree = 0 := by
  simp [minEDegree_eq_iInf]

theorem maxEDegree_ne_top_of_finite [Finite V] (G : SimpleGraph V) : G.maxEDegree ≠ ⊤ :=
  iSup_ne_top G.eDegree_ne_top_of_finite

theorem minEDegree_ne_top_of_finite [Nonempty V] [Finite V] (G : SimpleGraph V) :
    G.minEDegree ≠ ⊤ := by
  rw [minEDegree_eq_iInf, ne_eq, iInf_eq_top, not_forall]
  have ⟨v⟩ := ‹Nonempty V›
  exact ⟨v, G.eDegree_ne_top_of_finite v⟩

@[simp]
theorem natCast_maxDegree_eq_maxEDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxDegree = G.maxEDegree := by
  cases isEmpty_or_nonempty V
  · simp
  rw [maxEDegree_eq_iSup, maxDegree, ← Finset.coe_max' <| by simp, Finset.max'_eq_sup',
    Finset.sup'_image, Finset.sup'_univ_eq_ciSup]
  simpa [← natCast_degree_eq_eDegree] using ENat.natCast_iSup <| Set.finite_range _ |>.bddAbove

@[simp]
theorem natCast_minDegree_eq_minEDegree [Nonempty V] [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] : G.minDegree = G.minEDegree := by
  rw [minEDegree_eq_iInf, minDegree, ← Finset.coe_min' <| by simp, Finset.min'_eq_inf',
    Finset.inf'_image, Finset.inf'_univ_eq_ciInf]
  simpa [← natCast_degree_eq_eDegree] using! ENat.natCast_iInf

theorem maxEDegree_eq_natCast_iff [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj] {n : ℕ} :
    G.maxEDegree = n ↔ G.maxDegree = n := by
  simp [← natCast_maxDegree_eq_maxEDegree]

theorem minEDegree_eq_natCast_iff [Nonempty V] [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} : G.minEDegree = n ↔ G.minDegree = n := by
  simp [← natCast_minDegree_eq_minEDegree]

theorem minEDegree_eq_natCast_iff_of_neZero [Fintype V] {G : SimpleGraph V} [DecidableRel G.Adj]
    {n : ℕ} [NeZero n] : G.minEDegree = n ↔ G.minDegree = n := by
  cases isEmpty_or_nonempty V
  · simpa using NeZero.ne' n
  simp [← natCast_minDegree_eq_minEDegree]

@[simp]
theorem toNat_maxEDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.maxEDegree.toNat = G.maxDegree := by
  simp [← natCast_maxDegree_eq_maxEDegree]

@[simp]
theorem toNat_minEDegree [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    G.minEDegree.toNat = G.minDegree := by
  cases isEmpty_or_nonempty V
  · simp
  simp [← natCast_minDegree_eq_minEDegree]

variable {G H} in
theorem IsContained.maxEDegree_le (h : G ⊑ H) : G.maxEDegree ≤ H.maxEDegree := by
  refine G.maxEDegree_le_of_forall_eDegree_le fun v ↦ ?_
  grw [h.some.eDegree_le, eDegree_le_maxEDegree]

variable {G H} in
theorem Copy.minEDegree_le {f : Copy G H} (hf : Function.Surjective f) :
    G.minEDegree ≤ H.minEDegree := by
  refine H.le_minEDegree_of_forall_le_eDegree fun w ↦ ?_
  obtain ⟨v, rfl⟩ := hf w
  grw [← f.eDegree_le, ← minEDegree_le_eDegree]

variable {G H} in
theorem Hom.minEDegree_le {f : G →g H} (hf : Function.Bijective f) : G.minEDegree ≤ H.minEDegree :=
  Copy.minEDegree_le (f := ⟨f, hf.injective⟩) hf.surjective

variable {G H} in
theorem Iso.maxEDegree_eq (f : G ≃g H) : G.maxEDegree = H.maxEDegree :=
  f.toEquiv.iSup_congr f.eDegree_eq

variable {G H} in
theorem Iso.minEDegree_eq (f : G ≃g H) : G.minEDegree = H.minEDegree :=
  f.toEquiv.iInf_congr f.eDegree_eq

variable {G G'} in
@[gcongr]
theorem maxEDegree_mono (hle : G ≤ G') : G.maxEDegree ≤ G'.maxEDegree :=
  IsContained.of_le hle |>.maxEDegree_le

variable {G G'} in
@[gcongr]
theorem minEDegree_mono (hle : G ≤ G') : G.minEDegree ≤ G'.minEDegree :=
  Hom.ofLE hle |>.minEDegree_le Function.bijective_id

theorem maxEDegree_le_card : G.maxEDegree ≤ ENat.card V :=
  G.maxEDegree_le_of_forall_eDegree_le G.eDegree_le_card

theorem minEDegree_le_card [Nonempty V] (G : SimpleGraph V) : G.minEDegree ≤ ENat.card V := by
  have ⟨v⟩ := ‹Nonempty V›
  grw [G.minEDegree_le_eDegree v, eDegree_le_card]

theorem maxEDegree_lt_card_of_ne_top [Nonempty V] {G : SimpleGraph V} (h : G.maxEDegree ≠ ⊤) :
    G.maxEDegree < ENat.card V := by
  have ⟨v, hv⟩ := G.exists_eDegree_eq_maxEDegree h
  rw [← hv] at h ⊢
  exact G.eDegree_lt_card_of_ne_top h

variable {G} in
theorem minEDegree_lt_card_of_ne_top (h : G.minEDegree ≠ ⊤) : G.minEDegree < ENat.card V := by
  cases isEmpty_or_nonempty V
  · simp at h
  have ⟨v, hv⟩ := G.exists_eDegree_eq_minEDegree
  rw [← hv] at h ⊢
  exact G.eDegree_lt_card_of_ne_top h

theorem minEDegree_le_encard_edgeSet [Nonempty V] (G : SimpleGraph V) :
    G.minEDegree ≤ G.edgeSet.encard := by
  have ⟨v, hv⟩ := G.exists_eDegree_eq_minEDegree
  exact hv ▸ G.eDegree_le_encard_edgeSet v

theorem maxEDegree_le_encard_edgeSet : G.maxEDegree ≤ G.edgeSet.encard :=
  maxEDegree_le_of_forall_eDegree_le G.eDegree_le_encard_edgeSet

theorem minEDegree_le_maxEDegree [Nonempty V] (G : SimpleGraph V) :
    G.minEDegree ≤ G.maxEDegree := by
  have ⟨v⟩ := ‹Nonempty V›
  grw [G.minEDegree_le_eDegree v, eDegree_le_maxEDegree]

@[simp]
theorem maxEDegree_top : (completeGraph V).maxEDegree = ENat.card V - 1 := by
  cases isEmpty_or_nonempty V
  · simp [ENat.card_eq_zero_iff_empty V |>.mpr ‹_›]
  simp [maxEDegree_eq_iSup]

@[simp]
theorem minEDegree_top [Nonempty V] : (completeGraph V).minEDegree = ENat.card V - 1 := by
  simp [minEDegree_eq_iInf]

@[simp]
theorem maxEDegree_bot : (emptyGraph V).maxEDegree = 0 := by
  simp [maxEDegree_eq_iSup]

@[simp]
theorem minEDegree_bot [Nonempty V] : (emptyGraph V).minEDegree = 0 := by
  simp [minEDegree_eq_iInf]

variable {G} in
theorem IsRegularOfDegree.maxEDegree_eq [Nonempty V] [G.LocallyFinite] {d : ℕ}
    (h : G.IsRegularOfDegree d) : G.maxEDegree = d := by
  simp [maxEDegree_eq_iSup, h.eDegree_eq]

variable {G} in
theorem IsRegularOfDegree.minEDegree_eq [Nonempty V] [G.LocallyFinite] {d : ℕ}
    (h : G.IsRegularOfDegree d) : G.minEDegree = d := by
  simp [minEDegree_eq_iInf, h.eDegree_eq]

section Induce

variable {s : Set V}

variable {G} in
theorem eDegree_induce_of_neighborSet_subset {v : s} (h : G.neighborSet v ⊆ s) :
    (G.induce s).eDegree v = G.eDegree v := by
  rw [← encard_neighborSet, ← encard_neighborSet, neighborSet_induce,
    Set.encard_preimage_of_injective_subset_range Subtype.val_injective <| by simpa]

variable {G} in
theorem maxEDegree_induce_of_support_subset (h : G.support ⊆ s) :
    (G.induce s).maxEDegree = G.maxEDegree := by
  apply le_antisymm <| Embedding.induce s |>.isContained.maxEDegree_le
  refine G.maxEDegree_le_of_forall_eDegree_le fun v ↦ ?_
  by_cases hv : G.IsIsolated v
  · simp [hv]
  grw [← eDegree_le_maxEDegree _ ⟨v, h <| G.mem_support_iff_not_isIsolated.mpr hv⟩,
    eDegree_induce_of_neighborSet_subset <| G.neighborSet_subset_support v |>.trans h]

variable {G} in
theorem le_minEDegree_induce_of_support_subset (h : G.support ⊆ s) :
    G.minEDegree ≤ (G.induce s).minEDegree := by
  refine le_minEDegree_of_forall_le_eDegree fun v ↦ ?_
  grw [G.minEDegree_le_eDegree v, eDegree_induce_of_neighborSet_subset]
  grw [neighborSet_subset_support, h]

end Induce

theorem encard_commonNeighbors_le_eDegree_left : (G.commonNeighbors u v).encard ≤ G.eDegree u := by
  grw [commonNeighbors_subset_neighborSet_left, encard_neighborSet]

theorem encard_commonNeighbors_le_eDegree_right : (G.commonNeighbors u v).encard ≤ G.eDegree v := by
  grw [commonNeighbors_subset_neighborSet_right, encard_neighborSet]

variable {G u v} in
theorem Adj.encard_commonNeighbors_lt_eDegree_left (hadj : G.Adj u v)
    (hfin : (G.commonNeighbors u v).Finite) : (G.commonNeighbors u v).encard < G.eDegree u :=
  hfin.encard_lt_encard <| commonNeighbors_ssubset_neighborSet_left hadj

variable {G u v} in
theorem Adj.encard_commonNeighbors_lt_eDegree_right (hadj : G.Adj u v)
    (hfin : (G.commonNeighbors u v).Finite) : (G.commonNeighbors u v).encard < G.eDegree v :=
  hfin.encard_lt_encard <| commonNeighbors_ssubset_neighborSet_right hadj

theorem eDegree_map_apply (f : V ↪ W) : (G.map f).eDegree (f v) = G.eDegree v := by
  simp_rw [← encard_neighborSet, neighborSet_map, f.injective.encard_image]

variable {G H v} in
theorem Embedding.eDegree_eq_of_neighborSet_subset_range {f : G ↪g H}
    (h : H.neighborSet (f v) ⊆ Set.range f) : H.eDegree (f v) = G.eDegree v := by
  simp_rw [← encard_neighborSet, ← f.injective.encard_image, ← f.preimage_neighborSet,
    Set.image_preimage_eq_inter_range, Set.inter_eq_left.mpr h]

end SimpleGraph
