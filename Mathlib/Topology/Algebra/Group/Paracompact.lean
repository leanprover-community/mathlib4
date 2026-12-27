/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Topology.Algebra.Group.Pointwise

import Mathlib.Topology.Algebra.IsUniformGroup.Defs
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.Metrizable.Uniformity

/-!
# Refinements of covers by translates in topological groups

This file proves that, in a topological group, the cover by left translates of a neighbourhood of
`1` has a `σ`-disjoint open refinement. This is deduced from Stone's theorem that pseudometrizable
spaces are paracompact.
-/

public section

open Filter Function Set
open scoped Pointwise Topology Uniformity

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]

/-- In a topological group, for every neighbourhood `U` of `1`, the cover by left translates of `U`
has a `σ`-disjoint open refinement. -/
@[to_additive /-- In an additive topological group, for every neighbourhood `U` of `0`, the cover by
left translates of `U` has a `σ`-disjoint open refinement. -/]
lemma exists_isOpen_pairwise_disjoint_subset_smul {U : Set G} (hU : U ∈ 𝓝 1) :
    ∃ D : ℕ → G → Set G, (∀ n h, IsOpen (D n h)) ∧ (∀ x, ∃ n h, x ∈ D n h) ∧
      (∀ n h, D n h ⊆ h • U) ∧ ∀ n, Pairwise (Disjoint on D n) := by
  -- Find a pseudometrizable uniformity `u` on `G`, coarser than the left uniformity, for which the
  -- translates of `U` are uniform neighbourhoods.
  obtain ⟨u, hu, _, hUu⟩ := @UniformSpace.exists_ge_isCountablyGenerated G
    (IsTopologicalGroup.leftUniformSpace G) _ (preimage_mem_comap hU)
  -- Apply Stone's theorem to the interiors of the `h • U` in the topology of `u`.
  obtain ⟨D, hDo, hDcov, hDU, hDdisj, -⟩ :=
    @Metric.exists_locallyFinite_pairwise_disjoint_refinement G
      (@UniformSpace.pseudoMetricSpace G u _).toPseudoEMetricSpace G
      (fun h ↦ @interior G u.toTopologicalSpace (h • U))
      (fun _ ↦ @isOpen_interior G u.toTopologicalSpace _) <|
      iUnion_eq_univ_iff.2 fun h ↦ ⟨h, (@mem_interior_iff_mem_nhds G u.toTopologicalSpace _ _).2 <|
        mem_of_superset (@mem_nhds_left G u h _ hUu) fun x hx ↦ by
          simpa [mem_smul_set_iff_inv_smul_mem] using hx⟩
  exact ⟨D, fun n h ↦ UniformSpace.toTopologicalSpace_mono hu _ (hDo n h), hDcov,
    fun n h ↦ (hDU n h).trans (@interior_subset G u.toTopologicalSpace _), hDdisj⟩
