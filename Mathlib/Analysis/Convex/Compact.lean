/-
Copyright (c) 2026 Bjørn Solheim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Solheim
-/
module

public import Mathlib.Analysis.Convex.Topology
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Caratheodory
import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

/-!
# Compact convex hulls

The convex hull of a compact set with finite-dimensional vector span in a topological vector space
is compact.

Carathéodory's theorem says that every point in the convex hull of `K ⊆ E` is a convex
combination of at most `n + 1` points of `K`, where `n = finrank 𝕜 (vectorSpan 𝕜 K)`.
This is used to express the convex hull as the range of the convex combination map on
the product of the standard `n`-simplex and the set of `(n + 1)`-tuples of points of `K`.
When `E` is a topological vector space, the convex combination map is continuous.
When `K` itself is compact, then the domain of this convex combination map is compact.
Hence, under these conditions, the range, which is equal to the convex hull, is also compact.

The counterpart for finite sets in arbitrary dimension is `Set.Finite.isCompact_convexHull`.

## Main results

* `Set.convexHull_eq_range_iConvexComb_fin`: the convex hull of `K ⊆ E` is the range of convex
  combinations of `finrank 𝕜 (vectorSpan 𝕜 K) + 1` points of `K`.
* `IsCompact.convexHull`: the convex hull of a compact set with finite-dimensional vector span is
  compact.
-/

public section

open Set Convexity Module

variable {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E]

/-- If the vector span of `K ⊆ E` is finite-dimensional, then the convex hull of `K` is the range
of convex combinations of `finrank 𝕜 (vectorSpan 𝕜 K) + 1` points of `K`. -/
theorem Set.convexHull_eq_range_iConvexComb_fin [ConvexSpace 𝕜 E] [IsModuleConvexSpace 𝕜 E]
    (K : Set E) [FiniteDimensional 𝕜 (vectorSpan 𝕜 K)] :
    letI d := finrank 𝕜 (vectorSpan 𝕜 K) + 1
    convexHull 𝕜 K = range
      (fun p : StdSimplex 𝕜 (Fin d) × (Fin d → K) ↦ p.1.iConvexComb (p.2 · : Fin d → E)) := by
  refine Subset.antisymm (fun x hx ↦ ?_) (range_subset_iff.mpr fun ⟨w, z⟩ ↦ ?_)
  · rw [convexHull_eq_union] at hx
    simp only [mem_iUnion, exists_prop] at hx
    obtain ⟨t, htK, hind, hxt⟩ := hx
    have hcard : Fintype.card ↥(t : Set E) ≤ finrank 𝕜 (vectorSpan 𝕜 K) + 1 :=
      hind.card_le_finrank_succ.trans <| Nat.succ_le_succ <| Submodule.finrank_mono <|
        vectorSpan_mono 𝕜 (Subtype.range_coe ▸ htK)
    obtain ⟨w, hw⟩ := (convexHull_eq_range_iConvexComb (t : Set E)).subset hxt
    have := w.nonempty
    obtain ⟨s, hs⟩ : ∃ s : Fin (finrank 𝕜 (vectorSpan 𝕜 K) + 1) → ↥(t : Set E), s.Surjective :=
      Function.exists_surjective_iff.mpr
        ⟨inferInstance, Function.Embedding.nonempty_of_card_le (by simpa using hcard)⟩
    obtain ⟨v, rfl⟩ := StdSimplex.map_surjective hs w
    refine ⟨⟨v, fun i ↦ ⟨s i, htK (s i).property⟩⟩, ?_⟩
    simpa only [StdSimplex.affineMapMk_apply, iConvexComb_map] using hw
  · refine (convexHull_eq_range_iConvexComb K).superset ⟨w.map z, ?_⟩
    simp only [StdSimplex.affineMapMk_apply, iConvexComb_map]

variable (𝕜) [TopologicalSpace 𝕜] [OrderClosedTopology 𝕜] [CompactIccSpace 𝕜] [IsTopologicalRing 𝕜]
  [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul 𝕜 E]

attribute [local instance] ConvexSpace.ofModule in
/-- The convex hull of a compact set with finite-dimensional vector span is compact.
See also `Set.Finite.isCompact_convexHull`. -/
protected theorem IsCompact.convexHull {K : Set E} [FiniteDimensional 𝕜 (vectorSpan 𝕜 K)]
    (hK : IsCompact K) : IsCompact (convexHull 𝕜 K) := by
  rw [convexHull_eq_range_iConvexComb_fin K]
  have : CompactSpace K := isCompact_iff_compactSpace.mp hK
  simp only [iConvexComb_eq_sum, Finsupp.sum_fintype, zero_smul, implies_true]
  exact isCompact_range (by fun_prop)
