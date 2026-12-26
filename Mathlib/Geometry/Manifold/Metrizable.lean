/-
Copyright (c) 2022 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Normed.Module.FiniteDimension
public import Mathlib.Geometry.Manifold.IsManifold.Basic

import Mathlib.Topology.Compactness.Paracompact
import Mathlib.Topology.Metrizable.Urysohn

/-!
# Metrizability of a Lindelöf manifold

In this file we show that a Lindelöf (e.g., σ-compact) Hausdorff topological manifold
over a finite-dimensional real vector space is metrizable.
-/

public section

open TopologicalSpace

/-- A Lindelöf (e.g., σ-compact) Hausdorff topological manifold over a finite-dimensional real
vector space is metrizable. -/
theorem Manifold.metrizableSpace {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
    (M : Type*) [TopologicalSpace M] [ChartedSpace H M] [LindelofSpace M] [T2Space M] :
    MetrizableSpace M := by
  have := I.locallyCompactSpace; have := ChartedSpace.locallyCompactSpace H M
  have := I.secondCountableTopology
  have := ChartedSpace.secondCountable_of_lindelofSpace H M
  exact metrizableSpace_of_t3_secondCountable M
