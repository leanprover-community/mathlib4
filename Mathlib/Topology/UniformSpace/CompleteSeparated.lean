/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Topology.UniformSpace.UniformEmbedding

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Theory of complete separated uniform spaces.

This file is for elementary lemmas that depend on both Cauchy filters and separation.
-/

public section

open Filter

open Topology Filter

variable {X Y : Type*}

/-- In a separated space, a complete set is closed. -/
theorem IsComplete.isClosed [UniformSpace X] [T0Space X] {s : Set X} (h : IsComplete s) :
    IsClosed s :=
  isClosed_iff_clusterPt.2 fun a ha => by
    let f := 𝓝[s] a
    have : Cauchy f := cauchy_nhds.mono' ha inf_le_left
    rcases h f this inf_le_right with ⟨y, ys, fy⟩
    rwa [(tendsto_nhds_unique' ha inf_le_left fy : a = y)]

theorem IsUniformEmbedding.isClosedEmbedding [UniformSpace X] [UniformSpace Y] [CompleteSpace X]
    [T0Space Y] {f : X → Y} (hf : IsUniformEmbedding f) :
    IsClosedEmbedding f :=
  ⟨hf.isEmbedding, hf.isUniformInducing.isComplete_range.isClosed⟩

namespace IsDenseInducing

open Filter

variable [TopologicalSpace X] {Y : Type*} [TopologicalSpace Y]
variable {Z : Type*} [UniformSpace Z] [CompleteSpace Z] [T0Space Z]

theorem continuous_extend_of_cauchy {e : X → Y} {f : X → Z} (de : IsDenseInducing e)
    (h : ∀ b : Y, Cauchy (map f (comap e <| 𝓝 b))) : Continuous (de.extend f) :=
  de.continuous_extend fun b => CompleteSpace.complete (h b)

end IsDenseInducing
