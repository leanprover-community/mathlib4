/-
Copyright (c) 2024 Miyahara Kō. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Miyahara Kō
-/
module

public import Mathlib.Topology.Instances.Nat

/-!
# Topology on the positive natural numbers

The structure of a metric space on `ℕ+` is introduced in this file, induced from `ℝ`.
-/

public section

noncomputable section

open Metric

namespace PNat

instance : MetricSpace ℕ+ := .induced Pos.val Pos.val_injective inferInstance

theorem dist_eq (x y : ℕ+) : dist x y = |(↑x : ℝ) - ↑y| := rfl

@[simp, norm_cast]
theorem dist_val (x y : ℕ+) : dist (↑x : ℕ) (↑y : ℕ) = dist x y := rfl

@[deprecated (since := "2026-12-27")] alias dist_coe := dist_val

theorem isUniformEmbedding_val : IsUniformEmbedding (Pos.val (α := ℕ)) :=
  isUniformEmbedding_comap Pos.val_injective

@[deprecated (since := "2026-12-14")] alias isUniformEmbedding_coe := isUniformEmbedding_val

instance : DiscreteTopology ℕ+ := isUniformEmbedding_val.isEmbedding.discreteTopology

instance : ProperSpace ℕ+ where
  isCompact_closedBall n r := by
    change IsCompact (Pos.val ⁻¹' closedBall (↑n : ℕ) r)
    rw [Nat.closedBall_eq_Icc]
    exact ((Set.finite_Icc _ _).preimage Pos.val_injective.injOn).isCompact

instance : NoncompactSpace ℕ+ :=
  noncompactSpace_of_neBot <| by simp only [Filter.cocompact_eq_cofinite, Filter.cofinite_neBot]

end PNat
