/-
Copyright (c) 2026 Felix Pernegger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Pernegger
-/
module

public import Mathlib.Topology.InductiveDimension.Functions
public import Mathlib.Topology.Instances.Real.Lemmas

/-!
# Small inductive dimension of the real numbers

This file shows that the small inductive dimension of the real numbers is 1.
-/

public section

open Set Topology TopologicalSpace

/-- The small inductive dimension of the real numbers is 1. -/
theorem smallInductiveDimension_real : smallInductiveDimension ℝ = 1 := by
  apply smallInductiveDimension_eq
  · apply HasSmallInductiveDimensionLT.succ 1 _ Real.isTopologicalBasis_Ioo_rat
    intro U hU
    simp only [mem_iUnion, mem_singleton_iff, exists_prop] at hU
    obtain ⟨a, b, ab, rfl⟩ := hU
    rw [frontier_Ioo (by simp [ab]), ← zeroDimensionalSpace_def,
      zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
    simp only [isClopen_discrete, ofPred_true]
    exact discreteTopology_iff_isTopologicalBasis_univ.mp inferInstance
  · rw [← zeroDimensionalSpace_def, zeroDimensionalSpace_iff_isTopologicalBasis_isClopen]
    have eq : {s : Set ℝ | IsClopen s} = {∅, univ} := by
      ext
      simp [isClopen_iff]
    rw [eq, ← indiscreteTopology_iff_isTopologicalBasis, not_indiscrete_iff]
    infer_instance
