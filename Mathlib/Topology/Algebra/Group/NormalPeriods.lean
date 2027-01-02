/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.GroupTheory.Coset.Basic
public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Algebra.Group.Basic
public import Mathlib.Topology.Compactness.SigmaCompact
public import Mathlib.Topology.Metrizable.Basic

import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.Metrizable.Uniformity
import Mathlib.Topology.Separation.Cardinality

/-!
# Periods of continuous functions on σ-compact groups

In this file we bound the index of the subgroup of normal periods of a continuous function
from a σ-compact group to a metrizable space.
-/

public section

open Cardinal Set TopologicalSpace

namespace Subgroup
variable {G X : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [SigmaCompactSpace G] [TopologicalSpace X] [MetrizableSpace X] {f : G → X}

/-- The subgroup of normal periods of a continuous function from a σ-compact group
to a metrizable space has index at most `𝔠`. -/
@[to_additive/-- The subgroup of normal periods of a continuous function from a σ-compact group
to a metrizable space has index at most `𝔠`. -/]
lemma mk_quotient_normalPeriods_le_continuum (hf : Continuous f) : #(G ⧸ normalPeriods f) ≤ 𝔠 := by
  -- The function `Φ` sending `a` to `(x, y) ↦ f (x * a * y)`, seen as a family of functions on
  -- compact sets, is continuous to a metrizable space. Hence its range is second countable.
  have (n : ℕ) : CompactSpace (compactCovering (G × G) n) :=
    isCompact_iff_compactSpace.1 <| isCompact_compactCovering ..
  let F : C(G, C(G × G, X)) :=
    ContinuousMap.curry ⟨fun p : G × G × G ↦ f (p.2.1 * p.1 * p.2.2), by fun_prop⟩
  let Φ (a : G) (n : ℕ) : C(compactCovering (G × G) n, X) := (F a).restrict _
  have hΦc : Continuous Φ :=
    continuous_pi fun n ↦ (ContinuousMap.continuous_restrict _).comp F.continuous
  have hΦ {a b : G} (h : Φ a = Φ b) : a⁻¹ * b ∈ normalPeriods f := by
    intro x y
    obtain ⟨n, hn⟩ := exists_mem_compactCovering (x * a⁻¹, y)
    simpa [Φ, F, mul_assoc] using congr($(h.symm) n ⟨_, hn⟩)
  have hsep : IsSeparable (range Φ) := by
    let := metrizableSpaceMetric (∀ n, C(compactCovering (G × G) n, X))
    rw [← image_univ, ← iUnion_compactCovering, image_iUnion]
    exact .iUnion fun n ↦ ((isCompact_compactCovering G n).image hΦc).isSeparable
  have := hsep.secondCountableTopology
  have hinj : Function.Injective
      fun q : G ⧸ normalPeriods f ↦ (⟨Φ q.out, mem_range_self _⟩ : range Φ) := fun p q hpq ↦ by
    simpa using QuotientGroup.eq.2 <| hΦ <| congrArg Subtype.val hpq
  exact lift_le_continuum.1 <| (lift_mk_le_lift_mk_of_injective hinj).trans <|
    lift_le_continuum.2 <| TopologicalSpace.mk_le_continuum _

end Subgroup
