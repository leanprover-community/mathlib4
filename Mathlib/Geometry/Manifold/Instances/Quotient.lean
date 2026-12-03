/-
Copyright (c) 2025 Michael Rothgang, Pepa Montero, Archibald Browne, Enrique Díaz,
Juan José Madrigal. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Rothgang, Pepa Montero, Archibald Browne, Enrique Díaz, Juan José Madrigal
-/
module

public import Mathlib.Geometry.Manifold.Algebra.SMul
public import Mathlib.Geometry.Manifold.ContMDiffTransitions
public import Mathlib.Topology.Covering.Quotient

/-!
# Quotients of manifolds

This file contains results about quotients of manifolds by group actions.

## Main results

* `MulAction.contMDiffTransitions_quotientMk`: if the action is `C^n`, the quotient map
  `M → orbitRel.Quotient G M` satisfies `ContMDiffTransitions`.
* `MulAction.instChartedSpaceQuotient`: a choice of charted space structure on the quotient of a
  charted space by a free, properly discontinuous group action.
* `MulAction.isManifold_quotient_of_contMDiffConstSMul`: if, additionally, the action is `C^n`,
  the quotient is a `C^n` manifold.

## TODO

* if the action is free, properly discontinuous and `C^n`, the projection
  `M → orbitRel.Quotient G M` is `C^n`. This will follow from the corresponding TODO in
  `Mathlib.Geometry.Manifold.ContMDiffTransitions`.

## Tags

smooth manifold, smooth action, quotient manifold
-/

public noncomputable section

open scoped ContDiff

namespace MulAction

variable {M : Type*} [TopologicalSpace M]
  {G : Type*} [Group G] [MulAction G M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]

section ContMDiffConstSMul

/-!
## `C^n` transitions of the quotient map
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [ContMDiffConstSMul I n G M]

/-- For a group action such that the scalar multiplication `fun p : M ↦ g • p` is `C^n`, the
quotient map `M → orbitRel.Quotient G M` satisfies `ContMDiffTransitions`. -/
@[to_additive /-- For an additive group action such that the translation `fun p : M ↦ g +ᵥ p` is
`C^n`, the quotient map `M → orbitRel.Quotient G M` satisfies `ContMDiffTransitions`. -/]
lemma contMDiffTransitions_quotientMk :
    ContMDiffTransitions I n (Quotient.mk (orbitRel G M)) := by
  intro x y hxy
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (Quotient.exact hxy.symm)
  refine ⟨(g • ·), rfl, (contMDiff_const_smul g).contMDiffAt, .of_eq ?_⟩
  ext z
  simp

end ContMDiffConstSMul

section ProperlyDiscontinuousSMul

/-!
## Charted space structure on quotient by a group
-/

variable [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]

/-- The induced charted space structure on the quotient of a charted space by a free, properly
discontinuous group action. -/
@[to_additive /-- The induced charted space structure on the quotient of a charted space by a free,
properly discontinuous additive group action. -/]
instance instChartedSpaceQuotient : ChartedSpace H (orbitRel.Quotient G M) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.chartedSpaceOfRightInverse
    Quotient.out_eq

/-!
## Smooth manifold structure on quotient by a smooth action
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [IsManifold I n M]

variable (I) in
/-- The quotient of a `C^n` manifold by a free, properly discontinuous group action such that the
scalar multiplication `fun p : M ↦ g • p` is `C^n` is itself a `C^n` manifold, for the charts of
`MulAction.instChartedSpaceQuotient`. -/
@[to_additive /-- The quotient of a `C^n` manifold by a free, properly discontinuous additive group
action such that the translation `fun p : M ↦ g +ᵥ p` is `C^n` is itself a `C^n` manifold, for the
charts of `AddAction.instChartedSpaceQuotient`. -/]
instance isManifold_quotient_of_contMDiffConstSMul [ContMDiffConstSMul I n G M] :
    IsManifold I n (orbitRel.Quotient G M) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.isManifold_of_rightInverse
    Quotient.out_eq contMDiffTransitions_quotientMk

end ProperlyDiscontinuousSMul

end MulAction

end
