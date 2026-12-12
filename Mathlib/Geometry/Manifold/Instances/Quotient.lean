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

set_option doc.verso true
set_option doc.verso.suggestions false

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

open scoped ContDiff Manifold

namespace MulAction

variable
  {M : Type*} [TopologicalSpace M]
  {G : Type*} [Group G] [MulAction G M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [ContMDiffConstSMul I n G M]

/-- The quotient map of a group of is `C^n` homeomorphisms satisfies `ContMDiffTransitions`. -/
@[to_additive]
lemma contMDiffTransitions_quotientMk :
    ContMDiffTransitions I n (Quotient.mk (orbitRel G M)) := by
  intro x y hxy
  obtain ⟨g, rfl⟩ := mem_orbit_iff.mp (Quotient.exact hxy.symm)
  refine ⟨(g • ·), rfl, (contMDiff_const_smul g).contMDiffAt, .of_eq ?_⟩
  ext z
  simp

variable [ProperlyDiscontinuousSMul G M] [ContinuousConstSMul G M] [IsCancelSMul G M]
  [T2Space M] [LocallyCompactSpace M]

/-- The charted space structure induced on the quotient of a charted space by a free, properly
discontinuous group action. -/
@[to_additive]
instance instChartedSpaceQuotient : ChartedSpace H (orbitRel.Quotient G M) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.chartedSpaceOfRightInverse
    Quotient.out_eq

variable [IsManifold I n M]

/-- The quotient of a `C^n` manifold by a group of `C^n` homeomorphisms is a `C^n` manifold,
provided the group action is free and properly discontinuous. -/
@[to_additive]
instance : IsManifold I n (orbitRel.Quotient G M) :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.isManifold_of_rightInverse
    Quotient.out_eq contMDiffTransitions_quotientMk

end MulAction

end
