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

* `MulAction.instChartedSpaceQuotient`: a choice of charted space structure on the quotient of a
  charted space by a free, properly discontinuous group action.
* `MulAction.isManifold_quotient_of_contMDiffConstSMul`: if, additionally, the action is `C^n`,
  the quotient is a `C^n` manifold.

## TODO

* if the action is free, properly discontinuous and `C^n`, the projection `M → M⧸G` is `C^n`.

## Tags

smooth manifold, smooth action, quotient manifold
-/

public noncomputable section

open scoped ContDiff Manifold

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

namespace orbitRel.Quotient

/-!
## Local sections of the quotient map
-/

variable {x y : orbitRel.Quotient G M}

variable (x) in
/-- A choice of local section of the quotient map `M → orbitRel.Quotient G M` around `x`. -/
@[to_additive
/-- A choice of local section of the quotient map `M → orbitRel.Quotient G M` around `x`. -/]
abbrev localInverseAt : OpenPartialHomeomorph (orbitRel.Quotient G M) M :=
  isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.localInverseAt x.out

@[to_additive]
lemma localInverseAt_apply_mk_eq_smul {g : G} {p : M} (hp : g • p ∈ (x.localInverseAt).target) :
    x.localInverseAt ⟦p⟧ = g • p := by
  rw [← quotient_smul_eq (g := g),
    ← isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.localInverseAt_symm,
    (x.localInverseAt).right_inv hp]

variable (x y) in
/-- On the open set `(g • ·) ⁻¹' (y.localInverseAt).target`, the section comparison
`(x.localInverseAt).symm.trans (y.localInverseAt)` is the action of `g`. -/
@[to_additive /-- On the open set `(g +ᵥ ·) ⁻¹' (y.localInverseAt).target`, the section comparison
`(x.localInverseAt).symm.trans (y.localInverseAt)` is the additive action of `g`. -/]
lemma localInverseAt_symm_trans_eqOn_smul (g : G) :
    ((g • ·) ⁻¹' (y.localInverseAt).target).EqOn
      ((x.localInverseAt).symm.trans (y.localInverseAt)) (g • ·) := by
  intro _ hp
  simpa using localInverseAt_apply_mk_eq_smul hp

/-- If `⟦p⟧` is in the source of `x.localInverseAt`, then there is some `g ∈ G` such that
`g • p` lies in the target of `x.localInverseAt`. -/
@[to_additive /-- If `⟦p⟧` is in the source of `x.localInverseAt`, then there is some `g ∈ G` such
that `g +ᵥ p` lies in the target of `x.localInverseAt`. -/]
lemma exists_smul_mem_localInverseAt_target {p : M} (hp : ⟦p⟧ ∈ x.localInverseAt.source) :
    ∃ g : G, g • p ∈ (x.localInverseAt).target := by
  obtain ⟨g, hg⟩ := orbitRel_apply.mp (Quotient.exact
    (isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.apply_localInverseAt_of_mem hp))
  use g
  simpa [hg] using (x.localInverseAt).map_source hp

/-!
## Transition maps between charts
-/

variable (x y) in
/-- The transition map between the charts of the quotient associated to `x` and `y`. -/
@[to_additive
/-- The transition map between the charts of the quotient associated to `x` and `y`. -/]
def transitionMap : OpenPartialHomeomorph H H :=
  (chartAt H x.out).symm ≫ₕ ((x.localInverseAt).symm ≫ₕ y.localInverseAt) ≫ₕ chartAt H y.out

variable (x y) in
/-- Wherever `g` carries a point of `M` into the target of the local section at `y`, the transition
map of the quotient is just the action of `g`, read in the charts of `M` at `x.out` and `y.out`. -/
@[to_additive /-- Wherever `g` carries a point of `M` into the target of the local section at `y`,
the transition map of the quotient is just the additive action of `g`, read in the charts of `M`
at `x.out` and `y.out`. -/]
lemma transitionMap_eqOn_smul (g : G) : Set.EqOn (transitionMap x y)
    ((chartAt H x.out).symm ≫ₕ (Homeomorph.smul g).toOpenPartialHomeomorph ≫ₕ chartAt H y.out)
    ((chartAt H x.out).symm ⁻¹' ((g • ·) ⁻¹' (y.localInverseAt).target)) := by
  intro _ hz
  simpa [transitionMap] using
    congr((chartAt H y.out) $(localInverseAt_symm_trans_eqOn_smul x y g hz))

@[to_additive]
lemma mk_chartAt_symm_mem_localInverseAt_source {z : H} (hz : z ∈ (transitionMap x y).source) :
    ⟦(chartAt H x.out).symm z⟧ ∈ y.localInverseAt.source := by
  simp only [transitionMap, OpenPartialHomeomorph.trans_source, Set.mem_inter_iff, Set.mem_preimage,
    isLocalHomeomorph_quotientMk_of_properlyDiscontinuousSMul.localInverseAt_symm] at hz
  exact hz.2.1.2

end orbitRel.Quotient

/-!
## Smooth manifold structure on quotient by a smooth action
-/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω} [IsManifold I n M]

open orbitRel.Quotient IsManifold

variable (I) in
/-- The quotient of a `C^n` manifold by a free, properly discontinuous group action such that the
scalar multiplication `fun p : M ↦ g • p` is `C^n` is itself a `C^n` manifold, for the charts of
`MulAction.instChartedSpaceQuotient`. -/
@[to_additive /-- The quotient of a `C^n` manifold by a free, properly discontinuous additive group
action such that the translation `fun p : M ↦ g +ᵥ p` is `C^n` is itself a `C^n` manifold, for the
charts of `AddAction.instChartedSpaceQuotient`. -/]
instance isManifold_quotient_of_contMDiffConstSMul [ContMDiffConstSMul I n G M] :
    IsManifold I n (orbitRel.Quotient G M) where
  compatible := by
    rintro _ _ ⟨x, rfl⟩ ⟨y, rfl⟩
    rw [(localInverseAt x).trans_symm_eq_symm_trans_symm, (chartAt H x.out).symm.trans_assoc,
      ← (localInverseAt x).symm.trans_assoc]
    apply StructureGroupoid.locality
    intro z hz
    obtain ⟨g, hg⟩ :=
      exists_smul_mem_localInverseAt_target (mk_chartAt_symm_mem_localInverseAt_source hz)
    let t := ((chartAt H x.out).symm.source ∩ (chartAt H x.out).symm ⁻¹'
      ((g • ·) ⁻¹' (localInverseAt y).target))
    have ht : IsOpen t := (chartAt H x.out).symm.isOpen_inter_preimage <|
      (localInverseAt y).open_target.preimage (continuous_const_smul _)
    refine ⟨t, ht, ⟨hz.1, hg⟩, ?_⟩
    refine StructureGroupoid.restr_mem_of_eqOn (symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn
      (chart_mem_maximalAtlas x.out) (chart_mem_maximalAtlas y.out) ?_ ?_) ht
      ((transitionMap_eqOn_smul x y g).mono Set.inter_subset_right).symm ?_
    · rw [Homeomorph.toOpenPartialHomeomorph_apply]
      exact (ContMDiffConstSMul.contMDiff_const_smul g).contMDiffOn
    · rw [Homeomorph.toOpenPartialHomeomorph_symm_apply]
      exact (ContMDiffConstSMul.contMDiff_const_smul g⁻¹).contMDiffOn
    · rintro z' ⟨⟨h₁, _, h₂⟩, _, h₃⟩
      refine ⟨h₁, Set.mem_univ _, ?_⟩
      simpa [← localInverseAt_symm_trans_eqOn_smul x y g h₃] using h₂

end ProperlyDiscontinuousSMul

end MulAction

end
