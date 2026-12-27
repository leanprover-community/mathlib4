/-
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/
module

public import Mathlib.Geometry.Manifold.MFDeriv.NormedSpace

/-!
# Derivatives of maps in the tangent bundle

This file contains properties of derivatives which need the manifold structure of the tangent
bundle. Notably, it includes formulas for the tangent maps to charts, and unique differentiability
statements for subsets of the tangent bundle.
-/

@[expose] public section

open Bundle Set
open scoped Manifold

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M]
  [IsManifold I 1 M]
  {E' : Type*} [NormedAddCommGroup E'] [NormedSpace 𝕜 E'] {H' : Type*} [TopologicalSpace H']
  {I' : ModelWithCorners 𝕜 E' H'} {M' : Type*} [TopologicalSpace M'] [ChartedSpace H' M']
  [IsManifold I' 1 M']

/-- The derivative of the extended chart at a base point is the extended chart of the tangent
bundle, composed with the identification between the tangent bundle of the model space and the
product space. -/
theorem tangentMap_extChartAt {p q : TangentBundle I M} (h : q.proj ∈ (chartAt H p.proj).source) :
    tangentMap% (extChartAt I p.proj) q =
      (TotalSpace.toProd E E).symm (extChartAt I.tangent p q) := by
  dsimp only [tangentMap]
  rw [(mdifferentiableAt_extChartAt h).mfderiv]
  rfl

/-- The derivative of the inverse of the extended chart at a base point is the inverse of the
extended chart of the tangent bundle, composed with the identification between the tangent bundle of
the model space and the product space. -/
theorem tangentMapWithin_extChartAt_symm {p : TangentBundle I M} {q : TangentBundle 𝓘(𝕜, E) E}
    (h : q.proj ∈ (extChartAt I p.proj).target) :
    tangentMapWithin 𝓘(𝕜, E) I (extChartAt I p.proj).symm (extChartAt I p.proj).target q =
      (extChartAt I.tangent p).symm (TotalSpace.toProd E E q) := by
  have key := tangentCoordChange_def (I := I) (x := p.proj)
    (y := (extChartAt I p.proj).symm q.proj) (z := (extChartAt I p.proj).symm q.proj)
  rw [(extChartAt I p.proj).right_inv h] at key
  dsimp only [tangentMapWithin]
  rw [(mdifferentiableWithinAt_extChartAt_symm h).mfderivWithin, extChartAt_model_space_eq_id]
  simp only [writtenInExtChartAt, extChartAt_model_space_eq_id, PartialEquiv.refl_symm,
    PartialEquiv.refl_coe, PartialEquiv.refl_target, preimage_id, inter_univ, Function.comp_id]
  exact congr_arg (fun L : E →L[𝕜] E ↦
    (⟨(extChartAt I p.proj).symm q.proj, L q.snd⟩ : TangentBundle I M)) key.symm

/-- The derivative of the chart at a base point is the chart of the tangent bundle, composed with
the identification between the tangent bundle of the model space and the product space.
This abuses the defeq between the tangent bundle to `H` and the bundle with constant fiber `E`. -/
@[deprecated tangentMap_extChartAt +typeChanged (since := "2026-12-27")]
theorem tangentMap_chart {p q : TangentBundle I M} (h : q.proj ∈ (chartAt H p.proj).source) :
    tangentMap% (chartAt H p.proj) q =
      (TotalSpace.toProd _ _).symm
        ((chartAt (ModelProd H E) p : TangentBundle I M → ModelProd H E) q) := by
  dsimp [tangentMap]
  rw [mfderiv, ite_eq_left (mdifferentiableAt_chart h)]
  rfl

/-- The derivative of the inverse of the chart at a base point is the inverse of the chart of the
tangent bundle, composed with the identification between the tangent bundle of the model space and
the product space.
This abuses the defeq between the tangent bundle to `H` and the bundle with constant fiber `E`. -/
@[deprecated tangentMapWithin_extChartAt_symm +typeChanged (since := "2026-12-27")]
theorem tangentMap_chart_symm {p : TangentBundle I M} {q : TangentBundle I H}
    (h : q.proj ∈ (chartAt H p.proj).target) :
    tangentMap% (chartAt H p.proj).symm q =
      (chartAt (ModelProd H E) p).symm (TotalSpace.toProd H E q) := by
  dsimp only [tangentMap]
  rw [MDifferentiableAt.mfderiv_abuse (mdifferentiableAt_chart_symm h),
    show (extChartAt I q.proj).target = range I by simp only [mfld_simps]]
  have := tangentCoordChange_eq_range (I := I) (y := (chartAt H p.proj).symm q.proj)
    (by simpa using (chartAt H p.proj).map_target h)
  rw [show extChartAt I p.proj ((chartAt H p.proj).symm q.proj) = I q.proj by simp [h]] at this
  exact congr_arg (fun L : E →L[𝕜] E ↦
    (⟨(chartAt H p.proj).symm q.proj, L q.snd⟩ : TangentBundle I M)) this.symm

lemma mfderiv_extChartAt_eq_tangentCoordChange {x y : M} (hsrc : x ∈ (chartAt H y).source) :
    mfderiv% (extChartAt I y) x = tangentCoordChange I x y x := by
  rw [(mdifferentiableAt_extChartAt hsrc).mfderiv]
  rfl

@[deprecated mfderiv_extChartAt_eq_tangentCoordChange +typeChanged (since := "2026-12-27")]
lemma mfderiv_chartAt_eq_tangentCoordChange {x y : M} (hsrc : x ∈ (chartAt H y).source) :
    mfderiv% (chartAt H y) x = tangentCoordChange I x y x := by
  have := mdifferentiableAt_chart (I := I) hsrc
  simp [mfderiv, ite_eq_left this, Function.comp_assoc]
  rfl

/-- The preimage under the projection from the tangent bundle of a set with unique differential in
the basis also has unique differential. -/
theorem UniqueMDiffOn.tangentBundle_proj_preimage {s : Set M} (hs : UniqueMDiffOn I s) :
    UniqueMDiffOn I.tangent (π E (TangentSpace I) ⁻¹' s) :=
  hs.bundle_preimage _

/- TODO: define `vmfderiv` for the derivative from a vector space to a manifold, and use it
to rewrite the last term in the expression below. -/
/-- To write a linear map between tangent spaces in coordinates amounts to precomposing and
postcomposing it with derivatives of extended charts.
Concrete version of `inTangentCoordinates_eq`. -/
lemma inTangentCoordinates_eq_mfderiv_comp
    {N : Type*} {f : N → M} {g : N → M'}
    {ϕ : Π x : N, TangentSpace% (f x) →L[𝕜] TangentSpace% (g x)} {x₀ : N} {x : N}
    (hx : f x ∈ (chartAt H (f x₀)).source) (hy : g x ∈ (chartAt H' (g x₀)).source) :
    inTangentCoordinates I I' f g ϕ x₀ x =
      mvfderiv I' (extChartAt I' (g x₀)) (g x) ∘L (ϕ x) ∘L
      (mfderiv[(extChartAt I (f x₀)).target] (extChartAt I (f x₀)).symm (extChartAt I (f x₀) (f x))
        ∘L (NormedSpace.fromTangentSpace
          (extChartAt I (f x₀) (f x))).symm.toContinuousLinearMap) := by
  rw [inTangentCoordinates_eq f g ϕ hx hy, tangentBundleCore_coordChange,
    tangentBundleCore_coordChange]
  congr
  · have : MDiffAt (extChartAt I' (g x₀)) (g x) := mdifferentiableAt_extChartAt hy
    simp_all [mvfderiv, mfderiv]
    rfl
  · simp only [mfderivWithin, writtenInExtChartAt]
    rw [ite_eq_left]
    · simp [Function.comp_def, OpenPartialHomeomorph.left_inv (chartAt H (f x₀)) hx]
      rfl
    · apply mdifferentiableWithinAt_extChartAt_symm
      apply (extChartAt I (f x₀)).map_source
      simpa using hx

/-- To write a linear map between tangent spaces in coordinates amounts to precomposing and
postcomposing it with derivatives of extended charts.
Concrete version of `inTangentCoordinates_eq`, abusing defeq between the tangent space to the model
space and the model space. -/
lemma inTangentCoordinates_eq_mfderiv_comp_abuse
    {N : Type*} {f : N → M} {g : N → M'}
    {ϕ : Π x : N, TangentSpace% (f x) →L[𝕜] TangentSpace% (g x)} {x₀ : N} {x : N}
    (hx : f x ∈ (chartAt H (f x₀)).source) (hy : g x ∈ (chartAt H' (g x₀)).source) :
    inTangentCoordinates I I' f g ϕ x₀ x =
      mfderiv% (extChartAt I' (g x₀)) (g x) ∘L (ϕ x) ∘L
      mfderiv[(extChartAt I (f x₀)).target] (extChartAt I (f x₀)).symm
        (extChartAt I (f x₀) (f x)) :=
  inTangentCoordinates_eq_mfderiv_comp hx hy

open Bundle
variable (I) in
/-- The canonical identification between the tangent bundle to the model space and the product,
as a diffeomorphism. -/
def tangentBundleModelSpaceDiffeomorph (n : ℕ∞) :
    TangentBundle I H ≃ₘ^n⟮I.tangent, I.prod 𝓘(𝕜, E)⟯ ModelProd H E where
  __ := TotalSpace.toProd H E
  contMDiff_toFun := contMDiff_tangentBundleModelSpaceHomeomorph
  contMDiff_invFun := contMDiff_tangentBundleModelSpaceHomeomorph_symm
