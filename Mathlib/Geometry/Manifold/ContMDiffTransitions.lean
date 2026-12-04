/-
Copyright (c) 2026 Pepa Montero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Pepa Montero
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs

import Mathlib.Geometry.Manifold.ContMDiff.Atlas
import Mathlib.Geometry.Manifold.ContMDiff.Basic
import Mathlib.Geometry.Manifold.Notation

/-!
# Manifold structure induced by a local homeomorphism

Let `M` be a `C^n` manifold and let `f : M → M'` be a local homeomorphism with a right inverse `g`.

Pushing the charts of `M` forward along `f` gives a charted space structure
`IsLocalHomeomorph.chartedSpaceOfRightInverse` on `M'`, where the chart at `y : M'` is the local
inverse of `f` at `g y : M`, followed by the chart of `M` at `g y`.

This file shows that, for this structure, if `f` satisfies a certain condition
`ContMDiffTransitions I n f`, then `M'` is a `C^n` manifold and `f` is `C^n`.

## Main definitions

* `ContMDiffTransitions I n f`: any two points `x`, `y` with `f x = f y` are related by a map
  `σ : M → M` with `σ x = y` which preserves `f` near `x` and is `C^n` at `x`.

## Main results

* `IsLocalHomeomorph.isManifold_of_rightInverse`: if `M` is a `C^n` manifold and
  `ContMDiffTransitions I n f` holds, then `M'` is a `C^n` manifold for the charted space
  structure `hf.chartedSpaceOfRightInverse hg`.
* `IsLocalHomeomorph.isManifold`: the same for a surjective `f`, with the charted space
  structure `hf.chartedSpace hf'`.
* `IsLocalHomeomorph.contMDiff_of_rightInverse`: if `ContMDiffTransitions I n f` holds, then `f`
  is `C^n` for the charted space structure `hf.chartedSpaceOfRightInverse hg`.
* `IsLocalHomeomorph.contMDiff`: the same for a surjective `f`, with the charted space
  structure `hf.chartedSpace hf'`.

## TODO

* Show that, under `ContMDiffTransitions I n f`, `f` is an `IsLocalDiffeomorph` for this
  structure, and deduce that `φ : M' → N` is `C^n` if and only if `φ ∘ f` is.
* Conversely, show that if `f` is a `C^n` local diffeomorphism for some `C^n` manifold structure
  on `M'`, then `ContMDiffTransitions I n f` holds.
* Show that the maximal atlas of `hf.chartedSpaceOfRightInverse hg` does not depend on the choice
  `g` of right inverse.

## Tags

smooth manifold, local homeomorphism, charted space
-/

public noncomputable section

open scoped ContDiff Manifold Topology

variable {M : Type*} [TopologicalSpace M]
  {H : Type*} [TopologicalSpace H] [ChartedSpace H M]
  {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {I : ModelWithCorners 𝕜 E H} {n : ℕ∞ω}
  {M' : Type*} [TopologicalSpace M']
  {f : M → M'} {g : M' → M}

/-! ### The `ContMDiffTransitions` condition -/

variable (I n f) in
/-- If `x` and `y` belong to the same fiber of `f : M → M'`, there is a map `σ` sending `x` to `y`,
which is `C^n` at `x`, and such that `f ∘ σ = f` near `x`.

For convenience, `σ` is a globally defined map of type `σ : M → M`. Only its germ at `x` matters,
so one could equivalently ask for `σ : Filter.Germ (𝓝 x) M`. -/
@[expose]
def ContMDiffTransitions : Prop :=
  ∀ {x y : M}, f x = f y → ∃ σ : M → M, σ x = y ∧ CMDiffAt n σ x ∧ f ∘ σ =ᶠ[𝓝 x] f

namespace IsLocalHomeomorph

/-- If `f` is a local homeomorphism and `ContMDiffTransitions I n f` holds,
the transition map between two local inverses of `f` is `C^n` on its source. -/
lemma contMDiffOn_localInverseAt_symm_trans
    (hf : IsLocalHomeomorph f) (h : ContMDiffTransitions I n f) (x y : M) :
    letI τ : OpenPartialHomeomorph M M := (hf.localInverseAt x).symm ≫ₕ hf.localInverseAt y
    CMDiff[τ.source] n τ := by
  set τ := (hf.localInverseAt x).symm ≫ₕ hf.localInverseAt y
  have hτ {z : M} (hz : z ∈ τ.source) : f (τ z) = f z := by
    simpa [τ] using hf.apply_localInverseAt_of_mem (by simpa using hz.2)
  intro z hz
  -- Let `τ` be a transition map between `x : M` and `y`.
  -- At each `z ∈ τ.source`, the hypothesis `h` exhibits a `C^n` map `σ` near `z` mapping `z`
  -- to `τ z`. We show that `σ` and `τ` coincide near `z`.
  obtain ⟨σ, hσz, hσ, hfσ⟩ := h (hτ hz).symm
  refine (hσ.congr_of_eventuallyEq ?_).contMDiffWithinAt
  have ht : (hf.localInverseAt y).target ∈ 𝓝 (σ z) :=
    (hf.localInverseAt y).open_target.mem_nhds (hσz ▸ (τ.map_source hz).1)
  filter_upwards [τ.open_source.mem_nhds hz, hσ.continuousAt.preimage_mem_nhds ht, hfσ]
    with z' hz' hσz' hfσz'
  exact hf.injOn_localInverseAt_target (τ.map_source hz').1 hσz' ((hτ hz').trans hfσz'.symm)

/-! ### Manifold structure -/

/-- If `M` is a `C^n` manifold, `f : M → M'` is a local homeomorphism and
`ContMDiffTransitions I n f` holds, `M'` is a `C^n` manifold for the charts
`hf.chartedSpaceOfRightInverse hg` pushed forward from `M`. -/
theorem isManifold_of_rightInverse [IsManifold I n M]
    (hf : IsLocalHomeomorph f) (hg : Function.RightInverse g f) (h : ContMDiffTransitions I n f) :
    letI : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
    IsManifold I n M' := by
  let : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
  refine { compatible := ?_ }
  rintro - - ⟨y, rfl⟩ ⟨y', rfl⟩
  rw [OpenPartialHomeomorph.trans_symm_eq_symm_trans_symm, (chartAt H (g y)).symm.trans_assoc,
    ← (hf.localInverseAt (g y)).symm.trans_assoc]
  exact symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn
    (IsManifold.chart_mem_maximalAtlas _) (IsManifold.chart_mem_maximalAtlas _)
    (hf.contMDiffOn_localInverseAt_symm_trans h _ _)
    (hf.contMDiffOn_localInverseAt_symm_trans h _ _)

/-- If `M` is a `C^n` manifold, `f : M → M'` is a surjective local homeomorphism and
`ContMDiffTransitions I n f` holds, then `M'` is a `C^n` manifold for the charts
`hf.chartedSpace hf'` pushed forward from `M`. -/
theorem isManifold [IsManifold I n M]
    (hf : IsLocalHomeomorph f) (hf' : f.Surjective) (h : ContMDiffTransitions I n f) :
    letI : ChartedSpace H M' := hf.chartedSpace hf'
    IsManifold I n M' :=
  hf.isManifold_of_rightInverse _ h

/-! ### Smoothness of `f` -/

/-- If `f : M → M'` is a local homeomorphism with right inverse `g`, then `f` is `C^n` at `g y`
for the charts `hf.chartedSpaceOfRightInverse hg` pushed forward from `M`. -/
lemma contMDiffAt_of_rightInverse
    (hf : IsLocalHomeomorph f) (hg : Function.RightInverse g f) (y : M') :
    letI : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
    CMDiffAt n f (g y) := by
  let : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
  suffices CMDiffAt n (hf.localInverseAt (g y)).symm (g y) by rwa [hf.localInverseAt_symm] at this
  rw [contMDiffAt_iff]
  refine ⟨OpenPartialHomeomorph.continuousAt _ (by simp), ?_⟩
  -- The chart of `M'` at `y` is `hf.localInverseAt (g y)` followed by the chart of `M` at `g y`.
  -- So in the charts at `g y` and `y`, the map `(hf.localInverseAt (g y)).symm` is the identity
  -- on the target of `extChartAt I y`.
  rw [show (hf.localInverseAt (g y)).symm (g y) = y by simpa using hg y]
  refine contDiffWithinAt_id.congr_of_eventuallyEq_of_mem ?_ (Set.mem_range_self _)
  have hgy : extChartAt I (g y) (g y) ∈ (extChartAt I y).target := by
    have := mem_extChartAt_target (I := I) y
    change extChartAt I (g y) (hf.localInverseAt (g y) y) ∈ _ at this
    rwa [show hf.localInverseAt (g y) y = g y by
      simpa [hg y] using hf.localInverseAt_apply_self (x := g y)] at this
  filter_upwards [extChartAt_target_mem_nhdsWithin_of_mem hgy] with z hz
  exact (extChartAt I y).right_inv hz

/-- If `f : M → M'` is a local homeomorphism with right inverse `g` and
`ContMDiffTransitions I n f` holds, then `f` is `C^n` for the charts
`hf.chartedSpaceOfRightInverse hg` pushed forward from `M`. -/
theorem contMDiff_of_rightInverse
    (hf : IsLocalHomeomorph f) (hg : Function.RightInverse g f) (h : ContMDiffTransitions I n f) :
    letI : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
    CMDiff n f := by
  let : ChartedSpace H M' := hf.chartedSpaceOfRightInverse hg
  intro x
  obtain ⟨σ, hσx, hσ, hfσ⟩ := h (hg (f x)).symm
  refine ContMDiffAt.congr_of_eventuallyEq ?_ hfσ.symm
  refine ContMDiffAt.comp x ?_ hσ
  rw [hσx]
  exact hf.contMDiffAt_of_rightInverse hg (f x)

/-- If `f : M → M'` is a surjective local homeomorphism and `ContMDiffTransitions I n f` holds,
then `f` is `C^n` for the charts `hf.chartedSpace hf'` pushed forward from `M`. -/
theorem contMDiff
    (hf : IsLocalHomeomorph f) (hf' : f.Surjective) (h : ContMDiffTransitions I n f) :
    letI : ChartedSpace H M' := hf.chartedSpace hf'
    CMDiff n f :=
  hf.contMDiff_of_rightInverse _ h

end IsLocalHomeomorph

end
