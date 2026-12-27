/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.Deriv.Inverse
import Mathlib.Analysis.Complex.OpenMapping
import Mathlib.Analysis.Complex.RemovableSingularity

/-!
# Injective holomorphic functions

In this file we prove that a function `f : ℂ → ℂ`
that is complex differentiable and injective on an open set `U`
has nonzero derivative at all points of `U`, and its inverse is analytic on `f '' U`.

First, the inverse function is continuous by the open mapping theorem,
hence it is differentiable at `f z` whenever `deriv f z ≠ 0`.
Since the zeros of `deriv f` are isolated,
the removable singularity theorem implies that the inverse is analytic at the other points too.
Finally, the chain rule implies that `deriv f` has no zeros on `U`.
-/

open Complex Set Metric Function Filter
open scoped Topology

variable {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

/-- Auxiliary lemma for `DifferentiableOn.deriv_ne_zero_of_injOn`
and `DifferentiableOn.analyticAt_invFunOn`. -/
theorem deriv_ne_zero_and_analyticAt_invFunOn (hU : IsOpen U)
    (hf : DifferentiableOn ℂ f U) (hinj : InjOn f U) :
    ∀ z ∈ U, deriv f z ≠ 0 ∧ AnalyticAt ℂ (invFunOn f U) (f z) := by
  set g := invFunOn f U
  have hgf : ∀ z ∈ U, g (f z) = z := hinj.leftInvOn_invFunOn
  have hmap : ∀ z ∈ U, 𝓝 (f z) ≤ map f (𝓝 z) := by
    intro z hz
    refine (hf.analyticAt (hU.mem_nhds hz)).eventually_constant_or_nhds_le_map_nhds.resolve_left
      fun h ↦ ?_
    obtain ⟨w, ⟨hw, hwU⟩, hne⟩ := ((h.and (hU.mem_nhds hz)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] z, w ≠ z)).exists
    exact hne (hinj hwU hz hw)
  have hgc : ∀ z ∈ U, ContinuousAt g (f z) := by
    intro z hz
    rw [ContinuousAt, hgf z hz]
    refine (tendsto_map'_iff.mpr ?_).mono_left (hmap z hz)
    exact tendsto_id.congr' <| (hU.eventually_mem hz).mono fun w hw ↦ (hgf w hw).symm
  have hfg : ∀ z ∈ U, ∀ᶠ y in 𝓝 (f z), f (g y) = y := fun z hz ↦
    hmap z hz <| (hU.eventually_mem hz).mono fun w hw ↦ by simp [hgf w hw]
  have hgd : ∀ z ∈ U, deriv f z ≠ 0 → DifferentiableAt ℂ g (f z) := by
    intro z hz hz'
    refine (HasDerivAt.of_local_left_inverse (hgc z hz) ?_ hz' (hfg z hz)).differentiableAt
    rw [hgf z hz]
    exact (hf.differentiableAt (hU.mem_nhds hz)).hasDerivAt
  intro z hz
  have hfz := hf.differentiableAt (hU.mem_nhds hz)
  have hdf : ∀ᶠ w in 𝓝[≠] z, deriv f w ≠ 0 := by
    refine ((hf.deriv hU).analyticAt (hU.mem_nhds hz)).eventually_eq_zero_or_eventually_ne_zero
      |>.resolve_left fun h ↦ ?_
    obtain ⟨r, hr, hrU⟩ := Metric.eventually_nhds_iff_ball.mp (h.and (hU.eventually_mem hz))
    obtain ⟨w, hw, hne⟩ := ((isOpen_ball.eventually_mem (mem_ball_self hr)).filter_mono
      nhdsWithin_le_nhds |>.and (self_mem_nhdsWithin : ∀ᶠ w in 𝓝[≠] z, w ≠ z)).exists
    refine hne (hinj (hrU w hw).2 hz ?_)
    exact isOpen_ball.is_const_of_deriv_eq_zero (convex_ball z r).isPreconnected
      (hf.mono fun w hw ↦ (hrU w hw).2) (fun w hw ↦ (hrU w hw).1) hw (mem_ball_self hr)
  have hga : AnalyticAt ℂ g (f z) := by
    refine analyticAt_of_eventually_nhdsNE_differentiableAt_of_continuousAt ?_ (hgc z hz)
    rw [eventually_nhdsWithin_iff] at hdf ⊢
    refine hmap z hz <| mem_map.mpr ?_
    filter_upwards [hdf, hU.mem_nhds hz] with w hw hwU hne
    exact hgd w hwU (hw fun h ↦ hne (by simp_all))
  refine ⟨fun h₀ ↦ ?_, hga⟩
  have h1 := hga.differentiableAt.hasDerivAt.comp z hfz.hasDerivAt
  have h2 : HasDerivAt (g ∘ f) 1 z :=
    (hasDerivAt_id z).congr_of_eventuallyEq <| (hU.eventually_mem hz).mono hgf
  simpa [h₀] using h1.unique h2

public section

/-- If `f` is complex differentiable and injective on an open set `U`,
then its derivative does not vanish on `U`. -/
theorem DifferentiableOn.deriv_ne_zero_of_injOn (hf : DifferentiableOn ℂ f U) (hU : IsOpen U)
    (hinj : InjOn f U) (hz : z ∈ U) : _root_.deriv f z ≠ 0 :=
  (deriv_ne_zero_and_analyticAt_invFunOn hU hf hinj z hz).1

/-- If `f` is complex differentiable and injective on an open set `U`,
then its inverse is analytic at `f z` for all `z ∈ U`. -/
theorem DifferentiableOn.analyticAt_invFunOn (hf : DifferentiableOn ℂ f U) (hU : IsOpen U)
    (hinj : InjOn f U) (hz : z ∈ U) : AnalyticAt ℂ (invFunOn f U) (f z) :=
  (deriv_ne_zero_and_analyticAt_invFunOn hU hf hinj z hz).2

end
