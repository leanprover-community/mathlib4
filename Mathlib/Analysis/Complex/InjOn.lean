/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Complex.CauchyIntegral

import Mathlib.Analysis.Calculus.InverseFunctionTheorem.Analytic
import Mathlib.Analysis.Complex.Rouche

/-!
# Injective holomorphic functions

In this file we prove that a function `f : ℂ → ℂ`
that is analytic at `z` and is injective on a neighborhood of `z`
has nonzero derivative at `z`, and its inverse is analytic at `f z`.

Indeed, for `y ≠ f z` near `f z`, the number of solutions of `f w = y` near `z`
is equal to the order of vanishing of `f w - f z` at `w = z`,
see `AnalyticAt.exists_mem_nhds_forall_ncard_eq_analyticOrderNatAt`.
Since `f` is injective, this order is equal to one, hence `deriv f z ≠ 0`.
-/

public section

open Set Filter Function
open scoped Topology

variable {f : ℂ → ℂ} {U : Set ℂ} {z : ℂ}

/-- If `f` is analytic at `z` and is injective on a neighborhood of `z`,
then its derivative at `z` is not zero. -/
theorem AnalyticAt.deriv_ne_zero_of_injOn (hf : AnalyticAt ℂ f z) (hU : U ∈ 𝓝 z)
    (hinj : InjOn f U) : deriv f z ≠ 0 := by
  rw [← hf.analyticOrderNatAt_sub_le_one_iff]
  · obtain ⟨V, hV, hVf⟩ := hf.exists_mem_nhds_forall_ncard_eq_analyticOrderNatAt
    obtain ⟨y, hfin, hy, -⟩ := (hVf (V ∩ U) (inter_mem hV hU) inter_subset_left).exists
    rw [← hy, ncard_le_one hfin]
    exact fun a ha b hb ↦ hinj ha.1.2 hb.1.2 (ha.2.trans hb.2.symm)
  · intro hord
    simp only [analyticOrderAt_eq_top, sub_eq_zero] at hord
    obtain ⟨w, hwz, hfwz, hwU⟩ : ∃ w ≠ z, f w = f z ∧ w ∈ U :=
      (hord.and <| eventually_mem_set.mpr hU).exists_ne
    exact absurd (hinj hwU (mem_of_mem_nhds hU) hfwz) hwz

/-- If `f` is analytic at `z` and is injective on a neighborhood `U` of `z`,
then its inverse is analytic at `f z`. -/
theorem AnalyticAt.analyticAt_invFunOn (hf : AnalyticAt ℂ f z) (hU : U ∈ 𝓝 z)
    (hinj : InjOn f U) : AnalyticAt ℂ (invFunOn f U) (f z) := by
  rw [← analyticAt_comp_iff_of_deriv_ne_zero hf (hf.deriv_ne_zero_of_injOn hU hinj)]
  exact analyticAt_id.congr <| .symm <| mem_of_superset hU hinj.leftInvOn_invFunOn

/-- If `f` is complex differentiable and injective on an open set `U`,
then its derivative does not vanish on `U`. -/
theorem DifferentiableOn.deriv_ne_zero_of_injOn (hf : DifferentiableOn ℂ f U) (hU : IsOpen U)
    (hinj : InjOn f U) (hz : z ∈ U) : deriv f z ≠ 0 :=
  (hf.analyticAt (hU.mem_nhds hz)).deriv_ne_zero_of_injOn (hU.mem_nhds hz) hinj

/-- If `f` is complex differentiable and injective on an open set `U`,
then its inverse is analytic at `f z` for all `z ∈ U`. -/
theorem DifferentiableOn.analyticAt_invFunOn (hf : DifferentiableOn ℂ f U) (hU : IsOpen U)
    (hinj : InjOn f U) (hz : z ∈ U) : AnalyticAt ℂ (invFunOn f U) (f z) :=
  (hf.analyticAt (hU.mem_nhds hz)).analyticAt_invFunOn (hU.mem_nhds hz) hinj

/-- If `f` is complex differentiable and injective on an open set `U`,
then its inverse is analytic at `f z` for all `z ∈ U`. -/
theorem DifferentiableOn.analyticOnNhd_invFunOn (hf : DifferentiableOn ℂ f U) (hU : IsOpen U)
    (hinj : InjOn f U) : AnalyticOnNhd ℂ (invFunOn f U) (f '' U) :=
  forall_mem_image.mpr fun _ ↦ hf.analyticAt_invFunOn hU hinj

end
