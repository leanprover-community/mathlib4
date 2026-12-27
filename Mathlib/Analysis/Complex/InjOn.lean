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
see `AnalyticAt.exists_mem_nhds_forall_encard_eq_analyticOrderNatAt`.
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
  obtain ⟨V, hV, hVf⟩ := hf.exists_mem_nhds_forall_encard_eq_analyticOrderNatAt
  obtain ⟨y, hy⟩ := (hVf (V ∩ U) (inter_mem hV hU) inter_subset_left).exists
  have hf' : AnalyticAt ℂ (f · - f z) z := hf.sub analyticAt_const
  have hle : analyticOrderNatAt (f · - f z) z ≤ 1 := by
    rw [← Nat.cast_le (α := ℕ∞), ← hy, Nat.cast_one, encard_le_one_iff]
    exact fun a b ha hb ↦ hinj ha.1.2 hb.1.2 (ha.2.trans hb.2.symm)
  have hord : analyticOrderAt (f · - f z) z ≠ ⊤ := by
    rw [ne_eq, analyticOrderAt_eq_top]
    intro h
    obtain ⟨w, ⟨hw, hwU⟩, hne⟩ := (((h.and hU).filter_mono nhdsWithin_le_nhds).and
      (eventually_mem_nhdsWithin (a := z) (s := {z}ᶜ))).exists
    exact hne (hinj hwU (mem_of_mem_nhds hU) (sub_eq_zero.mp hw))
  rw [← Nat.cast_le (α := ℕ∞), Nat.cast_analyticOrderNatAt hord,
    ← hf.analyticOrderAt_deriv_add_one, Nat.cast_one] at hle
  rw [← hf.deriv.analyticOrderAt_eq_zero]
  exact nonpos_iff_eq_zero.mp <| (ENat.add_le_add_iff_right ENat.one_ne_top).mp <|
    hle.trans_eq (zero_add 1).symm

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

end
