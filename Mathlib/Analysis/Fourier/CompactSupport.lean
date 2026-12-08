/-
Copyright (c) 2026 Seewoo Lee. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Seewoo Lee
-/
module

public import Mathlib.Analysis.Calculus.FDeriv.Defs
public import Mathlib.Analysis.Fourier.FourierTransform

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.LpSpace

/-!
# A function and its Fourier transform cannot both have compact support

Let `V` be a nontrivial finite-dimensional real inner product space. If an integrable
function `f : V → E` and its Fourier transform `𝓕 f` both have compact support, then `f = 0`
almost everywhere.

## Main results

* `HasCompactSupport.differentiable_integral_cexp_mul_smul`: if `f` is integrable with compact
  support and `g` is continuous, then `z ↦ ∫ x, exp (z * g x) • f x` is entire.
* `Real.fourier_eq_zero_of_hasCompactSupport`: if both `f` and `𝓕 f` have compact support, then
  `𝓕 f = 0`.
* `Real.ae_eq_zero_of_hasCompactSupport_fourier`: if `f` is integrable and both `f` and `𝓕 f` have
  compact support, then `f = 0` almost everywhere.
* `Real.eq_zero_of_hasCompactSupport_fourier`: if `f` is continuous and both `f` and `𝓕 f` have
  compact support, then `f = 0`.

## Proof sketch

Fix `ξ ≠ 0` and let `F z = ∫ x, exp (-2πi z ⟪x, ξ⟫) • f x` for `z : ℂ`, so that
`F t = 𝓕 f (t • ξ)` for real `t`. Since `f` has compact support, `F` is entire
(`HasCompactSupport.differentiable_integral_cexp_mul_smul`). If `𝓕 f` vanishes outside the ball
of radius `R`, then `F` vanishes on the real half-line `t > R / ‖ξ‖`, so `F = 0` by the identity
theorem. Every point of `V` is of the form `t • ξ` with `t` real and `ξ ≠ 0` (here we use that `V`
is nontrivial), hence `𝓕 f = 0`. Since the Fourier transform is injective on integrable functions,
`f = 0` almost everywhere, and everywhere if `f` is continuous.
-/

@[expose] public section

open MeasureTheory Set Complex
open scoped FourierTransform Real RealInnerProductSpace

section Laplace

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℂ E] {μ : Measure X} {f : X → E} {g : X → ℂ}

/-- If `f` is integrable with compact support and `g` is continuous, then
`z ↦ ∫ x, exp (z * g x) • f x` is an entire function. -/
theorem HasCompactSupport.differentiable_integral_cexp_mul_smul (hsupp : HasCompactSupport f)
    (hf : Integrable f μ) (hg : Continuous g) :
    Differentiable ℂ fun z : ℂ ↦ ∫ x, cexp (z * g x) • f x ∂μ := by
  obtain ⟨M, hM⟩ := hsupp.isCompact.exists_bound_of_continuousOn hg.continuousOn
  replace hM (x : X) (hx : f x ≠ 0) : ‖g x‖ ≤ M := hM x (subset_tsupport f hx)
  have hexp (z : ℂ) (x : X) (hx : f x ≠ 0) : ‖cexp (z * g x)‖ ≤ Real.exp (‖z‖ * M) := by
    have : rexp ‖z * g x‖ ≤ rexp (‖z‖ * M) := by
      rw [norm_mul]
      gcongr
      exact hM x hx
    exact (norm_exp_le_exp_norm _).trans this
  have hmeas (z : ℂ) : AEStronglyMeasurable (fun x ↦ cexp (z * g x) • f x) μ :=
    (by fun_prop : Continuous fun x ↦ cexp (z * g x)).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  intro z₀
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds z₀ one_pos)
    (.of_forall hmeas) ?_ (F' := fun z x ↦ (cexp (z * g x) * g x) • f x)
    (bound := fun x ↦ Real.exp ((‖z₀‖ + 1) * M) * M * ‖f x‖) ?_ ?_ ?_ ?_).2.differentiableAt
  · refine (hf.norm.const_mul (Real.exp (‖z₀‖ * M))).mono' (hmeas z₀) (.of_forall fun x ↦ ?_)
    by_cases hx : f x = 0
    · simp [hx]
    · rw [norm_smul]
      gcongr
      exact hexp z₀ x hx
  · exact (by fun_prop : Continuous fun x ↦ cexp (z₀ * g x) * g x).aestronglyMeasurable.smul
      hf.aestronglyMeasurable
  · refine .of_forall fun x z hz ↦ ?_
    by_cases hx : f x = 0
    · simp [hx]
    · have hz : ‖z‖ ≤ ‖z₀‖ + 1 := (norm_le_norm_add_norm_sub' z z₀).trans <| by
        gcongr; exact (mem_ball_iff_norm.1 hz).le
      rw [norm_smul, norm_mul]
      gcongr
      · exact (hexp z x hx).trans <|
          Real.exp_le_exp.2 (mul_le_mul_of_nonneg_right hz ((norm_nonneg _).trans (hM x hx)))
      · exact hM x hx
  · exact hf.norm.const_mul _
  · exact .of_forall fun x z _ ↦ (hasDerivAt_mul_const (g x)).cexp.smul_const (f x)

end Laplace

variable {V E : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V] [NormedAddCommGroup E] [NormedSpace ℂ E] {f : V → E}

namespace Real

/-- If a function `f` and its Fourier transform both have compact support, then the Fourier
transform of `f` vanishes. This holds trivially if `f` is not integrable, since then `𝓕 f = 0`
by convention. -/
theorem fourier_eq_zero_of_hasCompactSupport [Nontrivial V] (hsupp : HasCompactSupport f)
    (hfourier : HasCompactSupport (𝓕 f)) : 𝓕 f = 0 := by
  by_cases hE : CompleteSpace E
  swap
  · exact funext fun _ ↦ integral_of_not_completeSpace hE
  by_cases hf : Integrable f
  swap
  · exact funext fun _ ↦ integral_undef (by simpa using hf)
  suffices h : ∀ ξ ≠ 0, ∀ t : ℝ, 𝓕 f (t • ξ) = 0 by
    ext ξ
    obtain rfl | hξ := eq_or_ne ξ 0
    · obtain ⟨e, he⟩ := exists_ne (0 : V)
      simpa using h e he 0
    · simpa using h ξ hξ 1
  intro ξ hξ
  obtain ⟨R, hR0, hR⟩ := hfourier.exists_pos_le_norm
  have hξ' : 0 < ‖ξ‖ := norm_pos_iff.2 hξ
  let F (z : ℂ) : E := ∫ x, cexp (z * (-2 * π * I * ⟪x, ξ⟫)) • f x
  have hF (t : ℝ) : F t = 𝓕 f (t • ξ) := by
    simp only [F, fourier_eq', inner_smul_right]
    congr! 4
    push_cast
    ring
  have hFa : AnalyticOnNhd ℂ F univ := analyticOnNhd_univ_iff_differentiable.2 <|
    hsupp.differentiable_integral_cexp_mul_smul hf (by fun_prop)
  set a := R / ‖ξ‖
  have hcl : (a : ℂ) ∈ closure ({z | F z = 0} \ {(a : ℂ)}) := by
    refine closure_mono ?_ (image_closure_subset_closure_image continuous_ofReal
      (mem_image_of_mem _ (by simp : a ∈ closure (Ioi a))))
    rintro _ ⟨t, ht : a < t, rfl⟩
    refine ⟨(hF t).trans (hR _ ?_), by simpa using ht.ne'⟩
    rw [norm_smul, Real.norm_of_nonneg ((div_pos hR0 hξ').trans ht).le]
    exact ((div_lt_iff₀ hξ').1 ht).le
  exact fun t ↦ (hF t).symm.trans <|
    hFa.eqOn_zero_of_preconnected_of_mem_closure isPreconnected_univ (mem_univ _) hcl (mem_univ _)

/-- If an integrable function `f` and its Fourier transform both have compact support, then `f`
vanishes almost everywhere. -/
theorem ae_eq_zero_of_hasCompactSupport_fourier [Nontrivial V] [CompleteSpace E]
    (hf : Integrable f) (hsupp : HasCompactSupport f) (hfourier : HasCompactSupport (𝓕 f)) :
    f =ᵐ[volume] 0 :=
  hf.ae_eq_zero_of_fourier_eq_zero (fourier_eq_zero_of_hasCompactSupport hsupp hfourier)

/-- If a continuous function `f` and its Fourier transform both have compact support, then
`f = 0`. -/
theorem eq_zero_of_hasCompactSupport_fourier [Nontrivial V] [CompleteSpace E] (hcont : Continuous f)
    (hsupp : HasCompactSupport f) (hfourier : HasCompactSupport (𝓕 f)) : f = 0 :=
  (hcont.ae_eq_iff_eq volume continuous_const).mp <| ae_eq_zero_of_hasCompactSupport_fourier
    (hcont.integrable_of_hasCompactSupport hsupp) hsupp hfourier

end Real
