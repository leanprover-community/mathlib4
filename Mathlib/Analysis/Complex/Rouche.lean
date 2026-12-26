/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Calculus.DiffContOnCl
public import Mathlib.Analysis.Calculus.LogDeriv
public import Mathlib.Analysis.Meromorphic.Divisor
public import Mathlib.MeasureTheory.Integral.CircleIntegral

import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Meromorphic.FactorizedRational
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Argument principle and Rouché's theorem

In this file we prove the argument principle for meromorphic functions on a closed disc
and Rouché's theorem in its symmetric form:
if `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on the boundary circle,
then `f` and `g` have the same number of zeros (counted with multiplicities) in the closed disc.

## Main results

* `Complex.circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`,
  `Complex.circleIntegral_logDeriv_eq_finsum_divisor_closedBall`:
  the argument principle for a function meromorphic on a closed disc.
* `Complex.finsum_divisor_closedBall_eq_of_norm_sub_lt`: Rouché's theorem for meromorphic functions.
* `Complex.finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt`: Rouché's theorem
  for functions that are analytic an open disc and continuous on its closure.
-/

public section

open Filter Function MeromorphicOn Metric
open scoped Real Topology

namespace Complex

variable {c : ℂ} {r : ℝ} {f g : ℂ → ℂ}

/-- If two functions `f g : ℂ → ℂ` are analytic on a neighborhood of the circle `sphere c r`
and never have opposite directions, `‖f z - g z‖ < ‖f z‖ + ‖g z‖` for all `z ∈ sphere c r`,
then the integrals of `logDeriv f` and of `logDeriv g` over the circle are equal.
-/
theorem circleIntegral_logDeriv_congr_of_norm_sub_lt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (sphere c r)) (hg : AnalyticOnNhd ℂ g (sphere c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ∮ z in C(c, r), logDeriv f z = ∮ z in C(c, r), logDeriv g z := by
  have hf₀ : ∀ z ∈ sphere c r, f z ≠ 0 := fun z hz ↦ left_ne_zero_of_norm_sub_lt_add (hfg z hz)
  have hg₀ : ∀ z ∈ sphere c r, g z ≠ 0 := fun z hz ↦ right_ne_zero_of_norm_sub_lt_add (hfg z hz)
  have hflog : AnalyticOnNhd ℂ (logDeriv f) (sphere c r) := hf.deriv.div hf hf₀
  have hglog : AnalyticOnNhd ℂ (logDeriv g) (sphere c r) := hg.deriv.div hg hg₀
  have hslit : ∀ z ∈ sphere c r, f z / g z ∈ slitPlane := by
    intro z hz
    rw [div_mem_slitPlane_iff_norm_sub_lt_add]
    exact hfg z hz
  have hfg_diff : ∀ z ∈ sphere c r, DifferentiableAt ℂ (f / g) z := by
    intro z hz
    exact (hf z hz).differentiableAt.div (hg z hz).differentiableAt (hg₀ z hz)
  rw [← sub_eq_zero, ← circleIntegral.integral_sub (hflog.continuousOn.circleIntegrable hr)
    (hglog.continuousOn.circleIntegrable hr),
    ← circleIntegral.integral_deriv_of_differentiableAt hr (f := log ∘ (f / g))]
  · refine circleIntegral.integral_congr hr fun z hz ↦ ?_
    rw [Complex.deriv_log_comp_eq_logDeriv, logDeriv_div]
    · exact hf₀ z hz
    · exact hg₀ z hz
    · exact (hf z hz).differentiableAt
    · exact (hg z hz).differentiableAt
    · exact hfg_diff z hz
    · exact hslit z hz
  · exact fun z hz ↦ differentiableAt_log (hslit z hz) |>.comp z (hfg_diff z hz)

theorem circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E] (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) {g' : ℂ → E} (hg' : DiffContOnCl ℂ g' (ball c r)) :
    ∮ z in C(c, r), logDeriv f z • g' z =
      (2 * π * I) • ∑ᶠ z, divisor f (closedBall c r) z • g' z := by
  set d := divisor f (closedBall c r)
  have htop : ∀ z ∈ closedBall c r, meromorphicOrderAt f z ≠ ⊤ := by
    intro z hz
    rcases NormedSpace.sphere_nonempty (x := c) |>.mpr hr with ⟨w, hw⟩
    refine hf_ball.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_closedBall
      (sphere_subset_closedBall hw) hz ?_
    simp [(hf_sphere w hw).meromorphicOrderAt_eq_zero_iff.2 (hf₀ w hw)]
  have hdfin : d.support.Finite := (divisor _ _).finiteSupport (isCompact_closedBall _ _)
  obtain ⟨s, hs⟩ : ∃ s : Finset ℂ, d.support = s := ⟨hdfin.toFinset, by simp⟩
  rcases hf_ball.extract_zeros_poles_logDeriv htop hs.le with ⟨g, hga, hg₀, hfg⟩
  have hd₀ : ∀ x ∈ sphere c r, d x = 0 := fun x hx ↦ (hf_sphere x hx).divisor_eq_zero (hf₀ x hx)
  calc
    ∮ z in C(c, r), logDeriv f z • g' z
      = ∮ z in C(c, r), (∑ w ∈ s, (d w / (z - w)) • g' z) + (logDeriv g z) • g' z := by
      refine circleIntegral.integral_congr hr fun x hx ↦ ?_
      rw [hfg x (sphere_subset_closedBall hx) (hf_sphere x hx) (hf₀ x hx), add_smul,
        Finset.sum_smul]
    _ = ∑ w ∈ s, ∮ z in C(c, r), (d w / (z - w)) • g' z := by
      have Hi : ∀ z ∈ s, CircleIntegrable (fun w ↦ (d z / (w - z)) • g' w) c r := by
        intro z hz
        refine ContinuousOn.circleIntegrable hr ?_
        refine continuousOn_const.div (by fun_prop) (fun x hx ↦ ?_) |>.smul ?_
        · rw [sub_ne_zero]
          rintro rfl
          rw [← Finset.mem_coe, ← hs, mem_support] at hz
          exact hz <| hd₀ x hx
        · exact hg'.continuousOn_ball.mono sphere_subset_closedBall
      rw [circleIntegral.integral_add, circleIntegral.integral_fun_sum,
        DiffContOnCl.circleIntegral_eq_zero hr, add_zero]
      · exact hga.deriv.div hga hg₀ |>.differentiableOn.diffContOnCl_ball subset_rfl |>.smul hg'
      · exact Hi
      · exact .fun_sum _ Hi
      · refine hga.deriv.div hga hg₀ |>.continuousOn.mono sphere_subset_closedBall |>.smul ?_
          |>.circleIntegrable hr
        exact hg'.continuousOn_ball.mono sphere_subset_closedBall
    _ = (2 * π * I) • ∑ z ∈ s, d z • g' z := by
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' : z ∈ ball c r := by
        rw [← Finset.mem_coe, ← hs, mem_support] at hz
        rw [← closedBall_sdiff_sphere]
        exact ⟨d.mem_of_apply_ne_zero hz, mt (hd₀ z) hz⟩
      simp only [div_eq_inv_mul, mul_smul, Int.cast_smul_eq_zsmul]
      rw [DiffContOnCl.circleIntegral_sub_inv_smul _ hz']
      · simp [mul_smul]
      · exact hg'.const_smul (d z)
    _ = (2 * π * I) • ∑ᶠ z, d z • g' z := by
      congr 1
      rw [finsum_eq_sum_of_support_subset]
      rw [← hs]
      simp +contextual [not_imp_not]

theorem circleIntegral_logDeriv_eq_finsum_divisor_closedBall (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∮ z in C(c, r), logDeriv f z = (2 * π * I) • ∑ᶠ z, (divisor f (closedBall c r) z : ℂ) := by
  simpa using circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall hr
    hf_ball hf_sphere hf₀ (diffContOnCl_const (c := (1 : ℂ)))

theorem finsum_divisor_closedBall_eq_of_norm_sub_lt
    (hfm : MeromorphicOn f (closedBall c r)) (hgm : MeromorphicOn g (closedBall c r))
    (hfa : AnalyticOnNhd ℂ f (sphere c r)) (hga : AnalyticOnNhd ℂ g (sphere c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ∑ᶠ z, divisor f (closedBall c r) z = ∑ᶠ z, divisor g (closedBall c r) z := by
  rcases lt_or_ge r 0 with hr | hr
  · simp [hr]
  · have hf₀ : ∀ z ∈ sphere c r, f z ≠ 0 := fun z hz ↦
      left_ne_zero_of_norm_sub_lt_add (hfg z hz)
    have hg₀ : ∀ z ∈ sphere c r, g z ≠ 0 := fun z hz ↦
      right_ne_zero_of_norm_sub_lt_add (hfg z hz)
    simpa [circleIntegral_logDeriv_eq_finsum_divisor_closedBall hr hfm hfa hf₀,
      circleIntegral_logDeriv_eq_finsum_divisor_closedBall hr hgm hga hg₀,
      ← Int.cast_finsum_of_charZero]
      using circleIntegral_logDeriv_congr_of_norm_sub_lt hr hfa hga hfg

/-- **Rouché's theorem** for functions analytic on a neighborhood of a closed ball:
if `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on the boundary sphere,
then `f` and `g` have the same number of zeros in the closed ball. -/
theorem finsum_mem_closedBall_analyticOrderNatAt_eq_of_analyticOnNhd
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hg : AnalyticOnNhd ℂ g (closedBall c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z =
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt g z := by
  zify
  rw [hf.finsum_mem_analyticOrderNatAt_eq_finsum_divisor,
    hg.finsum_mem_analyticOrderNatAt_eq_finsum_divisor]
  exact finsum_divisor_closedBall_eq_of_norm_sub_lt hf.meromorphicOn hg.meromorphicOn
    (hf.mono sphere_subset_closedBall) (hg.mono sphere_subset_closedBall) hfg

/-- **Rouché's theorem**: if `f` and `g` are complex differentiable on an open ball,
continuous on its closure, and `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on the boundary sphere,
then `f` and `g` have the same number of zeros in the closed ball. -/
theorem finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt
    (hf : DiffContOnCl ℂ f (ball c r)) (hg : DiffContOnCl ℂ g (ball c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z =
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt g z := by
  obtain ⟨r', hr'r, hfgr'⟩ := exists_lt_forall_lt_of_forall_mem_sphere
    (hf.continuousOn_ball.sub hg.continuousOn_ball).norm
    (hf.continuousOn_ball.norm.add hg.continuousOn_ball.norm) hfg
  have hsub : closedBall c r' ⊆ closedBall c r := closedBall_subset_closedBall hr'r.le
  have hann : ∀ z ∈ closedBall c r \ closedBall c r', ‖f z - g z‖ < ‖f z‖ + ‖g z‖ :=
    fun z hz ↦ hfgr' z ⟨hz.1, fun h ↦ hz.2 (ball_subset_closedBall h)⟩
  calc
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z
      = ∑ᶠ z ∈ closedBall c r', analyticOrderNatAt f z :=
      .symm <| finsum_mem_analyticOrderNatAt_eq_of_subset hsub fun z hz ↦
        left_ne_zero_of_norm_sub_lt_add (hann z hz)
    _ = ∑ᶠ z ∈ closedBall c r', analyticOrderNatAt g z := by
      refine finsum_mem_closedBall_analyticOrderNatAt_eq_of_analyticOnNhd ?_ ?_ fun z hz ↦ ?_
      · exact hf.differentiableOn.analyticOnNhd isOpen_ball |>.mono (closedBall_subset_ball hr'r)
      · exact hg.differentiableOn.analyticOnNhd isOpen_ball |>.mono (closedBall_subset_ball hr'r)
      · exact hfgr' z ⟨hsub (sphere_subset_closedBall hz),
          fun h ↦ (mem_ball.1 h).ne (mem_sphere.1 hz)⟩
    _ = ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt g z :=
      finsum_mem_analyticOrderNatAt_eq_of_subset hsub fun z hz ↦
        right_ne_zero_of_norm_sub_lt_add (hann z hz)

end Complex
