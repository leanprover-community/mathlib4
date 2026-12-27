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

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.ArgumentPrinciple
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Normed.Module.Connected
import Mathlib.Analysis.SpecialFunctions.Complex.LogDeriv
import Mathlib.Topology.MetricSpace.ProperSpace.Lemmas

/-!
# Rouché's theorem

In this file we prove Rouché's theorem in its symmetric form:
if `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on the boundary circle,
then `f` and `g` have the same number of zeros (counted with multiplicities) in the closed disc.
For meromorphic functions, the same is true
for the number of zeros minus the number of poles.

## Main results

* `Complex.finsum_divisor_closedBall_eq_of_norm_sub_lt`: Rouché's theorem for meromorphic functions.
* `Complex.finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt`: Rouché's theorem
  for functions that are complex differentiable on an open disc and continuous on its closure.
* `Complex.finsum_mem_closedBall_analyticOrderNatAt_add_eq_of_norm_lt`:
  the classical version of Rouché's theorem, assuming `‖g z‖ < ‖f z‖` on the boundary circle.
* `Complex.exists_mem_ball_eq_zero_iff_of_norm_sub_lt`: under the assumptions of Rouché's theorem,
  `f` has a zero in the open disc iff `g` has a zero there.
* `Complex.eventually_finsum_mem_closedBall_analyticOrderNatAt_sub_const_eq`:
  the number of solutions of `f z = w` in a closed disc is locally constant in `w`
  away from the image of the boundary circle.
* `DiffContOnCl.surjOn_ball`: if `ε ≤ ‖f z - f z₀‖` on a circle centered at `z₀`,
  then `f` maps the open disc onto a superset of the open disc of radius `ε` centered at `f z₀`.
* `DiffContOnCl.finsum_mem_ball_analyticOrderNatAt_sub_const_eq`: if, additionally,
  `f z ≠ f z₀` for all `z ≠ z₀` in the open disc, then the number of solutions of `f z = v`
  in this disc, counted with multiplicities, is equal to `analyticOrderNatAt (f · - f z₀) z₀`.
* `DiffContOnCl.analyticOrderNatAt_sub_const_le_finsum_mem_ball`: without this extra assumption,
  the number of solutions is at least `analyticOrderNatAt (f · - f z₀) z₀`.
* `AnalyticAt.exists_mem_nhds_forall_ncard_eq_analyticOrderNatAt`: if `f` is analytic at `z₀`,
  then for `y ≠ f z₀` near `f z₀`, the equation `f z = y` has exactly
  `analyticOrderNatAt (f · - f z₀) z₀` solutions near `z₀`, and all of them are simple.
-/

public section

open Complex Metric MeromorphicOn Set Filter
open scoped Topology

variable {c : ℂ} {r : ℝ} {f g : ℂ → ℂ}

namespace Complex

/-- If two functions `f g : ℂ → ℂ` are analytic on a neighborhood of the circle `sphere c r`
and their values never have opposite directions on this circle,
i.e., `‖f z - g z‖ < ‖f z‖ + ‖g z‖` for all `z ∈ sphere c r`,
then the integrals of `logDeriv f` and `logDeriv g` over the circle are equal. -/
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

/-- **Rouché's theorem** for meromorphic functions:
if `f` and `g` are meromorphic on a closed disc, are analytic on a neighborhood of its boundary
circle, and satisfy `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on this circle,
then the number of zeros minus the number of poles in the closed disc,
counted with multiplicities, is the same for `f` and `g`. -/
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

/-- **Rouché's theorem** for functions analytic on a neighborhood of a closed disc:
if `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on the boundary circle,
then `f` and `g` have the same number of zeros in the closed disc, counted with multiplicities. -/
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

/-- **Rouché's theorem**: if `f` and `g` are complex differentiable on an open disc,
continuous on its closure, and satisfy `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on the boundary circle,
then `f` and `g` have the same number of zeros in the closed disc, counted with multiplicities. -/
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

/-- **Rouché's theorem**, classical version:
if `f` and `g` are complex differentiable on an open disc, continuous on its closure,
and satisfy `‖g z‖ < ‖f z‖` on the boundary circle,
then `f + g` and `f` have the same number of zeros in the closed disc,
counted with multiplicities. -/
theorem finsum_mem_closedBall_analyticOrderNatAt_add_eq_of_norm_lt
    (hf : DiffContOnCl ℂ f (ball c r)) (hg : DiffContOnCl ℂ g (ball c r))
    (hfg : ∀ z ∈ sphere c r, ‖g z‖ < ‖f z‖) :
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (f + g) z =
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z :=
  finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt (hf.add hg) hf fun z hz ↦ by
    simpa using (hfg z hz).trans_le (le_add_of_nonneg_left (norm_nonneg (f z + g z)))

/-- If `f` is complex differentiable on an open disc and continuous on its closure,
then the equations `f z = w₁` and `f z = w₂` have the same number of solutions in the closed disc,
counted with multiplicities,
provided that `‖w₁ - w₂‖ < ‖f z - w₁‖ + ‖f z - w₂‖` on the boundary circle,
i.e., the image of the circle does not meet the segment with endpoints `w₁` and `w₂`. -/
theorem finsum_mem_closedBall_analyticOrderNatAt_sub_const_eq_of_norm_sub_lt {w₁ w₂ : ℂ}
    (hf : DiffContOnCl ℂ f (ball c r))
    (hw : ∀ z ∈ sphere c r, ‖w₁ - w₂‖ < ‖f z - w₁‖ + ‖f z - w₂‖) :
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (f · - w₁) z =
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (f · - w₂) z :=
  finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt (hf.sub_const w₁) (hf.sub_const w₂)
    fun z hz ↦ by simpa [norm_sub_rev w₂ w₁] using hw z hz

/-- If `f` is complex differentiable on an open disc and continuous on its closure,
then the number of solutions of `f z = w` in the closed disc, counted with multiplicities,
is locally constant in `w` away from the image of the boundary circle. -/
theorem eventually_finsum_mem_closedBall_analyticOrderNatAt_sub_const_eq {w : ℂ}
    (hf : DiffContOnCl ℂ f (ball c r)) (hw : ∀ z ∈ sphere c r, f z ≠ w) :
    ∀ᶠ w' in 𝓝 w, ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (f · - w') z =
      ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (f · - w) z := by
  have hclosed : IsClosed (f '' sphere c r) :=
    (isCompact_sphere c r).image_of_continuousOn
      (hf.continuousOn_ball.mono sphere_subset_closedBall) |>.isClosed
  have hmem : (f '' sphere c r)ᶜ ∈ 𝓝 w := hclosed.isOpen_compl.mem_nhds <| by
    rintro ⟨z, hz, hzw⟩
    exact hw z hz hzw
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.1 hmem
  filter_upwards [ball_mem_nhds w hε] with w' hw'
  refine finsum_mem_closedBall_analyticOrderNatAt_sub_const_eq_of_norm_sub_lt hf fun z hz ↦ ?_
  have hz' : ε ≤ ‖f z - w‖ := by
    rw [← dist_eq_norm, ← not_lt]
    exact fun h ↦ hsub h ⟨z, hz, rfl⟩
  exact (mem_ball_iff_norm.1 hw').trans_le <| hz'.trans <| le_add_of_nonneg_left (norm_nonneg _)

/-- Auxiliary lemma for `finsum_mem_closedBall_analyticOrderNatAt_eq_zero_iff`. -/
private theorem finsum_mem_closedBall_analyticOrderNatAt_eq_zero_iff_aux
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z = 0 ↔ ∀ z ∈ closedBall c r, f z ≠ 0 := by
  refine ⟨fun h z hz hfz ↦ ?_, fun h ↦ finsum_mem_eq_zero_of_forall_eq_zero fun z hz ↦
    analyticOrderNatAt_eq_zero.2 <| .inr <| .inl <| h z hz⟩
  have hfin : (Function.support fun z ↦
      ∑ᶠ _ : z ∈ closedBall c r, analyticOrderNatAt f z).Finite := by
    refine ((divisor f (closedBall c r)).finiteSupport (isCompact_closedBall c r)).subset ?_
    intro y hy
    by_cases hyr : y ∈ closedBall c r
    · simpa only [Function.mem_support, hyr, finsum_true, hf.divisor_apply hyr, ne_eq,
        Nat.cast_eq_zero] using hy
    · simp only [Function.mem_support, hyr, finsum_false, ne_eq, not_true_eq_false] at hy
  have hz₀ : analyticOrderNatAt f z = 0 := by
    by_contra hne
    have hzs : z ∈ hfin.toFinset := by
      simpa only [Set.Finite.mem_toFinset, Function.mem_support, hz, finsum_true] using hne
    rw [finsum_eq_sum _ hfin, Finset.sum_eq_zero_iff] at h
    exact hne (by simpa only [hz, finsum_true] using h z hzs)
  rcases (hf z hz).analyticOrderNatAt_eq_zero.1 hz₀ with h₀ | h₀
  · exact h₀ hfz
  · obtain ⟨w, hw⟩ := NormedSpace.sphere_nonempty (x := c).2 (nonempty_closedBall.1 ⟨z, hz⟩)
    exact hf₀ w hw <| hf.eqOn_zero_of_preconnected_of_eventuallyEq_zero
      isPreconnected_closedBall hz h₀ (sphere_subset_closedBall hw)

/-- Let `f` be a function that is complex differentiable on an open disc,
continuous on its closure, and does not vanish on the boundary circle.
Then the number of zeros of `f` in the closed disc, counted with multiplicities,
is equal to zero iff `f` has no zeros there.

This is not a tautology, because `analyticOrderNatAt` is zero
both at the points where `f` does not vanish and at the points where it vanishes identically. -/
theorem finsum_mem_closedBall_analyticOrderNatAt_eq_zero_iff
    (hf : DiffContOnCl ℂ f (ball c r)) (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z = 0 ↔ ∀ z ∈ closedBall c r, f z ≠ 0 := by
  obtain ⟨r', hr'r, hr'⟩ := exists_lt_forall_lt_of_forall_mem_sphere continuousOn_const
    hf.continuousOn_ball.norm fun z hz ↦ norm_pos_iff.2 (hf₀ z hz)
  have hsub : closedBall c r' ⊆ closedBall c r := closedBall_subset_closedBall hr'r.le
  have hann : ∀ z ∈ closedBall c r, z ∉ ball c r' → f z ≠ 0 := fun z hz hz' ↦
    norm_pos_iff.1 (hr' z ⟨hz, hz'⟩)
  rw [← finsum_mem_analyticOrderNatAt_eq_of_subset hsub fun z hz ↦
      hann z hz.1 fun h ↦ hz.2 (ball_subset_closedBall h),
    finsum_mem_closedBall_analyticOrderNatAt_eq_zero_iff_aux
      (hf.differentiableOn.analyticOnNhd isOpen_ball |>.mono (closedBall_subset_ball hr'r))
      fun z hz ↦ hann z (hsub (sphere_subset_closedBall hz)) fun h ↦
        (mem_ball.1 h).ne (mem_sphere.1 hz)]
  refine ⟨fun h z hz ↦ ?_, fun h z hz ↦ h z (hsub hz)⟩
  by_cases hz' : z ∈ ball c r'
  · exact h z (ball_subset_closedBall hz')
  · exact hann z hz hz'

/-- **Rouché's theorem**, existence version:
if `f` and `g` are complex differentiable on an open disc, continuous on its closure,
and satisfy `‖f z - g z‖ < ‖f z‖ + ‖g z‖` on the boundary circle,
then `f` has a zero in the open disc iff `g` has a zero there. -/
theorem exists_mem_ball_eq_zero_iff_of_norm_sub_lt
    (hf : DiffContOnCl ℂ f (ball c r)) (hg : DiffContOnCl ℂ g (ball c r))
    (hfg : ∀ z ∈ sphere c r, ‖f z - g z‖ < ‖f z‖ + ‖g z‖) :
    (∃ z ∈ ball c r, f z = 0) ↔ ∃ z ∈ ball c r, g z = 0 := by
  have key : ∀ {h : ℂ → ℂ}, DiffContOnCl ℂ h (ball c r) → (∀ z ∈ sphere c r, h z ≠ 0) →
      ((∃ z ∈ ball c r, h z = 0) ↔ ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt h z ≠ 0) := by
    intro h hh hh₀
    rw [ne_eq, finsum_mem_closedBall_analyticOrderNatAt_eq_zero_iff hh hh₀]
    push Not
    refine ⟨fun ⟨z, hz, hz₀⟩ ↦ ⟨z, ball_subset_closedBall hz, hz₀⟩, fun ⟨z, hz, hz₀⟩ ↦ ⟨z, ?_, hz₀⟩⟩
    exact (mem_closedBall.1 hz).lt_of_ne fun h ↦ hh₀ z h hz₀
  rw [key hf fun z hz ↦ left_ne_zero_of_norm_sub_lt_add (hfg z hz),
    key hg fun z hz ↦ right_ne_zero_of_norm_sub_lt_add (hfg z hz),
    finsum_mem_closedBall_analyticOrderNatAt_eq_of_norm_sub_lt hf hg hfg]

end Complex

/-- If `f` is complex differentiable on an open disc, continuous on its closure,
and does not vanish on the boundary circle,
then `f` has only finitely many zeros of finite positive order in the closed disc. -/
theorem DiffContOnCl.finite_closedBall_inter_support_analyticOrderNatAt
    (hf : DiffContOnCl ℂ f (ball c r)) (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    (closedBall c r ∩ Function.support (analyticOrderNatAt f)).Finite := by
  obtain ⟨r', hr'r, hr'⟩ := exists_lt_forall_lt_of_forall_mem_sphere continuousOn_const
    hf.continuousOn_ball.norm fun z hz ↦ norm_pos_iff.2 (hf₀ z hz)
  have hfa : AnalyticOnNhd ℂ f (closedBall c r') :=
    hf.differentiableOn.analyticOnNhd isOpen_ball |>.mono (closedBall_subset_ball hr'r)
  refine (hfa.finite_inter_support_analyticOrderNatAt (isCompact_closedBall c r')).subset ?_
  refine fun z ⟨hz, hzf⟩ ↦ ⟨?_, hzf⟩
  by_contra hz'
  exact hzf <| analyticOrderNatAt_eq_zero.2 <| .inr <| .inl <| norm_pos_iff.1 <|
    hr' z ⟨hz, fun h ↦ hz' (ball_subset_closedBall h)⟩

/-- Private helper for the next few lemmas, this statement seems too technical
to be in the public API. -/
private theorem DiffContOnCl.finsum_mem_ball_analyticOrderNatAt_sub_const_eq_add {z₀ v : ℂ} {ε : ℝ}
    (h : DiffContOnCl ℂ f (ball z₀ r)) (hr : 0 < r) (hf : ∀ z ∈ sphere z₀ r, ε ≤ ‖f z - f z₀‖)
    (hv : v ∈ ball (f z₀) ε) :
    ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (f · - v) z =
      analyticOrderNatAt (f · - f z₀) z₀ +
        ∑ᶠ z ∈ ball z₀ r \ {z₀}, analyticOrderNatAt (f · - f z₀) z := by
  rw [mem_ball_iff_norm] at hv
  calc
    _ = ∑ᶠ z ∈ closedBall z₀ r, analyticOrderNatAt (f · - v) z := by
      rw [finsum_mem_analyticOrderNatAt_eq_of_subset ball_subset_closedBall]
      simp only [closedBall_sdiff_ball, sub_ne_zero]
      rintro z hz rfl
      exact hv.not_ge <| hf z hz
    _ = ∑ᶠ z ∈ closedBall z₀ r, analyticOrderNatAt (f · - f z₀) z := by
      refine finsum_mem_closedBall_analyticOrderNatAt_sub_const_eq_of_norm_sub_lt h fun z hz ↦ ?_
      exact hv.trans_le <| (hf z hz).trans <| le_add_of_nonneg_left <| norm_nonneg _
    _ = ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (f · - f z₀) z := by
      rw [finsum_mem_analyticOrderNatAt_eq_of_subset ball_subset_closedBall]
      simp only [closedBall_sdiff_ball]
      exact fun z hz ↦ norm_pos_iff.mp <| (norm_nonneg _).trans_lt <| hv.trans_le <| hf z hz
    _ = ∑ᶠ z ∈ {z₀} ∪ ball z₀ r \ {z₀}, analyticOrderNatAt (f · - f z₀) z := by
      rw [union_sdiff_cancel]
      simpa
    _ = _ := by
      rw [finsum_mem_union' (by simp), finsum_mem_singleton]
      · exact finite_singleton _ |>.subset inter_subset_left
      · refine (h.sub_const (f z₀)).finite_closedBall_inter_support_analyticOrderNatAt ?_
          |>.subset ?_
        · exact fun z hz ↦ norm_pos_iff.mp <| (norm_nonneg _).trans_lt <| hv.trans_le <| hf z hz
        · exact inter_subset_inter_left _ <| sdiff_subset.trans ball_subset_closedBall

/-- Let `f` be a function that is complex differentiable on an open disc with center `z₀`
and continuous on its closure.
Suppose that `f z ≠ f z₀` for all `z ≠ z₀` in this disc
and `ε ≤ ‖f z - f z₀‖` on the boundary circle.
Then for each `v` in the open disc of radius `ε` centered at `f z₀`,
the number of solutions of `f z = v` in the disc, counted with multiplicities,
is equal to the order of vanishing of `f z - f z₀` at `z₀`.

See also `DiffContOnCl.analyticOrderNatAt_sub_const_le_finsum_mem_ball` for an inequality
that doesn't assume that `f z ≠ f z₀` for `z ≠ z₀`. -/
theorem DiffContOnCl.finsum_mem_ball_analyticOrderNatAt_sub_const_eq {z₀ v : ℂ} {ε : ℝ}
    (h : DiffContOnCl ℂ f (ball z₀ r)) (hr : 0 < r) (hf : ∀ z ∈ sphere z₀ r, ε ≤ ‖f z - f z₀‖)
    (hne : ∀ z ∈ ball z₀ r, f z = f z₀ → z = z₀) (hv : v ∈ ball (f z₀) ε) :
    ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (f · - v) z = analyticOrderNatAt (f · - f z₀) z₀ := by
  rw [h.finsum_mem_ball_analyticOrderNatAt_sub_const_eq_add hr hf hv, add_eq_left]
  exact finsum_mem_eq_zero_of_forall_eq_zero fun z hz ↦ analyticOrderNatAt_eq_zero.2 <|
    .inr <| .inl <| sub_ne_zero.2 <| mt (hne z hz.1) hz.2

/-- Let `f` be a function that is complex differentiable on an open disc with center `z₀`
and continuous on its closure.
If `ε ≤ ‖f z - f z₀‖` on the boundary circle,
then for each `v` in the open disc of radius `ε` centered at `f z₀`,
the number of solutions of `f z = v` in the disc, counted with multiplicities,
is at least the order of vanishing of `f z - f z₀` at `z₀`.

See also `DiffContOnCl.finsum_mem_ball_analyticOrderNatAt_sub_const_eq` for an equality
that assumes that `f z ≠ f z₀` for `z ≠ z₀`. -/
theorem DiffContOnCl.analyticOrderNatAt_sub_const_le_finsum_mem_ball {z₀ v : ℂ} {ε : ℝ}
    (h : DiffContOnCl ℂ f (ball z₀ r)) (hr : 0 < r) (hf : ∀ z ∈ sphere z₀ r, ε ≤ ‖f z - f z₀‖)
    (hv : v ∈ ball (f z₀) ε) :
    analyticOrderNatAt (f · - f z₀) z₀ ≤ ∑ᶠ z ∈ ball z₀ r, analyticOrderNatAt (f · - v) z := by
  rw [h.finsum_mem_ball_analyticOrderNatAt_sub_const_eq_add hr hf hv]
  exact Nat.le_add_right _ _

/-- Let `f` be a function that is complex differentiable on an open disc with center `z₀`
and continuous on its closure.
If `ε ≤ ‖f z - f z₀‖` on the boundary circle,
then `f` takes every value from the open disc of radius `ε` centered at `f z₀`. -/
theorem DiffContOnCl.surjOn_ball {z₀ : ℂ} {ε : ℝ} (h : DiffContOnCl ℂ f (ball z₀ r))
    (hr : 0 < r) (hf : ∀ z ∈ sphere z₀ r, ε ≤ ‖f z - f z₀‖) :
    Set.SurjOn f (ball z₀ r) (ball (f z₀) ε) := by
  intro v hv
  by_contra hne
  have hfa : AnalyticOnNhd ℂ (f · - f z₀) (ball z₀ r) :=
    (h.sub_const _).differentiableOn.analyticOnNhd isOpen_ball
  -- If `f z = v` has no solutions, then `f z - f z₀` has order zero or infinity at `z₀`.
  have hord : analyticOrderNatAt (f · - f z₀) z₀ = 0 := by
    grw [h.analyticOrderNatAt_sub_const_le_finsum_mem_ball hr hf hv,
      finsum_mem_eq_zero_of_forall_eq_zero]
    simp only [analyticOrderNatAt_eq_zero, sub_ne_zero]
    exact fun z hz ↦ .inr <| .inl fun hzv ↦ hne ⟨_, hz, hzv⟩
  -- Hence `f` is constant on the closed disc, which contradicts the estimate on the circle.
  have hconst : EqOn (f · - f z₀) 0 (closedBall z₀ r) := by
    refine EqOn.of_subset_closure (s := ball z₀ r) ?_ (h.sub_const _).continuousOn_ball
      continuousOn_const ball_subset_closedBall (closure_ball z₀ hr.ne').ge
    refine hfa.eqOn_zero_of_preconnected_of_eventuallyEq_zero isPreconnected_ball
      (mem_ball_self hr) ?_
    simpa [(hfa z₀ (mem_ball_self hr)).analyticOrderNatAt_eq_zero] using hord
  obtain ⟨w, hw⟩ := NormedSpace.sphere_nonempty (x := z₀).2 hr.le
  have hε : ε ≤ 0 := by simpa [hconst (sphere_subset_closedBall hw)] using hf w hw
  exact (pos_of_mem_ball hv).not_ge hε

/-- Let `f` be a function analytic at `z₀`
and let `n` be the order of vanishing of `f z - f z₀` at `z₀`.
Then for all sufficiently small neighborhoods `V` of `z₀`
and all `y ≠ f z₀` sufficiently close to `f z₀` (depending on `V`),
the equation `f z = y` has exactly `n` solutions in `V`, and all these solutions are simple.

If `f` is locally constant near `z₀`, then `analyticOrderNatAt (f · - f z₀) z₀ = 0`,
and the equation has no solutions, so we don't need to exclude this case. -/
theorem AnalyticAt.exists_mem_nhds_forall_ncard_eq_analyticOrderNatAt {z₀ : ℂ}
    (hf : AnalyticAt ℂ f z₀) :
    ∃ U ∈ 𝓝 z₀, ∀ V ∈ 𝓝 z₀, V ⊆ U → ∀ᶠ y in 𝓝[≠] (f z₀),
      {z ∈ V | f z = y}.Finite ∧
        {z ∈ V | f z = y}.ncard = analyticOrderNatAt (f · - f z₀) z₀ ∧
        ∀ z ∈ V, f z = y → deriv f z ≠ 0 := by
  have hf' : AnalyticAt ℂ (f · - f z₀) z₀ := hf.sub analyticAt_const
  rcases hf'.eventually_eq_zero_or_eventually_ne_zero with hconst | hne
  · -- If `f` is locally constant, then both sides are equal to zero.
    refine ⟨_, hconst, fun V _ hVU ↦ eventually_mem_nhdsWithin.mono fun y hy ↦ ?_⟩
    suffices ∀ z ∈ V, f z ≠ y by
      have he : {z ∈ V | f z = y} = ∅ := by grind
      simp +contextual [*, eq_comm.trans analyticOrderNatAt_eq_zero, EventuallyEq]
    grind
  have hfreq : ∃ᶠ (x : ℂ) in 𝓝 z₀, f x - f z₀ ≠ 0 := hne.frequently.filter_mono nhdsWithin_le_nhds
  have hord : analyticOrderAt (f · - f z₀) z₀ ≠ ⊤ := by simp [analyticOrderAt_eq_top, hfreq]
  have hpos : analyticOrderNatAt (f · - f z₀) z₀ ≠ 0 := by
    simp [analyticOrderNatAt_eq_zero, EventuallyEq, *]
  have hderiv : ∀ᶠ z in 𝓝[≠] z₀, deriv f z ≠ 0 := by
    refine hf.deriv.eventually_eq_zero_or_eventually_ne_zero.resolve_left fun h ↦ hord ?_
    rw [← hf.analyticOrderAt_deriv_add_one, analyticOrderAt_eq_top.mpr h, top_add]
  -- Choose a disc such that `f z ≠ f z₀` and `deriv f z ≠ 0` for all `z ≠ z₀` in its closure.
  obtain ⟨R, hR₀, hR⟩ : ∃ R > 0, ∀ z ∈ closedBall z₀ R,
      AnalyticAt ℂ f z ∧ (f z = f z₀ → z = z₀) ∧ (deriv f z = 0 → z = z₀) := by
    simp only [eventually_nhdsWithin_iff, sub_eq_zero, mem_compl_iff, mem_singleton_iff, ne_eq,
      not_imp_not] at hne hderiv
    exact nhds_basis_closedBall.eventually_iff.mp <| hf.eventually_analyticAt.and <| hne.and hderiv
  choose hfa hfz hdf using hR
  -- For smaller concentric discs, the claim follows from Rouché's theorem,
  -- because all solutions of `f z = y`, `y ≠ f z₀`, are simple.
  have key : ∀ r, 0 < r → r ≤ R → ∀ᶠ y in 𝓝[≠] (f z₀),
      {z ∈ ball z₀ r | f z = y}.ncard = analyticOrderNatAt (f · - f z₀) z₀ := by
    intro r hr₀ hrR
    grw [← hrR] at hfa hfz hdf
    have hd : DiffContOnCl ℂ f (ball z₀ r) := by
      refine DifferentiableOn.diffContOnCl fun z hz ↦ ?_
      exact (hfa z (closure_ball_subset_closedBall hz)).differentiableAt.differentiableWithinAt
    obtain ⟨ε, hε₀, hε⟩ : ∃ ε > 0, ∀ z ∈ sphere z₀ r, ε ≤ ‖f z - f z₀‖ := by
      refine (isCompact_sphere z₀ r).exists_forall_le (f := fun z ↦ ‖f z - f z₀‖) ?_ fun z hz ↦ ?_
      · exact (hd.sub_const _).continuousOn_ball.norm.mono sphere_subset_closedBall
      · simpa [sub_eq_zero]
          using mt (hfz z <| sphere_subset_closedBall hz) (ne_of_mem_sphere hz hr₀.ne')
    filter_upwards [mem_nhdsWithin_of_mem_nhds (ball_mem_nhds _ hε₀), self_mem_nhdsWithin]
      with y hy hyne
    rw [← hd.finsum_mem_ball_analyticOrderNatAt_sub_const_eq hr₀ hε _ hy,
      AnalyticOnNhd.finsum_mem_analyticOrderNatAt_eq_ncard] <;> try simp only [sub_eq_zero]
    · exact hd.differentiableOn.analyticOnNhd isOpen_ball |>.sub analyticOnNhd_const
    · rintro z hz rfl hdf'
      refine hyne <| congrArg f <| hdf z (ball_subset_closedBall hz) ?_
      simpa using hdf'
    · exact fun z hz ↦ hfz _ <| ball_subset_closedBall hz
  -- Finally, sandwich a neighborhood between two discs.
  refine ⟨ball z₀ R, ball_mem_nhds _ hR₀, fun V hV hVR ↦ ?_⟩
  obtain ⟨r, ⟨hr₀, hrR⟩, hrV⟩ : ∃ r, (0 < r ∧ r < R) ∧ ball z₀ r ⊆ V  :=
    (nhds_basis_uniformity <| uniformity_basis_dist_lt hR₀).mem_iff.mp hV
  filter_upwards [key R hR₀ le_rfl, key r hr₀ hrR.le, self_mem_nhdsWithin] with y hyR hyr hyne
  have hVR' : {z ∈ V | f z = y} ⊆ {z ∈ ball z₀ R | f z = y} := fun z hz ↦ ⟨hVR hz.1, hz.2⟩
  have hrV' : {z ∈ ball z₀ r | f z = y} ⊆ {z ∈ V | f z = y} := fun z hz ↦ ⟨hrV hz.1, hz.2⟩
  have hfin : {z ∈ ball z₀ R | f z = y}.Finite := finite_of_ncard_ne_zero (hyR.trans_ne hpos)
  refine ⟨hfin.subset hVR', le_antisymm ?_ ?_, ?_⟩
  · exact (ncard_le_ncard hVR' hfin).trans_eq hyR
  · exact hyr.symm.trans_le (ncard_le_ncard hrV' (hfin.subset hVR'))
  · rintro z hz rfl hdf'
    exact hyne <| congrArg f <| hdf _ (ball_subset_closedBall <| hVR hz) hdf'
