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

/-!
# Argument principle

In this file we prove the argument principle for functions on a closed disc.
Let `f` be a function that is meromorphic on a closed disc
and has neither zeros nor poles on its boundary circle.
Then the integral of the logarithmic derivative of `f` over the circle is equal to `2πi` times
the number of zeros minus the number of poles of `f` in the disc, counted with multiplicities.

We also prove a weighted version, where the logarithmic derivative is multiplied by a function `g`
and each zero or pole `z` is counted with weight `g z`.

## Main results

* `Complex.circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`,
  `Complex.circleIntegral_logDeriv_eq_finsum_divisor_closedBall`:
  the argument principle for a function meromorphic on a closed disc,
  with and without weights, formulated in terms of `MeromorphicOn.divisor`.
* `Complex.circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt`,
  `Complex.circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt`:
  the argument principle for a function analytic on a neighborhood of a closed disc,
  with and without weights, formulated in terms of `analyticOrderNatAt`.
* `Complex.circleIntegral_deriv_div_sub_smul_eq_finsum_mem_closedBall_analyticOrderNatAt`,
  `Complex.circleIntegral_deriv_div_sub_eq_finsum_mem_closedBall_analyticOrderNatAt`:
  the argument principle for solutions of `f z = w`, with and without weights.
* `Complex.circleIntegral_mul_deriv_div_sub_of_forall_eq`:
  an integral formula for the inverse function.

The versions with suffix `_of_meromorphicOrderAt_eq_zero` allow removable singularities
on the boundary circle.
-/

public section

open Filter Function MeromorphicOn Metric
open scoped Real

namespace Complex

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]
  {c w : ℂ} {r : ℝ} {f : ℂ → ℂ}

/-- **Argument principle** for meromorphic functions on a closed disc, weighted version.

Let `f : ℂ → ℂ` be a function that is meromorphic on a closed disc
and has order zero at every point of the boundary circle.
Let `g : ℂ → E` be a function that is complex differentiable on the open disc
and continuous on the closed disc.
Then the integral of the logarithmic derivative of `f` multiplied by `g` over the circle
is equal to `2πi` times the sum of `g z` over the zeros and poles `z` of `f` in the closed disc,
where zeros are counted with their multiplicities
and poles are counted with the negatives of their multiplicities.

The assumption on the circle allows `f` to have removable singularities there.
See `circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`
for a version assuming that `f` is analytic and does not vanish on the circle. -/
theorem circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall_of_meromorphicOrderAt_eq_zero
    (hr : 0 ≤ r) (hf : MeromorphicOn f (closedBall c r))
    (hf₀ : ∀ z ∈ sphere c r, meromorphicOrderAt f z = 0)
    {g : ℂ → E} (hg : DiffContOnCl ℂ g (ball c r)) :
    ∮ z in C(c, r), logDeriv f z • g z =
      (2 * π * I) • ∑ᶠ z, divisor f (closedBall c r) z • g z := by
  set d := divisor f (closedBall c r)
  have hd₀ : ∀ x ∈ sphere c r, d x = 0 := fun x hx ↦ by
    simp [d, hf.divisor_apply (sphere_subset_closedBall hx), hf₀ x hx]
  -- Discharge the trivial case `r = 0`
  rcases hr.eq_or_lt with rfl | hr_pos
  · have hd (z) : d z = 0 := by
      by_cases hz : z ∈ closedBall c 0
      · exact hd₀ z (by simpa using hz)
      · exact d.apply_eq_zero_of_notMem hz
    simp [hd]
  -- Since `f` has order zero at the circle,
  -- it can't have order infinity anywhere in the closed disc.
  have htop : ∀ z ∈ closedBall c r, meromorphicOrderAt f z ≠ ⊤ := by
    intro z hz
    rcases NormedSpace.sphere_nonempty (x := c) |>.mpr hr with ⟨w, hw⟩
    refine hf.meromorphicOrderAt_ne_top_of_isPreconnected isPreconnected_closedBall
      (sphere_subset_closedBall hw) hz ?_
    simp [hf₀ w hw]
  have hdfin : d.support.Finite := (divisor _ _).finiteSupport (isCompact_closedBall _ _)
  -- It's easier to deal with sums over `Finset`s, so lift the support of the divisor to `Finset ℂ`
  lift d.support to Finset ℂ using hdfin with s hs
  rcases hf.extract_zeros_poles_logDeriv htop hs.ge with ⟨fₐ, hfₐ_analytic, hfₐ_ne_zero, hf_fₐ⟩
  calc
    ∮ z in C(c, r), logDeriv f z • g z
      = ∮ z in C(c, r), ∑ w ∈ s, (d w / (z - w)) • g z + logDeriv fₐ z • g z := by
      -- First, rewrite the logarithmic derivative of `f` as a sum over zeros and poles,
      -- plus the logarithmic derivative of the analytic part.
      refine circleIntegral.circleIntegral_congr_codiscreteWithin ?_ hr_pos.ne'
      rw [abs_of_nonneg hr]
      filter_upwards [hf_fₐ.filter_mono (codiscreteWithin_mono sphere_subset_closedBall)] with x hx
      rw [hx, add_smul, Finset.sum_smul]
    _ = ∑ w ∈ s, ∮ z in C(c, r), (d w / (z - w)) • g z := by
      -- Second, move integrals inside the sum
      -- and note that the integral of the analytic part is zero.
      have Hi : ∀ z ∈ s, CircleIntegrable (fun w ↦ (d z / (w - z)) • g w) c r := by
        intro z hz
        refine ContinuousOn.circleIntegrable hr ?_
        refine continuousOn_const.div (by fun_prop) (fun x hx ↦ ?_) |>.smul ?_
        · rw [sub_ne_zero]
          rintro rfl
          rw [← Finset.mem_coe, hs, mem_support] at hz
          exact hz <| hd₀ x hx
        · exact hg.continuousOn_ball.mono sphere_subset_closedBall
      rw [circleIntegral.integral_add, circleIntegral.integral_fun_sum,
        DiffContOnCl.circleIntegral_eq_zero hr, add_zero]
      · exact hfₐ_analytic.deriv.div hfₐ_analytic hfₐ_ne_zero
          |>.differentiableOn.diffContOnCl_ball subset_rfl |>.smul hg
      · exact Hi
      · exact .fun_sum _ Hi
      · refine hfₐ_analytic.deriv.div hfₐ_analytic hfₐ_ne_zero
          |>.continuousOn.mono sphere_subset_closedBall |>.smul ?_ |>.circleIntegrable hr
        exact hg.continuousOn_ball.mono sphere_subset_closedBall
    _ = (2 * π * I) • ∑ z ∈ s, d z • g z := by
      -- Finally, simplify `∮ z in C(c, r), (d w / (z - w)) = (2 * π * I) • d z`,
      rw [Finset.smul_sum]
      refine Finset.sum_congr rfl fun z hz ↦ ?_
      have hz' : z ∈ ball c r := by
        rw [← Finset.mem_coe, hs, mem_support] at hz
        rw [← closedBall_sdiff_sphere]
        exact ⟨d.mem_of_apply_ne_zero hz, mt (hd₀ z) hz⟩
      simp only [div_eq_inv_mul, mul_smul, Int.cast_smul_eq_zsmul]
      rw [DiffContOnCl.circleIntegral_sub_inv_smul _ hz']
      · simp [mul_smul]
      · exact hg.const_smul (d z)
    _ = (2 * π * I) • ∑ᶠ z, d z • g z := by
      -- then rewrite back to `finsum`.
      congr 1
      rw [finsum_eq_sum_of_support_subset]
      simp +contextual [not_imp_not, hs]

/-- **Argument principle** for meromorphic functions on a closed disc.

Let `f : ℂ → ℂ` be a function that is meromorphic on a closed disc
and has order zero at every point of the boundary circle.
Then the integral of the logarithmic derivative of `f` over the circle
is equal to `2πi` times the number of zeros minus the number of poles of `f` in the closed disc,
counted with multiplicities.

The assumption on the circle allows `f` to have removable singularities there.
See `circleIntegral_logDeriv_eq_finsum_divisor_closedBall`
for a version assuming that `f` is analytic and does not vanish on the circle. -/
theorem circleIntegral_logDeriv_eq_finsum_divisor_closedBall_of_meromorphicOrderAt_eq_zero
    (hr : 0 ≤ r) (hf : MeromorphicOn f (closedBall c r))
    (hf₀ : ∀ z ∈ sphere c r, meromorphicOrderAt f z = 0) :
    ∮ z in C(c, r), logDeriv f z = (2 * π * I) • ∑ᶠ z, (divisor f (closedBall c r) z : ℂ) := by
  simpa using
    circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall_of_meromorphicOrderAt_eq_zero
      hr hf hf₀ (diffContOnCl_const (c := (1 : ℂ)))

/-- **Argument principle** for meromorphic functions on a closed disc, weighted version.

Let `f : ℂ → ℂ` be a function that is meromorphic on a closed disc
and has neither zeros nor poles on the boundary circle.
Let `g : ℂ → E` be a function that is complex differentiable on the open disc
and continuous on the closed disc.
Then the integral of the logarithmic derivative of `f` multiplied by `g` over the circle
is equal to `2πi` times the sum of `g z` over the zeros and poles `z` of `f` in the closed disc,
where zeros are counted with their multiplicities
and poles are counted with the negatives of their multiplicities.

See also `circleIntegral_logDeriv_eq_finsum_divisor_closedBall` for the usual argument principle,
i.e., the case `g z = 1`,
and `circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt`
for a version for analytic functions. -/
theorem circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) {g : ℂ → E} (hg : DiffContOnCl ℂ g (ball c r)) :
    ∮ z in C(c, r), logDeriv f z • g z =
      (2 * π * I) • ∑ᶠ z, divisor f (closedBall c r) z • g z :=
  circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall_of_meromorphicOrderAt_eq_zero hr hf_ball
    (fun z hz ↦ (hf_sphere z hz).meromorphicOrderAt_eq_zero_iff.2 (hf₀ z hz)) hg

/-- **Argument principle** for meromorphic functions on a closed disc.

Let `f : ℂ → ℂ` be a function that is meromorphic on a closed disc
and has neither zeros nor poles on the boundary circle.
Then the integral of the logarithmic derivative of `f` over the circle
is equal to `2πi` times the number of zeros minus the number of poles of `f` in the closed disc,
counted with multiplicities.

See also `circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`
for a version that counts zeros and poles with a weight `g : ℂ → E`,
and `circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt`
for a version for analytic functions. -/
theorem circleIntegral_logDeriv_eq_finsum_divisor_closedBall (hr : 0 ≤ r)
    (hf_ball : MeromorphicOn f (closedBall c r)) (hf_sphere : AnalyticOnNhd ℂ f (sphere c r))
    (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∮ z in C(c, r), logDeriv f z = (2 * π * I) • ∑ᶠ z, (divisor f (closedBall c r) z : ℂ) := by
  simpa using circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall hr
    hf_ball hf_sphere hf₀ (diffContOnCl_const (c := (1 : ℂ)))

/-- **Argument principle** for functions analytic on a neighborhood of a closed disc,
weighted version.

Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc
and has no zeros on the boundary circle.
Let `g : ℂ → E` be a function that is complex differentiable on the open disc
and continuous on the closed disc.
Then the integral of the logarithmic derivative of `f` multiplied by `g` over the circle
is equal to `2πi` times the sum of `g z` over the zeros `z` of `f` in the closed disc,
counted with multiplicities.

See also `circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt`
for the usual argument principle, i.e., the case `g z = 1`,
and `circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall`
for a version for meromorphic functions. -/
theorem circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0)
    {g : ℂ → E} (hg : DiffContOnCl ℂ g (ball c r)) :
    ∮ z in C(c, r), logDeriv f z • g z =
      (2 * π * I) • ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt f z • g z := by
  rw [circleIntegral_logDeriv_smul_eq_finsum_divisor_closedBall hr hf.meromorphicOn
    (hf.mono sphere_subset_closedBall) hf₀ hg]
  congr 2 with z
  by_cases hz : z ∈ closedBall c r <;> simp [hf.divisor_apply, hz]

/-- **Argument principle** for functions analytic on a neighborhood of a closed disc.

Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc
and has no zeros on the boundary circle.
Then the integral of the logarithmic derivative of `f` over the circle
is equal to `2πi` times the number of zeros of `f` in the closed disc,
counted with multiplicities.

See also `circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt`
for a version that counts zeros with a weight `g : ℂ → E`,
and `circleIntegral_logDeriv_eq_finsum_divisor_closedBall`
for a version for meromorphic functions. -/
theorem circleIntegral_logDeriv_eq_finsum_mem_closedBall_analyticOrderNatAt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hf₀ : ∀ z ∈ sphere c r, f z ≠ 0) :
    ∮ z in C(c, r), logDeriv f z =
      (2 * π * I) • ∑ᶠ z ∈ closedBall c r, (analyticOrderNatAt f z : ℂ) := by
  simpa using circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt hr
    hf hf₀ (diffContOnCl_const (c := (1 : ℂ)))

/-- **Argument principle** for solutions of `f z = w`, weighted version.

Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc
and does not take the value `w` on the boundary circle.
Let `g : ℂ → E` be a function that is complex differentiable on the open disc
and continuous on the closed disc.
Then the integral of `(f' z / (f z - w)) • g z` over the circle
is equal to `2πi` times the sum of `g z` over the solutions of `f z = w` in the closed disc,
counted with multiplicities. -/
theorem circleIntegral_deriv_div_sub_smul_eq_finsum_mem_closedBall_analyticOrderNatAt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hw : ∀ z ∈ sphere c r, f z ≠ w)
    {g : ℂ → E} (hg : DiffContOnCl ℂ g (ball c r)) :
    ∮ z in C(c, r), (deriv f z / (f z - w)) • g z =
      (2 * π * I) • ∑ᶠ z ∈ closedBall c r, analyticOrderNatAt (f · - w) z • g z := by
  simpa [logDeriv_apply] using
    circleIntegral_logDeriv_smul_eq_finsum_mem_closedBall_analyticOrderNatAt hr
     (hf.fun_sub analyticOnNhd_const) (fun z hz ↦ sub_ne_zero.2 (hw z hz)) hg

/-- **Argument principle** for solutions of `f z = w`.

Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc
and does not take the value `w` on the boundary circle.
Then the integral of `f' z / (f z - w)` over the circle
is equal to `2πi` times the number of solutions of `f z = w` in the closed disc,
counted with multiplicities. -/
theorem circleIntegral_deriv_div_sub_eq_finsum_mem_closedBall_analyticOrderNatAt (hr : 0 ≤ r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hw : ∀ z ∈ sphere c r, f z ≠ w) :
    ∮ z in C(c, r), deriv f z / (f z - w) =
      (2 * π * I) • ∑ᶠ z ∈ closedBall c r, (analyticOrderNatAt (f · - w) z : ℂ) := by
  simpa using circleIntegral_deriv_div_sub_smul_eq_finsum_mem_closedBall_analyticOrderNatAt hr
    hf hw (diffContOnCl_const (c := (1 : ℂ)))

/-- Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc.
Suppose that `f` takes the value `f z₀` in the closed disc only at `z₀`,
where `z₀` is a point of the open disc such that `f' z₀ ≠ 0`.
Let `g : ℂ → E` be a function that is complex differentiable on the open disc
and continuous on the closed disc.
Then the integral of `(f' z / (f z - f z₀)) • g z` over the circle is equal to `2πi • g z₀`.

For `f = id`, this is the Cauchy integral formula. -/
theorem circleIntegral_deriv_div_sub_smul_of_forall_eq {z₀ : ℂ} (hz₀ : z₀ ∈ ball c r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hinj : ∀ z ∈ closedBall c r, f z = f z₀ → z = z₀)
    (hf' : deriv f z₀ ≠ 0) {g : ℂ → E} (hg : DiffContOnCl ℂ g (ball c r)) :
    ∮ z in C(c, r), (deriv f z / (f z - f z₀)) • g z = (2 * π * I) • g z₀ := by
  have hz₀' := ball_subset_closedBall hz₀
  rw [circleIntegral_deriv_div_sub_smul_eq_finsum_mem_closedBall_analyticOrderNatAt
    (pos_of_mem_ball hz₀).le hf _ hg]
  · rw [finsum_eq_single _ z₀]
    · simp [hz₀', analyticOrderNatAt, (hf z₀ hz₀').analyticOrderAt_sub_eq_one_of_deriv_ne_zero hf']
    · intro z hne
      by_cases hz : z ∈ closedBall c r
      · have : analyticOrderNatAt (f · - f z₀) z = 0 :=
          analyticOrderNatAt_eq_zero.2 <| .inr <| .inl <| sub_ne_zero.2 <| mt (hinj z hz) hne
        simp [this]
      · simp [hz]
  · rintro z hz hfz
    obtain rfl := hinj z (sphere_subset_closedBall hz) hfz
    exact (mem_ball.1 hz₀).ne (mem_sphere.1 hz)

/-- An integral formula for the inverse function.

Let `f : ℂ → ℂ` be a function that is analytic on a neighborhood of a closed disc.
Suppose that `f` takes the value `f z₀` in the closed disc only at `z₀`,
where `z₀` is a point of the open disc such that `f' z₀ ≠ 0`.
Then the integral of `z * f' z / (f z - f z₀)` over the circle is equal to `2πi * z₀`. -/
theorem circleIntegral_mul_deriv_div_sub_of_forall_eq {z₀ : ℂ} (hz₀ : z₀ ∈ ball c r)
    (hf : AnalyticOnNhd ℂ f (closedBall c r)) (hinj : ∀ z ∈ closedBall c r, f z = f z₀ → z = z₀)
    (hf' : deriv f z₀ ≠ 0) :
    ∮ z in C(c, r), z * deriv f z / (f z - f z₀) = 2 * π * I * z₀ := by
  simpa [mul_div_assoc, mul_comm] using
    circleIntegral_deriv_div_sub_smul_of_forall_eq hz₀ hf hinj hf' differentiable_id.diffContOnCl

end Complex
