/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.MeasureTheory.Integral.CircleAverage

/-!
# Circle Averages of Negative Powers of the Distance to a Point

For a point `a : ℂ` and a real exponent `p`, this file studies the function `‖· - a‖ ^ p` on circles
in the complex plane. If `p` is negative and `a` lies on the circle, then the function has a
singularity there. The results of this file show that the singularity is harmless as long as
`-1 < p`.

## Main results

- `circleIntegrable_norm_sub_const_rpow`: if `-1 < p`, then `‖· - a‖ ^ p` is circle integrable, for
  every circle and every point `a`.
- `circleIntegrable_norm_sub_const_rpow_iff`: the function `‖· - a‖ ^ p` is circle integrable on the
  circle with center `c` and radius `|r|` if and only if `r = 0` or `-1 < p`, or `a` does not lie on
  the circle.
- `circleAverage_norm_sub_const_rpow_le`: if `-1 < p ≤ 0`, then the circle average of `‖· - a‖ ^ p`
  over a circle of radius `r ≠ 0` is at most `|r| ^ p / (p + 1)`.

The bound for the circle average depends neither on the center of the circle nor on `a`. In
particular, it does not deteriorate when `a` approaches the circle. This is what makes the bound
useful: it estimates circle averages of functions with finitely many singularities of this type, no
matter where the singularities are.

The assumption `-1 < p` is necessary. If `a` lies on a circle of nonzero radius and `p ≤ -1`, then
`‖· - a‖ ^ p` is not circle integrable by `circleIntegrable_norm_sub_const_rpow_iff`, and the circle
averages of `‖· - a‖⁻¹` are unbounded as `a` approaches the circle.

**Note** `circleIntegrable_norm_sub_const_rpow` is tagged `@[fun_prop]`. To apply it, `fun_prop`
needs a discharger for the hypothesis `-1 < p`, as in `fun_prop (disch := norm_num)`.
-/

open intervalIntegral MeasureTheory Metric Real Set

variable {a c : ℂ} {r p θ : ℝ}

-- Pointwise majorization of the rotated integrand, by the chord bound and Jordan's inequality.
lemma norm_circleMap_sub_rpow_le (hr : 0 < r) (hp : p ≤ 0) (hθ : θ ∈ Ioo 0 (2 * π)) :
    ‖circleMap c r (θ + (a - c).arg) - a‖ ^ p ≤ (r / π * min θ (2 * π - θ)) ^ p := by
  have hmin : 0 < min θ (2 * π - θ) := lt_min hθ.1 (sub_pos.2 hθ.2)
  -- The chord bound
  have chord := mul_abs_sin_le_norm_circleMap_zero_sub r (θ + (a - c).arg) (a - c)
  rw [add_sub_cancel_right, ← circleMap_sub_center c, sub_sub_sub_cancel_right] at chord
  -- Jordan's inequality
  have jordan {x : ℝ} (h₀ : 0 ≤ x) (hx : x ≤ π) : r / π * x ≤ r * |sin (x / 2)| :=
    calc r / π * x = r * (2 / π * (x / 2)) := by ring
      _ ≤ r * |sin (x / 2)| := by
        gcongr
        exact (mul_le_sin (by positivity) (by linarith)).trans (le_abs_self _)
  refine rpow_le_rpow_of_nonpos (by positivity) (le_trans ?_ chord) hp
  -- Apply Jordan's inequality to the angular distance from the nearer end of the interval
  obtain h | h := le_total θ π
  · rw [min_eq_left (by linarith)]
    exact jordan hθ.1.le h
  · rw [min_eq_right (by linarith), show θ / 2 = π - (2 * π - θ) / 2 by ring, sin_pi_sub]
    exact jordan (by linarith [hθ.2]) (by linarith)

-- On the left half of the interval, the majorant is a power function.
lemma majorant_eqOn :
    EqOn (fun θ ↦ (r / π * min θ (2 * π - θ)) ^ p) (fun θ ↦ (r / π * θ) ^ p) (Icc 0 π) :=
  fun θ hθ ↦ by simp only [min_eq_left (by linarith [hθ.2] : θ ≤ 2 * π - θ)]

lemma intervalIntegrable_majorant_left (hr : 0 < r) (hp : -1 < p) :
    IntervalIntegrable (fun θ ↦ (r / π * min θ (2 * π - θ)) ^ p) volume 0 π := by
  rw [intervalIntegrable_congr (majorant_eqOn.mono (uIoc_of_le pi_pos.le ▸ Ioc_subset_Icc_self))]
  simpa [div_div_cancel₀ hr.ne'] using
    (intervalIntegrable_rpow' hp (a := 0) (b := r)).comp_mul_left (c := r / π)

-- The majorant is symmetric about `π`: the substitution `θ ↦ 2 * π - θ` swaps the two halves.
lemma intervalIntegrable_majorant_right (hr : 0 < r) (hp : -1 < p) :
    IntervalIntegrable (fun θ ↦ (r / π * min θ (2 * π - θ)) ^ p) volume π (2 * π) := by
  simpa [min_comm, two_mul] using
    ((intervalIntegrable_majorant_left hr hp).comp_sub_left (2 * π)).symm

lemma integral_majorant (hr : 0 < r) (hp : -1 < p) :
    ∫ θ in 0..2 * π, (r / π * min θ (2 * π - θ)) ^ p = 2 * π * (r ^ p / (p + 1)) := by
  -- On `[0, π]`, the substitution `x = r / π * θ` computes the integral
  have h₁ : ∫ θ in 0..π, (r / π * min θ (2 * π - θ)) ^ p = π * (r ^ p / (p + 1)) := by
    rw [integral_congr (majorant_eqOn.mono (uIcc_of_le pi_pos.le).subset),
      integral_comp_mul_left (· ^ p) (by positivity), mul_zero, div_mul_cancel₀ r (by positivity),
      integral_rpow (.inl hp), zero_rpow (by linarith), sub_zero, rpow_add_one hr.ne', smul_eq_mul]
    field
  -- The substitution `θ ↦ 2 * π - θ` reduces the integral over `[π, 2 * π]` to that over `[0, π]`
  have h₂ : ∫ θ in π..2 * π, (r / π * min θ (2 * π - θ)) ^ p = π * (r ^ p / (p + 1)) := by
    rw [← h₁]
    simpa [min_comm, two_mul] using (integral_comp_sub_left
      (fun θ ↦ (r / π * min θ (2 * π - θ)) ^ p) (2 * π) (a := 0) (b := π)).symm
  rw [← integral_add_adjacent_intervals (intervalIntegrable_majorant_left hr hp)
    (intervalIntegrable_majorant_right hr hp), h₁, h₂]
  ring

public section

/-!
## Main Results
-/

/--
If `-1 < p`, then the function `‖· - a‖ ^ p` is circle integrable, for every center `c`, every
radius `r` and every point `a`. The point `a` may lie on the circle, where the function has a
singularity if `p` is negative. See `circleIntegrable_norm_sub_const_rpow_iff` for a
characterization of circle integrability that includes the case `p ≤ -1`.
-/
@[fun_prop]
theorem circleIntegrable_norm_sub_const_rpow (hp : -1 < p) :
    CircleIntegrable (‖· - a‖ ^ p) c r := by
  wlog! hr : 0 < r generalizing r
  · obtain rfl | hr := hr.eq_or_lt
    · exact circleIntegrable_zero_radius
    · exact circleIntegrable_neg_radius.1 (this (neg_pos.2 hr))
  obtain hp₀ | hp₀ := lt_or_ge 0 p
  · exact (Continuous.rpow_const (by fun_prop) fun _ ↦ .inr hp₀.le).continuousOn.circleIntegrable'
  -- Rotate the circle by `arg (a - c)` and compare with the majorant
  rw [circleIntegrable_iff_intervalIntegrable_add (a - c).arg]
  refine ((intervalIntegrable_majorant_left hr hp).trans (intervalIntegrable_majorant_right hr hp))
    |>.mono_fun' (Measurable.aestronglyMeasurable (by fun_prop)) ?_
  rw [uIoc_of_le two_pi_pos.le, ← restrict_Ioo_eq_restrict_Ioc]
  filter_upwards [ae_restrict_mem measurableSet_Ioo] with θ hθ using
    (norm_of_nonneg (by positivity)).trans_le (norm_circleMap_sub_rpow_le hr hp₀ hθ)

/--
The function `‖· - a‖ ^ p` is circle integrable on the circle with center `c` and radius `|r|` if
and only if `r = 0` or `-1 < p`, or `a` does not belong to this circle. See
`circleIntegrable_sub_zpow_iff` for integer powers of `· - a`.
-/
@[simp]
theorem circleIntegrable_norm_sub_const_rpow_iff :
    CircleIntegrable (‖· - a‖ ^ p) c r ↔ r = 0 ∨ -1 < p ∨ a ∉ sphere c |r| := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · -- If `p ≤ -1`, then `‖· - a‖⁻¹` is bounded by a multiple of `‖· - a‖ ^ p` on the circle
    by_contra! ⟨hr, hp, ha⟩
    have key (θ : ℝ) :
        ‖(circleMap c r θ - a)⁻¹‖ ≤ (2 * |r|) ^ (-1 - p) * ‖circleMap c r θ - a‖ ^ p := by
      obtain h₀ | h₀ := (norm_nonneg (circleMap c r θ - a)).eq_or_lt
      · simpa [← h₀] using by positivity
      · have : ‖circleMap c r θ - a‖ ≤ 2 * |r| := by
          calc ‖circleMap c r θ - a‖
            _ = ‖(circleMap c r θ - c) - (a - c)‖ := by rw [sub_sub_sub_cancel_right]
            _ ≤ ‖circleMap c r θ - c‖ + ‖a - c‖ := norm_sub_le _ _
            _ = 2 * |r| := by
              rw [mem_sphere_iff_norm.1 ha, circleMap_sub_center, norm_circleMap_zero, two_mul]
        calc ‖(circleMap c r θ - a)⁻¹‖
          _ = ‖circleMap c r θ - a‖ ^ (-1 - p) * ‖circleMap c r θ - a‖ ^ p := by
            rw [norm_inv, ← rpow_add h₀, sub_add_cancel, rpow_neg_one]
          _ ≤ (2 * |r|) ^ (-1 - p) * ‖circleMap c r θ - a‖ ^ p := by
            gcongr
    have : CircleIntegrable (fun z ↦ (z - a)⁻¹) c r :=
      (h.const_mul ((2 * |r|) ^ (-1 - p))).mono_fun' (Measurable.aestronglyMeasurable (by fun_prop))
        (.of_forall key)
    exact (circleIntegrable_sub_inv_iff.1 this).elim hr (· ha)
  · rintro (rfl | hp | ha)
    · exact circleIntegrable_zero_radius
    · exact circleIntegrable_norm_sub_const_rpow hp
    · exact ((continuousOn_id.sub continuousOn_const).norm.rpow_const fun z hz ↦
        .inl (norm_ne_zero_iff.2 (sub_ne_zero.2 (ne_of_mem_of_not_mem hz ha)))).circleIntegrable'

/--
If `-1 < p ≤ 0`, then the circle average of `‖· - a‖ ^ p` over a circle of nonzero radius `r` is at
most `|r| ^ p / (p + 1)`. The bound depends neither on the center `c` nor on the point `a`, which
may lie on the circle or arbitrarily close to it. For `p = 0`, the bound is an equality.
-/
theorem circleAverage_norm_sub_const_rpow_le (hr : r ≠ 0) (hp₁ : -1 < p) (hp₂ : p ≤ 0) :
    circleAverage (‖· - a‖ ^ p) c r ≤ |r| ^ p / (p + 1) := by
  have hr' : 0 < |r| := abs_pos.2 hr
  -- Rotate the circle by `arg (a - c)` and compare with the integral of the majorant
  rw [← circleAverage_abs_radius, circleAverage_eq_integral_add (a - c).arg, smul_eq_mul,
    inv_mul_le_iff₀ two_pi_pos, ← integral_majorant hr' hp₁]
  exact integral_mono_on_of_le_Ioo two_pi_pos.le
    ((circleIntegrable_iff_intervalIntegrable_add _).1 (circleIntegrable_norm_sub_const_rpow hp₁))
    ((intervalIntegrable_majorant_left hr' hp₁).trans (intervalIntegrable_majorant_right hr' hp₁))
    fun _ ↦ norm_circleMap_sub_rpow_le hr' hp₂
