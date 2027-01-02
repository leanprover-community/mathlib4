/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Convex.Integral
public import Mathlib.MeasureTheory.Integral.CircleAverage

import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.SpecialFunctions.Integrals.CircleAverageRpow

/-!
# The Lemma on Logarithmic Derivatives

This file will, in the future, establish Nevanlinna's "Lemma on Logarithmic Derivatives". At
present, it collects material that will be used in the proof.

See Section VI.4 of {cite "lang1987"}[Lang, _Introduction to Complex Hyperbolic Spaces_] for a
detailed discussion. A full formalized proof of the lemma on logarithmic derivatives is available at
{url}`https://github.com/kebekus/ProjectVD`
-/

public section

open Filter Metric Real Set

/-!
## A Jensen-Type Inequality for Circle Averages
-/

/-- If `u` is circle integrable and nonnegative on the circle, then `log (1 + u)` is circle
integrable. -/
lemma CircleIntegrable.log_one_add {u : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (h₀ : ∀ z ∈ sphere c |r|, 0 ≤ u z) (hu : CircleIntegrable u c r) :
    CircleIntegrable (fun z ↦ Real.log (1 + u z)) c r := by
  apply IntervalIntegrable.mono_fun (IntervalIntegrable.abs hu)
  · apply AEMeasurable.aestronglyMeasurable
    exact Real.measurable_log.comp_aemeasurable
      (aemeasurable_const.add (intervalIntegrable_iff.1 hu).aemeasurable)
  · filter_upwards with θ
    have h₁ : 0 ≤ u (circleMap c r θ) := h₀ _ (circleMap_mem_sphere' c r θ)
    simp only [norm_eq_abs, abs_abs]
    grw [abs_of_nonneg (log_nonneg (by linarith)), abs_of_nonneg h₁,
      log_one_add_le_self (by linarith)]

/--
For a nonnegative circle-integrable function `u`, the circle average of `log⁺ u` is at most `log⁺`
of the circle average, up to an additive constant `log 2`. This can be seen as an analogue of
Jensen's inequality `ConcaveOn.le_map_set_average` for circle averages, where `log⁺` takes the roles
of the concave function.
-/
theorem Real.circleAverage_posLog_le_posLog_circleAverage {u : ℂ → ℝ} {c : ℂ} {r : ℝ}
    (h₀ : ∀ z ∈ sphere c |r|, 0 ≤ u z) (hu : CircleIntegrable u c r) :
    circleAverage (log⁺ ∘ u) c r ≤ log⁺ (circleAverage u c r) + Real.log 2 := by
  have hInt : CircleIntegrable (fun z ↦ log (1 + u z)) c r := hu.log_one_add h₀
  grw [circleAverage_mono hu.posLog_comp hInt (fun z hz ↦ posLog_le_log_one_add (h₀ z hz)),
    ← log_one_add_le_posLog, circleAverage_eq_intervalAverage, circleAverage_eq_intervalAverage]
  have hConcave : ConcaveOn ℝ (Ici 0) (fun x ↦ log (1 + x)) :=
    (strictConcaveOn_log_one_add.subset (Ici_subset_Ioi.2 neg_one_lt_zero)
      (convex_Ici 0)).concaveOn
  exact hConcave.le_map_set_average
    (ContinuousOn.log (by fun_prop) (by grind))
    isClosed_Ici (by simp [uIoc_of_le Real.two_pi_pos.le, Real.pi_pos])
    measure_uIoc_lt_top.ne
    (MeasureTheory.ae_restrict_of_forall_mem measurableSet_uIoc
      fun θ _ ↦ h₀ _ (circleMap_mem_sphere' c r θ))
    (intervalIntegrable_iff.1 hu) (intervalIntegrable_iff.1 hInt)

/-!
## The Exponent-`1/2` Trick
-/

/-- **The exponent-`1/2` trick.** Let `F` be a function whose norm is bounded, away from a discrete
subset of the circle `sphere c |r|`, by a constant `K` plus a finite sum of simple poles
`m a / ‖w - a‖` with weights `m a ≥ 1`. Then the circle average of `log⁺ ‖F‖` is bounded by
`log⁺ K` plus twice `log⁺` of the *total weight* `∑ a ∈ s, m a`, up to an absolute constant and a
term `log⁺ |r|⁻¹` that vanishes for `1 ≤ |r|`.

The point is the logarithmic dependence on the total weight, obtained by applying Jensen's
inequality `Real.circleAverage_posLog_le_posLog_circleAverage` to the square root of the sum of
poles. Bounding `log⁺` of the sum termwise (`Real.posLog_sum`) would yield a bound linear in
`∑ a ∈ s, m a`. -/
theorem circleAverage_posLog_norm_le_of_le_add_sum_div_norm_sub {E : Type*}
    [NormedAddCommGroup E] {F : ℂ → E} {s : Finset ℂ} {m : ℂ → ℝ} {c : ℂ} {K r : ℝ}
    (hr : r ≠ 0) (hm : ∀ a ∈ s, 1 ≤ m a)
    (hF : CircleIntegrable (log⁺ ‖F ·‖) c r)
    (h : ∀ᶠ w in codiscreteWithin (sphere c |r|), ‖F w‖ ≤ K + ∑ a ∈ s, m a / ‖w - a‖) :
    circleAverage (log⁺ ‖F ·‖) c r
      ≤ log⁺ K + 2 * log⁺ (∑ a ∈ s, m a) + log⁺ |r|⁻¹ + 5 * log 2 := by
  have hm₀ (a) (ha : a ∈ s) : 0 ≤ m a := zero_le_one.trans (hm a ha)
  -- The square root of the sum of poles is bounded by `g`, which is circle integrable
  let g : ℂ → ℝ := ∑ a ∈ s, m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))
  have hg (w) : g w = ∑ a ∈ s, m a * ‖w - a‖ ^ (-(2 : ℝ)⁻¹) := by simp [g]
  have hg₀ (w) : 0 ≤ g w :=
    hg w ▸ Finset.sum_nonneg fun a ha ↦ mul_nonneg (hm₀ a ha) (by positivity)
  have int_g : CircleIntegrable g c r := by fun_prop (disch := norm_num)
  -- Pointwise bound: `log⁺ ‖F w‖ ≤ log 2 + log⁺ K + 2 * log⁺ (g w)` away from a discrete set
  have h₁ : (log⁺ ‖F ·‖) ≤ᶠ[codiscreteWithin (sphere c |r|)]
      (fun _ ↦ log 2 + log⁺ K) + (2 : ℝ) • log⁺ ∘ g := by
    filter_upwards [h] with w hw
    have hterm : ∀ a ∈ s, 0 ≤ m a / ‖w - a‖ := fun a ha ↦ div_nonneg (hm₀ a ha) (by positivity)
    have hsqrt : (∑ a ∈ s, m a / ‖w - a‖) ^ (2⁻¹ : ℝ) ≤ g w := by
      grw [hg, rpow_sum_le_sum_rpow s hterm (by norm_num) (by norm_num)]
      gcongr with a ha
      rw [div_rpow (hm₀ a ha) (norm_nonneg _), rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
      gcongr
      exact rpow_le_self_of_one_le (hm a ha) (by norm_num)
    have hlog := posLog_le_posLog (by linarith [rpow_nonneg (Finset.sum_nonneg hterm) 2⁻¹]) hsqrt
    rw [posLog_rpow (by linarith [Finset.sum_nonneg hterm]) (by norm_num)] at hlog
    grw [posLog_le_posLog (by linarith [norm_nonneg (F w)]) hw, posLog_add]
    simp only [Pi.add_apply, Pi.smul_apply, Function.comp_apply, smul_eq_mul]
    linarith
  -- The circle average of `g`, using the uniform bound for the singular terms
  have h₂ : circleAverage g c r ≤ 2 * (∑ a ∈ s, m a) * |r|⁻¹ ^ (2⁻¹ : ℝ) := by
    rw [circleAverage_sum fun a _ ↦ by fun_prop (disch := norm_num), Finset.mul_sum,
      Finset.sum_mul]
    gcongr with a ha
    grw [circleAverage_smul, smul_eq_mul, circleAverage_norm_sub_const_rpow_le hr (by norm_num)
      (by norm_num), inv_rpow (abs_nonneg r), rpow_neg (abs_nonneg r)]
    · exact le_of_eq (by ring)
    · exact hm₀ a ha
  have h₃ : log⁺ (2 * ∑ a ∈ s, m a) ≤ log 2 + log⁺ (∑ a ∈ s, m a) :=
    mod_cast posLog_nat_mul (n := 2)
  -- Integrate the pointwise bound, apply Jensen's inequality, and expand `log⁺` of the result
  grw [circleAverage_mono_codiscreteWithin hF (by fun_prop) h₁ hr,
    circleAverage_add (by fun_prop) (by fun_prop), circleAverage_const, circleAverage_smul,
    circleAverage_posLog_le_posLog_circleAverage (fun z _ ↦ hg₀ z) int_g,
    posLog_le_posLog (neg_one_lt_zero.le.trans (circleAverage_nonneg_of_nonneg fun z _ ↦ hg₀ z)) h₂,
    posLog_mul, h₃, posLog_rpow (by linarith [inv_nonneg.2 (abs_nonneg r)]) (by norm_num)]
  exact le_of_eq (by simp only [smul_eq_mul]; ring)
