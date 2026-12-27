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
`log⁺ K` plus twice `log⁺` of the *total weight* `∑ a ∈ s, m a`, up to an absolute constant.

The point is the logarithmic dependence on the total weight: bounding `log⁺` of the sum termwise
(`Real.posLog_sum`) would yield a bound linear in `∑ a ∈ s, m a`. Instead, take square roots
first: `‖F w‖ ^ (1/2)` is bounded by `K ^ (1/2) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-1/2)`, whose circle
average is bounded *uniformly* in the poles `a` (`circleAverage_norm_sub_const_rpow_le`), and
Jensen's inequality `Real.circleAverage_posLog_le_posLog_circleAverage` turns the average of
`log⁺` of this bound into `log⁺` of its average.

The constant `6 * log 2` is `2 * (log 2 + log 2 + log 2)`: one `log 2` from Jensen's inequality,
one from `Real.posLog_add`, and one from the constant `2 = 1 / (p + 1)` in
`circleAverage_norm_sub_const_rpow_le` at `p = -1/2`; the factor `2` undoes the square root. The
term `log⁺ |r|⁻¹` is the radius dependence of that same bound; it vanishes for `1 ≤ |r|`. -/
theorem circleAverage_posLog_norm_le_of_le_add_sum_div_norm_sub {E : Type*}
    [NormedAddCommGroup E] {F : ℂ → E} {s : Finset ℂ} {m : ℂ → ℝ} {c : ℂ} {K r : ℝ}
    (hr : r ≠ 0) (hK : 0 ≤ K) (hm : ∀ a ∈ s, 1 ≤ m a)
    (hF : CircleIntegrable (log⁺ ‖F ·‖) c r)
    (h : ∀ᶠ w in codiscreteWithin (sphere c |r|), ‖F w‖ ≤ K + ∑ a ∈ s, m a / ‖w - a‖) :
    circleAverage (log⁺ ‖F ·‖) c r
      ≤ log⁺ K + 2 * log⁺ (∑ a ∈ s, m a) + log⁺ |r|⁻¹ + 6 * log 2 := by
  have hm₀ (a) (ha : a ∈ s) : 0 ≤ m a := zero_le_one.trans (hm a ha)
  -- The explicit bound function for `‖F ·‖ ^ (1/2)`
  set g : ℂ → ℝ := (fun _ ↦ K ^ (2⁻¹ : ℝ)) + ∑ a ∈ s, m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹)) with hg_def
  have hg_apply (w) : g w = K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-(2 : ℝ)⁻¹) := by
    simp [hg_def]
  have hg₀ (w) : 0 ≤ g w := by
    rw [hg_apply]
    exact add_nonneg (by positivity)
      (Finset.sum_nonneg fun a ha ↦ mul_nonneg (hm₀ a ha) (by positivity))
  -- Step 1: `‖F w‖ ^ (1/2) ≤ g w` away from a discrete set, by subadditivity of `x ↦ x ^ (1/2)`
  have step1 : ∀ᶠ w in codiscreteWithin (sphere c |r|), ‖F w‖ ^ (2⁻¹ : ℝ) ≤ g w := by
    filter_upwards [h] with w hw
    rw [hg_apply]
    have hterm : ∀ a ∈ s, 0 ≤ m a / ‖w - a‖ := fun a ha ↦ div_nonneg (hm₀ a ha) (by positivity)
    calc ‖F w‖ ^ (2⁻¹ : ℝ)
        ≤ (K + ∑ a ∈ s, m a / ‖w - a‖) ^ (2⁻¹ : ℝ) := by gcongr
      _ ≤ K ^ (2⁻¹ : ℝ) + (∑ a ∈ s, m a / ‖w - a‖) ^ (2⁻¹ : ℝ) :=
          rpow_add_le_add_rpow hK (Finset.sum_nonneg hterm) (by norm_num) (by norm_num)
      _ ≤ K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, (m a / ‖w - a‖) ^ (2⁻¹ : ℝ) := by
          gcongr
          exact rpow_sum_le_sum_rpow s hterm (by norm_num) (by norm_num)
      _ ≤ K ^ (2⁻¹ : ℝ) + ∑ a ∈ s, m a * ‖w - a‖ ^ (-(2 : ℝ)⁻¹) := by
          gcongr with a ha
          rw [div_rpow (hm₀ a ha) (norm_nonneg _), rpow_neg (norm_nonneg _), ← div_eq_mul_inv]
          gcongr
          exact rpow_le_self_of_one_le (hm a ha) (by norm_num)
  -- Step 2: `log⁺ ‖F w‖ = 2 * log⁺ (‖F w‖ ^ (1/2)) ≤ 2 * log⁺ (g w)`
  have step2 : ∀ᶠ w in codiscreteWithin (sphere c |r|), log⁺ ‖F w‖ ≤ 2 * log⁺ (g w) := by
    filter_upwards [step1] with w hw
    have h₂ := posLog_le_posLog (neg_one_lt_zero.le.trans (rpow_nonneg (norm_nonneg _) _)) hw
    rw [posLog_rpow (neg_one_lt_zero.le.trans (norm_nonneg _)) (by norm_num)] at h₂
    linarith
  -- Integrability of the bound function and of `log⁺ ∘ g`
  have int_terms : ∀ a ∈ s, CircleIntegrable (m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))) c r :=
    fun a _ ↦ (circleIntegrable_norm_sub_const_rpow (by norm_num)).const_smul
  have int_g : CircleIntegrable g c r := by
    rw [hg_def]
    fun_prop (disch := norm_num)
  -- Step 3: integrate the pointwise bound
  have step3 : circleAverage (log⁺ ‖F ·‖) c r ≤ 2 * circleAverage (log⁺ ∘ g) c r := by
    calc circleAverage (log⁺ ‖F ·‖) c r
        ≤ circleAverage ((2 : ℝ) • log⁺ ∘ g) c r :=
          circleAverage_mono_codiscreteWithin hF (by fun_prop) step2 hr
      _ = 2 * circleAverage (log⁺ ∘ g) c r := by rw [circleAverage_smul, smul_eq_mul]
  -- Step 4: the circle average of `g`, using the uniform bound for the singular terms
  have step4 : circleAverage g c r
      ≤ K ^ (2⁻¹ : ℝ) + 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹) := by
    rw [hg_def, circleAverage_add (circleIntegrable_const _ _ _) (CircleIntegrable.sum _ int_terms),
      circleAverage_const, circleAverage_sum int_terms]
    gcongr
    calc ∑ a ∈ s, circleAverage (m a • (‖· - a‖ ^ (-(2 : ℝ)⁻¹))) c r
        = ∑ a ∈ s, m a * circleAverage (‖· - a‖ ^ (-(2 : ℝ)⁻¹)) c r := by
          simp only [circleAverage_smul, smul_eq_mul]
      _ ≤ ∑ a ∈ s, m a * (2 * |r| ^ (-(2 : ℝ)⁻¹)) := by
          gcongr with a ha
          · exact hm₀ a ha
          · grw [circleAverage_norm_sub_const_rpow_le hr (by norm_num) (by norm_num)]
            exact le_of_eq (by ring)
      _ = 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹) := by rw [← Finset.sum_mul]; ring
  -- Step 5: Jensen's inequality, and expansion of `log⁺` of the resulting bound
  have hC1 : circleAverage (log⁺ ∘ g) c r ≤ log⁺ (circleAverage g c r) + log 2 :=
    circleAverage_posLog_le_posLog_circleAverage (fun z _ ↦ hg₀ z) int_g
  have hmono : log⁺ (circleAverage g c r)
      ≤ log⁺ (K ^ (2⁻¹ : ℝ) + 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹)) :=
    posLog_le_posLog (neg_one_lt_zero.le.trans (circleAverage_nonneg_of_nonneg fun z _ ↦ hg₀ z))
      step4
  have e₃ : log⁺ (2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹))
      ≤ log 2 + log⁺ (∑ a ∈ s, m a) + 2⁻¹ * log⁺ |r|⁻¹ := by
    have h₂ : log⁺ (2 * ∑ a ∈ s, m a) ≤ log 2 + log⁺ (∑ a ∈ s, m a) :=
      mod_cast posLog_nat_mul (n := 2)
    calc log⁺ (2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹))
        ≤ log⁺ (2 * ∑ a ∈ s, m a) + log⁺ (|r| ^ (-(2 : ℝ)⁻¹)) := posLog_mul
      _ ≤ log 2 + log⁺ (∑ a ∈ s, m a) + 2⁻¹ * log⁺ |r|⁻¹ := by
          rw [rpow_neg (abs_nonneg r), ← inv_rpow (abs_nonneg r),
            posLog_rpow (neg_one_lt_zero.le.trans (inv_nonneg.2 (abs_nonneg r))) (by norm_num)]
          linarith
  have e₄ : log⁺ (K ^ (2⁻¹ : ℝ) + 2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹))
      ≤ log 2 + log⁺ (K ^ (2⁻¹ : ℝ)) + log⁺ (2 * (∑ a ∈ s, m a) * |r| ^ (-(2 : ℝ)⁻¹)) :=
    posLog_add
  rw [posLog_rpow (neg_one_lt_zero.le.trans hK) (by norm_num)] at e₄
  linarith
