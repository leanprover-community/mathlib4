/-
Copyright (c) 2026 Haruto Chan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Haruto Chan
-/
module

public import Mathlib.NumberTheory.Harmonic.ZetaAsymp

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntegralEqImproper
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Two-step Euler-Maclaurin continuation of the Riemann zeta function

This file develops the two-step Euler-Maclaurin summation formula for the Riemann zeta function,
extending the formula for `riemannZeta₀` (hence `riemannZeta₁` and `riemannZeta`) to the half-plane
`{s : ℂ | -1 < s.re}`, along with explicit remainder and strip norm bounds.

## Main definitions

* `bernoulli2Periodic`: the periodized second Bernoulli polynomial
  `t ↦ (Int.fract t)^2 / 2 - Int.fract t / 2 + 1 / 12`.
* `eulerMaclaurinIntegral`: the remainder integral
  `∫ t in Set.Ioi (1 : ℝ), (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2)`.

## Main results

* `abs_bernoulli2Periodic_le`: `|bernoulli2Periodic t| ≤ 1 / 12` for all `t : ℝ`.
* `continuous_bernoulli2Periodic`: `bernoulli2Periodic` is continuous on `ℝ`.
* `norm_eulerMaclaurinIntegral_le`: `‖eulerMaclaurinIntegral s‖ ≤ (12 * (s.re + 1))⁻¹` for
  `-1 < s.re`.
* `differentiableOn_eulerMaclaurinIntegral`: `eulerMaclaurinIntegral` is holomorphic on
  `{s : ℂ | -1 < s.re}`.
* `riemannZeta₀_eq_eulerMaclaurin`, `riemannZeta₁_eq_eulerMaclaurin`,
  `riemannZeta_eq_eulerMaclaurin`: the two-step Euler-Maclaurin formulas for `riemannZeta₀`,
  `riemannZeta₁`, and `riemannZeta` on `-1 < s.re`.
* `norm_riemannZeta₀_le_of_neg_one_lt_re`, `norm_riemannZeta₁_le_of_neg_one_lt_re`: explicit
  polynomial norm bounds on `{s : ℂ | -1 < s.re}`.
-/

@[expose] public section

open MeasureTheory intervalIntegral Filter Topology

/-- The periodized second Bernoulli polynomial
`t ↦ (Int.fract t)^2 / 2 - Int.fract t / 2 + 1 / 12`. -/
noncomputable def bernoulli2Periodic (t : ℝ) : ℝ :=
  (Int.fract t) ^ 2 / 2 - Int.fract t / 2 + 1 / 12

/-- On `[0, 1)`, `(u)^2 / 2 - u / 2 + 1 / 12` lies in `[-1 / 24, 1 / 12]`, so
`|bernoulli2Periodic t| ≤ 1 / 12`. -/
lemma abs_bernoulli2Periodic_le (t : ℝ) : |bernoulli2Periodic t| ≤ 1 / 12 := by
  let u := Int.fract t
  have hu0 : 0 ≤ u := Int.fract_nonneg t
  have hu1 : u ≤ 1 := (Int.fract_lt_one t).le
  rw [abs_le]
  constructor
  · have h1 : bernoulli2Periodic t = (u - 1 / 2) ^ 2 / 2 - 1 / 24 := by
      dsimp [bernoulli2Periodic, u]; ring
    have hsq : 0 ≤ (u - 1 / 2) ^ 2 / 2 := by positivity
    linarith
  · have h2 : bernoulli2Periodic t = 1 / 12 - u * (1 - u) / 2 := by
      dsimp [bernoulli2Periodic, u]; ring
    have hprod : 0 ≤ u * (1 - u) / 2 :=
      div_nonneg (mul_nonneg hu0 (sub_nonneg.mpr hu1)) (by norm_num)
    linarith

private lemma bernoulli2Periodic_eqOn_Ico (n : ℤ) :
    Set.EqOn bernoulli2Periodic (fun t ↦ (t - n) ^ 2 / 2 - (t - n) / 2 + 1 / 12)
      (Set.Ico (n : ℝ) ((n : ℝ) + 1)) := by
  intro t ht
  have hfl : ⌊t⌋ = n := Int.floor_eq_iff.mpr ⟨ht.1, ht.2⟩
  simp [bernoulli2Periodic, Int.fract, hfl]

private lemma bernoulli2Periodic_eqOn_Icc (n : ℤ) :
    Set.EqOn bernoulli2Periodic (fun t ↦ (t - n) ^ 2 / 2 - (t - n) / 2 + 1 / 12)
      (Set.Icc (n : ℝ) ((n : ℝ) + 1)) := by
  intro t ht
  rcases eq_or_lt_of_le ht.2 with rfl | hlt
  · have hfl : ⌊(n : ℝ) + 1⌋ = n + 1 := by
      rw [← Int.cast_one, ← Int.cast_add, Int.floor_intCast]
    have hfr : Int.fract ((n : ℝ) + 1) = 0 := by simp [Int.fract, hfl]
    simp only [bernoulli2Periodic, hfr]
    ring
  · exact bernoulli2Periodic_eqOn_Ico n ⟨ht.1, hlt⟩

/-- The periodized second Bernoulli polynomial is continuous on `ℝ`. -/
lemma continuous_bernoulli2Periodic : Continuous bernoulli2Periodic := by
  rw [continuous_iff_continuousAt]
  intro x
  let n : ℤ := ⌊x⌋
  have hright : ContinuousWithinAt bernoulli2Periodic (Set.Ici x) x := by
    let p : ℝ → ℝ := fun t ↦ (t - n) ^ 2 / 2 - (t - n) / 2 + 1 / 12
    have hp : ContinuousWithinAt p (Set.Ici x) x := by fun_prop
    refine hp.congr_of_eventuallyEq ?_ (bernoulli2Periodic_eqOn_Ico n
      ⟨Int.floor_le x, Int.lt_floor_add_one x⟩)
    exact Filter.eventually_of_mem (Ico_mem_nhdsGE (Int.lt_floor_add_one x)) fun t ht ↦
      bernoulli2Periodic_eqOn_Ico n ⟨(Int.floor_le x).trans ht.1, ht.2⟩
  have hleft : ContinuousWithinAt bernoulli2Periodic (Set.Iic x) x := by
    rcases eq_or_lt_of_le (Int.floor_le x) with hxn | hnx
    · let m : ℤ := n - 1
      let p : ℝ → ℝ := fun t ↦ (t - m) ^ 2 / 2 - (t - m) / 2 + 1 / 12
      have hm1 : (m : ℝ) + 1 = x := by dsimp [m]; push_cast; linarith
      have hx_mem : x ∈ Set.Icc (m : ℝ) ((m : ℝ) + 1) := ⟨by linarith, hm1.symm.le⟩
      have hp : ContinuousWithinAt p (Set.Iic x) x := by fun_prop
      refine hp.congr_of_eventuallyEq ?_ (bernoulli2Periodic_eqOn_Icc m hx_mem)
      exact Filter.eventually_of_mem (Ioc_mem_nhdsLE (by linarith : (m : ℝ) < x)) fun t ht ↦
        bernoulli2Periodic_eqOn_Icc m ⟨ht.1.le, ht.2.trans_eq hm1.symm⟩
    · let p : ℝ → ℝ := fun t ↦ (t - n) ^ 2 / 2 - (t - n) / 2 + 1 / 12
      have hp : ContinuousWithinAt p (Set.Iic x) x := by fun_prop
      refine hp.congr_of_eventuallyEq ?_
        (bernoulli2Periodic_eqOn_Ico n ⟨hnx.le, Int.lt_floor_add_one x⟩)
      exact Filter.eventually_of_mem (Ioc_mem_nhdsLE hnx) fun t ht ↦
        bernoulli2Periodic_eqOn_Ico n ⟨ht.1.le, ht.2.trans_lt (Int.lt_floor_add_one x)⟩
  rw [← continuousWithinAt_univ, ← Set.Iic_union_Ici (a := x)]
  exact hleft.union hright

/-- The two-step Euler-Maclaurin remainder integral
`∫ t in Set.Ioi (1 : ℝ), (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2)`. -/
noncomputable def eulerMaclaurinIntegral (s : ℂ) : ℂ :=
  ∫ t in Set.Ioi (1 : ℝ), (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2)

private lemma integrableOn_eulerMaclaurinIntegrand {s : ℂ} (hs : -1 < s.re) :
    IntegrableOn (fun t : ℝ ↦ (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2))
      (Set.Ioi 1) := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (1 / 12 : ℝ) * t ^ (-(s.re + 2))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 2) < -1) zero_lt_one).const_mul _
  refine hdom.mono' ?_ ?_
  · refine (ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi)
    refine (Complex.continuous_ofReal.comp continuous_bernoulli2Periodic).continuousOn.mul ?_
    exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
      Or.inl (by simpa using (zero_lt_one.trans ht))
  · refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have hre : (-s - 2).re = -(s.re + 2) := by simp; ring
    rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre]
    exact mul_le_mul_of_nonneg_right (abs_bernoulli2Periodic_le t) (by positivity)

/-- Explicit bound `‖eulerMaclaurinIntegral s‖ ≤ (12 * (s.re + 1))⁻¹` on `-1 < s.re`. -/
theorem norm_eulerMaclaurinIntegral_le {s : ℂ} (hs : -1 < s.re) :
    ‖eulerMaclaurinIntegral s‖ ≤ (12 * (s.re + 1))⁻¹ := by
  have hdom : IntegrableOn (fun t : ℝ ↦ (1 / 12 : ℝ) * t ^ (-(s.re + 2))) (Set.Ioi 1) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(s.re + 2) < -1) zero_lt_one).const_mul _
  have hint_eq : ∫ t in Set.Ioi (1 : ℝ), (1 / 12 : ℝ) * t ^ (-(s.re + 2)) =
      (12 * (s.re + 1))⁻¹ := by
    rw [MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (by linarith : -(s.re + 2) < -1) zero_lt_one, Real.one_rpow]
    have hs1 : s.re + 1 ≠ 0 := by linarith
    have hexp : -(s.re + 2) + 1 = -(s.re + 1) := by ring
    rw [hexp]
    field_simp [hs1]
  calc ‖eulerMaclaurinIntegral s‖
      ≤ ∫ t in Set.Ioi (1 : ℝ),
          ‖(bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2)‖ :=
        norm_integral_le_integral_norm _
    _ ≤ ∫ t in Set.Ioi (1 : ℝ), (1 / 12 : ℝ) * t ^ (-(s.re + 2)) := by
        refine setIntegral_mono_on (integrableOn_eulerMaclaurinIntegrand hs).norm hdom
          measurableSet_Ioi fun t ht ↦ ?_
        have ht_pos : 0 < t := zero_lt_one.trans ht
        have hre : (-s - 2).re = -(s.re + 2) := by simp; ring
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre]
        exact mul_le_mul_of_nonneg_right (abs_bernoulli2Periodic_le t) (by positivity)
    _ = (12 * (s.re + 1))⁻¹ := hint_eq

/-- `eulerMaclaurinIntegral` is holomorphic on `{s : ℂ | -1 < s.re}`. -/
theorem differentiableOn_eulerMaclaurinIntegral :
    DifferentiableOn ℂ eulerMaclaurinIntegral {s : ℂ | -1 < s.re} := by
  intro s₀ hs₀
  change -1 < s₀.re at hs₀
  let r : ℝ := (s₀.re + 1) / 3
  have hr : 0 < r := by dsimp [r]; linarith
  let F : ℂ → ℝ → ℂ := fun w t ↦ (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-w - 2)
  let F' : ℂ → ℝ → ℂ :=
    fun w t ↦ (bernoulli2Periodic t : ℂ) * (-((Real.log t : ℝ) : ℂ) * (t : ℂ) ^ (-w - 2))
  let bound : ℝ → ℝ := fun t ↦ (12 * r)⁻¹ * t ^ (-(1 + r))
  have hF_meas : ∀ᶠ w in 𝓝 s₀, AEStronglyMeasurable (F w) (volume.restrict (Set.Ioi 1)) :=
    Filter.Eventually.of_forall fun w ↦ by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      refine (Complex.continuous_ofReal.comp continuous_bernoulli2Periodic).continuousOn.mul ?_
      exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
        Or.inl (by simpa using zero_lt_one.trans ht)
  have hF_int : Integrable (F s₀) (volume.restrict (Set.Ioi 1)) :=
    integrableOn_eulerMaclaurinIntegrand hs₀
  have hF'_meas : AEStronglyMeasurable (F' s₀) (volume.restrict (Set.Ioi 1)) := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    refine (Complex.continuous_ofReal.comp continuous_bernoulli2Periodic).continuousOn.mul ?_
    refine (ContinuousOn.neg ?_).mul ?_
    · exact Complex.continuous_ofReal.comp_continuousOn
        (Real.continuousOn_log.mono fun t ht ↦ (zero_lt_one.trans ht).ne')
    · exact ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
        Or.inl (by simpa using zero_lt_one.trans ht)
  have h_bound : ∀ᵐ t ∂(volume.restrict (Set.Ioi 1)),
      ∀ w ∈ Metric.ball s₀ r, ‖F' w t‖ ≤ bound t := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht w hw ↦ ?_
    have ht1 : 1 < t := ht
    have ht_pos : 0 < t := zero_lt_one.trans ht1
    have hlog_nonneg : 0 ≤ Real.log t := Real.log_nonneg ht1.le
    have hw_re : 1 + 2 * r < w.re + 2 := by
      have hdist : |w.re - s₀.re| < r :=
        lt_of_le_of_lt (Complex.abs_re_le_norm (w - s₀)) (by simpa [dist_eq_norm] using hw)
      rw [abs_lt] at hdist
      dsimp [r] at *
      linarith
    have hlog_eq : ‖((Real.log t : ℝ) : ℂ)‖ = Real.log t := by
      rw [Complex.norm_real, Real.norm_of_nonneg hlog_nonneg]
    have hpow_le : t ^ (-(w.re + 2)) ≤ t ^ (-(1 + 2 * r)) :=
      Real.rpow_le_rpow_of_exponent_le ht1.le (by linarith)
    have hlog_rpow : r * Real.log t ≤ t ^ r := by
      have h := Real.log_le_sub_one_of_pos (by positivity : 0 < t ^ r)
      rw [Real.log_rpow ht_pos] at h
      linarith
    have hlog_le : Real.log t ≤ r⁻¹ * t ^ r := by
      rw [← div_eq_inv_mul, le_div_iff₀ hr, mul_comm]
      exact hlog_rpow
    have hre : (-w - 2).re = -(w.re + 2) := by simp; ring
    dsimp [F', bound]
    rw [norm_mul, norm_mul, norm_neg, Complex.norm_real, Real.norm_eq_abs, hlog_eq,
      Complex.norm_cpow_eq_rpow_re_of_pos ht_pos, hre]
    calc |bernoulli2Periodic t| * (Real.log t * t ^ (-(w.re + 2)))
        ≤ (1 / 12) * ((r⁻¹ * t ^ r) * t ^ (-(1 + 2 * r))) := by
          refine mul_le_mul (abs_bernoulli2Periodic_le t)
            (mul_le_mul hlog_le hpow_le (by positivity) (by positivity))
            (mul_nonneg hlog_nonneg (by positivity)) (by norm_num)
      _ = (12 * r)⁻¹ * (t ^ r * t ^ (-(1 + 2 * r))) := by
          rw [mul_inv]; ring
      _ = (12 * r)⁻¹ * t ^ (-(1 + r)) := by
          rw [← Real.rpow_add ht_pos, show r + -(1 + 2 * r) = -(1 + r) by ring]
  have hbound_int : Integrable bound (volume.restrict (Set.Ioi 1)) :=
    (integrableOn_Ioi_rpow_of_lt (by linarith : -(1 + r) < -1) zero_lt_one).const_mul _
  have h_diff : ∀ᵐ t ∂(volume.restrict (Set.Ioi 1)),
      ∀ w ∈ Metric.ball s₀ r, HasDerivAt (F · t) (F' w t) w := by
    refine ae_restrict_of_forall_mem measurableSet_Ioi fun t ht w _ ↦ ?_
    have ht_pos : 0 < t := zero_lt_one.trans ht
    have h1 : HasDerivAt (fun w : ℂ ↦ -w - 2) (-1) w :=
      (hasDerivAt_id w).neg.sub_const 2
    have h2 := h1.const_cpow (Or.inl (Complex.ofReal_ne_zero.mpr ht_pos.ne'))
    refine ((h2.const_mul (bernoulli2Periodic t : ℂ)).congr_deriv ?_)
    dsimp [F']
    rw [← Complex.ofReal_log ht_pos.le]
    ring
  have hderiv := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Metric.ball_mem_nhds s₀ hr) hF_meas hF_int hF'_meas h_bound hbound_int h_diff).2
  exact hderiv.differentiableAt.differentiableWithinAt

private lemma eulerMaclaurin_interval (s : ℂ) (k : ℕ) :
    ((k + 1 : ℕ) : ℂ) ^ (-s) - ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), (t : ℂ) ^ (-s) =
      (((k + 1 : ℕ) : ℂ) ^ (-s) - ((k + 2 : ℕ) : ℂ) ^ (-s)) / 2 -
        (s / 12) * (((k + 2 : ℕ) : ℂ) ^ (-s - 1) - ((k + 1 : ℕ) : ℂ) ^ (-s - 1)) -
        s * (s + 1) * ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ),
          (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2) := by
  let n : ℤ := k + 1
  let a : ℝ := (n : ℝ)
  let b : ℝ := a + 1
  have hab : a ≤ b := by dsimp [a, b]; linarith
  have ha_pos : 0 < a := by dsimp [a, n]; positivity
  let p : ℝ → ℝ := fun t ↦ (t - n) ^ 2 / 2 - (t - n) / 2 + 1 / 12
  let L : ℝ → ℂ := fun t ↦
    ((t - a - 1 / 2 : ℝ) : ℂ) * (t : ℂ) ^ (-s) + s * (p t : ℂ) * (t : ℂ) ^ (-s - 1)
  let L' : ℝ → ℂ := fun t ↦
    (t : ℂ) ^ (-s) - s * (s + 1) * ((p t : ℂ) * (t : ℂ) ^ (-s - 2))
  have hder : ∀ t ∈ Set.uIcc a b, HasDerivAt L (L' t) t := by
    intro t ht
    rw [Set.uIcc_of_le hab] at ht
    have ht_pos : 0 < t := lt_of_lt_of_le ha_pos ht.1
    have hpow1 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s)) (-s * (t : ℂ) ^ (-s - 1)) t := by
      by_cases hs0 : -s = 0
      · simp only [hs0, Complex.cpow_zero, zero_mul]
        exact hasDerivAt_const t (1 : ℂ)
      · exact hasDerivAt_ofReal_cpow_const ht_pos.ne' hs0
    have hpow2 : HasDerivAt (fun x : ℝ ↦ (x : ℂ) ^ (-s - 1))
        ((-s - 1) * (t : ℂ) ^ (-s - 2)) t := by
      by_cases hs1 : -s - 1 = 0
      · rw [hs1, zero_mul]
        simpa [hs1] using hasDerivAt_const t (1 : ℂ)
      · rw [show (-s - 2 : ℂ) = (-s - 1) - 1 by ring]
        exact hasDerivAt_ofReal_cpow_const ht_pos.ne' hs1
    have hlin : HasDerivAt (fun x : ℝ ↦ ((x - a - 1 / 2 : ℝ) : ℂ)) (1 : ℂ) t := by
      simpa using (((hasDerivAt_id t).sub_const a).sub_const (1 / 2)).ofReal_comp
    have hp_der : HasDerivAt (fun x : ℝ ↦ (p x : ℂ)) ((t - a - 1 / 2 : ℝ) : ℂ) t := by
      have ht1 : HasDerivAt (fun x : ℝ ↦ (x - (n : ℝ)) ^ 2) (2 * (t - (n : ℝ))) t := by
        refine (((hasDerivAt_id t).sub_const (n : ℝ)).pow 2).congr_deriv ?_
        simp
      have ht2 := (hasDerivAt_id t).sub_const (n : ℝ)
      have hpr : HasDerivAt p (t - a - 1 / 2) t :=
        (((ht1.div_const 2).sub (ht2.div_const 2)).add_const (1 / 12)).congr_deriv
          (by dsimp [a]; ring)
      exact hpr.ofReal_comp
    have hL1 := hlin.mul hpow1
    have hL2 := (hp_der.const_mul s).mul hpow2
    refine (hL1.add hL2).congr_deriv ?_
    dsimp [L']
    simp only [Complex.ofReal_sub]
    ring
  have hint : IntervalIntegrable L' volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ContinuousOn.integrableOn_Icc ?_
    have hc1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Icc a b) :=
      ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
        Or.inl (by simpa using lt_of_lt_of_le ha_pos ht.1)
    have hcp : ContinuousOn (fun t : ℝ ↦ (p t : ℂ)) (Set.Icc a b) := by fun_prop
    have hc2 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s - 2)) (Set.Icc a b) :=
      ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
        Or.inl (by simpa using lt_of_lt_of_le ha_pos ht.1)
    exact hc1.sub (continuousOn_const.mul (hcp.mul hc2))
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt hder hint
  have hint1 : IntervalIntegrable (fun t : ℝ ↦ (t : ℂ) ^ (-s)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    exact (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
      Or.inl (by simpa using lt_of_lt_of_le ha_pos ht.1)).integrableOn_Icc
  have hint2 : IntervalIntegrable (fun t : ℝ ↦ (p t : ℂ) * (t : ℂ) ^ (-s - 2)) volume a b := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hab]
    refine ContinuousOn.integrableOn_Icc ?_
    exact Continuous.continuousOn (by fun_prop) |>.mul
      (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
        Or.inl (by simpa using lt_of_lt_of_le ha_pos ht.1))
  have hcongr : ∫ t in a..b, (p t : ℂ) * (t : ℂ) ^ (-s - 2) =
      ∫ t in a..b, (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2) := by
    refine intervalIntegral.integral_congr fun t ht ↦ ?_
    rw [Set.uIcc_of_le hab] at ht
    have ht_eq := bernoulli2Periodic_eqOn_Icc n ⟨ht.1, ht.2⟩
    dsimp [p] at *
    rw [ht_eq]
  have hsplit : ∫ t in a..b, L' t =
      (∫ t in a..b, (t : ℂ) ^ (-s)) -
        s * (s + 1) * ∫ t in a..b, (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2) := by
    rw [← hcongr,
      show L' = fun t : ℝ ↦ (t : ℂ) ^ (-s) - s * (s + 1) * ((p t : ℂ) * (t : ℂ) ^ (-s - 2))
        from rfl,
      intervalIntegral.integral_sub hint1 (hint2.const_mul _), intervalIntegral.integral_const_mul]
  have hpa : p a = 1 / 12 := by dsimp [p, a]; ring
  have hpb : p b = 1 / 12 := by dsimp [p, b, a]; ring
  have hLb : L b = (b : ℂ) ^ (-s) / 2 + (s / 12) * (b : ℂ) ^ (-s - 1) := by
    dsimp [L]
    rw [hpb, show b - a - 1 / 2 = 1 / 2 by dsimp [b]; ring]
    push_cast; ring
  have hLa : L a = -(a : ℂ) ^ (-s) / 2 + (s / 12) * (a : ℂ) ^ (-s - 1) := by
    dsimp [L]
    rw [hpa, show a - a - 1 / 2 = -(1 / 2) by ring]
    push_cast; ring
  have ha_cast : (a : ℂ) = ((k + 1 : ℕ) : ℂ) := by dsimp [a, n]; push_cast; rfl
  have hb_cast : (b : ℂ) = ((k + 2 : ℕ) : ℂ) := by dsimp [b, a, n]; push_cast; ring
  have ha_real : a = ((k + 1 : ℕ) : ℝ) := by dsimp [a, n]; push_cast; rfl
  have hb_real : b = ((k + 2 : ℕ) : ℝ) := by dsimp [b, a, n]; push_cast; ring
  rw [hftc, hLb, hLa] at hsplit
  rw [← ha_real, ← hb_real, ← ha_cast, ← hb_cast]
  linear_combination hsplit

private lemma riemannZeta_eq_eulerMaclaurin_of_one_lt_re {s : ℂ} (hs : 1 < s.re) :
    riemannZeta s = (s - 1)⁻¹ + 1 / 2 + s / 12 - s * (s + 1) * eulerMaclaurinIntegral s := by
  have hz := zeta_eq_tsum_one_div_nat_add_one_cpow hs
  have hsum_eq : ∑' k : ℕ, ((k + 1 : ℕ) : ℂ) ^ (-s) = riemannZeta s := by
    rw [hz]
    refine tsum_congr fun k ↦ ?_
    rw [one_div, ← Complex.cpow_neg]
    push_cast; rfl
  have hsum : Summable (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ (-s)) := by
    refine .of_norm ?_
    have hr := (summable_nat_add_iff 1).mpr (Real.summable_nat_rpow_inv.mpr hs)
    refine hr.congr fun k ↦ ?_
    conv_rhs =>
      rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
        Complex.neg_re, Real.rpow_neg (by positivity)]
  have hpart : ∀ N : ℕ,
      (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) -
        ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (t : ℂ) ^ (-s) =
      (1 - ((N + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
        (s / 12) * (((N + 1 : ℕ) : ℂ) ^ (-s - 1) - 1) -
        s * (s + 1) * ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2) := by
    intro N
    have hsum_iv : ∀ (f : ℝ → ℂ) (_ : ContinuousOn f (Set.Ici 1)) (M : ℕ),
        ∑ k ∈ Finset.range M, ∫ t in ((k + 1 : ℕ) : ℝ)..((k + 2 : ℕ) : ℝ), f t =
          ∫ t in (1 : ℝ)..((M + 1 : ℕ) : ℝ), f t := by
      intro f hf M
      induction M with
      | zero => simp
      | succ M ih =>
        rw [Finset.sum_range_succ, ih]
        refine intervalIntegral.integral_add_adjacent_intervals ?_ ?_
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_cast; omega)]
          exact (hf.mono fun t (ht : t ∈ Set.Icc _ _) ↦ ht.1).integrableOn_Icc
        · rw [intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_cast; omega)]
          exact (hf.mono fun t (ht : t ∈ Set.Icc _ _) ↦
            le_trans (by exact_mod_cast Nat.le_add_left 1 M) ht.1).integrableOn_Icc
    have hc1 : ContinuousOn (fun t : ℝ ↦ (t : ℂ) ^ (-s)) (Set.Ici 1) :=
      ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
        Or.inl (by simpa using (by norm_num : (0 : ℝ) < 1).trans_le ht)
    have hc2 : ContinuousOn
        (fun t : ℝ ↦ (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2)) (Set.Ici 1) :=
      (Complex.continuous_ofReal.comp continuous_bernoulli2Periodic).continuousOn.mul
        (ContinuousOn.cpow_const Complex.continuous_ofReal.continuousOn fun t ht ↦
          Or.inl (by simpa using (by norm_num : (0 : ℝ) < 1).trans_le ht))
    have htele1 : (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) -
        (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-s)) =
        1 - ((N + 1 : ℕ) : ℂ) ^ (-s) := by
      have h := Finset.sum_range_sub' (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ (-s)) N
      simpa [← Finset.sum_sub_distrib, add_assoc, one_add_one_eq_two] using h
    have htele2 : (∑ k ∈ Finset.range N, ((k + 2 : ℕ) : ℂ) ^ (-s - 1)) -
        (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s - 1)) =
        ((N + 1 : ℕ) : ℂ) ^ (-s - 1) - 1 := by
      have h := Finset.sum_range_sub (fun k : ℕ ↦ ((k + 1 : ℕ) : ℂ) ^ (-s - 1)) N
      simpa [← Finset.sum_sub_distrib, add_assoc, one_add_one_eq_two] using h
    have hsum_all := Finset.sum_congr rfl fun k (_ : k ∈ Finset.range N) ↦
      eulerMaclaurin_interval s k
    simp only [Finset.sum_sub_distrib, ← Finset.mul_sum, ← Finset.sum_div] at hsum_all
    rw [hsum_iv _ hc1 N, hsum_iv _ hc2 N, htele1, htele2] at hsum_all
    exact hsum_all
  have htend_cast : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (tendsto_add_atTop_nat 1)
  have htend_int1 :
      Tendsto (fun N : ℕ ↦ ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (t : ℂ) ^ (-s))
        atTop (𝓝 ((s - 1)⁻¹)) := by
    have hIoi : ∫ t in Set.Ioi (1 : ℝ), (t : ℂ) ^ (-s) = (s - 1)⁻¹ := by
      rw [integral_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) zero_lt_one]
      have hs1 : s - 1 ≠ 0 := fun h ↦ by simp [sub_eq_zero.mp h] at hs
      simp only [Complex.ofReal_one, Complex.one_cpow]
      rw [show -s + 1 = -(s - 1) by ring]
      field_simp [hs1]
    rw [← hIoi]
    exact intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_Ioi_cpow_of_lt (by simp; linarith : (-s).re < -1) zero_lt_one) htend_cast
  have htend_int2 :
      Tendsto (fun N : ℕ ↦ ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
        (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2))
        atTop (𝓝 (eulerMaclaurinIntegral s)) :=
    intervalIntegral_tendsto_integral_Ioi 1
      (integrableOn_eulerMaclaurinIntegrand (by linarith)) htend_cast
  have htend_pow1 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ (-s)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re)).comp htend_cast).congr fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity),
      Complex.neg_re]
  have htend_pow2 : Tendsto (fun N : ℕ ↦ ((N + 1 : ℕ) : ℂ) ^ (-s - 1)) atTop (𝓝 0) := by
    rw [tendsto_zero_iff_norm_tendsto_zero]
    refine ((tendsto_rpow_neg_atTop (by linarith : 0 < s.re + 1)).comp htend_cast).congr
      fun N ↦ ?_
    dsimp only [Function.comp_apply]
    rw [← Complex.ofReal_natCast, Complex.norm_cpow_eq_rpow_re_of_pos (by positivity)]
    congr 1; simp; ring
  have hLHS : Tendsto (fun N : ℕ ↦
      (∑ k ∈ Finset.range N, ((k + 1 : ℕ) : ℂ) ^ (-s)) -
        ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ), (t : ℂ) ^ (-s))
      atTop (𝓝 (riemannZeta s - (s - 1)⁻¹)) :=
    (hsum_eq ▸ hsum.hasSum.tendsto_sum_nat).sub htend_int1
  have hRHS : Tendsto (fun N : ℕ ↦
      (1 - ((N + 1 : ℕ) : ℂ) ^ (-s)) / 2 -
        (s / 12) * (((N + 1 : ℕ) : ℂ) ^ (-s - 1) - 1) -
        s * (s + 1) * ∫ t in (1 : ℝ)..((N + 1 : ℕ) : ℝ),
          (bernoulli2Periodic t : ℂ) * (t : ℂ) ^ (-s - 2))
      atTop (𝓝 (1 / 2 + s / 12 - s * (s + 1) * eulerMaclaurinIntegral s)) := by
    have h1 := ((tendsto_const_nhds (x := (1 : ℂ))).sub htend_pow1).div_const 2
    have h2 := (tendsto_const_nhds (x := s / 12)).mul
      (htend_pow2.sub (tendsto_const_nhds (x := (1 : ℂ))))
    have h3 := (tendsto_const_nhds (x := s * (s + 1))).mul htend_int2
    convert (h1.sub h2).sub h3 using 2
    ring
  have heq := tendsto_nhds_unique (hLHS.congr (fun N ↦ hpart N)) hRHS
  linear_combination heq

/-- Two-step Euler-Maclaurin representation of `riemannZeta₀` on `{s : ℂ | -1 < s.re}`. -/
theorem riemannZeta₀_eq_eulerMaclaurin {s : ℂ} (hs : -1 < s.re) :
    riemannZeta₀ s = 1 / 2 + s / 12 - s * (s + 1) * eulerMaclaurinIntegral s := by
  let U : Set ℂ := {w : ℂ | -1 < w.re}
  have hU_open : IsOpen U := isOpen_lt continuous_const Complex.continuous_re
  have hf_diff : DifferentiableOn ℂ riemannZeta₀ U := differentiable_riemannZeta₀.differentiableOn
  have hg_diff : DifferentiableOn ℂ
      (fun w : ℂ ↦ 1 / 2 + w / 12 - w * (w + 1) * eulerMaclaurinIntegral w) U := by
    refine ((differentiableOn_const _).add (differentiableOn_id.div_const _)).sub ?_
    exact (differentiableOn_id.mul (differentiableOn_id.add_const _)).mul
      differentiableOn_eulerMaclaurinIntegral
  have heq_on : Set.EqOn riemannZeta₀
      (fun w : ℂ ↦ 1 / 2 + w / 12 - w * (w + 1) * eulerMaclaurinIntegral w) U := by
    refine (hf_diff.analyticOnNhd hU_open).eqOn_of_preconnected_of_eventuallyEq
      (hg_diff.analyticOnNhd hU_open) (convex_halfSpace_re_gt (-1)).isPreconnected
      (by change (-1 : ℝ) < (2 : ℂ).re; norm_num) ?_
    refine eventuallyEq_of_mem
      ((isOpen_lt continuous_const Complex.continuous_re).mem_nhds
        (by simp : (1 : ℝ) < (2 : ℂ).re))
      fun w hw ↦ ?_
    have hw1 : w ≠ 1 := fun h ↦ by simp [h] at hw
    have h1 := riemannZeta_eq_inv_sub_add hw1
    have h2 := riemannZeta_eq_eulerMaclaurin_of_one_lt_re hw
    linear_combination h2 - h1
  exact heq_on hs

/-- Two-step Euler-Maclaurin representation of `riemannZeta₁` on `{s : ℂ | -1 < s.re}`. -/
theorem riemannZeta₁_eq_eulerMaclaurin {s : ℂ} (hs : -1 < s.re) :
    riemannZeta₁ s =
      1 + (s - 1) * (1 / 2 + s / 12 - s * (s + 1) * eulerMaclaurinIntegral s) := by
  rw [riemannZeta₁, riemannZeta₀_eq_eulerMaclaurin hs]

/-- Two-step Euler-Maclaurin continuation of `riemannZeta` on `{s : ℂ | -1 < s.re} \ {1}`. -/
theorem riemannZeta_eq_eulerMaclaurin {s : ℂ} (hs : -1 < s.re) (hs1 : s ≠ 1) :
    riemannZeta s =
      (s - 1)⁻¹ + 1 / 2 + s / 12 - s * (s + 1) * eulerMaclaurinIntegral s := by
  rw [riemannZeta_eq_inv_sub_add hs1, riemannZeta₀_eq_eulerMaclaurin hs]
  ring

/-- Explicit norm bound on `riemannZeta₀ s` for `-1 < s.re`. -/
theorem norm_riemannZeta₀_le_of_neg_one_lt_re {s : ℂ} (hs : -1 < s.re) :
    ‖riemannZeta₀ s‖ ≤ 1 / 2 + ‖s‖ / 12 + ‖s‖ * (‖s‖ + 1) / (12 * (s.re + 1)) := by
  rw [riemannZeta₀_eq_eulerMaclaurin hs]
  have h0 : 0 < s.re + 1 := by linarith
  have h12 : ‖(1 / 2 : ℂ)‖ = 1 / 2 := by norm_num
  have h12c : ‖(12 : ℂ)‖ = 12 := by norm_num
  calc ‖1 / 2 + s / 12 - s * (s + 1) * eulerMaclaurinIntegral s‖
      ≤ ‖(1 / 2 : ℂ)‖ + ‖s / 12‖ + ‖s * (s + 1) * eulerMaclaurinIntegral s‖ := by
        refine (norm_sub_le _ _).trans ?_
        gcongr
        exact norm_add_le _ _
    _ = 1 / 2 + ‖s‖ / 12 + ‖s‖ * ‖s + 1‖ * ‖eulerMaclaurinIntegral s‖ := by
        rw [h12, norm_div, norm_mul, norm_mul, h12c]
    _ ≤ 1 / 2 + ‖s‖ / 12 + ‖s‖ * (‖s‖ + 1) * (12 * (s.re + 1))⁻¹ := by
        gcongr
        · exact (norm_add_le s 1).trans (by norm_num)
        · exact norm_eulerMaclaurinIntegral_le hs
    _ = 1 / 2 + ‖s‖ / 12 + ‖s‖ * (‖s‖ + 1) / (12 * (s.re + 1)) := by ring

/-- Explicit norm bound on `riemannZeta₁ s` for `-1 < s.re`. -/
theorem norm_riemannZeta₁_le_of_neg_one_lt_re {s : ℂ} (hs : -1 < s.re) :
    ‖riemannZeta₁ s‖ ≤
      1 + (‖s‖ + 1) * (1 / 2 + ‖s‖ / 12 + ‖s‖ * (‖s‖ + 1) / (12 * (s.re + 1))) := by
  rw [riemannZeta₁]
  calc ‖1 + (s - 1) * riemannZeta₀ s‖
      ≤ ‖(1 : ℂ)‖ + ‖s - 1‖ * ‖riemannZeta₀ s‖ := by
        rw [← norm_mul]; exact norm_add_le _ _
    _ ≤ 1 + (‖s‖ + 1) * (1 / 2 + ‖s‖ / 12 + ‖s‖ * (‖s‖ + 1) / (12 * (s.re + 1))) := by
        gcongr
        · norm_num
        · exact (norm_sub_le s 1).trans (by norm_num)
        · exact norm_riemannZeta₀_le_of_neg_one_lt_re hs
