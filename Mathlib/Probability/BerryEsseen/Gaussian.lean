/-
Copyright (c) 2026 Jonathan Thomas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Thomas
-/
module

public import Mathlib.Probability.CDF
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Convex.Deriv
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.IntegralEqImproper

set_option doc.verso true
set_option doc.verso.module false
set_option doc.verso.suggestions false

/-!
# Facts about the standard Gaussian density and distribution function

Auxiliary facts about the standard Gaussian density `φ = gaussianPDFReal 0 1` and the standard
Gaussian cumulative distribution function `Φ = cdf (gaussianReal 0 1)`, needed for Stein's method
in the proof of the Berry–Esseen theorem.

## Main statements

* `hasDerivAt_cdf_gaussianReal_zero_one`: `Φ' = φ`.
* `cdf_gaussianReal_zero_one_neg`: `Φ (-x) = 1 - Φ x`.
* `mills_right`, `mills_left`: the Mills ratio bounds `1 - Φ w ≤ φ w / w` for `0 < w` and
  `Φ w ≤ φ w / (-w)` for `w < 0`.
* `cdf_mul_one_sub_cdf_le`: `Φ w * (1 - Φ w) ≤ exp (-w ^ 2 / 2) / 4`.
* `cdf_sub_one_add_one_div_le`: `Φ x - 1 + 1 / (1 + x ^ 2) ≤ 0.5434` for `0 ≤ x`.

## Notation

* `φ`: the standard Gaussian density `gaussianPDFReal 0 1`.
* `Φ`: the standard Gaussian cdf `cdf (gaussianReal 0 1)`.

Both notations are scoped in `ProbabilityTheory.BerryEsseen`.
-/

@[expose] public section

namespace ProbabilityTheory.BerryEsseen

open MeasureTheory ProbabilityTheory Set Real Filter Topology
open scoped NNReal

/-- The standard Gaussian density, `φ x = exp (-x ^ 2 / 2) / √(2π)`. -/
scoped notation "φ" => gaussianPDFReal 0 1

/-- The standard Gaussian cumulative distribution function. -/
scoped notation "Φ" => cdf (gaussianReal 0 1)

theorem gaussianPDFReal_zero_one_eq (x : ℝ) : φ x = (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := by
  simp [gaussianPDFReal]

theorem gaussianPDFReal_zero_one_nonneg (x : ℝ) : 0 ≤ φ x := gaussianPDFReal_nonneg 0 1 x
theorem gaussianPDFReal_zero_one_neg (x : ℝ) : φ (-x) = φ x := by simp [gaussianPDFReal_zero_one_eq]
theorem continuous_gaussianPDFReal_zero_one : Continuous φ := by
  have : φ = fun x ↦ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := funext gaussianPDFReal_zero_one_eq
  rw [this]; fun_prop
theorem integrable_gaussianPDFReal_zero_one : Integrable φ := integrable_gaussianPDFReal 0 1

theorem exp_mul_gaussianPDFReal_zero_one (x : ℝ) : √(2 * π) * rexp (x ^ 2 / 2) * φ x = 1 := by
  rw [gaussianPDFReal_zero_one_eq]
  have hp : 0 < √(2 * π) := Real.sqrt_pos.mpr (by positivity)
  rw [show √(2 * π) * rexp (x ^ 2 / 2) * ((√(2 * π))⁻¹ * rexp (-x ^ 2 / 2)) =
      (√(2 * π) * (√(2 * π))⁻¹) * (rexp (x ^ 2 / 2) * rexp (-x ^ 2 / 2)) by ring,
    mul_inv_cancel₀ hp.ne', ← Real.exp_add, show x ^ 2 / 2 + -x ^ 2 / 2 = 0 by ring,
    Real.exp_zero, mul_one]

theorem cdf_gaussianReal_zero_one_eq_integral (x : ℝ) : Φ x = ∫ t in Iic x, φ t := by
  rw [cdf_eq_real, measureReal_def, gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Iic (fun t _ ↦ gaussianPDFReal_nonneg 0 1 t))

theorem one_sub_cdf_gaussianReal_zero_one (x : ℝ) : 1 - Φ x = ∫ t in Ioi x, φ t := by
  rw [cdf_eq_real, ← probReal_compl_eq_one_sub measurableSet_Iic, compl_Iic, measureReal_def,
    gaussianReal_apply_eq_integral 0 one_ne_zero]
  exact ENNReal.toReal_ofReal
    (setIntegral_nonneg measurableSet_Ioi (fun t _ ↦ gaussianPDFReal_nonneg 0 1 t))

theorem cdf_gaussianReal_zero_one_nonneg (x : ℝ) : 0 ≤ Φ x := cdf_nonneg _ x
theorem cdf_gaussianReal_zero_one_le_one (x : ℝ) : Φ x ≤ 1 := cdf_le_one _ x
theorem cdf_gaussianReal_zero_one_mono {x y : ℝ} (h : x ≤ y) : Φ x ≤ Φ y :=
  monotone_cdf _ h

theorem cdf_gaussianReal_zero_one_eq_add (x : ℝ) : Φ x = Φ 0 + ∫ t in (0 : ℝ)..x, φ t := by
  rw [cdf_gaussianReal_zero_one_eq_integral, cdf_gaussianReal_zero_one_eq_integral,
    ← intervalIntegral.integral_Iic_sub_Iic integrable_gaussianPDFReal_zero_one.integrableOn
      integrable_gaussianPDFReal_zero_one.integrableOn]
  ring

theorem hasDerivAt_cdf_gaussianReal_zero_one (x : ℝ) : HasDerivAt Φ (φ x) x := by
  have h := (continuous_gaussianPDFReal_zero_one.integral_hasStrictDerivAt 0 x).hasDerivAt
  have := h.const_add (Φ 0)
  exact this.congr_of_eventuallyEq (Eventually.of_forall fun y ↦ cdf_gaussianReal_zero_one_eq_add y)

theorem continuous_cdf_gaussianReal_zero_one : Continuous Φ :=
  continuous_iff_continuousAt.mpr fun x ↦ (hasDerivAt_cdf_gaussianReal_zero_one x).continuousAt

theorem cdf_gaussianReal_zero_one_neg (x : ℝ) : Φ (-x) = 1 - Φ x := by
  rw [one_sub_cdf_gaussianReal_zero_one, cdf_gaussianReal_zero_one_eq_integral]
  have := integral_comp_neg_Iic (-x) φ
  simp only [gaussianPDFReal_zero_one_neg, neg_neg] at this
  exact this

theorem tendsto_gaussianPDFReal_zero_one_atTop : Tendsto φ atTop (𝓝 0) := by
  have h1 : Tendsto (fun x : ℝ ↦ x ^ 2 / 2) atTop atTop :=
    (tendsto_pow_atTop two_ne_zero).atTop_div_const (by norm_num)
  have h2 := (Real.tendsto_exp_neg_atTop_nhds_zero.comp h1).const_mul (√(2 * π))⁻¹
  rw [mul_zero] at h2
  refine h2.congr fun x ↦ ?_
  simp [gaussianPDFReal_zero_one_eq, neg_div]

theorem hasDerivAt_gaussianPDFReal_zero_one (x : ℝ) : HasDerivAt φ (-x * φ x) x := by
  have : φ = fun x ↦ (√(2 * π))⁻¹ * rexp (-x ^ 2 / 2) := funext gaussianPDFReal_zero_one_eq
  rw [this]
  have h1 : HasDerivAt (fun x : ℝ ↦ -x ^ 2 / 2) (-x) x := by
    have := ((hasDerivAt_pow 2 x).neg).div_const 2
    convert this using 1; push_cast; ring
  convert (h1.exp).const_mul (√(2 * π))⁻¹ using 1; ring

theorem hasDerivAt_neg_gaussianPDFReal_zero_one (x : ℝ) :
    HasDerivAt (fun t ↦ -φ t) (x * φ x) x := by
  convert (hasDerivAt_gaussianPDFReal_zero_one x).neg using 1
  ring

theorem integrableOn_mul_gaussianPDFReal_zero_one {w : ℝ} (hw : 0 ≤ w) :
    IntegrableOn (fun t ↦ t * φ t) (Ioi w) :=
  integrableOn_Ioi_deriv_of_nonneg (g := fun t ↦ -φ t) (l := 0)
    continuous_gaussianPDFReal_zero_one.neg.continuousWithinAt
    (fun x _ ↦ hasDerivAt_neg_gaussianPDFReal_zero_one x)
    (fun x hx ↦ mul_nonneg (hw.trans (le_of_lt hx)) (gaussianPDFReal_zero_one_nonneg x))
    (by simpa using tendsto_gaussianPDFReal_zero_one_atTop.neg)

/-- For `0 ≤ w`, `∫ t in Ioi w, t * φ t = φ w`. -/
theorem integral_Ioi_mul_gaussianPDFReal_zero_one {w : ℝ} (hw : 0 ≤ w) :
    ∫ t in Ioi w, t * φ t = φ w := by
  have := integral_Ioi_of_hasDerivAt_of_tendsto (f := fun t ↦ -φ t) (m := 0)
    continuous_gaussianPDFReal_zero_one.neg.continuousWithinAt
    (fun x _ ↦ hasDerivAt_neg_gaussianPDFReal_zero_one x)
    (integrableOn_mul_gaussianPDFReal_zero_one hw)
    (by simpa using tendsto_gaussianPDFReal_zero_one_atTop.neg)
  rw [this]; ring

theorem mills_right {w : ℝ} (hw : 0 < w) : 1 - Φ w ≤ φ w / w := by
  rw [one_sub_cdf_gaussianReal_zero_one]
  calc ∫ t in Ioi w, φ t ≤ ∫ t in Ioi w, t * φ t / w := by
        refine setIntegral_mono_on integrable_gaussianPDFReal_zero_one.integrableOn
          ((integrableOn_mul_gaussianPDFReal_zero_one hw.le).div_const w) measurableSet_Ioi
          fun t ht ↦ ?_
        have : w ≤ t := le_of_lt ht
        have h0 := gaussianPDFReal_zero_one_nonneg t
        rw [le_div_iff₀ hw]
        nlinarith
    _ = φ w / w := by rw [integral_div, integral_Ioi_mul_gaussianPDFReal_zero_one hw.le]

theorem mills_left {w : ℝ} (hw : w < 0) : Φ w ≤ φ w / (-w) := by
  have := mills_right (w := -w) (by linarith)
  rw [cdf_gaussianReal_zero_one_neg, gaussianPDFReal_zero_one_neg] at this
  linarith

theorem cdf_gaussianReal_zero_one_zero : Φ 0 = 1 / 2 := by
  have := cdf_gaussianReal_zero_one_neg 0
  rw [neg_zero] at this; linarith

theorem five_halves_lt_sqrt_two_pi : 5 / 2 < √(2 * π) := by
  rw [Real.lt_sqrt (by norm_num)]; nlinarith [Real.pi_gt_d2]

/-- The function `4 (2 Φ w - 1) - √(2π) w` is concave on `[0, ∞)`. -/
theorem concaveOn_four_mul_two_mul_cdf_sub :
    ConcaveOn ℝ (Ici 0) (fun w ↦ 4 * (2 * Φ w - 1) - √(2 * π) * w) := by
  have hd : ∀ x, HasDerivAt (fun w ↦ 4 * (2 * Φ w - 1) - √(2 * π) * w)
      (8 * φ x - √(2 * π)) x := fun x ↦ by
    have := ((((hasDerivAt_cdf_gaussianReal_zero_one x).const_mul 2).sub_const 1).const_mul
      4).sub ((hasDerivAt_id' x).const_mul (√(2 * π)))
    convert this using 1; ring
  refine AntitoneOn.concaveOn_of_deriv (convex_Ici 0)
    (continuous_iff_continuousAt.2 fun x ↦ (hd x).continuousAt).continuousOn
    (fun x _ ↦ (hd x).differentiableAt.differentiableWithinAt) ?_
  rw [interior_Ici]
  intro x hx y hy hxy
  rw [(hd x).deriv, (hd y).deriv]
  have : φ y ≤ φ x := by
    rw [gaussianPDFReal_zero_one_eq, gaussianPDFReal_zero_one_eq]
    have hx0 : 0 < x := hx
    exact mul_le_mul_of_nonneg_left (Real.exp_le_exp.2 (by nlinarith)) (by positivity)
  linarith

theorem four_mul_cdf_mul_one_sub_cdf_le_of_le {w : ℝ} (hw : 8 / 5 ≤ w) :
    4 * (Φ w * (1 - Φ w)) ≤ rexp (-w ^ 2 / 2) := by
  have hm := mills_right (by linarith : (0 : ℝ) < w)
  have hp := cdf_gaussianReal_zero_one_le_one w
  have hp0 := cdf_gaussianReal_zero_one_nonneg w
  rw [gaussianPDFReal_zero_one_eq] at hm
  have he := Real.exp_pos (-w ^ 2 / 2)
  have hs := five_halves_lt_sqrt_two_pi
  have hinv : (√(2 * π))⁻¹ ≤ 2 / 5 := by
    rw [inv_eq_one_div, div_le_iff₀ (by positivity)]; linarith
  have h1 : 1 - Φ w ≤ rexp (-w ^ 2 / 2) / 4 := by
    refine hm.trans ?_
    rw [div_le_div_iff₀ (by linarith) (by norm_num)]
    nlinarith [mul_le_mul_of_nonneg_right hinv he.le]
  nlinarith [mul_le_mul_of_nonneg_right hp (by linarith : (0 : ℝ) ≤ 1 - Φ w)]

theorem four_mul_cdf_mul_one_sub_cdf_le_of_nonneg {w : ℝ} (hw : 0 ≤ w) :
    4 * (Φ w * (1 - Φ w)) ≤ rexp (-w ^ 2 / 2) := by
  rcases le_total (8 / 5) w with hw' | hw'
  · exact four_mul_cdf_mul_one_sub_cdf_le_of_le hw'
  set h : ℝ → ℝ := fun w ↦ 4 * (2 * Φ w - 1) - √(2 * π) * w with hh
  set g : ℝ → ℝ := fun w ↦ (2 * Φ w - 1) ^ 2 + rexp (-w ^ 2 / 2) - 1 with hg
  have hiff : ∀ x, 4 * (Φ x * (1 - Φ x)) ≤ rexp (-x ^ 2 / 2) ↔ 0 ≤ g x := fun x ↦ by
    simp only [hg]; constructor <;> intro h <;> nlinarith
  rw [hiff]
  have hs0 : √(2 * π) ≠ 0 := by positivity
  have hgd : ∀ x, HasDerivAt g (φ x * h x) x := fun x ↦ by
    have h1 := (((hasDerivAt_cdf_gaussianReal_zero_one x).const_mul 2).sub_const 1).pow 2
    have h2 := ((hasDerivAt_pow 2 x).neg.div_const 2).exp
    convert (h1.add h2).sub_const 1 using 1
    simp only [hh, Pi.neg_apply]
    rw [gaussianPDFReal_zero_one_eq]
    field_simp
    ring
  have hgc : Continuous g := continuous_iff_continuousAt.2 fun x ↦ (hgd x).continuousAt
  have h0 : h 0 = 0 := by simp [hh, cdf_gaussianReal_zero_one_zero]
  have hcc : ∀ s t, 0 ≤ s → s ≤ t → 0 < t → s / t * h t ≤ h s := by
    intro s t hs hst ht
    have hb : 0 ≤ s / t := div_nonneg hs ht.le
    have ha : 0 ≤ 1 - s / t := by rw [sub_nonneg, div_le_one ht]; exact hst
    have := concaveOn_four_mul_two_mul_cdf_sub.2 (mem_Ici.2 le_rfl) (mem_Ici.2 ht.le) ha hb
      (by ring)
    have e : (1 - s / t) • (0 : ℝ) + (s / t) • t = s := by
      simp only [smul_eq_mul, mul_zero, zero_add]; field_simp
    rw [e, smul_eq_mul, smul_eq_mul] at this
    change (1 - s / t) * h 0 + s / t * h t ≤ h s at this
    rw [h0, mul_zero, zero_add] at this
    exact this
  have hφ := gaussianPDFReal_zero_one_nonneg
  rcases le_or_gt 0 (h w) with hpos | hneg
  · -- `h ≥ 0` on `[0, w]`, so `g` is monotone there
    have hmono : MonotoneOn g (Icc 0 w) := by
      refine monotoneOn_of_deriv_nonneg (convex_Icc 0 w) hgc.continuousOn
        (fun x _ ↦ (hgd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hgd x).deriv]
      have hw0 : 0 < w := hx.1.trans hx.2
      have := hcc x w hx.1.le hx.2.le hw0
      exact mul_nonneg (hφ x) (le_trans (mul_nonneg (div_nonneg hx.1.le hw0.le) hpos) this)
    have := hmono (left_mem_Icc.2 hw) (right_mem_Icc.2 hw) hw
    have hg0 : g 0 = 0 := by simp [hg, cdf_gaussianReal_zero_one_zero]
    linarith
  · -- `h < 0` on `[w, 8 / 5]`, so `g` is antitone there
    have hw0 : 0 < w := by
      rcases hw.eq_or_lt with h' | h'
      · rw [← h', h0] at hneg; exact absurd hneg (lt_irrefl 0)
      · exact h'
    have hanti : AntitoneOn g (Icc w (8 / 5)) := by
      refine antitoneOn_of_deriv_nonpos (convex_Icc w (8 / 5)) hgc.continuousOn
        (fun x _ ↦ (hgd x).differentiableAt.differentiableWithinAt) fun x hx ↦ ?_
      rw [interior_Icc] at hx
      rw [(hgd x).deriv]
      have hx0 : 0 < x := hw0.trans hx.1
      have := hcc w x hw hx.1.le hx0
      have hhx : h x ≤ 0 := by
        by_contra hc; push Not at hc
        have : 0 ≤ w / x * h x := mul_nonneg (div_nonneg hw hx0.le) hc.le
        linarith
      exact mul_nonpos_of_nonneg_of_nonpos (hφ x) hhx
    have := hanti (left_mem_Icc.2 hw') (right_mem_Icc.2 hw') hw'
    have h85 := (hiff (8 / 5)).1 (four_mul_cdf_mul_one_sub_cdf_le_of_le le_rfl)
    linarith

/-- The sharp bound `Φ w (1 - Φ w) ≤ exp (-w ^ 2 / 2) / 4`, equivalent to the sharp bound
`√(2π) / 4` on the Stein solution. -/
theorem cdf_mul_one_sub_cdf_le (w : ℝ) : Φ w * (1 - Φ w) ≤ rexp (-w ^ 2 / 2) / 4 := by
  rcases le_total 0 w with hw | hw
  · have := four_mul_cdf_mul_one_sub_cdf_le_of_nonneg hw; linarith
  · have := four_mul_cdf_mul_one_sub_cdf_le_of_nonneg (neg_nonneg.2 hw)
    rw [cdf_gaussianReal_zero_one_neg, neg_sq] at this
    linarith

theorem cdf_gaussianReal_zero_one_le_half_add {x : ℝ} (hx : 0 ≤ x) :
    Φ x ≤ 1 / 2 + x / √(2 * π) := by
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const (a := 0) (b := x)
    (C := (√(2 * π))⁻¹) (f := φ) fun t _ ↦ by
      rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_zero_one_nonneg t),
        gaussianPDFReal_zero_one_eq]
      exact mul_le_of_le_one_right (by positivity) (Real.exp_le_one_iff.2 (by nlinarith))
  rw [Real.norm_eq_abs, sub_zero, abs_of_nonneg hx] at hb
  have e : x / √(2 * π) = (√(2 * π))⁻¹ * x := by ring
  rw [cdf_gaussianReal_zero_one_eq_add x, cdf_gaussianReal_zero_one_zero, e]
  linarith [le_abs_self (∫ t in (0 : ℝ)..x, φ t)]

/-- Combined with Cantelli's inequality, this bounds the Kolmogorov distance between any centred
law with variance at most `1` and the standard Gaussian by `0.5434`. -/
theorem cdf_sub_one_add_one_div_le {x : ℝ} (hx : 0 ≤ x) :
    Φ x - 1 + 1 / (1 + x ^ 2) ≤ 5434 / 10000 := by
  rcases le_total x 1 with hx1 | hx1
  · have hΦ := cdf_gaussianReal_zero_one_le_half_add hx
    have hs : 2.5066 < √(2 * π) := by
      rw [Real.lt_sqrt (by norm_num)]; nlinarith [Real.pi_gt_d6]
    have h1 : x / √(2 * π) ≤ 39895 / 100000 * x := by
      rw [div_le_iff₀ (by positivity)]; nlinarith
    have hp : 1 ≤ (10434 / 10000 - 39895 / 100000 * x) * (1 + x ^ 2) := by
      nlinarith [sq_nonneg (x - 1 / 5), mul_nonneg hx (sq_nonneg (x - 1 / 5)),
        mul_nonneg (sub_nonneg.2 hx1) (sq_nonneg (x - 1 / 5)), mul_nonneg hx (sub_nonneg.2 hx1)]
    have : 1 / (1 + x ^ 2) ≤ 10434 / 10000 - 39895 / 100000 * x := by
      rw [div_le_iff₀ (by positivity)]; linarith
    linarith
  · have := cdf_gaussianReal_zero_one_le_one x
    have : 1 / (1 + x ^ 2) ≤ 1 / 2 := by
      rw [div_le_div_iff₀ (by positivity) (by norm_num)]; nlinarith
    linarith

end ProbabilityTheory.BerryEsseen
