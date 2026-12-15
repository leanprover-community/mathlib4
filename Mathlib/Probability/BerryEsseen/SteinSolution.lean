/-
Copyright (c) 2026 Jonathan Thomas. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jonathan Thomas
-/
module

public import Mathlib.Probability.BerryEsseen.Gaussian

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.DivergenceTheorem

set_option doc.verso true
set_option doc.verso.module false
set_option doc.verso.suggestions false

/-!
# The solution of the Stein equation for a half-line indicator

For `z : ℝ`, the function `steinSol z` solves the Stein equation
`f' w - w * f w = 1{w ≤ z} - Φ z` (away from `w = z`). Explicitly,
`steinSol z w = √(2π) * exp (w ^ 2 / 2) * Φ (min w z) * (1 - Φ (max w z))`,
and `steinSolDeriv z w = w * steinSol z w + 1{w ≤ z} - Φ z` is its derivative off `{z}`.

## Main statements

* `abs_mul_steinSol_le`: `|w * steinSol z w| ≤ 1`.
* `steinSol_nonneg`, `steinSol_le`: `0 ≤ steinSol z w ≤ 26 / 25`.
* `steinSol_le_sqrt_two_pi_div_four`: the sharp bound `steinSol z w ≤ √(2π) / 4`.
* `abs_steinSolDeriv_le`: `|steinSolDeriv z w| ≤ 1`.
* `steinSol_sub`: the fundamental theorem of calculus for `steinSol z`.
* `abs_mul_steinSol_sub_mul_steinSol_le`:
  `|(w + u) f (w + u) - (w + v) f (w + v)| ≤ (2|w| + 26/25) (|u| + |v|)`.

## References

* [L. H. Y. Chen, L. Goldstein, Q.-M. Shao, *Normal Approximation by Stein's Method*][chen2011],
  Chapter 2.
-/

@[expose] public section

namespace ProbabilityTheory.BerryEsseen

open MeasureTheory ProbabilityTheory Set Real Filter Topology

/-- The bounded solution of the Stein equation `f' w - w * f w = 1{w ≤ z} - Φ z`:
`steinSol z w = √(2π) * exp (w ^ 2 / 2) * Φ (min w z) * (1 - Φ (max w z))`. -/
noncomputable def steinSol (z w : ℝ) : ℝ :=
  √(2 * π) * rexp (w ^ 2 / 2) * Φ (min w z) * (1 - Φ (max w z))
/-- The derivative of `steinSol z` away from `z`, given by the Stein equation:
`steinSolDeriv z w = w * steinSol z w + 1{w ≤ z} - Φ z`. -/
noncomputable def steinSolDeriv (z w : ℝ) : ℝ := w * steinSol z w + (if w ≤ z then 1 else 0) - Φ z

variable (z : ℝ)

theorem steinSol_factor_pos (w : ℝ) : 0 < √(2 * π) * rexp (w ^ 2 / 2) :=
  mul_pos (Real.sqrt_pos.mpr (by positivity)) (Real.exp_pos _)

theorem steinSol_nonneg (w : ℝ) : 0 ≤ steinSol z w := by
  have := steinSol_factor_pos w
  have h1 := cdf_gaussianReal_zero_one_nonneg (min w z)
  have h2 := cdf_gaussianReal_zero_one_le_one (max w z)
  have : 0 ≤ 1 - Φ (max w z) := by linarith
  unfold steinSol
  positivity

theorem steinSol_le_factor_mul (w : ℝ) :
    steinSol z w ≤ √(2 * π) * rexp (w ^ 2 / 2) * (Φ w * (1 - Φ w)) := by
  have hK := steinSol_factor_pos w
  have h1 : Φ (min w z) ≤ Φ w := cdf_gaussianReal_zero_one_mono (min_le_left _ _)
  have h2 : 1 - Φ (max w z) ≤ 1 - Φ w := by
    have := cdf_gaussianReal_zero_one_mono (le_max_left w z); linarith
  have h3 := cdf_gaussianReal_zero_one_nonneg (min w z)
  have h4 : 0 ≤ 1 - Φ (max w z) := by
    have := cdf_gaussianReal_zero_one_le_one (max w z); linarith
  have : Φ (min w z) * (1 - Φ (max w z)) ≤ Φ w * (1 - Φ w) :=
    mul_le_mul h1 h2 h4 (cdf_gaussianReal_zero_one_nonneg w)
  unfold steinSol; rw [mul_assoc (√(2 * π) * rexp (w ^ 2 / 2))]
  exact mul_le_mul_of_nonneg_left this hK.le

theorem mul_steinSol_le_right {w : ℝ} (hw : 0 < w) : w * steinSol z w ≤ 1 := by
  have hK := steinSol_factor_pos w
  have hm := mills_right hw
  rw [le_div_iff₀ hw] at hm
  have h1 := steinSol_le_factor_mul z w
  have hp := cdf_gaussianReal_zero_one_le_one w; have hp0 := cdf_gaussianReal_zero_one_nonneg w
  have : w * (Φ w * (1 - Φ w)) ≤ φ w := by
    have : Φ w * (1 - Φ w) ≤ 1 - Φ w := by nlinarith
    nlinarith
  calc w * steinSol z w ≤ w * (√(2 * π) * rexp (w ^ 2 / 2) * (Φ w * (1 - Φ w))) :=
        mul_le_mul_of_nonneg_left h1 hw.le
    _ = √(2 * π) * rexp (w ^ 2 / 2) * (w * (Φ w * (1 - Φ w))) := by ring
    _ ≤ √(2 * π) * rexp (w ^ 2 / 2) * φ w := mul_le_mul_of_nonneg_left this hK.le
    _ = 1 := exp_mul_gaussianPDFReal_zero_one w

theorem mul_steinSol_le_left {w : ℝ} (hw : w < 0) : -w * steinSol z w ≤ 1 := by
  have hK := steinSol_factor_pos w
  have hm := mills_left hw
  rw [le_div_iff₀ (by linarith)] at hm
  have h1 := steinSol_le_factor_mul z w
  have hp := cdf_gaussianReal_zero_one_le_one w; have hp0 := cdf_gaussianReal_zero_one_nonneg w
  have : -w * (Φ w * (1 - Φ w)) ≤ φ w := by
    have : Φ w * (1 - Φ w) ≤ Φ w := by nlinarith
    nlinarith
  calc -w * steinSol z w ≤ -w * (√(2 * π) * rexp (w ^ 2 / 2) * (Φ w * (1 - Φ w))) :=
        mul_le_mul_of_nonneg_left h1 (by linarith)
    _ = √(2 * π) * rexp (w ^ 2 / 2) * (-w * (Φ w * (1 - Φ w))) := by ring
    _ ≤ √(2 * π) * rexp (w ^ 2 / 2) * φ w := mul_le_mul_of_nonneg_left this hK.le
    _ = 1 := exp_mul_gaussianPDFReal_zero_one w

theorem abs_mul_steinSol_le (w : ℝ) : |w * steinSol z w| ≤ 1 := by
  have h0 := steinSol_nonneg z w
  rcases lt_trichotomy w 0 with h | h | h
  · have := mul_steinSol_le_left z h
    rw [abs_le]; constructor <;> nlinarith
  · simp [h]
  · have := mul_steinSol_le_right z h
    rw [abs_le]; constructor <;> nlinarith

theorem steinSol_le (w : ℝ) : steinSol z w ≤ 26 / 25 := by
  have h0 := steinSol_nonneg z w
  by_cases hw1 : 1 ≤ w
  · have := mul_steinSol_le_right z (by linarith : (0:ℝ) < w); nlinarith
  by_cases hw2 : w ≤ -1
  · have := mul_steinSol_le_left z (by linarith : w < 0); nlinarith
  push Not at hw1 hw2
  have hK := steinSol_le_factor_mul z w
  have hq : Φ w * (1 - Φ w) ≤ 1 / 4 := by nlinarith [sq_nonneg (Φ w - 1 / 2)]
  have he : rexp (w ^ 2 / 2) ≤ rexp (1 / 2) := Real.exp_le_exp.mpr (by nlinarith)
  have he2 : rexp (1 / 2) < 1.6488 := by
    have h1 : rexp (1 / 2) ^ 2 = rexp 1 := by rw [← Real.exp_natCast_mul]; norm_num
    have h2 := Real.exp_one_lt_d9
    nlinarith [Real.exp_pos (1 / 2)]
  have hs : √(2 * π) < 2.5067 := by
    have h1 : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    have h2 := Real.pi_lt_d4
    nlinarith [Real.sqrt_nonneg (2 * π)]
  have hq0 : 0 ≤ Φ w * (1 - Φ w) :=
    mul_nonneg (cdf_gaussianReal_zero_one_nonneg w)
      (by linarith [cdf_gaussianReal_zero_one_le_one w])
  calc steinSol z w ≤ √(2 * π) * rexp (w ^ 2 / 2) * (Φ w * (1 - Φ w)) := hK
    _ ≤ 2.5067 * 1.6488 * (1 / 4) := by
        apply mul_le_mul _ hq hq0 (by norm_num)
        exact mul_le_mul hs.le (he.trans he2.le) (Real.exp_pos _).le (by norm_num)
    _ ≤ 26 / 25 := by norm_num

/-- The sharp bound `steinSol z w ≤ √(2π) / 4` (see Chen–Goldstein–Shao, Ch. 2). -/
theorem steinSol_le_sqrt_two_pi_div_four (w : ℝ) : steinSol z w ≤ √(2 * π) / 4 := by
  have hf := steinSol_factor_pos w
  have he : rexp (w ^ 2 / 2) * rexp (-w ^ 2 / 2) = 1 := by
    rw [← Real.exp_add, show w ^ 2 / 2 + -w ^ 2 / 2 = 0 by ring, Real.exp_zero]
  calc steinSol z w ≤ √(2 * π) * rexp (w ^ 2 / 2) * (Φ w * (1 - Φ w)) := steinSol_le_factor_mul z w
    _ ≤ √(2 * π) * rexp (w ^ 2 / 2) * (rexp (-w ^ 2 / 2) / 4) :=
        mul_le_mul_of_nonneg_left (cdf_mul_one_sub_cdf_le w) hf.le
    _ = √(2 * π) * (rexp (w ^ 2 / 2) * rexp (-w ^ 2 / 2)) / 4 := by ring
    _ = √(2 * π) / 4 := by rw [he, mul_one]

theorem steinSol_le_627 (w : ℝ) : steinSol z w ≤ 627 / 1000 := by
  have hs : √(2 * π) < 2.5067 := by
    have h1 : √(2 * π) ^ 2 = 2 * π := Real.sq_sqrt (by positivity)
    have h2 := Real.pi_lt_d4
    nlinarith [Real.sqrt_nonneg (2 * π)]
  linarith [steinSol_le_sqrt_two_pi_div_four z w]

/-- `|f'| ≤ 1` for the Stein solution `f = steinSol z` (away from `z`; at `z` this is the
right-hand side of the Stein equation). The proof uses the Mills ratio bounds. -/
theorem abs_steinSolDeriv_le (w : ℝ) : |steinSolDeriv z w| ≤ 1 := by
  have hK := steinSol_factor_pos w
  have hE := exp_mul_gaussianPDFReal_zero_one w
  have ha0 := cdf_gaussianReal_zero_one_nonneg w; have ha1 := cdf_gaussianReal_zero_one_le_one w
  have hb0 := cdf_gaussianReal_zero_one_nonneg z; have hb1 := cdf_gaussianReal_zero_one_le_one z
  -- the Mills ratio bounds, multiplied by `√(2π) * exp (w ^ 2 / 2) = 1 / φ w`
  have hR : 0 < w → w * (√(2 * π) * rexp (w ^ 2 / 2)) * (1 - Φ w) ≤ 1 := fun hw ↦ by
    have hm := mills_right hw
    rw [le_div_iff₀ hw] at hm
    calc w * (√(2 * π) * rexp (w ^ 2 / 2)) * (1 - Φ w)
        = √(2 * π) * rexp (w ^ 2 / 2) * ((1 - Φ w) * w) := by ring
      _ ≤ √(2 * π) * rexp (w ^ 2 / 2) * φ w := mul_le_mul_of_nonneg_left hm hK.le
      _ = 1 := hE
  have hL : w < 0 → -w * (√(2 * π) * rexp (w ^ 2 / 2)) * Φ w ≤ 1 := fun hw ↦ by
    have hm := mills_left hw
    rw [le_div_iff₀ (by linarith)] at hm
    calc -w * (√(2 * π) * rexp (w ^ 2 / 2)) * Φ w
        = √(2 * π) * rexp (w ^ 2 / 2) * (Φ w * -w) := by ring
      _ ≤ √(2 * π) * rexp (w ^ 2 / 2) * φ w := mul_le_mul_of_nonneg_left hm hK.le
      _ = 1 := hE
  unfold steinSolDeriv steinSol
  set K := √(2 * π) * rexp (w ^ 2 / 2) with hKdef
  rw [abs_le]
  rcases le_or_gt w z with hwz | hzw
  · rw [ite_eq_left hwz, min_eq_left hwz, max_eq_right hwz]
    have hab : Φ w ≤ Φ z := cdf_gaussianReal_zero_one_mono hwz
    rcases lt_or_ge 0 w with hw | hw
    · have h2 : w * (K * Φ w * (1 - Φ z)) ≤ Φ w * (w * K * (1 - Φ w)) := by
        nlinarith [mul_nonneg (mul_nonneg (mul_nonneg hw.le hK.le) ha0) (sub_nonneg.2 hab)]
      have h3 : Φ w * (w * K * (1 - Φ w)) ≤ Φ w := mul_le_of_le_one_right ha0 (hR hw)
      have h4 : 0 ≤ w * (K * Φ w * (1 - Φ z)) :=
        mul_nonneg hw.le (mul_nonneg (mul_nonneg hK.le ha0) (by linarith))
      constructor <;> linarith
    · have h4 : w * (K * Φ w * (1 - Φ z)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hw (mul_nonneg (mul_nonneg hK.le ha0) (by linarith))
      have h5 : -(w * (K * Φ w * (1 - Φ z))) ≤ 1 - Φ z := by
        rcases hw.lt_or_eq with hw' | hw'
        · nlinarith [mul_le_of_le_one_left (sub_nonneg.2 hb1) (hL hw')]
        · rw [hw', zero_mul, neg_zero]; linarith
      constructor <;> linarith
  · rw [ite_eq_right (not_le.mpr hzw), min_eq_right hzw.le, max_eq_left hzw.le]
    have hba : Φ z ≤ Φ w := cdf_gaussianReal_zero_one_mono hzw.le
    rcases lt_or_ge 0 w with hw | hw
    · have h2 : w * (K * Φ z * (1 - Φ w)) = Φ z * (w * K * (1 - Φ w)) := by ring
      have h3 : Φ z * (w * K * (1 - Φ w)) ≤ Φ z := mul_le_of_le_one_right hb0 (hR hw)
      have h4 : 0 ≤ w * (K * Φ z * (1 - Φ w)) :=
        mul_nonneg hw.le (mul_nonneg (mul_nonneg hK.le hb0) (by linarith))
      constructor <;> linarith
    · have h4 : w * (K * Φ z * (1 - Φ w)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg hw (mul_nonneg (mul_nonneg hK.le hb0) (by linarith))
      have h5 : -(w * (K * Φ z * (1 - Φ w))) ≤ 1 - Φ w := by
        rcases hw.lt_or_eq with hw' | hw'
        · have h6 : -w * K * Φ z ≤ -w * K * Φ w :=
            mul_le_mul_of_nonneg_left hba (mul_nonneg (by linarith) hK.le)
          nlinarith [mul_le_mul_of_nonneg_right (h6.trans (hL hw')) (sub_nonneg.2 ha1)]
        · rw [hw', zero_mul, neg_zero]; linarith [cdf_gaussianReal_zero_one_le_one 0]
      constructor <;> linarith

theorem hasDerivAt_exp_sq (w : ℝ) :
    HasDerivAt (fun y : ℝ ↦ rexp (y ^ 2 / 2)) (rexp (w ^ 2 / 2) * w) w := by
  have := ((hasDerivAt_pow 2 w).div_const 2).exp
  convert this using 1; push_cast; ring

theorem hasDerivAt_steinSol {w : ℝ} (hw : w ≠ z) :
    HasDerivAt (steinSol z) (steinSolDeriv z w) w := by
  have hK := (hasDerivAt_exp_sq w).const_mul (√(2 * π))
  have hE := exp_mul_gaussianPDFReal_zero_one w
  rcases lt_or_gt_of_ne hw with h | h
  · have hg := (hK.mul (hasDerivAt_cdf_gaussianReal_zero_one w)).mul_const (1 - Φ z)
    refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Iio_mem_nhds h] with y hy
      unfold steinSol; rw [min_eq_left (le_of_lt hy), max_eq_right (le_of_lt hy)]; rfl
    · unfold steinSolDeriv steinSol
      rw [ite_eq_left h.le, min_eq_left h.le, max_eq_right h.le]
      linear_combination (1 - Φ z) * hE
  · have hg := (hK.mul_const (Φ z)).mul ((hasDerivAt_cdf_gaussianReal_zero_one w).const_sub 1)
    refine (hg.congr_of_eventuallyEq ?_).congr_deriv ?_
    · filter_upwards [Ioi_mem_nhds h] with y hy
      unfold steinSol; rw [min_eq_right (le_of_lt hy), max_eq_left (le_of_lt hy)]; rfl
    · unfold steinSolDeriv steinSol
      rw [ite_eq_right (not_le.mpr h), min_eq_right h.le, max_eq_left h.le]
      linear_combination (-Φ z) * hE

theorem continuous_steinSol : Continuous (steinSol z) := by
  have := continuous_cdf_gaussianReal_zero_one
  unfold steinSol
  fun_prop

theorem measurable_steinSolDeriv : Measurable (steinSolDeriv z) := by
  unfold steinSolDeriv
  have h1 : Measurable fun w : ℝ ↦ w * steinSol z w :=
    (continuous_id.mul (continuous_steinSol z)).measurable
  have h2 : Measurable fun w : ℝ ↦ if w ≤ z then (1 : ℝ) else 0 :=
    Measurable.ite measurableSet_Iic measurable_const measurable_const
  exact (h1.add h2).sub_const _

theorem intervalIntegrable_steinSolDeriv (a b : ℝ) :
    IntervalIntegrable (steinSolDeriv z) volume a b := by
  refine (intervalIntegrable_const (c := (1 : ℝ))).mono_fun
    (measurable_steinSolDeriv z).aestronglyMeasurable (ae_of_all _ fun w ↦ ?_)
  simpa [Real.norm_eq_abs] using abs_steinSolDeriv_le z w

theorem steinSol_sub (a b : ℝ) : steinSol z b - steinSol z a = ∫ t in a..b, steinSolDeriv z t := by
  rcases le_total a b with hab | hab
  · exact (integral_eq_of_hasDerivAt_off_countable_of_le (steinSol z) (steinSolDeriv z) hab
      (countable_singleton z) (continuous_steinSol z).continuousOn
      (fun x hx ↦ hasDerivAt_steinSol z hx.2) (intervalIntegrable_steinSolDeriv z a b)).symm
  · rw [intervalIntegral.integral_symm]
    have := (integral_eq_of_hasDerivAt_off_countable_of_le (steinSol z) (steinSolDeriv z) hab
      (countable_singleton z) (continuous_steinSol z).continuousOn
      (fun x hx ↦ hasDerivAt_steinSol z hx.2) (intervalIntegrable_steinSolDeriv z b a))
    linarith

theorem steinSol_lip (a b : ℝ) : |steinSol z b - steinSol z a| ≤ |b - a| := by
  rw [steinSol_sub]
  have := intervalIntegral.norm_integral_le_of_norm_le_const (a := a) (b := b) (C := 1)
    (f := steinSolDeriv z) (fun x _ ↦ by simpa [Real.norm_eq_abs] using abs_steinSolDeriv_le z x)
  simpa [Real.norm_eq_abs] using this

theorem abs_mul_steinSol_sub_mul_steinSol_le (w u v : ℝ) :
    |(w + u) * steinSol z (w + u) - (w + v) * steinSol z (w + v)| ≤
      (|w| + 627 / 1000) * (|u| + |v|) := by
  have hl := steinSol_lip z (w + v) (w + u)
  have h1 := steinSol_le_627 z (w + u); have h2 := steinSol_le_627 z (w + v)
  have h3 := steinSol_nonneg z (w + u); have h4 := steinSol_nonneg z (w + v)
  set f := steinSol z
  have e : (w + u) * f (w + u) - (w + v) * f (w + v) =
      w * (f (w + u) - f (w + v)) + u * f (w + u) - v * f (w + v) := by ring
  rw [e]
  have huv : |w + u - (w + v)| ≤ |u| + |v| := by
    rw [show w + u - (w + v) = u + -v by ring]; exact (abs_add_le _ _).trans (by rw [abs_neg])
  calc |w * (f (w + u) - f (w + v)) + u * f (w + u) - v * f (w + v)|
      ≤ |w| * |f (w + u) - f (w + v)| + |u| * f (w + u) + |v| * f (w + v) := by
        rw [← abs_mul, ← abs_of_nonneg h3, ← abs_of_nonneg h4, ← abs_mul, ← abs_mul,
          abs_of_nonneg h3, abs_of_nonneg h4]
        exact (abs_sub _ _).trans (by
          linarith [abs_add_le (w * (f (w + u) - f (w + v))) (u * f (w + u))])
    _ ≤ |w| * (|u| + |v|) + |u| * (627 / 1000) + |v| * (627 / 1000) := by
        gcongr
        exact hl.trans huv
    _ = (|w| + 627 / 1000) * (|u| + |v|) := by ring

end ProbabilityTheory.BerryEsseen
