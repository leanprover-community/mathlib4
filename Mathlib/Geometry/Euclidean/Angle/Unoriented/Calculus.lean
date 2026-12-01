/-
Copyright (c) 2026 Gawain E. Kang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gawain E. Kang
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Angles along a differentiable path of unit vectors

This file bounds the angle between the endpoints of a path of unit vectors by the length of the
path.

## Main results

* `InnerProductGeometry.angle_le_integral_norm_deriv`: if `u` is a continuously differentiable
  path of unit vectors on `[a, b]`, then `angle (u a) (u b) ≤ ∫ x in a..b, ‖u' x‖`.
-/

public section

open Real Set Filter Topology MeasureTheory intervalIntegral
open scoped RealInnerProductSpace

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Auxiliary lemma for `angle_le_integral_norm_deriv`: a barrier argument with slack `ε`. -/
private theorem cos_le_inner_of_hasDerivWithinAt_aux {u u' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hu' : ∀ x ∈ Ico a b, HasDerivWithinAt u (u' x) (Ici x) x)
    (hu'c : ContinuousOn u' (Icc a b)) (hnorm : ∀ x ∈ Icc a b, ‖u x‖ = 1) {ε : ℝ} (hε : 0 < ε)
    (hπ : (∫ x in a..b, ‖u' x‖) + ε * (b - a + 1) < π) :
    cos ((∫ x in a..b, ‖u' x‖) + ε * (b - a + 1)) ≤ ⟪u a, u b⟫ := by
  set Λ : ℝ → ℝ := fun y ↦ ∫ x in a..y, ‖u' x‖
  set φ : ℝ → ℝ := fun y ↦ Λ y + ε * (y - a + 1)
  have hn := hu'c.norm
  have ha : ‖u a‖ = 1 := hnorm a (left_mem_Icc.2 hab)
  have hΛc : ContinuousOn Λ (Icc a b) := by
    simpa [uIcc_of_le hab] using
      continuousOn_primitive_interval' (hn.intervalIntegrable_of_Icc hab) left_mem_uIcc
  have hΛd : ∀ y ∈ Ico a b, HasDerivWithinAt Λ ‖u' y‖ (Ici y) y := by
    intro y hy
    have hI : Icc a b ∈ 𝓝[≥] y :=
      mem_of_superset (Icc_mem_nhdsGE hy.2) (Icc_subset_Icc_left hy.1)
    have hI' : Icc a b ∈ 𝓝[>] y := nhdsWithin_mono _ Ioi_subset_Ici_self hI
    exact integral_hasDerivWithinAt_right
      ((hn.mono (Icc_subset_Icc_right hy.2.le)).intervalIntegrable_of_Icc hy.1)
      ((hn.stronglyMeasurableAtFilter_nhdsWithin (μ := volume) measurableSet_Icc y).filter_mono
        (nhdsWithin_le_of_mem hI'))
      ((hn y (Ico_subset_Icc_self hy)).mono_of_mem_nhdsWithin hI')
  have hΛb : ∀ y ∈ Icc a b, Λ y ≤ Λ b := by
    intro y hy
    change ∫ x in a..y, ‖u' x‖ ≤ ∫ x in a..b, ‖u' x‖
    have := integral_interval_sub_left (μ := volume) (hn.intervalIntegrable_of_Icc hab)
      ((hn.mono (Icc_subset_Icc_right hy.2)).intervalIntegrable_of_Icc hy.1)
    linarith [integral_nonneg (μ := volume) hy.2 fun x _ ↦ norm_nonneg (u' x)]
  have hφd : ∀ y ∈ Ico a b, HasDerivWithinAt φ (‖u' y‖ + ε) (Ici y) y := fun y hy ↦
    ((hΛd y hy).add (HasDerivWithinAt.const_mul ε
      (((hasDerivWithinAt_id y (Ici y)).sub_const a).add_const 1))).congr_deriv (by ring)
  -- Compare `-⟪u a, u y⟫` with the barrier `-cos (φ y)` on `[a, b]`.
  have hcmp := image_le_of_deriv_right_lt_deriv_boundary' (a := a) (b := b)
    (f := fun y ↦ -⟪u a, u y⟫) (f' := fun y ↦ -⟪u a, u' y⟫)
    (B := fun y ↦ -cos (φ y)) (B' := fun y ↦ sin (φ y) * (‖u' y‖ + ε))
    (continuousOn_const.inner hu).neg
    (fun y hy ↦ by
      have h := (hasDerivWithinAt_const y (Ici y) (u a)).inner ℝ (hu' y hy)
      rw [inner_zero_left, add_zero] at h
      exact h.neg)
    (by simp [φ, Λ, ha, cos_le_one])
    (continuous_cos.comp_continuousOn (hΛc.add (by fun_prop))).neg
    (fun y hy ↦ by
      have := ((hφd y hy).cos).neg
      rw [neg_mul, neg_neg] at this
      exact this)
    (fun y hy heq ↦ by
      have hy' : y ∈ Icc a b := Ico_subset_Icc_self hy
      -- `u y` is orthogonal to `u' y`, since `‖u‖ = 1` on `[y, b]`.
      have horth : ⟪u y, u' y⟫ = 0 := by
        have h2 : HasDerivWithinAt (‖u ·‖ ^ 2) 0 (Ici y) y := by
          refine (hasDerivWithinAt_const y _ (1 : ℝ)).congr_of_eventuallyEq ?_
            (by simp [hnorm y hy'])
          filter_upwards [Ico_mem_nhdsGE hy.2] with x hx
          simp [hnorm x ⟨hy.1.trans hx.1, hx.2.le⟩]
        have := (uniqueDiffWithinAt_Ici y).eq_deriv _ (hu' y hy).norm_sq h2
        linarith
      have hc : ⟪u a, u y⟫ = cos (φ y) := by simpa using heq
      have hφpos : 0 < φ y := by
        have : 0 ≤ Λ y := integral_nonneg hy.1 fun x _ ↦ norm_nonneg (u' x)
        have : 0 < ε * (y - a + 1) := mul_pos hε (by linarith [hy.1])
        linarith
      have hφlt : φ y < π := by
        have := hΛb y hy'
        have : ε * (y - a + 1) < ε * (b - a + 1) := by nlinarith [hy.2]
        simp only [φ]
        linarith
      have hsin := sin_pos_of_pos_of_lt_pi hφpos hφlt
      -- Write `⟪u a, u' y⟫` with the component of `u a` orthogonal to `u y`.
      have hw : ⟪u a, u' y⟫ = ⟪u a - ⟪u a, u y⟫ • u y, u' y⟫ := by
        rw [inner_sub_left, real_inner_smul_left, horth, mul_zero, sub_zero]
      have hwn : ‖u a - ⟪u a, u y⟫ • u y‖ = sin (φ y) := by
        refine (pow_left_inj₀ (norm_nonneg _) hsin.le two_ne_zero).1 ?_
        rw [norm_sub_sq_real, real_inner_smul_right, norm_smul, mul_pow, Real.norm_eq_abs,
          sq_abs, hnorm y hy', ha, hc]
        nlinarith [sin_sq_add_cos_sq (φ y)]
      have hcs := abs_real_inner_le_norm (u a - ⟪u a, u y⟫ • u y) (u' y)
      rw [hwn] at hcs
      change -⟪u a, u' y⟫ < sin (φ y) * (‖u' y‖ + ε)
      rw [hw]
      nlinarith [neg_le_abs ⟪u a - ⟪u a, u y⟫ • u y, u' y⟫, mul_pos hsin hε])
    (right_mem_Icc.2 hab)
  simpa only [φ, neg_le_neg_iff] using hcmp

/-- **Angle and length.** If `u` is a continuously differentiable path of unit vectors on
`[a, b]`, with derivative `u'`, then the angle between `u a` and `u b` is at most the length
`∫ x in a..b, ‖u' x‖` of `u`. -/
theorem angle_le_integral_norm_deriv {u u' : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hu' : ∀ x ∈ Ico a b, HasDerivWithinAt u (u' x) (Ici x) x)
    (hu'c : ContinuousOn u' (Icc a b)) (hnorm : ∀ x ∈ Icc a b, ‖u x‖ = 1) :
    angle (u a) (u b) ≤ ∫ x in a..b, ‖u' x‖ := by
  set Λ := ∫ x in a..b, ‖u' x‖
  rcases lt_or_ge Λ π with hπ | hπ
  swap
  · exact (angle_le_pi _ _).trans hπ
  have hden : 0 < b - a + 1 := by linarith
  have hΛ : 0 ≤ Λ := integral_nonneg hab fun x _ ↦ norm_nonneg (u' x)
  refine ge_of_tendsto (f := fun ε : ℝ ↦ Λ + ε * (b - a + 1)) (x := 𝓝[>] 0) ?_ ?_
  · exact ((Continuous.tendsto (by fun_prop) 0).mono_left nhdsWithin_le_nhds).trans_eq (by simp)
  filter_upwards [Ioo_mem_nhdsGT (div_pos (sub_pos.2 hπ) hden)] with ε ⟨hε, hεπ⟩
  have hεπ' : Λ + ε * (b - a + 1) < π := by
    rw [lt_div_iff₀ hden] at hεπ
    linarith
  have hc := cos_le_inner_of_hasDerivWithinAt_aux hab hu hu' hu'c hnorm hε hεπ'
  rw [inner_eq_cos_angle_of_norm_eq_one (hnorm a (left_mem_Icc.2 hab))
    (hnorm b (right_mem_Icc.2 hab))] at hc
  exact (strictAntiOn_cos.le_iff_ge ⟨by positivity, hεπ'.le⟩
    ⟨angle_nonneg _ _, angle_le_pi _ _⟩).1 hc

end InnerProductGeometry
