/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Arg

import Mathlib.Analysis.SpecialFunctions.Log.Monotone
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# Solving the polar equations for the complex Lambert W function

This file solves `w * cexp w = z` in polar coordinates. Writing `w = ρ * cexp (ϕ * I)` with
`θ = z.arg + k * (2 * π)`, the equation becomes the system `ϕ + ρ * sin ϕ = θ` and
`ρ * cexp (ρ * cos ϕ) = ‖z‖`. So we define `ρ = solutionNormW := (θ - ϕ) / sin ϕ` and
`‖z‖ = solutionNormZ := solutionNormW * cexp (solutionNormW * cos ϕ)` and prove that
this system of equations has a unique solution.

## Main results

* `Complex.LambertW.existsUnique_arg_add_im_eq`: for `z = ρ * cexp (θ * I)` with `0 < ρ` and
  `θ ∈ (-π, π]`, there exists a unique `w` with `w.arg + w.im = θ` such that `w * cexp w = z`.
* `Complex.LambertW.existsUnique_arg_add_im_eq_pi`: for `z = ρ * cexp (π * I)` with
  `(rexp 1)⁻¹ < ρ`, there exists a unique `w` in upper half plane with `w.arg + w.im = π` such that
  `w * cexp w = z`.
-/

noncomputable section

open Real Complex Set Filter Topology

open scoped ComplexConjugate

namespace Real

variable {x : ℝ}

public theorem existsUnique_mem_Ico_mul_exp_eq_of_mem_Ico (hx : x ∈ Ico (-(rexp 1)⁻¹) 0) :
    ∃! t ∈ Ico (-1) 0, t * rexp t = x := by
  obtain ⟨t, ht, hteq⟩ : ∃ t ∈ Icc (-1) 0, t * rexp t = x :=
    intermediate_value_Icc (by norm_num) (by fun_prop) ⟨by grind [exp_neg], by simpa using hx.2.le⟩
  exact ⟨t, ⟨⟨ht.left, by grind⟩, hteq⟩, fun y hy => exp_injective (mul_log_strictMonoOn.injOn
    (exp_le_exp.mpr hy.left.left) (exp_le_exp.mpr ht.left) (by grind [log_exp]))⟩

-- TODO : refer to `Real.lambertWNegOne`
public theorem existsUnique_mem_Iic_mul_exp_eq_of_mem_Ico (hx : x ∈ Ico (-(rexp 1)⁻¹) 0) :
    ∃! t ∈ Iic (-1), t * rexp t = x := by
  have htend : Tendsto (fun t : ℝ => t * rexp t) atBot (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.comp tendsto_neg_atBot_atTop |>.neg
  have hl : atBot ≤ 𝓟 (Iic (-1 : ℝ)) := le_principal_iff.mpr <| Iic_mem_atBot (-1)
  obtain ⟨t, ht, hteq⟩ : ∃ t ∈ Iic (-1), t * rexp t = x :=
    isPreconnected_Iic.intermediate_value_Ico le_rfl hl (by fun_prop) htend (by grind [exp_neg])
  exact ⟨t, ⟨ht, hteq⟩, fun y hy => exp_injective <| mul_log_strictAntiOn.injOn
    ⟨exp_nonneg y, exp_le_exp.mpr hy.left⟩ ⟨exp_nonneg t, exp_le_exp.mpr ht⟩ (by grind [log_exp])⟩

theorem existsUnique_nonneg_mul_exp_eq_of_nonneg (hx : 0 ≤ x) : ∃! t ≥ 0, t * rexp t = x := by
  obtain ⟨t, ht, hteq⟩ : ∃ t ∈ Ici 0, t * rexp t = x :=
    isPreconnected_Ici (a := (0 : ℝ)) |>.intermediate_value_Ici le_rfl
      (le_principal_iff.mpr <| Ici_mem_atTop 0) (by fun_prop)
      (tendsto_id.atTop_mul_atTop₀ tendsto_exp_atTop) (by grind)
  exact ⟨t, ⟨ht, hteq⟩, fun u ⟨hu, rfl⟩ => exp_injective <| mul_log_strictMonoOn.injOn
    (exp_le_exp.mpr (by grind)) (exp_le_exp.mpr (by grind)) (by grind [log_exp])⟩

end Real

namespace Complex

variable {x z w : ℂ} {i : ℤ}

-- used in `LambertW/Bijectivity.lean`
public theorem mem_slitPlane_of_notMem (hz : z ≠ 0) (hz' : z ∉ Iio 0 ×ℂ {0}) :
    z ∈ Complex.slitPlane := by
  contrapose hz
  simp [mem_reProdIm, mem_slitPlane_iff] at hz hz'
  apply Complex.ext ?_ hz.right
  grind [zero_re]

theorem arg_add_im_eq_pi_of_arg_eq_pi (h : x.arg = π) : x.arg + x.im = π := by
  simpa [(arg_eq_pi_iff.mp h).right]

-- used in `Complex.LambertW.im_pos_of_arg_add_im_eq_pi_of_mul_exp_mem`
public theorem arg_pos_of_arg_add_im_pos (h : 0 < w.arg + w.im) : 0 < w.arg := by
  rcases lt_trichotomy w.arg 0 with h | h | h
  · linarith [arg_neg_iff.mp h]
  · linarith [arg_eq_zero_iff.mp h |>.right]
  · exact h

theorem arg_mem_Ioo_of_arg_add_im_pos (hw : w ≠ 0)
    (harg : w.arg ≠ π) (hA : 0 < w.arg + w.im) : w.arg ∈ Ioo 0 (min (w.arg + w.im) π) := by
  replace harg : w.arg < π := lt_of_le_of_ne (arg_le_pi w) harg
  have harg₀ : 0 < w.arg := arg_pos_of_arg_add_im_pos hA
  refine ⟨harg₀, lt_min ?_ harg⟩
  nlinarith [norm_mul_sin_arg w, Real.sin_pos_of_pos_of_lt_pi harg₀ harg, norm_pos_iff.mpr hw]

end Complex

variable {ρ θ ϕ : ℝ}

namespace Real

theorem tendsto_div_sin_nhdsGT_zero :
    Tendsto (fun u : ℝ => u / sin u) (𝓝[>] 0) (𝓝 1) := by
  simpa [slope_fun_def_field, cos_zero, inv_div] using hasDerivAt_iff_tendsto_slope.mp
    (hasDerivAt_sin 0) |>.mono_left (nhdsGT_le_nhdsNE 0) |>.inv₀ (by simp)

theorem tendsto_mul_exp_neg_div_two_atTop :
    Tendsto (fun r : ℝ => r * rexp (-r / 2)) atTop (𝓝 0) := by
  convert (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.comp <|
    tendsto_id.atTop_div_const zero_lt_two).const_mul 2 using 2 <;> simp [field]

/-- The aux function to solve the polar equation; its output represents the norm of `w`. -/
@[reducible]
def LambertW.solutionNormW (θ : ℝ) : ℝ -> ℝ :=
  fun ϕ : ℝ => (θ - ϕ) / sin ϕ

/-- The aux function to solve the polar equation; its output represents the norm of `z`. -/
@[reducible]
def LambertW.solutionNormZ (θ : ℝ) : ℝ -> ℝ :=
  fun ϕ : ℝ => solutionNormW θ ϕ * rexp (solutionNormW θ ϕ * cos ϕ)

theorem LambertW.sin_pos_of_mem_Ioo_inf_pi (hϕ : ϕ ∈ Ioo 0 (min θ π)) : 0 < sin ϕ :=
  sin_pos_of_pos_of_lt_pi hϕ.1 <| hϕ.2.trans_le inf_le_right

theorem LambertW.continuousOn_solutionNormW {s : Set ℝ} (hs : ∀ x ∈ s, sin x ≠ 0) :
    ContinuousOn (solutionNormW θ) s :=
  continuous_const.sub continuous_id |>.continuousOn |>.div continuous_sin.continuousOn hs

theorem LambertW.continuousOn_solutionNormZ {s : Set ℝ} (hs : ∀ x ∈ s, sin x ≠ 0) :
    ContinuousOn (solutionNormZ θ) s :=
  letI h := continuousOn_solutionNormW hs
  h.mul (h.mul continuous_cos.continuousOn).rexp

theorem LambertW.hasDerivAt_solutionNormW (θ : ℝ) (hs : sin ϕ ≠ 0) :
    HasDerivAt (solutionNormW θ) (-(sin ϕ + (θ - ϕ) * cos ϕ) / sin ϕ ^ 2) ϕ := by
  refine hasDerivAt_id ϕ |>.const_sub θ |>.div (hasDerivAt_sin ϕ) hs |>.congr_deriv ?_
  simp only [id_eq, neg_add, SubNegMonoid.sub_eq_add_neg, field]

theorem LambertW.deriv_solutionNormW {ϕ : ℝ} (hs : sin ϕ ≠ 0) :
    deriv (solutionNormW θ) ϕ = -(sin ϕ + (θ - ϕ) * cos ϕ) / sin ϕ ^ 2 :=
  hasDerivAt_solutionNormW θ hs |>.deriv

theorem LambertW.deriv_solutionNormZ_neg {ϕ : ℝ} (hϕ : ϕ ∈ Ioo 0 (min θ π)) :
    deriv (solutionNormZ θ) ϕ < 0 := by
  have hs₀ : 0 < sin ϕ := sin_pos_of_mem_Ioo_inf_pi hϕ
  have : DifferentiableAt ℝ (solutionNormW θ) ϕ :=
    (hasDerivAt_solutionNormW θ hs₀.ne').differentiableAt
  have hderiv : deriv (solutionNormZ θ) ϕ = -rexp (solutionNormW θ ϕ * cos ϕ) *
      ((sin ϕ + (θ - ϕ) * cos ϕ) ^ 2 / sin ϕ ^ 3 + (θ - ϕ) ^ 2 / sin ϕ) := by
    rw [deriv_fun_mul this (by fun_prop), _root_.deriv_exp (by fun_prop),
      deriv_fun_mul (by fun_prop) differentiableAt_cos, deriv_cos, deriv_solutionNormW hs₀.ne',
      ← div_mul_cancel₀ (solutionNormW θ ϕ) hs₀.ne', solutionNormW]
    field_simp
    ring
  rw [hderiv, neg_mul, Left.neg_neg_iff]
  have hθϕ : 0 < θ - ϕ := sub_pos.mpr <| hϕ.right.trans_le inf_le_left
  positivity

theorem LambertW.strictAntiOn_solutionNormZ :
    StrictAntiOn (solutionNormZ θ) (Ioo 0 (min θ π)) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 (min θ π))
    (continuousOn_solutionNormZ fun _ hx => sin_pos_of_mem_Ioo_inf_pi hx |>.ne')
    fun _ hϕ => deriv_solutionNormZ_neg (by rwa [interior_Ioo] at hϕ)

theorem LambertW.injOn_solutionNormZ (θ : ℝ) :
    InjOn (solutionNormZ θ) (Ioo 0 (min θ π)) :=
  strictAntiOn_solutionNormZ.injOn

theorem LambertW.tendsto_solutionNormW_nhdsGT_zero (hθ : 0 < θ) :
    Tendsto (solutionNormW θ) (𝓝[>] 0) atTop :=
  continuous_const.sub continuous_id |>.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    |>.pos_mul_atTop (sub_pos.mpr hθ) <| tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsGT_zero

theorem LambertW.tendsto_solutionNormW_nhdsLT_pi (hθ : π < θ) :
    Tendsto (solutionNormW θ) (𝓝[<] π) atTop :=
  continuous_const.sub continuous_id |>.tendsto π |>.mono_left nhdsWithin_le_nhds
    |>.pos_mul_atTop (sub_pos.mpr hθ) <| tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsLT_pi

theorem LambertW.tendsto_solutionNormW_pi_nhdsLT_pi :
    Tendsto (solutionNormW π) (𝓝[<] π) (𝓝 1) := by
  have : Tendsto (fun ϕ : ℝ => π - ϕ) (𝓝[<] π) (𝓝[>] 0) :=
    sub_self π ▸ le_of_eq (map_subLeft_nhdsLT (c := π) (a := π))
  simpa [Function.comp_def] using tendsto_div_sin_nhdsGT_zero.comp this

theorem LambertW.tendsto_solutionNormZ_nhdsGT_zero (hθ : 0 < θ) :
    Tendsto (solutionNormZ θ) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ <| tendsto_solutionNormW_nhdsGT_zero hθ
  filter_upwards [Ioo_mem_nhdsGT (a := min θ (π / 2)) (by grind [pi_pos])] with ϕ hϕ
  have hrϕ : 0 ≤ solutionNormW θ ϕ := div_nonneg (by grind) (by grind [sin_pos_of_pos_of_lt_pi])
  exact le_mul_of_one_le_right hrϕ <| one_le_exp <| mul_nonneg hrϕ <|
    cos_pos_of_mem_Ioo ⟨by grind, hϕ.right.trans_le inf_le_right⟩ |>.le

theorem LambertW.tendsto_solutionNormZ_nhdsLT_self (hθ1 : 0 < θ) (hθ2 : θ < π) :
    Tendsto (solutionNormZ θ) (𝓝[<] θ) (𝓝 0) := by
  have : ContinuousAt (solutionNormZ θ) θ := by
    fun_prop (disch := exact sin_pos_of_pos_of_lt_pi hθ1 hθ2 |>.ne')
  simpa [solutionNormZ, solutionNormW] using this.tendsto.mono_left nhdsWithin_le_nhds

theorem LambertW.tendsto_solutionNormZ_nhdsLT_pi (hθ : π < θ) :
    Tendsto (solutionNormZ θ) (𝓝[<] π) (𝓝 0) := by
  apply squeeze_zero' (g := fun ϕ : ℝ => solutionNormW θ ϕ * rexp (-(solutionNormW θ ϕ) / 2))
  · filter_upwards [Ioo_mem_nhdsLT pi_pos] with x hx using
      mul_nonneg (div_nonneg (by grind) (by grind [sin_pos_of_pos_of_lt_pi])) (exp_nonneg _)
  · -- On `(π - π / 3, π)` we have `cos ϕ ≤ cos (π - π / 3) = -(1 / 2)`;
    -- the point is written as `π - π / 3` (not `2 / 3 * π`) so that `cos_pi_sub` applies.
    filter_upwards [Ioo_mem_nhdsLT (a := π - π / 3) (by grind [pi_pos])] with ϕ hϕ
    have hr : 0 ≤ solutionNormW θ ϕ := div_nonneg (by grind [hϕ.right]) <| le_of_lt <|
      sin_pos_of_pos_of_lt_pi (by grind [hϕ.left]) hϕ.right
    have hcos : cos ϕ ≤ -(1 / 2) := by
      grw [cos_le_cos_of_nonneg_of_le_pi (by grind) hϕ.right.le hϕ.left.le,
        cos_pi_sub, cos_pi_div_three]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hr
  · exact tendsto_mul_exp_neg_div_two_atTop.comp (tendsto_solutionNormW_nhdsLT_pi hθ)

theorem LambertW.tendsto_solutionNormZ_nhdsLT_inf_pi (hθ1 : θ ≠ π) (hθ2 : 0 < θ) :
    Tendsto (solutionNormZ θ) (𝓝[<] (min θ π)) (𝓝 0) := by
  rcases le_or_gt π θ with hθ' | hθ'
  · rw [min_eq_right hθ']
    exact tendsto_solutionNormZ_nhdsLT_pi <| lt_of_le_of_ne hθ' <| Ne.symm hθ1
  · simpa [min_eq_left_of_lt hθ'] using tendsto_solutionNormZ_nhdsLT_self hθ2 hθ'

theorem LambertW.tendsto_solutionNormZ_pi_nhdsLT_pi :
    Tendsto (solutionNormZ π) (𝓝[<] π) (𝓝 (rexp 1)⁻¹) := by
  simpa [exp_neg] using tendsto_solutionNormW_pi_nhdsLT_pi.mul <|
    continuous_exp.tendsto (1 * -1) |>.comp <| tendsto_solutionNormW_pi_nhdsLT_pi.mul <|
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_cos_nhdsLT_pi

theorem LambertW.existsUnique_solutionNormZ_pi (hρ : (rexp 1)⁻¹ < ρ) :
    ∃! ϕ ∈ Ioo 0 π, solutionNormZ π ϕ = ρ := by
  obtain ⟨φ, hφ, hφρ⟩ : ∃ φ ∈ Ioo 0 π, solutionNormZ π φ = ρ :=
    isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr (Ioo_mem_nhdsLT pi_pos)) (le_principal_iff.mpr (Ioo_mem_nhdsGT pi_pos))
      (continuousOn_solutionNormZ fun x hx => sin_pos_of_mem_Ioo hx |>.ne')
      tendsto_solutionNormZ_pi_nhdsLT_pi (tendsto_solutionNormZ_nhdsGT_zero pi_pos) hρ
  exact ⟨φ, ⟨hφ, hφρ⟩, fun φ' hφ' => (min_self π ▸ injOn_solutionNormZ π)
    hφ'.left hφ (hφ'.right.trans hφρ.symm)⟩

theorem LambertW.existsUnique_solutionNormZ (hθ1 : θ ≠ π) (hθ2 : 0 < θ) (hρ : 0 < ρ) :
    ∃! ϕ ∈ Ioo 0 (min θ π), solutionNormZ θ ϕ = ρ := by
  obtain ⟨ϕ, hϕ⟩ : ∃ ϕ ∈ Ioo 0 (min θ π), solutionNormZ θ ϕ = ρ :=
    isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr <| Ioo_mem_nhdsLT <| lt_min hθ2 pi_pos)
      (le_principal_iff.mpr <| Ioo_mem_nhdsGT <| lt_min hθ2 pi_pos)
      (continuousOn_solutionNormZ fun x hx => sin_pos_of_mem_Ioo_inf_pi hx |>.ne')
      (tendsto_solutionNormZ_nhdsLT_inf_pi hθ1 hθ2) (tendsto_solutionNormZ_nhdsGT_zero hθ2) hρ
  exact ⟨ϕ, hϕ, fun _ hϕ' => by grind [injOn_solutionNormZ θ, InjOn]⟩

end Real

namespace Complex

theorem arg_mul_exp_ofReal_mul_I (hρ : 0 < ρ) (hϕ : ϕ ∈ Ioc (-π) π) :
    ((ρ : ℂ) * cexp (ϕ * I)).arg = ϕ := by
  grind [arg_ofReal_mul hρ, arg_exp_mul_I, toIocMod_eq_self]

theorem LambertW.existsUnique_aux (hθ : 0 < θ) (hρ : 0 < ρ)
    (H : ∃! ϕ ∈ Ioo 0 (min θ π), (θ - ϕ) / Real.sin ϕ *
      rexp ((θ - ϕ) / Real.sin ϕ * Real.cos ϕ) = ρ) :
    ∃! w : ℂ, (w.arg ≠ π ∧ w.arg + w.im = θ) ∧ w * cexp w = ρ * cexp (θ * I) := by
  set r : ℝ → ℝ := LambertW.solutionNormW θ with hr
  obtain ⟨ϕ, ⟨hϕ, hrρ⟩, Huniq⟩ := H
  have hsin {ϕ : ℝ} (hϕ : ϕ ∈ Ioo 0 (min θ π)) : 0 < Real.sin ϕ :=
    sin_pos_of_pos_of_lt_pi hϕ.left <| hϕ.right.trans_le inf_le_right
  have hsϕ : 0 < Real.sin ϕ := hsin hϕ
  have hϕπ : ϕ < π := hϕ.2.trans_le inf_le_right
  have hrsin : r ϕ * Real.sin ϕ = θ - ϕ := div_mul_cancel₀ _ hsϕ.ne'
  have hr₀ : 0 < r ϕ := div_pos (by linarith [hϕ.2.trans_le (inf_le_left (a := θ) (b := π))]) hsϕ
  have hϕ : ϕ ∈ Ioc (-π) π := ⟨by linarith [hϕ.left], hϕπ.le⟩
  refine ⟨r ϕ * cexp (ϕ * I),
    ⟨⟨by simpa only [arg_mul_exp_ofReal_mul_I hr₀ hϕ] using hϕπ.ne, ?_⟩, ?_⟩, ?_⟩
  · rw [arg_mul_exp_ofReal_mul_I hr₀ hϕ, mul_im, ofReal_im, zero_mul, add_zero,
      exp_ofReal_mul_I_im, ofReal_re, hrsin, add_sub_cancel]
  · calc
      _ = ↑(r ϕ * rexp (r ϕ * Real.cos ϕ)) * cexp (↑(ϕ + r ϕ * Real.sin ϕ) * I) := by
        nth_rw 2 [exp_mul_I]
        simp [mul_add, exp_add, ofReal_add, add_mul, exp_add, field, mul_assoc]
      _ = ρ * cexp (θ * I) := by grind
  · rintro w' ⟨⟨hne, hw'θ⟩, hw'ρ⟩
    have hw'₀ : w' ≠ 0 := fun nh =>
      mul_ne_zero (ofReal_ne_zero.mpr hρ.ne') (exp_ne_zero _) <| by rw [← hw'ρ, nh, zero_mul]
    have hargmem : w'.arg ∈ Ioo 0 (min θ π) :=
      hw'θ ▸ arg_mem_Ioo_of_arg_add_im_pos hw'₀ hne (hw'θ ▸ hθ)
    have hw'r : ‖w'‖ = r w'.arg := by
      rwa [hr, LambertW.solutionNormW, eq_div_iff (hsin hargmem).ne',
        norm_mul_sin_arg w', eq_sub_iff_add_eq']
    have hρ' : r w'.arg * rexp (r w'.arg * Real.cos w'.arg) = ρ := by
      apply congrArg norm at hw'ρ
      rw [norm_mul, norm_exp, ← norm_mul_cos_arg, hw'r] at hw'ρ
      simpa [norm_exp, norm_real, abs_of_pos hρ] using hw'ρ
    rw [← norm_mul_exp_arg_mul_I w', hw'r, Huniq w'.arg ⟨hargmem, hρ'⟩]

theorem LambertW.existsUnique_arg_add_im_eq_of_pos (hθ1 : θ ≠ π) (hθ2 : 0 < θ)
    (hρ : 0 < ρ) : ∃! w : ℂ, w.arg + w.im = θ ∧ w * cexp w = ρ * cexp (θ * I) := by
  refine (existsUnique_congr fun w => and_congr_left fun _ =>
    and_iff_right_of_imp fun h1 h => ?_).mp <| existsUnique_aux hθ2 hρ <|
      LambertW.existsUnique_solutionNormZ hθ1 hθ2 hρ
  exact hθ1 <| h1 ▸ arg_add_im_eq_pi_of_arg_eq_pi h

public theorem LambertW.existsUnique_arg_add_im_eq_pi (hρ : (rexp 1)⁻¹ < ρ) :
    ∃! w : ℂ, w.arg + w.im = π ∧ w * cexp w = ρ * cexp (π * I) ∧ w.im > 0 := by
  refine (existsUnique_congr fun w => ⟨fun ⟨⟨hne, h1⟩, h2⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩).mp <|
    existsUnique_aux pi_pos (inv_pos.mpr (Real.exp_pos 1) |>.trans hρ) <|
      (min_self π).symm ▸ LambertW.existsUnique_solutionNormZ_pi hρ
  · exact ⟨h1, h2, by grind [arg_le_pi]⟩
  · exact ⟨⟨by grind, h1⟩, h2⟩

public theorem LambertW.existsUnique_arg_add_im_eq (hθ1 : θ ≠ π) (hθ2 : θ ≠ -π) (hρ : 0 < ρ) :
    ∃! w : ℂ, w.arg + w.im = θ ∧ w * cexp w = ρ * cexp (θ * I) := by
  rcases lt_trichotomy θ 0 with hθ' | rfl | hθ'
  · obtain ⟨w, ⟨hw1, hw2⟩, H⟩ : ∃! w : ℂ, w.arg + w.im = -θ ∧ w * cexp w = ρ * cexp (↑(-θ) * I) :=
      existsUnique_arg_add_im_eq_of_pos (θ := -θ) (by grind) (by linarith) hρ
    refine ⟨conj w, ⟨?_, ?_⟩, ?_⟩
    · simp [arg_conj, show w.arg ≠ π by grind [arg_eq_pi_iff], ← neg_add, hw1]
    · rw [exp_conj, ← map_mul, hw2, map_mul, conj_ofReal,
        ← exp_conj, map_mul, conj_I, conj_ofReal, ofReal_neg, neg_mul_neg]
    · intro w' ⟨hw'ϕ, hw'ρ⟩
      have hw'ϕ1 : w'.arg ≠ π := by grind [arg_add_im_eq_pi_of_arg_eq_pi]
      specialize H (conj w') ⟨?_, ?_⟩
      · simp [arg_conj, hw'ϕ1, ← hw'ϕ, add_comm]
      · simp [← map_mul, hw'ρ]
        simp [← exp_conj, conj_ofReal, conj_I]
      rw [← H, conj_conj]
  · rw [ofReal_zero, zero_mul, exp_zero, mul_one]
    obtain ⟨x, hx, H⟩ : ∃! t ≥ 0, t * rexp t = ρ := existsUnique_nonneg_mul_exp_eq_of_nonneg hρ.le
    refine ⟨x, ⟨by simp [arg_eq_zero_iff, hx.left],
      Complex.ext (by simp [exp_ofReal_re, hx]) (by simp)⟩, fun x' ⟨hx'1, hx'2⟩ => ?_⟩
    have him : x'.im = 0 := by grind [arg_neg_iff]
    rw [Complex.ext (z := x') (w := x'.re) rfl him] at hx'2 ⊢
    rw [← ofReal_exp, ← ofReal_mul, ofReal_inj] at hx'2
    have : 0 < x'.re := by grind [arg_eq_zero_iff]
    rw [H x'.re ⟨this.le, hx'2⟩]
  · exact existsUnique_arg_add_im_eq_of_pos hθ1 hθ' hρ

end Complex
