/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Log.Monotone
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
TODO doc
-/

noncomputable section

section LambertWAux

namespace Real

open Filter Topology Set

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
  have htend : Tendsto (fun t => t * rexp t) atBot (𝓝 0) := by
    simpa using tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.comp tendsto_neg_atBot_atTop |>.neg
  have hl : atBot ≤ 𝓟 (Iic (-1 : ℝ)) := le_principal_iff.mpr <| Iic_mem_atBot (-1)
  obtain ⟨t, ht, hteq⟩ : ∃ t ∈ Iic (-1), t * rexp t = x :=
    isPreconnected_Iic.intermediate_value_Ico le_rfl hl (by fun_prop) htend (by grind [exp_neg])
  exact ⟨t, ⟨ht, hteq⟩, fun y hy => exp_injective <| mul_log_strictAntiOn.injOn
    ⟨exp_nonneg y, exp_le_exp.mpr hy.left⟩ ⟨exp_nonneg t, exp_le_exp.mpr ht⟩ (by grind [log_exp])⟩

theorem existsUnique_nonneg_mul_exp_eq_of_nonneg (hx : 0 ≤ x) : ∃! t ≥ 0, t * rexp t = x := by
  obtain ⟨t, ht, hteq⟩ : ∃ t ∈ Icc 0 (x + 1), t * rexp t = x :=
    intermediate_value_Icc (by positivity) (by fun_prop)
      ⟨by simpa, by nlinarith [one_le_exp (show 0 ≤ x + 1 by positivity)]⟩
  exact ⟨t, ⟨ht.1, hteq⟩, fun u hu => exp_injective (mul_log_strictMonoOn.injOn
    (exp_le_exp.mpr (by linarith [hu.1])) (exp_le_exp.mpr (by linarith [ht.1]))
    (by rw [log_exp, log_exp, mul_comm (exp u) u, hu.2, mul_comm (exp t) t, ← hteq]))⟩

end Real

namespace Complex

open Real Set

open scoped ComplexConjugate

variable {x y z w : ℂ} {i : ℤ}

public theorem arg_add_im_eq_pi_of_arg_eq_pi (h : x.arg = π) : x.arg + x.im = π := by
  simpa [(arg_eq_pi_iff.mp h).right]

public theorem mem_slitPlane_of_notMem (hz : z ≠ 0) (hz' : z ∉ Iio 0 ×ℂ {0}) :
    z ∈ Complex.slitPlane := by
  contrapose hz
  simp [mem_reProdIm, mem_slitPlane_iff] at hz hz'
  apply Complex.ext ?_ hz.right
  grind [zero_re]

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

theorem add_log_im : (x + x.log).im = x.arg + x.im := by
  simp [log, add_comm]

public theorem arg_mul_exp_eq_of_mem (hx : x ≠ 0)
    (h : x.arg + x.im ∈ Ioc ((2 * i - 1) * π) ((2 * i + 1) * π)) :
    (x * cexp x).arg = x.arg + x.im - i * (2 * π) := by
  rw [arg_mul_eq_toIocMod hx (exp_ne_zero x), arg_exp, ← self_sub_toIocDiv_zsmul (b := x.im),
    ← add_sub_assoc, toIocMod_sub_zsmul, toIocMod_eq_iff]
  exact ⟨by grind [pi_pos], i, by ring⟩

public theorem mul_exp_mem_of_arg_add_im_eq
    (hw : w.arg + w.im ∈ Ioc ((2 * i - 1) * π) ((2 * i + 1) * π))
    (hz : w * cexp w ∈ Iio 0 ×ℂ {0}) : w.arg + w.im = (2 * i + 1) * π := by
  grind [arg_mul_exp_eq_of_mem (fun h => by simp [h, mem_reProdIm] at hz) hw, arg_eq_pi_iff.mpr hz]

public theorem mul_exp_eq_of_arg_add_im_eq (hx : x ≠ 0) (h : x.arg + x.im = (2 * i + 1) * π) :
    x * cexp x = -rexp (x + log x).re := by
  nth_rw 1 [← exp_log hx, ← exp_add, ← add_comm]
  apply Complex.ext
  · rw [exp_re, add_log_im, h, add_mul, one_mul, mul_comm 2, mul_assoc]
    rw_mod_cast [Real.cos_int_mul_two_pi_add_pi i]
    rw [mul_neg_one]
  · rw_mod_cast [exp_im, add_log_im, h, Real.sin_int_mul_pi (2 * i + 1), mul_zero]

/-- If `w.arg + w.im = π` and `w * exp w ∈ [-(exp 1)⁻¹, 0)`, then `w` is real. -/
public theorem im_eq_zero_of_arg_add_im_eq_pi_of_mul_exp_mem {w : ℂ}
    (hw1 : w.arg + w.im = π) (hw2 : w * cexp w ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0}) : w.im = 0 := by
  obtain ⟨hzre1, hzre2⟩ : (w * cexp w).re ∈ Ico (-(rexp 1)⁻¹) 0 := hw2.left
  have hw₀ : w ≠ 0 := fun hw => by simp [hw] at hzre2
  by_contra nh
  -- if `w.im ≠ 0`, we can get `0 < w.im < π` and calculating the norm of
  -- `z` gives `‖w * cexp w‖ = w.im / sin w.im * rexp (-w.im * cot w.im)`
  -- which is strictly greater than `(rexp 1)⁻¹`, contradicting `hw2`.
  -- the proof below shows `- w.im * cot w.im + log (w.im / sin w.im) > -1 + 0` instead.
  obtain ⟨nh, harg⟩ : 0 < w.im ∧ w.im = π - w.arg := by grind [arg_le_pi w]
  have hnormsin : ‖w‖ * Real.sin w.im = w.im := by simp [norm_mul_sin_arg, harg]
  have hsin : 0 < Real.sin w.im := by nlinarith [hnormsin, norm_pos_iff.mpr hw₀]
  have hnorm : ‖w‖ = w.im / Real.sin w.im := by rwa [eq_div_iff hsin.ne']
  have hnormcos : ‖w‖ * -Real.cos w.im = w.re := by simp [norm_mul_cos_arg, harg]
  have him1 : w.im < π := by
    by_contra! hc
    have : Real.sin (w.im - 2 * π) ≤ 0 := Real.sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith [neg_pi_lt_arg w]) (by linarith)
    grind [Real.sin_sub_two_pi]
  have him2 : w.im * Real.cos w.im < Real.sin w.im := by
    rcases lt_or_ge w.im (π / 2) with h | h
    · have hc : 0 < Real.cos w.im := Real.cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩
      simpa [Real.tan_eq_sin_div_cos, hc.ne'] using mul_lt_mul_of_pos_right (Real.lt_tan nh h) hc
    · grw [Real.cos_nonpos_of_pi_div_two_le_of_le h (by linarith [pi_pos]), mul_zero, hsin]
  have H : -1 < (w + log w).re := by
    rw [add_re, log_re, ← hnormcos, hnorm]
    have h1 : -1 < -(w.im * Real.cos w.im / Real.sin w.im) :=
      neg_lt_neg <| div_lt_one hsin |>.mpr him2
    have h2 : 0 < Real.log ‖w‖ :=
      Real.log_pos (by simpa [hnorm, one_lt_div hsin] using Real.sin_lt nh)
    linear_combination (norm := (field_simp; ring_nf)) h1 + h2
    nth_rw 3 [← hnormsin]
    simp [field, hsin.ne']
  rw [mul_exp_eq_of_arg_add_im_eq (i := 0) hw₀ (by grind), neg_re, ofReal_re,
    ← Real.exp_neg, neg_le_neg_iff] at hzre1
  exact False.elim <| H.not_ge <| Real.exp_le_exp.mp hzre1

public theorem im_eq_zero_of_arg_add_im_eq_neg_pi_of_mul_exp_mem
    (hw1 : w.arg + w.im = -π) (hw2 : w * cexp w ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0}) : w.im = 0 := by
  rw [← neg_eq_zero, ← conj_im]
  apply im_eq_zero_of_arg_add_im_eq_pi_of_mul_exp_mem ?_ ?_
  · rw [conj_im, arg_conj, ite_eq_right (by grind [pi_pos, arg_eq_pi_iff]), ← neg_add, hw1, neg_neg]
  · simp_all [mem_reProdIm, exp_conj, ← map_mul]

end Complex

section Solve

open Real Complex ComplexConjugate Set Filter Topology

variable {ρ θ ϕ : ℝ}

namespace Real

theorem tendsto_div_sin_nhdsGT_zero :
    Tendsto (fun u : ℝ => u / sin u) (𝓝[>] 0) (𝓝 1) := by
  have : Tendsto (slope sin 0) (𝓝[>] 0) (𝓝 (cos 0)) :=
    (hasDerivAt_iff_tendsto_slope.mp (hasDerivAt_sin 0)).mono_left (nhdsGT_le_nhdsNE 0)
  simpa [slope_fun_def_field, cos_zero, inv_div] using this.inv₀ (by simp)

theorem tendsto_mul_exp_neg_div_two_atTop :
    Tendsto (fun r : ℝ => r * rexp (-r / 2)) atTop (𝓝 0) := by
  convert (tendsto_pow_mul_exp_neg_atTop_nhds_zero 1 |>.comp <|
    tendsto_id.atTop_div_const zero_lt_two).const_mul 2 using 2 <;> simp [field]

/-- The aux function to solve polar equation; its output represents the norm of `w`. -/
def LambertW.solutionNormWAux (θ : ℝ) : ℝ -> ℝ := fun ϕ => (θ - ϕ) / sin ϕ

/-- The aux function to solve polar equation; its output represents the norm of `z`. -/
def LambertW.solutionNormZAux (θ : ℝ) : ℝ -> ℝ := fun ϕ =>
  solutionNormWAux θ ϕ * rexp (solutionNormWAux θ ϕ * cos ϕ)

theorem LambertW.sin_pos_of_mem_Ioo_inf_pi (hϕ : ϕ ∈ Ioo 0 (min θ π)) : 0 < sin ϕ :=
  sin_pos_of_pos_of_lt_pi hϕ.1 <| hϕ.2.trans_le inf_le_right

theorem LambertW.continuousOn_solutionNormWAux {s : Set ℝ} (hs : ∀ x ∈ s, sin x ≠ 0) :
    ContinuousOn (solutionNormWAux θ) s :=
  continuous_const.sub continuous_id |>.continuousOn |>.div continuous_sin.continuousOn hs

theorem LambertW.continuousOn_solutionNormZAux {s : Set ℝ} (hs : ∀ x ∈ s, sin x ≠ 0) :
    ContinuousOn (solutionNormZAux θ) s :=
  letI h1 := continuousOn_solutionNormWAux hs
  h1.mul (h1.mul continuous_cos.continuousOn).rexp

theorem LambertW.hasDerivAt_solutionNormWAux (θ : ℝ) (hs : sin ϕ ≠ 0) :
    HasDerivAt (solutionNormWAux θ) (-(sin ϕ + (θ - ϕ) * cos ϕ) / sin ϕ ^ 2) ϕ := by
  refine hasDerivAt_id ϕ |>.const_sub θ |>.div (hasDerivAt_sin ϕ) hs |>.congr_deriv ?_
  simp only [id_eq, field, neg_add, SubNegMonoid.sub_eq_add_neg]

theorem LambertW.deriv_solutionNormWAux {ϕ : ℝ} (hs : sin ϕ ≠ 0) :
    deriv (solutionNormWAux θ) ϕ = -(sin ϕ + (θ - ϕ) * cos ϕ) / sin ϕ ^ 2 :=
  hasDerivAt_solutionNormWAux θ hs |>.deriv

theorem LambertW.deriv_solutionNormZAux_neg {ϕ : ℝ} (hϕ : ϕ ∈ Ioo 0 (min θ π)) :
    deriv (solutionNormZAux θ) ϕ < 0 := by
  have hs₀ : 0 < sin ϕ := sin_pos_of_mem_Ioo_inf_pi hϕ
  have : DifferentiableAt ℝ (solutionNormWAux θ) ϕ :=
    (hasDerivAt_solutionNormWAux θ hs₀.ne').differentiableAt
  have hderiv : deriv (solutionNormZAux θ) ϕ = -rexp (solutionNormWAux θ ϕ * cos ϕ) *
      ((sin ϕ + (θ - ϕ) * cos ϕ) ^ 2 / sin ϕ ^ 3 + (θ - ϕ) ^ 2 / sin ϕ) := by
    unfold solutionNormZAux
    rw [deriv_fun_mul this (by fun_prop), _root_.deriv_exp (by fun_prop),
      deriv_fun_mul (by fun_prop) differentiableAt_cos, deriv_cos,
      deriv_solutionNormWAux hs₀.ne',
      ← div_mul_cancel₀ (solutionNormWAux θ ϕ) hs₀.ne', solutionNormWAux]
    field_simp
    ring
  rw [hderiv, neg_mul, Left.neg_neg_iff]
  have hθϕ : 0 < θ - ϕ := sub_pos.mpr <| hϕ.right.trans_le inf_le_left
  positivity

theorem LambertW.strictAntiOn_solutionNormZAux :
    StrictAntiOn (solutionNormZAux θ) (Ioo 0 (min θ π)) :=
  strictAntiOn_of_deriv_neg (convex_Ioo 0 (min θ π))
    (continuousOn_solutionNormZAux fun _ hx => sin_pos_of_mem_Ioo_inf_pi hx |>.ne')
    fun _ hϕ => deriv_solutionNormZAux_neg (by rwa [interior_Ioo] at hϕ)

theorem LambertW.injOn_solutionNormZAux (θ : ℝ) :
    InjOn (solutionNormZAux θ) (Ioo 0 (min θ π)) :=
  strictAntiOn_solutionNormZAux.injOn

theorem LambertW.tendsto_solutionNormWAux_nhdsGT_zero (hθ : 0 < θ) :
    Tendsto (solutionNormWAux θ) (𝓝[>] 0) atTop :=
  continuous_const.sub continuous_id |>.tendsto 0 |>.mono_left nhdsWithin_le_nhds
    |>.pos_mul_atTop (sub_pos.mpr hθ) <| tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsGT_zero

theorem LambertW.tendsto_solutionNormWAux_nhdsLT_pi (hθ : π < θ) :
    Tendsto (solutionNormWAux θ) (𝓝[<] π) atTop :=
  continuous_const.sub continuous_id |>.tendsto π |>.mono_left nhdsWithin_le_nhds
    |>.pos_mul_atTop (sub_pos.mpr hθ) <| tendsto_inv_nhdsGT_zero.comp tendsto_sin_nhdsLT_pi

theorem LambertW.tendsto_solutionNormWAux_pi_nhdsLT_pi :
    Tendsto (solutionNormWAux π) (𝓝[<] π) (𝓝 1) := by
  unfold solutionNormWAux
  have : Tendsto (fun ϕ : ℝ => π - ϕ) (𝓝[<] π) (𝓝[>] 0) :=
    sub_self π ▸ le_of_eq (Filter.map_subLeft_nhdsLT (c := π) (a := π))
  simpa [Function.comp_def] using tendsto_div_sin_nhdsGT_zero.comp this

theorem LambertW.tendsto_solutionNormZAux_nhdsGT_zero (hθ : 0 < θ) :
    Tendsto (solutionNormZAux θ) (𝓝[>] 0) atTop := by
  refine tendsto_atTop_mono' (𝓝[>] 0) ?_ <| tendsto_solutionNormWAux_nhdsGT_zero hθ
  filter_upwards [Ioo_mem_nhdsGT (a := min θ (π / 2)) (by grind [pi_pos])] with ϕ hϕ
  have hrϕ : 0 ≤ solutionNormWAux θ ϕ := div_nonneg (by grind) (by grind [sin_pos_of_pos_of_lt_pi])
  exact le_mul_of_one_le_right hrϕ <| one_le_exp <| mul_nonneg hrϕ <|
    cos_pos_of_mem_Ioo ⟨by grind [pi_pos], hϕ.right.trans_le inf_le_right⟩ |>.le

theorem LambertW.tendsto_solutionNormZAux_nhdsLT_self (hθ1 : 0 < θ) (hθ2 : θ < π) :
    Tendsto (solutionNormZAux θ) (𝓝[<] θ) (𝓝 0) := by
  have : ContinuousAt (solutionNormZAux θ) θ := by
    unfold solutionNormZAux solutionNormWAux
    fun_prop (disch := exact sin_pos_of_pos_of_lt_pi hθ1 hθ2 |>.ne')
  simpa [solutionNormZAux, solutionNormWAux] using this.tendsto.mono_left nhdsWithin_le_nhds

theorem LambertW.tendsto_solutionNormZAux_nhdsLT_pi (hθ : π < θ) :
    Tendsto (solutionNormZAux θ) (𝓝[<] π) (𝓝 0) := by
  apply squeeze_zero' (g := fun ϕ => solutionNormWAux θ ϕ * rexp (-(solutionNormWAux θ ϕ) / 2))
  · filter_upwards [Ioo_mem_nhdsLT pi_pos] with x hx using
      mul_nonneg (div_nonneg (by grind) (by grind [sin_pos_of_pos_of_lt_pi])) (exp_nonneg _)
  · -- On `(π - π / 3, π)` we have `cos ϕ ≤ cos (π - π / 3) = -(1 / 2)`;
    -- the point is written as `π - π / 3` (not `2 / 3 * π`) so that `cos_pi_sub` applies.
    filter_upwards [Ioo_mem_nhdsLT (a := π - π / 3) (by grind [pi_pos])] with ϕ hϕ
    have hr : 0 ≤ solutionNormWAux θ ϕ := div_nonneg (by grind [hϕ.right]) <| le_of_lt <|
      sin_pos_of_pos_of_lt_pi (by grind [pi_pos, hϕ.left]) hϕ.right
    have hcos : cos ϕ ≤ -(1 / 2) := by
      grw [cos_le_cos_of_nonneg_of_le_pi (by grind) hϕ.right.le hϕ.left.le,
        cos_pi_sub, cos_pi_div_three]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by nlinarith)) hr
  · exact tendsto_mul_exp_neg_div_two_atTop.comp (tendsto_solutionNormWAux_nhdsLT_pi hθ)

theorem LambertW.tendsto_solutionNormZAux_nhdsLT_inf_pi (hθ1 : θ ≠ π) (hθ2 : 0 < θ) :
    Tendsto (solutionNormZAux θ) (𝓝[<] (min θ π)) (𝓝 0) := by
  rcases le_or_gt π θ with hθ' | hθ'
  · rw [min_eq_right hθ']
    exact tendsto_solutionNormZAux_nhdsLT_pi <| lt_of_le_of_ne hθ' <| Ne.symm hθ1
  · simpa [min_eq_left_of_lt hθ'] using tendsto_solutionNormZAux_nhdsLT_self hθ2 hθ'

theorem LambertW.tendsto_solutionNormZAux_pi_nhdsLT_pi :
    Tendsto (solutionNormZAux π) (𝓝[<] π) (𝓝 (rexp 1)⁻¹) := by
  unfold solutionNormZAux
  simpa [exp_neg] using tendsto_solutionNormWAux_pi_nhdsLT_pi.mul <|
    continuous_exp.tendsto (1 * -1) |>.comp <| tendsto_solutionNormWAux_pi_nhdsLT_pi.mul <|
      tendsto_nhds_of_tendsto_nhdsWithin tendsto_cos_nhdsLT_pi

theorem LambertW.existsUnique_solutionNormZAux_pi (hρ : (rexp 1)⁻¹ < ρ) :
    ∃! ϕ ∈ Ioo 0 π, solutionNormZAux π ϕ = ρ := by
  obtain ⟨φ, hφ, hφρ⟩ : ∃ φ ∈ Ioo 0 π, solutionNormZAux π φ = ρ :=
    isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr (Ioo_mem_nhdsLT pi_pos)) (le_principal_iff.mpr (Ioo_mem_nhdsGT pi_pos))
      (continuousOn_solutionNormZAux fun x hx => sin_pos_of_mem_Ioo hx |>.ne')
      tendsto_solutionNormZAux_pi_nhdsLT_pi (tendsto_solutionNormZAux_nhdsGT_zero pi_pos) hρ
  exact ⟨φ, ⟨hφ, hφρ⟩, fun φ' hφ' => (min_self π ▸ injOn_solutionNormZAux π)
    hφ'.left hφ (hφ'.right.trans hφρ.symm)⟩

theorem LambertW.existsUnique_solutionNormZAux (hθ1 : θ ≠ π) (hθ2 : 0 < θ) (hρ : 0 < ρ) :
    ∃! ϕ ∈ Ioo 0 (min θ π), solutionNormZAux θ ϕ = ρ := by
  obtain ⟨ϕ, hϕ⟩ : ∃ ϕ ∈ Ioo 0 (min θ π), solutionNormZAux θ ϕ = ρ :=
    isPreconnected_Ioo.intermediate_value_Ioi
      (le_principal_iff.mpr <| Ioo_mem_nhdsLT <| lt_min hθ2 pi_pos)
      (le_principal_iff.mpr <| Ioo_mem_nhdsGT <| lt_min hθ2 pi_pos)
      (continuousOn_solutionNormZAux fun x hx => sin_pos_of_mem_Ioo_inf_pi hx |>.ne')
      (tendsto_solutionNormZAux_nhdsLT_inf_pi hθ1 hθ2) (tendsto_solutionNormZAux_nhdsGT_zero hθ2) hρ
  exact ⟨ϕ, hϕ, fun _ hϕ' => by grind [injOn_solutionNormZAux θ, InjOn]⟩

end Real

namespace Complex

theorem arg_mul_exp_ofReal_mul_I (hρ : 0 < ρ) (hϕ : ϕ ∈ Ioc (-π) π) :
    ((ρ : ℂ) * cexp (ϕ * I)).arg = ϕ := by
  grind [arg_ofReal_mul hρ, arg_exp_mul_I, toIocMod_eq_self]

theorem LambertW.existsUnique_aux (hθ : 0 < θ) (hρ : 0 < ρ)
    (H : ∃! ϕ ∈ Ioo 0 (min θ π), (θ - ϕ) / Real.sin ϕ *
      rexp ((θ - ϕ) / Real.sin ϕ * Real.cos ϕ) = ρ) :
    ∃! w : ℂ, (w.arg ≠ π ∧ w.arg + w.im = θ) ∧ w * cexp w = ρ * cexp (θ * I) := by
  set r : ℝ → ℝ := fun ϕ => (θ - ϕ) / Real.sin ϕ with hr
  obtain ⟨ϕ, ⟨hϕ, hrρ⟩, Huniq⟩ := H
  have hsin : ∀ ϕ ∈ Ioo 0 (min θ π), 0 < Real.sin ϕ := fun _ hϕ =>
    Real.sin_pos_of_pos_of_lt_pi hϕ.left <| hϕ.right.trans_le inf_le_right
  have hsϕ : 0 < Real.sin ϕ := hsin ϕ hϕ
  have hϕπ : ϕ < π := hϕ.2.trans_le inf_le_right
  have hrsin : r ϕ * Real.sin ϕ = θ - ϕ := div_mul_cancel₀ _ hsϕ.ne'
  have hr₀ : 0 < r ϕ := div_pos (by linarith [hϕ.2.trans_le (inf_le_left (a := θ) (b := π))]) hsϕ
  have hϕ : ϕ ∈ Ioc (-π) π := ⟨by linarith [pi_pos, hϕ.left], hϕπ.le⟩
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
      rwa [hr, eq_div_iff (hsin _ hargmem).ne', norm_mul_sin_arg w', eq_sub_iff_add_eq']
    have hρ' : r w'.arg * rexp (r w'.arg * Real.cos w'.arg) = ρ := by
      apply congrArg norm at hw'ρ
      rw [norm_mul, norm_exp, ← norm_mul_cos_arg, hw'r] at hw'ρ
      simpa [norm_exp, norm_real, abs_of_pos hρ] using hw'ρ
    rw [← norm_mul_exp_arg_mul_I w', hw'r, Huniq w'.arg ⟨hargmem, hρ'⟩]

theorem LambertW.existsUnique_arg_add_im_eq_of_pos (hθ1 : θ ≠ π) (hθ2 : 0 < θ)
    (hρ : 0 < ρ) : ∃! w : ℂ, w.arg + w.im = θ ∧ w * cexp w = ρ * cexp (θ * I) := by
  refine (existsUnique_congr fun w => and_congr_left fun _ =>
    and_iff_right_of_imp fun h1 h => ?_).mp <| LambertW.existsUnique_aux hθ2 hρ <|
      Real.LambertW.existsUnique_solutionNormZAux hθ1 hθ2 hρ
  exact hθ1 <| h1 ▸ arg_add_im_eq_pi_of_arg_eq_pi h

public theorem LambertW.existsUnique_arg_add_im_eq_pi (hρ : (rexp 1)⁻¹ < ρ) :
    ∃! w : ℂ, w.arg + w.im = π ∧ w * cexp w = ρ * cexp (π * I) ∧ w.im > 0 := by
  refine (existsUnique_congr fun w => ⟨fun ⟨⟨hne, h1⟩, h2⟩ => ?_, fun ⟨h1, h2, h3⟩ => ?_⟩).mp <|
    existsUnique_aux pi_pos (inv_pos.mpr (Real.exp_pos 1) |>.trans hρ) <|
      (min_self π).symm ▸ Real.LambertW.existsUnique_solutionNormZAux_pi hρ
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
    refine ⟨x, ⟨by simp [arg_eq_zero_iff, hx.left.le],
      Complex.ext (by simp [exp_ofReal_re, hx]) (by simp)⟩, fun x' ⟨hx'1, hx'2⟩ => ?_⟩
    have him : x'.im = 0 := by grind [arg_neg_iff]
    rw [Complex.ext (z := x') (w := x'.re) rfl him] at hx'2 ⊢
    rw [← ofReal_exp, ← ofReal_mul, ofReal_inj] at hx'2
    have : 0 < x'.re := by grind [arg_eq_zero_iff]
    rw [H x'.re ⟨this.le, hx'2⟩]
  · exact existsUnique_arg_add_im_eq_of_pos hθ1 hθ' hρ

end Complex

end Solve

end LambertWAux

-- Imports can be reduced:
--   public import Mathlib.Analysis.SpecialFunctions.Complex.Log

-- import Mathlib.Analysis.SpecialFunctions.Log.Monotone
-- public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
-- #min_imports
