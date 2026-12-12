/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.LambertW.Domain

import Mathlib.Analysis.SpecialFunctions.LambertW.Solvability
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Bijectivity of `w ↦ w * cexp w` on the branches of the Lambert W function

This file proves that `fun w => w * cexp w` is a bijection from `Complex.LambertW.range k` onto
`Complex.LambertW.domain k`, i.e., every point of the domain of a branch has a unique preimage
in its range.

## Implementation notes

To prove the bijectivity, we first handle seven basic cases and then combine them to obtain the
cases `k = 0`, `k = -1`, and `k ≠ 0, -1`, from which the general result follows.

The seven basic cases are:
* `w = 0` ↔ `z = 0`, the trivial case
* `w ∈ [-1, 0)` ↔ `z ∈ [-1 / e, 0)`, `W₀` on ℝ
* `w.arg + w.im = π ∧ w.im > 0`, where `z ∈ (-∞, -1 / e)`, the upper boundary of range of `W₀`
* `w ∈ (-∞, -1]` ↔ `z ∈ [-1 / e, 0)`, `W₋₁` on ℝ
* `w.arg + w.im = -π`, where `z ∈ (-∞, -1 / e)`, the lower boundary of range of `W₀`
* `w.arg + w.im = (2 * k + 1) * π ∧ k ≠ 0, -1` ↔ `z ∈ (-∞, 0)`, with `w` on the
  boundary of the range
* `w.arg + w.im ∈ Ioo ((2 * k - 1) * π) ((2 * k + 1) * π) ∧ w ≠ 0 ∧ k ≠ 0, -1` ↔
  `z ∈ Complex.slitPlane`, with `w` in the interior of range

-/

noncomputable section

namespace Complex.LambertW

open Real Set Filter Topology

open scoped ComplexConjugate

variable {k i : ℤ} {x z w : ℂ}

theorem add_log_im : (x + x.log).im = x.arg + x.im := by
  simp [log, add_comm]

theorem arg_mul_exp_eq_of_mem (hx : x ≠ 0)
    (h : x.arg + x.im ∈ Ioc ((2 * i - 1) * π) ((2 * i + 1) * π)) :
    (x * cexp x).arg = x.arg + x.im - i * (2 * π) := by
  rw [arg_mul_eq_toIocMod hx (exp_ne_zero x), arg_exp, ← self_sub_toIocDiv_zsmul (b := x.im),
    ← add_sub_assoc, toIocMod_sub_zsmul, toIocMod_eq_iff]
  exact ⟨by grind, i, by ring⟩

theorem mul_exp_mem_of_arg_add_im_eq
    (hw : w.arg + w.im ∈ Ioc ((2 * i - 1) * π) ((2 * i + 1) * π))
    (hz : w * cexp w ∈ Iio 0 ×ℂ {0}) : w.arg + w.im = (2 * i + 1) * π := by
  grind [arg_mul_exp_eq_of_mem (fun h => by simp [h, mem_reProdIm] at hz) hw, arg_eq_pi_iff.mpr hz]

theorem mul_exp_eq_of_arg_add_im_eq (hx : x ≠ 0) (h : x.arg + x.im = (2 * i + 1) * π) :
    x * cexp x = -rexp (x + log x).re := by
  nth_rw 1 [← exp_log hx, ← exp_add, ← add_comm]
  apply Complex.ext
  · rw [exp_re, add_log_im, h, add_mul, one_mul, mul_comm 2, mul_assoc]
    rw_mod_cast [Real.cos_int_mul_two_pi_add_pi i]
    rw [mul_neg_one]
  · rw_mod_cast [exp_im, add_log_im, h, Real.sin_int_mul_pi (2 * i + 1), mul_zero]

theorem mem_slitPlane_of_notMem (hz : z ≠ 0) (hz' : z ∉ Iio 0 ×ℂ {0}) :
    z ∈ Complex.slitPlane := by
  simp [mem_slitPlane_iff, mem_reProdIm, Complex.ext_iff] at hz hz' ⊢
  grind

/-- If `w.arg + w.im = π` and `w * exp w ∈ [-(exp 1)⁻¹, 0)`, then `w` is real. -/
theorem im_eq_zero_of_arg_add_im_eq_pi_of_mul_exp_mem {w : ℂ}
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
    have : Real.sin (w.im - 2 * π) ≤ 0 := sin_nonpos_of_nonpos_of_neg_pi_le
      (by linarith [neg_pi_lt_arg w]) (by linarith)
    grind [Real.sin_sub_two_pi]
  have him2 : w.im * Real.cos w.im < Real.sin w.im := by
    rcases lt_or_ge w.im (π / 2) with h | h
    · have hc : 0 < Real.cos w.im := cos_pos_of_mem_Ioo ⟨by linarith, h⟩
      simpa [Real.tan_eq_sin_div_cos, hc.ne'] using mul_lt_mul_of_pos_right (lt_tan nh h) hc
    · grw [cos_nonpos_of_pi_div_two_le_of_le h (by linarith), mul_zero, hsin]
  have H : -1 < (w + log w).re := by
    rw [add_re, log_re, ← hnormcos, hnorm]
    have h1 : -1 < -(w.im * Real.cos w.im / Real.sin w.im) :=
      neg_lt_neg <| div_lt_one hsin |>.mpr him2
    have h2 : 0 < Real.log ‖w‖ :=
      log_pos (by simpa [hnorm, one_lt_div hsin] using sin_lt nh)
    linear_combination (norm := (field_simp; ring_nf)) h1 + h2
    nth_rw 3 [← hnormsin]
    simp [field, hsin.ne']
  rw [mul_exp_eq_of_arg_add_im_eq (i := 0) hw₀ (by grind), neg_re, ofReal_re,
    ← Real.exp_neg, neg_le_neg_iff] at hzre1
  exact False.elim <| H.not_ge <| exp_le_exp.mp hzre1

theorem arg_add_im_mem_Ioo_of_mem_range_zero_of_mul_exp_mem
    (hw : w ∈ range 0) (hz : w * cexp w ∈ Complex.slitPlane) :
    w.arg + w.im ∈ Ioo (-π) π := by
  refine ⟨hw.left.left, lt_of_le_of_ne hw.left.right
    fun nh => mem_slitPlane_iff_arg.mp hz |>.left ?_⟩
  grind [arg_mul_exp_eq_of_mem (x := w) (i := 0) (by aesop) (by simpa using hw.left)]

theorem arg_add_im_eq_pi_of_mem_range_zero
    (hw1 : w ∈ range 0) (hz : w * cexp w ∈ Iio 0 ×ℂ {0}) :
    w.arg + w.im = π := by
  grind [mul_exp_mem_of_arg_add_im_eq (w := w) (i := 0) (by simpa using hw1.left)]

theorem im_pos_of_arg_add_im_eq_pi_of_mul_exp_mem
    (hw2 : w.arg + w.im = π) (hz : w * cexp w ∈ Iio (-(rexp 1)⁻¹) ×ℂ {0}) :
    0 < w.im := by
  apply lt_of_le_of_ne <| arg_nonneg_iff.mp <| le_of_lt <|
    by grind [arg_neg_iff, arg_eq_zero_iff, hw2 ▸ pi_pos]
  intro nh
  rw [← nh, add_zero, arg_eq_pi_iff] at hw2
  simp only [mem_reProdIm, mem_Iio, mem_singleton_iff] at hz
  exact hz.left.not_ge (by simpa [nh.symm, exp_re] using neg_exp_one_inv_le_mul_exp w.re)

theorem mem_of_mem_range_zero_of_mul_exp_mem
    (hw1 : w ∈ range 0) (hw2 : w.arg + w.im = π) (hz : w * cexp w ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0}) :
    w ∈ Ico (-1) 0 ×ℂ {0} := by
  have : w.im = 0 := im_eq_zero_of_arg_add_im_eq_pi_of_mul_exp_mem hw2 hz
  rw [this, add_zero, arg_eq_pi_iff] at hw2
  exact ⟨⟨by simpa [hw2, mem_reProdIm] using hw1.right, hw2.left⟩, this⟩

theorem arg_add_im_mem_Ioo_of_mem_range_neg_one_of_mul_exp_notMem
    (hw : w ∈ range (-1)) (hz : w * cexp w ∉ Iio 0 ×ℂ {0}) :
    w.arg + w.im ∈ Ioo (-3 * π) (-π) := by
  replace hw : w.arg + w.im ∈ Ioc (-3 * π) (-π) := by
    apply mem_range_neg_one_iff.mp hw |>.resolve_right fun nh => hz ?_
    simp [mem_reProdIm, exp_re, exp_im, nh.right, mul_neg_iff, exp_pos w.re]
    grind
  refine ⟨hw.left, lt_of_le_of_ne hw.right fun nh => ?_⟩
  have : (w * cexp w).arg = w.arg + w.im - (-1 : ℤ) * (2 * π) :=
    arg_mul_exp_eq_of_mem (x := w) (i := -1)
      (fun nh => by simp [nh, pi_pos.not_ge] at hw) (by grind)
  rw [nh] at this
  conv_rhs at this => ring_nf
  exact hz <| arg_eq_pi_iff.mp this

theorem arg_add_im_mem_Ioc_of_mem_range_neg_one_of_mul_exp_mem
    (hw : w ∈ range (-1)) (hz : w * cexp w ∈ Iio (-(rexp 1)⁻¹) ×ℂ {0}) :
    w.arg + w.im ∈ Ioc (-3 * π) (-π) :=
  mem_range_neg_one_iff.mp hw |>.resolve_right fun nh => absurd hz.left <|
    by simp [exp_im, exp_re, nh, neg_exp_one_inv_le_mul_exp]

theorem mem_Iic_of_mem_range_neg_one_of_mul_exp_mem
    (hw : w ∈ range (-1)) (hz : w * cexp w ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0}) :
    w ∈ Iic (-1) ×ℂ {0} := mem_range_neg_one_iff.mp hw |>.resolve_left fun nh => by
  have : (w * cexp w).arg = w.arg + w.im - (-1 : ℤ) * (2 * π) :=
    arg_mul_exp_eq_of_mem (x := w) (i := -1) (fun nh => by simp [mem_reProdIm, nh] at hz) (by grind)
  rw [arg_eq_pi_iff (z := w * cexp w) |>.mpr <| by grind [mem_reProdIm.mp hz]] at this
  replace : w.im = 0 := by
    rw [← neg_eq_zero, ← conj_im]
    apply im_eq_zero_of_arg_add_im_eq_pi_of_mul_exp_mem ?_ ?_
    · rw [conj_im, arg_conj, ite_eq_right (by grind [arg_eq_pi_iff])]
      grind
    · simp [mem_reProdIm] at hz ⊢
      grind
  grind [arg_mem_Ioc]

--  The seven basic cases (without the trivial one).

theorem existsUnique_eq_pi_mul_exp_eq (hz : z ∈ Iio (-(rexp 1)⁻¹) ×ℂ {0}) :
    ∃! w : ℂ, w.arg + w.im = π ∧ w * cexp w = z ∧ w.im > 0 := by
  have hzre : z.re < 0 := hz.left.trans <| neg_lt_zero.mpr <| by positivity
  have hρ : (rexp 1)⁻¹ < ‖z‖ := by
    simpa [norm_eq_sqrt_sq_add_sq, show z.im = 0 from hz.right,
      sqrt_sq_eq_abs, abs_of_neg hzre, lt_neg] using hz.left
  have hz' : z = ‖z‖ * cexp (π * I) := by
    conv_lhs => rw [← norm_mul_exp_arg_mul_I z, arg_eq_pi_iff.mpr ⟨hzre, hz.right⟩]
  obtain ⟨w, ⟨hw, hwz⟩, H⟩ : ∃! w : ℂ, w.arg + w.im = π ∧
      w * cexp w = ‖z‖ * cexp (π * I) ∧ w.im > 0 := existsUnique_arg_add_im_eq_pi hρ
  exact ⟨w, ⟨hw, hz' ▸ hwz⟩, fun w' ⟨hw', hw'z, hw'im⟩ => H w' ⟨hw', hw'z.trans hz', hw'im⟩⟩

theorem existsUnique_mem_reProdIm_exp_eq {s : Set ℝ}
    (hz : z.im = 0) (H : ∃! t ∈ s, t * rexp t = z.re) :
    ∃! w : ℂ, w ∈ s ×ℂ {0} ∧ w * cexp w = z := by
  obtain ⟨x, ⟨hx1, hx2⟩, H⟩ : ∃! t ∈ s, t * rexp t = z.re := H
  refine ⟨x, ⟨by simpa [mem_reProdIm], ?_⟩, fun w' ⟨hw'1, hw'2⟩ => ?_⟩
  · simpa [Complex.ext_iff, exp_re, hx2] using hz.symm
  · apply Complex.ext (z := w') (w := x) (H w'.re ⟨hw'1.left, ?_⟩) hw'1.right
    simp [← hw'2, exp_re, mem_singleton_iff.mp <| mem_reProdIm.mp hw'1 |>.right]

theorem existsUnique_mem_Ico_exp_eq (hz : z ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0}) :
    ∃! w : ℂ, w ∈ Ico (-1) 0 ×ℂ {0} ∧ w * cexp w = z :=
  existsUnique_mem_reProdIm_exp_eq hz.right <| existsUnique_mem_Ico_mul_exp_eq_of_mem_Ico hz.left

theorem existsUnique_mem_Iic_exp_eq (hz : z ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0}) :
    ∃! w : ℂ, w ∈ Iic (-1) ×ℂ {0} ∧ w * cexp w = z :=
  existsUnique_mem_reProdIm_exp_eq hz.right <| existsUnique_mem_Iic_mul_exp_eq_of_mem_Ico hz.left

theorem existsUnique_eq_neg_pi_mul_exp_eq (hz : z ∈ Iio (-(rexp 1)⁻¹) ×ℂ {0}) :
    ∃! w : ℂ, w.arg + w.im = -π ∧ w * cexp w = z := by
  obtain ⟨w, ⟨hw, hwz, hwim⟩, H⟩ : ∃! w : ℂ, w.arg + w.im = π ∧ w * cexp w = z ∧ w.im > 0 :=
    existsUnique_eq_pi_mul_exp_eq hz
  refine ⟨conj w, ⟨?_, ?_⟩, ?_⟩
  · grind [arg_conj, conj_im, arg_eq_pi_iff]
  · rw [exp_conj, ← map_mul, hwz, conj_eq_iff_im, hz.right]
  · intro w' ⟨hw', hw'z⟩
    rw [← H (conj w') ⟨?_, ?_, ?_⟩, conj_conj]
    · grind [arg_conj, conj_im, arg_eq_pi_iff, pi_pos]
    · rw [exp_conj, ← map_mul, hw'z, conj_eq_iff_im, hz.right]
    · grind [arg_mem_Ioc w', pi_pos, conj_im]

theorem existsUnique_eq_mul_exp_eq (hk : k ≠ 0) (hk' : k ≠ -1) (hz : z ∈ Iio 0 ×ℂ {0}) :
    ∃! w : ℂ, w.arg + w.im = (2 * k + 1) * π ∧ w * cexp w = z := by
  set θ := (2 * k + 1) * π with hθ
  have hθ1 : θ ≠ π := fun nh => hk (by exact_mod_cast (show (k : ℝ) = 0 by grind [pi_pos]))
  have hθ2 : θ ≠ -π := fun nh => hk' (by exact_mod_cast (show (k : ℝ) = -1 by grind [pi_pos]))
  have hargz : z.arg = π := arg_eq_pi_iff.mpr ⟨hz.left, hz.right⟩
  set ρ := ‖z‖
  have hθz : cexp (θ * I) = cexp (z.arg * I) := by
    rw [hθ, hargz, ofReal_mul, ofReal_add, add_mul, add_mul, add_comm, ofReal_mul, ofReal_intCast,
      ofReal_ofNat, mul_comm 2, mul_assoc (k * 2 : ℂ), mul_assoc (k : ℂ), ← mul_assoc 2,
      exp_periodic.int_mul k, ofReal_one, one_mul]
  have hz' : z = ρ * cexp (θ * I) := by rw [← norm_mul_exp_arg_mul_I z, hθz]
  obtain ⟨w, ⟨hw, hwz⟩, H⟩ : ∃! w : ℂ, w.arg + w.im = θ ∧ w * cexp w = ρ * cexp (θ * I) :=
    existsUnique_arg_add_im_eq hθ1 hθ2 <| norm_pos_iff.mpr fun h => by simp [h, mem_reProdIm] at hz
  exact ⟨w, ⟨hw, hz' ▸ hwz⟩, fun w' ⟨hw', hw'z⟩ => H w' ⟨hw', by rw [hw'z, hz']⟩⟩

theorem existsUnique_mem_Ioo_mul_exp_eq (k : ℤ) (hz : z ∈ Complex.slitPlane) :
    ∃! w : ℂ, w.arg + w.im ∈ Ioo ((2 * k - 1) * π) ((2 * k + 1) * π) ∧ w * cexp w = z := by
  set θ := z.arg + k * (2 * π) with hθ
  have hθ' : z.arg ∈ Ioo (-π) π :=
    ⟨arg_mem_Ioc z |>.left, lt_of_le_of_ne (arg_mem_Ioc z |>.right) <| slitPlane_arg_ne_pi hz⟩
  have hθ1 : θ ≠ π := by
    rcases (show k ≤ 0 ∨ k ≥ 1 by lia) with hk | hk <;> [apply ne_of_lt; apply ne_of_gt]
      <;> grw [hθ, hk] <;> grind
  have hθ2 : θ ≠ -π := by
    rcases (show k ≤ -1 ∨ k ≥ 0 by lia) with hk | hk <;> [apply ne_of_lt; apply ne_of_gt]
      <;> grw [hθ, hk] <;> grind
  have hθz : cexp (θ * I) = cexp (z.arg * I) := by
    rw [hθ, ofReal_add, add_mul, ofReal_mul, ofReal_intCast, ofReal_mul, ofReal_ofNat,
      mul_assoc, exp_periodic.int_mul k]
  set ρ := ‖z‖
  have hz' : z = ρ * cexp (θ * I) := by rw [← norm_mul_exp_arg_mul_I z, hθz]
  obtain ⟨w, ⟨hw, hwz⟩, H⟩ : ∃! w : ℂ, w.arg + w.im = θ ∧ w * cexp w = ρ * cexp (θ * I) :=
    existsUnique_arg_add_im_eq hθ1 hθ2 (norm_pos_iff.mpr <| slitPlane_ne_zero hz)
  refine ⟨w, by grind, fun w' ⟨hw', hw'z⟩ => H w' ⟨?_, ?_⟩⟩
  · grind [arg_mul_exp_eq_of_mem (by grind [slitPlane_ne_zero]) ⟨hw'.left, hw'.right.le⟩]
  · exact hw'z.trans hz'

-- Combine basic cases to obtain the cases `k = 0`, `k = -1`, and `k ≠ 0, -1`.

theorem existsUnique_mem_range_zero :
    ∃! w : ℂ, w ∈ range 0 ∧ w * cexp w = z := by
  by_cases hz : z = 0
  · exact ⟨0, ⟨zero_mem_range_zero, by simp [hz]⟩, fun w hw => by simpa [hz] using hw.right⟩
  by_cases hz' : z ∈ Iio 0 ×ℂ {0}
  · rcases lt_or_ge z.re (-(rexp 1)⁻¹) with hz'' | hz''
    · replace hz'' : z ∈ Iio (-(rexp 1)⁻¹) ×ℂ {0} := ⟨hz'', hz'.right⟩
      refine existsUnique_congr ?_ |>.mp (existsUnique_eq_pi_mul_exp_eq hz'')
      grind [mem_range_zero_iff, pi_pos, arg_add_im_eq_pi_of_mem_range_zero,
        im_pos_of_arg_add_im_eq_pi_of_mul_exp_mem]
    · replace hz'' : z ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0} := ⟨⟨hz'', hz'.left⟩, hz'.right⟩
      refine existsUnique_congr ?_ |>.mp (existsUnique_mem_Ico_exp_eq hz'')
      grind [mem_range_zero_iff, mem_reProdIm, arg_eq_pi_iff, pi_pos,
        mem_of_mem_range_zero_of_mul_exp_mem, arg_add_im_eq_pi_of_mem_range_zero]
  · replace hz : z ∈ Complex.slitPlane := mem_slitPlane_of_notMem hz hz'
    refine existsUnique_congr (fun w => ⟨fun hw => ?_, fun ⟨hw, hwz⟩ => ?_⟩) |>.mp <|
      existsUnique_mem_Ioo_mul_exp_eq 0 hz
    · grind [mem_range_zero_iff, arg_eq_pi_iff]
    · exact ⟨by simpa using arg_add_im_mem_Ioo_of_mem_range_zero_of_mul_exp_mem hw (hwz ▸ hz), hwz⟩

theorem existsUnique_mem_range_neg_one (hz : z ≠ 0) :
    ∃! w : ℂ, w ∈ range (-1) ∧ w * cexp w = z := by
  by_cases hz' : z ∈ Iio 0 ×ℂ {0}
  · rcases lt_or_ge z.re (-(rexp 1)⁻¹) with hz'' | hz''
    · replace hz'' : z ∈ Iio (-(rexp 1)⁻¹) ×ℂ {0} := ⟨hz'', hz'.2⟩
      refine existsUnique_congr (fun w => ⟨fun ⟨hw, hwz⟩ => ?_, fun ⟨hw, hwz⟩ => ?_⟩) |>.mp <|
        existsUnique_eq_neg_pi_mul_exp_eq hz''
      · exact ⟨mem_range_neg_one_iff.mpr <| Or.inl ⟨by grind [pi_pos], hw.le⟩, hwz⟩
      · have : w.arg + w.im ∈ Ioc (-3 * π) (-π) :=
          arg_add_im_mem_Ioc_of_mem_range_neg_one_of_mul_exp_mem hw (hwz ▸ hz'')
        exact ⟨by grind [mul_exp_mem_of_arg_add_im_eq (w := w) (i := -1)], hwz⟩
    · replace hz'' : z ∈ Ico (-(rexp 1)⁻¹) 0 ×ℂ {0} := ⟨⟨hz'', hz'.left⟩, hz'.right⟩
      refine existsUnique_congr (fun w => ⟨fun ⟨hw, hwz⟩ => ?_, fun ⟨hw, hwz⟩ => ?_⟩) |>.mp <|
        existsUnique_mem_Iic_exp_eq hz''
      · exact ⟨mem_range_neg_one_iff.mpr <| Or.inr hw, hwz⟩
      · exact ⟨mem_Iic_of_mem_range_neg_one_of_mul_exp_mem hw (hwz ▸ hz''), hwz⟩
  · replace hz : z ∈ Complex.slitPlane := mem_slitPlane_of_notMem hz hz'
    refine existsUnique_congr (fun w => ⟨fun ⟨⟨hwl, hwr⟩, hwz⟩ => ?_, fun ⟨hw, hwz⟩ => ?_⟩) |>.mp <|
      existsUnique_mem_Ioo_mul_exp_eq (-1) hz
    · have : w.arg + w.im ∈ Ioo (-3 * π) (-π) :=
        arg_add_im_mem_Ioo_of_mem_range_neg_one_of_mul_exp_notMem hw (hwz ▸ hz')
      exact ⟨by grind, hwz⟩
    · simp only [Int.reduceNeg, Int.cast_neg, Int.cast_one, mul_neg, mul_one] at hwl hwr
      exact ⟨mem_range_neg_one_iff.mpr <| Or.inl ⟨by grind, by grind⟩, hwz⟩

theorem existsUnique_mem_range_of_ne (hk : k ≠ 0) (hk' : k ≠ -1) (hz : z ≠ 0) :
    ∃! w : ℂ, w ∈ range k ∧ w * cexp w = z := by
  by_cases hz' : z ∈ Iio 0 ×ℂ {0}
  · refine existsUnique_congr (fun w => ⟨fun ⟨hw, hwz⟩ => ?_, fun ⟨hw, hwz⟩ => ?_⟩) |>.mp <|
      existsUnique_eq_mul_exp_eq hk hk' hz'
    · exact ⟨mem_range_iff_of_ne hk hk' |>.mpr ⟨by grind [pi_pos], hw.le⟩, hwz⟩
    · exact ⟨mul_exp_mem_of_arg_add_im_eq (mem_range_iff_of_ne hk hk' |>.mp hw) (hwz ▸ hz'), hwz⟩
  · replace hz : z ∈ Complex.slitPlane := mem_slitPlane_of_notMem hz hz'
    refine existsUnique_congr (fun w => ⟨fun ⟨⟨hwl, hwr⟩, hwz⟩ => ?_, fun ⟨hw, hwz⟩ => ?_⟩) |>.mp <|
      existsUnique_mem_Ioo_mul_exp_eq k hz
    · exact ⟨mem_range_iff_of_ne hk hk' |>.mpr ⟨hwl, hwr.le⟩, hwz⟩
    · have hw' : w.arg + w.im ∈ Ioc ((2 * k - 1) * π) ((2 * k + 1) * π) :=
        mem_range_iff_of_ne hk hk' |>.mp hw
      refine ⟨⟨hw'.left, lt_of_le_of_ne hw'.2 fun h_eq => hz' <| hwz ▸ arg_eq_pi_iff.mp ?_⟩, hwz⟩
      rw [mul_exp_eq_of_arg_add_im_eq (ne_zero_of_mem_range hk hw) h_eq, ← ofReal_neg,
        arg_ofReal_of_neg <| neg_neg_iff_pos.mpr <| exp_pos _]

-- Final theorem about `ExistsUnique`

theorem existsUnique_mem_range_mul_exp_eq (hz : z ∈ domain k) :
    ∃! w ∈ range k, w * cexp w = z := by
  rcases (show k = 0 ∨ k = -1 ∨ (k ≠ 0 ∧ k ≠ -1) by tauto) with rfl | rfl | ⟨hk, hk'⟩
  exacts [existsUnique_mem_range_zero,
    existsUnique_mem_range_neg_one (by rwa [domain_of_ne_zero (by decide)] at hz),
    existsUnique_mem_range_of_ne hk hk' (by rwa [domain_of_ne_zero hk] at hz)]

--  Public theorems about bijectivity.

public theorem mul_exp_mem_domain (hw : w ∈ range k) : w * cexp w ∈ domain k := by
  grind [domain, ne_zero_of_mem_range, exp_ne_zero]

public theorem image_mul_exp_range : (fun w => w * cexp w) '' range k = domain k :=
  eq_of_subset_of_subset (image_subset_iff.mpr fun _ hw => mul_exp_mem_domain hw)
    fun _ hz => (existsUnique_mem_range_mul_exp_eq hz).exists

public theorem mapsTo_mul_exp_range :
    MapsTo (fun w => w * cexp w) (range k) (domain k) :=
  @mul_exp_mem_domain k

public theorem injOn_mul_exp_range :
    InjOn (fun w => w * cexp w) (range k) := by
  intro w₁ hw₁ w₂ hw₂ h
  exact (existsUnique_mem_range_mul_exp_eq (mul_exp_mem_domain hw₁)).unique ⟨hw₁, rfl⟩ ⟨hw₂, h.symm⟩

public theorem surjOn_mul_exp_range :
    SurjOn (fun w => w * cexp w) (range k) (domain k) := by
  simpa only [← image_mul_exp_range] using surjOn_image _ _

/-- `w => w * exp w` is a bijection from `range k` onto `domain k`. -/
public theorem bijOn_mul_exp_range_domain :
    BijOn (fun w => w * cexp w) (range k) (domain k) :=
  ⟨mapsTo_mul_exp_range, injOn_mul_exp_range, surjOn_mul_exp_range⟩

end Complex.LambertW
