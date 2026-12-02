/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.LambertW.Domain
public import Mathlib.Analysis.SpecialFunctions.LambertW.FileName

/-!
TODO doc
-/

noncomputable section

namespace Complex

open Real Set Filter Topology

open scoped ComplexConjugate

variable {k : ℤ} {x z w : ℂ}

namespace LambertW

section LambertWRangeDomain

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
  apply lt_of_le_of_ne <| arg_nonneg_iff.mp <| le_of_lt <| arg_pos_of_arg_add_im_pos <| hw2 ▸ pi_pos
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
    simp [mem_reProdIm, exp_re, exp_im, nh.right, mul_neg_iff, Real.exp_pos w.re, LT.lt.not_gt]
    grind
  refine ⟨hw.left, lt_of_le_of_ne hw.right fun nh => ?_⟩
  have : (w * cexp w).arg = w.arg + w.im - ↑(-1 : ℤ) * (2 * π) :=
    arg_mul_exp_eq_of_mem (x := w) (i := -1) (fun nh => by simp [nh, pi_pos.not_ge] at hw)
      (by simp [nh, field]; norm_num)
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
  have : (w * cexp w).arg = w.arg + w.im - ↑(-1 : ℤ) * (2 * π) :=
    arg_mul_exp_eq_of_mem (x := w) (i := -1)
    (fun nh => by simp [mem_reProdIm, nh] at hz) (by grind)
  rw [arg_eq_pi_iff (z := w * cexp w) |>.mpr <| by grind [mem_reProdIm.mp hz]] at this
  replace : w.im = 0 := im_eq_zero_of_arg_add_im_eq_neg_pi_of_mul_exp_mem (by grind) hz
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
      w * cexp w = ↑‖z‖ * cexp (↑π * I) ∧ w.im > 0 := existsUnique_arg_add_im_eq_pi hρ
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

theorem existsUnique_mem_range_zero (z : ℂ) :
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
        arg_ofReal_of_neg <| neg_neg_iff_pos.mpr <| Real.exp_pos _]

/-- The `w` is `W_ k z`, see also `Complex.lambertW`,
`Complex.lambertW_mul_exp_lambertW_of_mem_domain` and `Complex.eq_lambertW_of_eq_mul_exp`. -/
public theorem existsUnique_mem_range_mul_exp_eq (hz : z ∈ domain k) :
    ∃! w ∈ range k, w * cexp w = z := by
  rcases (show k = 0 ∨ k = -1 ∨ (k ≠ 0 ∧ k ≠ -1) by tauto) with rfl | rfl | ⟨hk, hk'⟩
  exacts [existsUnique_mem_range_zero z,
    existsUnique_mem_range_neg_one (by rwa [domain_of_ne_zero (by decide)] at hz),
    existsUnique_mem_range_of_ne hk hk' (by rwa [domain_of_ne_zero hk] at hz)]

--  Public theorems about bijectivity.

public theorem mul_exp_mem_domain (hw : w ∈ range k) : w * cexp w ∈ domain k := by
  grind [domain, ne_zero_of_mem_range, exp_ne_zero]

public theorem image_mul_exp_range :
    (fun w => w * cexp w) '' range k = domain k :=
  eq_of_subset_of_subset (image_subset_iff.mpr fun _ hw => mul_exp_mem_domain hw)
    fun _ hz => (existsUnique_mem_range_mul_exp_eq hz).exists

public theorem mapsTo_mul_exp_range :
    MapsTo (fun w => w * cexp w) (range k) (domain k) := fun _ hw => mul_exp_mem_domain hw

public theorem injOn_mul_exp_range :
    InjOn (fun w => w * cexp w) (range k) := by
  intro w₁ hw₁ w₂ hw₂ (h : w₁ * cexp w₁ = w₂ * cexp w₂)
  exact (existsUnique_mem_range_mul_exp_eq (mul_exp_mem_domain hw₁)).unique ⟨hw₁, rfl⟩ ⟨hw₂, h.symm⟩

public theorem surjOn_mul_exp_range :
    SurjOn (fun w => w * cexp w) (range k) (domain k) := by
  simpa only [← image_mul_exp_range] using surjOn_image _ _

/-- `w => w * exp w` is a bijection from `range k` onto `domain k`. -/
public theorem bijOn_mul_exp_range_domain :
    BijOn (fun w => w * cexp w) (range k) (domain k) :=
  ⟨mapsTo_mul_exp_range, injOn_mul_exp_range, surjOn_mul_exp_range⟩

end LambertWRangeDomain

end LambertW

end Complex
