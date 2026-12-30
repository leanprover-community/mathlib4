/-
Copyright (c) 2025 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Fabrizio Barroero, Christopher Hoskin
-/
module

public import Mathlib.Analysis.SpecialFunctions.Complex.Log
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Complex

import Mathlib.Analysis.Calculus.Deriv.Linear

/-!
# circleMap

This file defines the circle map $`θ ↦ c + R e^{θi}`, a parametrization of a circle.

## Main definitions

* `circleMap c R`: the exponential map $`θ ↦ c + R e^{θi}`.
* `circlePath c R`: the closed path $`t ↦ c + R e^{2πti}` based at `c + R`.

## Tags
-/

@[expose] public section
noncomputable section circleMap

open Complex Function Metric Real Set Filter

open scoped ComplexConjugate Pointwise

/-- The exponential map $`θ ↦ c + R e^{θi}`. The range of this map is the circle in `ℂ` with center
`c` and radius `|R|`. -/
def circleMap (c : ℂ) (R : ℝ) : ℝ → ℂ := fun θ ↦ c + R * exp (θ * I)

theorem circleMap_def (c : ℂ) (R : ℝ) : circleMap c R = fun (θ : ℝ) ↦ c + R * exp (θ * I) :=
  rfl

@[simp]
theorem circleMap_sub_center (c : ℂ) (R : ℝ) (θ : ℝ) : circleMap c R θ - c = circleMap 0 R θ := by
  simp [circleMap]

theorem circleMap_zero (R θ : ℝ) : circleMap 0 R θ = R * exp (θ * I) := zero_add _

@[simp]
theorem norm_circleMap_zero (R : ℝ) (θ : ℝ) : ‖circleMap 0 R θ‖ = |R| := by simp [circleMap]

@[simp]
theorem nnNorm_circleMap_zero (R : ℝ) (θ : ℝ) : ‖circleMap 0 R θ‖₊ = ‖R‖₊ := by simp [circleMap]

@[deprecated (since := "2026-10-31")] alias nnnorm_circleMap_zero := nnNorm_circleMap_zero

theorem circleMap_notMem_ball (c : ℂ) (R : ℝ) (θ : ℝ) : circleMap c R θ ∉ ball c R := by
  simp [Complex.dist_eq, le_abs_self]

theorem circleMap_ne_mem_ball {c : ℂ} {R : ℝ} {w : ℂ} (hw : w ∈ ball c R) (θ : ℝ) :
    circleMap c R θ ≠ w :=
  (ne_of_mem_of_not_mem hw (circleMap_notMem_ball _ _ _)).symm

theorem circleMap_mem_sphere' (c : ℂ) (R : ℝ) (θ : ℝ) : circleMap c R θ ∈ sphere c |R| := by simp

theorem circleMap_mem_sphere (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    circleMap c R θ ∈ sphere c R := by
  simpa only [abs_of_nonneg hR] using circleMap_mem_sphere' c R θ

theorem circleMap_mem_closedBall (c : ℂ) {R : ℝ} (hR : 0 ≤ R) (θ : ℝ) :
    circleMap c R θ ∈ closedBall c R :=
  sphere_subset_closedBall (circleMap_mem_sphere c hR θ)

theorem norm_circleMap_sub_le (c : ℂ) (R : ℝ) (θ : ℝ) (x : ℂ) :
    ‖circleMap c R θ - x‖ ≤ |R| + dist c x := by
  rw [← dist_eq_norm, ← mem_sphere.1 (circleMap_mem_sphere' c R θ)]
  exact dist_triangle _ _ _

/-- If `w` does not lie on the circle `sphere c |R|`, there is a radius `d > 0` such that all
points of `ball w d` keep distance at least `d` from every point `circleMap c R θ` of the circle. -/
theorem exists_ball_forall_le_norm_circleMap_sub {R : ℝ} {c w : ℂ} (hw : w ∉ sphere c |R|) :
    ∃ d > 0, ∀ x ∈ ball w d, ∀ θ : ℝ, d ≤ ‖circleMap c R θ - x‖ := by
  have hd₀ : 0 < abs (dist w c - |R|) :=
    abs_pos.2 (sub_ne_zero.2 fun h ↦ hw (mem_sphere.2 h))
  refine ⟨abs (dist w c - |R|) / 2, by positivity, fun x hx θ ↦ ?_⟩
  rw [mem_ball] at hx
  have h₁ : dist (circleMap c R θ) c = |R| := mem_sphere.1 (circleMap_mem_sphere' c R θ)
  have h₂ : abs (dist w c - |R|) ≤ dist (circleMap c R θ) w := by
    calc abs (dist w c - |R|) = |dist (circleMap c R θ) c - dist w c| := by rw [h₁, abs_sub_comm]
      _ ≤ dist (circleMap c R θ) w := abs_dist_sub_le _ _ _
  have h₃ := dist_triangle (circleMap c R θ) x w
  rw [← dist_eq_norm]
  linarith

@[simp]
theorem circleMap_eq_center_iff {c : ℂ} {R : ℝ} {θ : ℝ} : circleMap c R θ = c ↔ R = 0 := by
  simp [circleMap, Complex.exp_ne_zero]

@[simp]
theorem circleMap_zero_radius (c : ℂ) : circleMap c 0 = const ℝ c :=
  funext fun _ ↦ circleMap_eq_center_iff.2 rfl

theorem circleMap_ne_center {c : ℂ} {R : ℝ} (hR : R ≠ 0) {θ : ℝ} : circleMap c R θ ≠ c :=
  mt circleMap_eq_center_iff.1 hR

lemma circleMap_zero_mul (R₁ R₂ θ₁ θ₂ : ℝ) :
    (circleMap 0 R₁ θ₁) * (circleMap 0 R₂ θ₂) = circleMap 0 (R₁ * R₂) (θ₁ + θ₂) := by
  simp only [circleMap_zero, ofReal_mul, ofReal_add, add_mul, Complex.exp_add]
  ring

lemma circleMap_zero_div (R₁ R₂ θ₁ θ₂ : ℝ) :
    (circleMap 0 R₁ θ₁) / (circleMap 0 R₂ θ₂) = circleMap 0 (R₁ / R₂) (θ₁ - θ₂) := by
  simp only [circleMap_zero, ofReal_div, ofReal_sub, sub_mul, Complex.exp_sub]
  ring

lemma circleMap_zero_inv (R θ : ℝ) : (circleMap 0 R θ)⁻¹ = circleMap 0 R⁻¹ (-θ) := by
  simp [circleMap_zero, Complex.exp_neg, mul_comm]

lemma circleMap_zero_pow (n : ℕ) (R θ : ℝ) :
    (circleMap 0 R θ) ^ n = circleMap 0 (R ^ n) (n * θ) := by
  simp [circleMap_zero, mul_pow, ← Complex.exp_natCast_mul, ← mul_assoc]

lemma circleMap_zero_zpow (n : ℤ) (R θ : ℝ) :
    (circleMap 0 R θ) ^ n = circleMap 0 (R ^ n) (n * θ) := by
  simp [circleMap_zero, mul_zpow, ← Complex.exp_intCast_mul, ← mul_assoc]

lemma conj_circleMap_zero (r θ : ℝ) :
    conj (circleMap 0 r θ) = circleMap 0 r (-θ) := by
  simp [circleMap_zero, ← exp_conj]

lemma conj_circleMap (c : ℂ) (r θ : ℝ) :
    conj (circleMap c r θ) = circleMap (conj c) r (-θ) :=
  sub_left_injective (b := conj c) <| by simp [← map_sub, conj_circleMap_zero]

lemma circleMap_zero_re (r θ : ℝ) : (circleMap 0 r θ).re = r * Real.cos θ := by
  simp [circleMap_zero]

lemma circleMap_zero_im (r θ : ℝ) : (circleMap 0 r θ).im = r * Real.sin θ := by
  simp [circleMap_zero]

@[simp] lemma circleMap_zero_norm_arg (z : ℂ) : circleMap 0 ‖z‖ z.arg = z := by
  rw [circleMap_zero, norm_mul_exp_arg_mul_I]

/--
Law of cosines for the chord between two points `circleMap c r θ` and `circleMap c s φ`.
-/
lemma norm_circleMap_sub_circleMap_sq (c : ℂ) (r s θ φ : ℝ) :
    ‖circleMap c r θ - circleMap c s φ‖ ^ 2 =
      r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - φ) := by
  suffices ‖circleMap 0 r θ - circleMap 0 s φ‖ ^ 2 = r ^ 2 + s ^ 2 - 2 * r * s * Real.cos (θ - φ) by
    simpa [circleMap] using this ..
  rw [← normSq_eq_norm_sq, normSq_sub, conj_circleMap_zero]
  simp [circleMap_zero_mul, circleMap_zero_re, normSq_eq_norm_sq, sub_eq_add_neg, mul_assoc]

/--
Points of the circle `circleMap 0 r` keep distance at least `r * |sin ((θ - arg a) / 2)|` from any
point `a`. The bound is sharp: equality holds for `a = 0` and `θ = π`.
-/
theorem mul_abs_sin_le_norm_circleMap_zero_sub (r θ : ℝ) (a : ℂ) :
    r * |Real.sin ((θ - a.arg) / 2)| ≤ ‖circleMap 0 r θ - a‖ := by
  obtain hr | hr := le_total r 0
  · exact (mul_nonpos_of_nonpos_of_nonneg hr (abs_nonneg _)).trans (norm_nonneg _)
  refine le_of_pow_le_pow_left₀ two_ne_zero (norm_nonneg _) ?_
  conv_rhs => rw [← circleMap_zero_norm_arg a, norm_circleMap_sub_circleMap_sq]
  rw [mul_pow, sq_abs, Real.sin_sq_eq_half_sub, mul_div_cancel₀ _ two_ne_zero]
  nlinarith [Real.cos_le_one (θ - a.arg), Real.neg_one_le_cos (θ - a.arg), norm_nonneg a,
    sq_nonneg (r - ‖a‖), mul_nonneg hr (norm_nonneg a)]

@[simp]
theorem circleMap_apply_zero (c : ℂ) (R : ℝ) : circleMap c R 0 = c + R := by
  simp [circleMap]

@[simp]
lemma circleMap_pi_div_two (c : ℂ) (R : ℝ) : circleMap c R (π / 2) = c + R * I := by
  simp [circleMap]

@[simp]
lemma circleMap_neg_pi_div_two (c : ℂ) (R : ℝ) : circleMap c R (-π / 2) = c - R * I := by
  simp [circleMap, sub_eq_add_neg]

@[simp]
lemma circleMap_pi (c : ℂ) (R : ℝ) : circleMap c R π = c - R := by
  simp [circleMap, sub_eq_add_neg]

@[simp]
lemma circleMap_neg_pi (c : ℂ) (R : ℝ) : circleMap c R (-π) = c - R := by
  simp [circleMap, sub_eq_add_neg]

@[simp]
lemma circleMap_two_pi (c : ℂ) (R : ℝ) : circleMap c R (2 * π) = c + R := by
  simp [circleMap]

/-- `circleMap` is `2π`-periodic. -/
theorem periodic_circleMap (c : ℂ) (R : ℝ) : Periodic (circleMap c R) (2 * π) := fun θ ↦ by
  simp [circleMap, add_mul, exp_periodic _]

theorem Set.Countable.preimage_circleMap {s : Set ℂ} (hs : s.Countable) (c : ℂ) {R : ℝ}
    (hR : R ≠ 0) : (circleMap c R ⁻¹' s).Countable :=
  show (((↑) : ℝ → ℂ) ⁻¹' ((· * I) ⁻¹'
      (exp ⁻¹' ((R * ·) ⁻¹' ((c + ·) ⁻¹' s))))).Countable from
    (((hs.preimage (add_right_injective _)).preimage <|
      mul_right_injective₀ <| ofReal_ne_zero.2 hR).preimage_cexp.preimage <|
        mul_left_injective₀ I_ne_zero).preimage ofReal_injective

lemma circleMap_eq_circleMap_iff {a b R : ℝ} (c : ℂ) (h_R : R ≠ 0) :
    circleMap c R a = circleMap c R b ↔ ∃ (n : ℤ), a * I = b * I + n * (2 * π * I) := by
  have : circleMap c R a = circleMap c R b ↔ (exp (a * I)).arg = (exp (b * I)).arg := by
    simp [circleMap, ext_norm_arg_iff, h_R]
  simp [this, arg_eq_arg_iff, exp_eq_exp_iff_exists_int]

lemma eq_of_circleMap_eq {a b R : ℝ} {c : ℂ} (h_R : R ≠ 0) (h_dist : |a - b| < 2 * π)
    (h : circleMap c R a = circleMap c R b) : a = b := by
  rw [circleMap_eq_circleMap_iff c h_R] at h
  obtain ⟨n, hn⟩ := h
  simp only [show n * (2 * π * I) = (n * 2 * π) * I by ring, ← add_mul, mul_eq_mul_right_iff,
    I_ne_zero, or_false] at hn
  norm_cast at hn
  simp only [hn, Int.cast_mul, Int.cast_ofNat, mul_assoc, add_sub_cancel_left, abs_mul,
    Nat.abs_ofNat, abs_pi] at h_dist
  simp (disch := positivity) at h_dist
  norm_cast at h_dist
  simp [hn, Int.abs_lt_one_iff.mp h_dist]

open scoped Interval in
/-- `circleMap` is injective on `Ι a b` if the distance between `a` and `b` is at most `2π`. -/
theorem injOn_circleMap_of_abs_sub_le {a b R : ℝ} {c : ℂ} (h_R : R ≠ 0) (_ : |a - b| ≤ 2 * π) :
    (Ι a b).InjOn (circleMap c R) := by
  rintro _ ⟨_, _⟩ _ ⟨_, _⟩ h
  apply eq_of_circleMap_eq h_R _ h
  rw [abs_lt]
  constructor <;> linarith [max_sub_min_eq_abs' a b]

/-- `circleMap` is injective on `Ico a b` if the distance between `a` and `b` is at most `2π`. -/
theorem injOn_circleMap_of_abs_sub_le' {a b R : ℝ} {c : ℂ} (h_R : R ≠ 0) (_ : b - a ≤ 2 * π) :
    (Set.Ico a b).InjOn (circleMap c R) := by
  rintro _ ⟨_, _⟩ _ ⟨_, _⟩ h
  apply eq_of_circleMap_eq h_R _ h
  grind

section

/-- The range of `circleMap c R` is the circle with center `c` and radius `|R|`. -/
@[simp]
theorem range_circleMap (c : ℂ) (R : ℝ) : range (circleMap c R) = sphere c |R| := by
  rw [circleMap_def, range_add, range_mul, range_exp_mul_I, smul_sphere _ 0 zero_le_one]
  simp

/-- The image of `(0, 2π]` under `circleMap c R` is the circle with center `c` and radius `|R|`. -/
@[simp]
theorem image_circleMap_Ioc (c : ℂ) (R : ℝ) : circleMap c R '' Ioc 0 (2 * π) = sphere c |R| := by
  rw [← range_circleMap, ← (periodic_circleMap c R).image_Ioc Real.two_pi_pos 0, zero_add]

theorem hasDerivAt_circleMap (c : ℂ) (R : ℝ) (θ : ℝ) :
    HasDerivAt (circleMap c R) (circleMap 0 R θ * I) θ := by
  simpa only [mul_assoc, one_mul, ofRealCLM_apply, circleMap, ofReal_one, zero_add]
    using! (((ofRealCLM.hasDerivAt (x := θ)).mul_const I).cexp.const_mul (R : ℂ)).const_add c

@[fun_prop]
theorem differentiable_circleMap (c : ℂ) (R : ℝ) : Differentiable ℝ (circleMap c R) := fun θ ↦
  (hasDerivAt_circleMap c R θ).differentiableAt

/-- The circleMap is real analytic. -/
@[fun_prop]
theorem analyticOnNhd_circleMap (c : ℂ) (R : ℝ) {u : Set ℝ} :
    AnalyticOnNhd ℝ (circleMap c R) u := by
  intro
  fun_prop [circleMap]

/-- The circleMap is continuously differentiable. -/
@[fun_prop]
theorem contDiff_circleMap (c : ℂ) (R : ℝ) {n : WithTop ℕ∞} :
    ContDiff ℝ n (circleMap c R) :=
  (analyticOnNhd_circleMap c R).contDiff

@[continuity, fun_prop]
theorem continuous_circleMap (c : ℂ) (R : ℝ) : Continuous (circleMap c R) :=
  (differentiable_circleMap c R).continuous

@[fun_prop]
theorem measurable_circleMap (c : ℂ) (R : ℝ) : Measurable (circleMap c R) :=
  (continuous_circleMap c R).measurable

@[simp]
theorem deriv_circleMap (c : ℂ) (R : ℝ) (θ : ℝ) : deriv (circleMap c R) θ = circleMap 0 R θ * I :=
  (hasDerivAt_circleMap _ _ _).deriv

theorem deriv_circleMap_eq_zero_iff {c : ℂ} {R : ℝ} {θ : ℝ} :
    deriv (circleMap c R) θ = 0 ↔ R = 0 := by
  simp [I_ne_zero]

theorem deriv_circleMap_ne_zero {c : ℂ} {R : ℝ} {θ : ℝ} (hR : R ≠ 0) :
    deriv (circleMap c R) θ ≠ 0 :=
  mt deriv_circleMap_eq_zero_iff.mp hR

theorem lipschitzWith_circleMap (c : ℂ) (R : ℝ) : LipschitzWith (Real.nnabs R) (circleMap c R) :=
  lipschitzWith_of_nnNorm_deriv_le (differentiable_circleMap _ _) fun θ ↦
    NNReal.coe_le_coe.1 <| by simp

theorem continuous_circleMap_inv {R : ℝ} {z w : ℂ} (hw : w ∈ ball z R) :
    Continuous fun θ ↦ (circleMap z R θ - w)⁻¹ := by
  have : ∀ θ, circleMap z R θ - w ≠ 0 := by
    simp [sub_ne_zero, circleMap_ne_mem_ball hw]
  fun_prop

theorem tendsto_circleMap_codiscrete_codiscreteWithin {c : ℂ} {R : ℝ} (hR : R ≠ 0) :
    Tendsto (circleMap c R) (codiscrete ℝ) (codiscreteWithin (sphere c |R|)) := by
  intro s hs
  refine mem_codiscreteWithin_iff_forall_mem_nhdsNE.2 fun θ _ ↦ ?_
  filter_upwards [(hasDerivAt_circleMap c R θ).tendsto_nhdsNE (by simp [hR])
    (mem_codiscreteWithin_iff_forall_mem_nhdsNE.1 hs _ (circleMap_mem_sphere' c R θ))] with x hx
  simpa using hx

@[deprecated (since := "2026-12-26")]
alias circleMap_preimage_codiscrete := tendsto_circleMap_codiscrete_codiscreteWithin

theorem circleMap_neg_radius {r x : ℝ} {c : ℂ} :
    circleMap c (-r) x = circleMap c r (x + π) := by
  simp [circleMap, add_mul, Complex.exp_add]

/-- The closed path $`t ↦ c + R e^{2πti}` based at `c + R`, which traverses the circle in `ℂ` with
center `c` and radius `|R|` once counterclockwise. -/
def circlePath (c : ℂ) (R : ℝ) : Path (c + R) (c + R) where
  toFun t := circleMap c R (2 * π * t)
  source' := by simp
  target' := by simp

end

section circlePath

variable {c w : ℂ} {R : ℝ}

theorem coe_circlePath (c : ℂ) (R : ℝ) :
    ⇑(circlePath c R) = fun t : unitInterval ↦ circleMap c R (2 * π * t) :=
  rfl

@[simp]
theorem circlePath_apply (c : ℂ) (R : ℝ) (t : unitInterval) :
    circlePath c R t = circleMap c R (2 * π * t) :=
  rfl

theorem circlePath_half (c : ℂ) (R : ℝ) : circlePath c R unitInterval.half = c - R := by
  rw [circlePath_apply, unitInterval.coe_half, ← circleMap_pi]
  ring_nf

theorem circlePath_one_div_four (c : ℂ) (R : ℝ) :
    circlePath c R ⟨1 / 4, by norm_num, by norm_num⟩ = c + R * I := by
  rw [circlePath_apply, ← circleMap_pi_div_two]
  ring_nf

theorem circlePath_three_div_four (c : ℂ) (R : ℝ) :
    circlePath c R ⟨3 / 4, by norm_num, by norm_num⟩ = c - R * I := by
  rw [circlePath_apply, ← circleMap_neg_pi_div_two, ← periodic_circleMap c R (-π / 2)]
  ring_nf

theorem circlePath_sub_center (c : ℂ) (R : ℝ) (t : unitInterval) :
    circlePath c R t - c = circlePath 0 R t := by
  simp

theorem circlePath_zero_center (R : ℝ) (t : unitInterval) :
    circlePath 0 R t = R * exp (2 * π * t * I) := by
  simp [circleMap]

theorem norm_circlePath_zero (R : ℝ) (t : unitInterval) : ‖circlePath 0 R t‖ = |R| := by
  simp

theorem circlePath_mem_sphere' (c : ℂ) (R : ℝ) (t : unitInterval) :
    circlePath c R t ∈ sphere c |R| :=
  circleMap_mem_sphere' c R _

theorem circlePath_mem_sphere (c : ℂ) (hR : 0 ≤ R) (t : unitInterval) :
    circlePath c R t ∈ sphere c R :=
  circleMap_mem_sphere c hR _

theorem circlePath_mem_closedBall (c : ℂ) (hR : 0 ≤ R) (t : unitInterval) :
    circlePath c R t ∈ closedBall c R :=
  circleMap_mem_closedBall c hR _

theorem circlePath_notMem_ball (c : ℂ) (R : ℝ) (t : unitInterval) : circlePath c R t ∉ ball c R :=
  circleMap_notMem_ball c R _

theorem circlePath_ne_mem_ball (hw : w ∈ ball c R) (t : unitInterval) : circlePath c R t ≠ w :=
  circleMap_ne_mem_ball hw _

theorem norm_circlePath_sub_le (c : ℂ) (R : ℝ) (t : unitInterval) (x : ℂ) :
    ‖circlePath c R t - x‖ ≤ |R| + dist c x :=
  norm_circleMap_sub_le c R _ x

theorem circlePath_eq_center_iff {t : unitInterval} : circlePath c R t = c ↔ R = 0 := by
  simp

theorem circlePath_ne_center (hR : R ≠ 0) {t : unitInterval} : circlePath c R t ≠ c :=
  circleMap_ne_center hR

/-- The circle path of radius `0` is constant. -/
@[simp]
theorem circlePath_zero_radius (c : ℂ) :
    circlePath c 0 = (Path.refl c).cast (by simp) (by simp) :=
  Path.ext <| funext fun _ ↦ congr_fun (circleMap_zero_radius c) _

theorem circlePath_neg_radius (c : ℂ) (R : ℝ) (t : unitInterval) :
    circlePath c (-R) t = circleMap c R (2 * π * t + π) :=
  circleMap_neg_radius

/-- The reverse of `circlePath c R` traverses the circle clockwise. -/
theorem circlePath_symm_apply (c : ℂ) (R : ℝ) (t : unitInterval) :
    (circlePath c R).symm t = circleMap c R (-(2 * π * t)) := by
  rw [← periodic_circleMap c R]
  simp [mul_sub, neg_add_eq_sub]

/-- Complex conjugation reverses the orientation of `circlePath`. -/
theorem conj_circlePath (c : ℂ) (R : ℝ) (t : unitInterval) :
    conj (circlePath c R t) = (circlePath (conj c) R).symm t := by
  rw [circlePath_symm_apply, circlePath_apply, conj_circleMap]

/-- The image of `(0, 1]` under `circlePath c R` is the circle with center `c` and radius `|R|`. -/
@[simp]
theorem image_circlePath_Ioc (c : ℂ) (R : ℝ) : circlePath c R '' Ioc 0 1 = sphere c |R| := by
  refine (image_subset_range _ _).trans (range_subset_iff.2 (circlePath_mem_sphere' c R))
    |>.antisymm ?_
  rw [← image_circleMap_Ioc]
  rintro _ ⟨θ, ⟨h₀, h₁⟩, rfl⟩
  have h : 0 < θ / (2 * π) := by positivity
  have h' : θ / (2 * π) ≤ 1 := div_le_one_of_le₀ h₁ (by positivity)
  refine ⟨⟨θ / (2 * π), h.le, h'⟩, ⟨h, h'⟩, ?_⟩
  simp [mul_div_cancel₀ θ Real.two_pi_pos.ne']

/-- The range of `circlePath c R` is the circle with center `c` and radius `|R|`. -/
@[simp]
theorem range_circlePath (c : ℂ) (R : ℝ) : range (circlePath c R) = sphere c |R| :=
  (range_subset_iff.2 (circlePath_mem_sphere' c R)).antisymm <|
    (image_circlePath_Ioc c R).symm.trans_subset (image_subset_range _ _)

theorem Set.Countable.preimage_circlePath {s : Set ℂ} (hs : s.Countable) (c : ℂ) (hR : R ≠ 0) :
    (circlePath c R ⁻¹' s).Countable :=
  (hs.preimage_circleMap c hR).preimage <|
    (mul_right_injective₀ Real.two_pi_pos.ne').comp Subtype.val_injective

theorem continuous_circlePath_inv (hw : w ∈ ball c R) :
    Continuous fun t ↦ (circlePath c R t - w)⁻¹ :=
  (continuous_circleMap_inv hw).comp (by fun_prop : Continuous fun t : unitInterval ↦ 2 * π * t)

/-- If `R ≠ 0`, then `circlePath c R` is a simple closed path: it only meets itself at its
endpoints. -/
theorem circlePath_eq_circlePath_iff (c : ℂ) (hR : R ≠ 0) {s t : unitInterval} :
    circlePath c R s = circlePath c R t ↔ s = t ∨ s = 0 ∧ t = 1 ∨ s = 1 ∧ t = 0 := by
  refine ⟨fun h ↦ ?_, by rintro (rfl | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩) <;> simp⟩
  by_cases hst : |(s : ℝ) - t| < 1
  · left
    have := eq_of_circleMap_eq hR (by
      rw [← mul_sub, abs_mul, abs_of_pos Real.two_pi_pos]
      exact mul_lt_of_lt_one_right Real.two_pi_pos hst) h
    exact Subtype.ext (mul_left_cancel₀ Real.two_pi_pos.ne' this)
  · right
    have hs := s.property
    have ht := t.property
    simp only [Subtype.ext_iff, Icc.coe_zero, Icc.coe_one, mem_Icc] at hs ht ⊢
    grind

/-- `circlePath c R` is injective away from its starting point. -/
theorem injOn_circlePath_Ioc (c : ℂ) (hR : R ≠ 0) : (Ioc 0 1).InjOn (circlePath c R) := by
  grind [InjOn, circlePath_eq_circlePath_iff]

/-- `circlePath c R` is injective away from its end point. -/
theorem injOn_circlePath_Ico (c : ℂ) (hR : R ≠ 0) : (Ico 0 1).InjOn (circlePath c R) := by
  grind [InjOn, circlePath_eq_circlePath_iff]

theorem lipschitzWith_circlePath (c : ℂ) (R : ℝ) :
    LipschitzWith (Real.nnabs (2 * π * R)) (circlePath c R) := by
  refine LipschitzWith.of_dist_le_mul fun s t ↦ ?_
  refine ((lipschitzWith_circleMap c R).dist_le_mul _ _).trans_eq ?_
  rw [Real.coe_nnabs, Real.coe_nnabs, Subtype.dist_eq, Real.dist_eq, Real.dist_eq, ← mul_sub,
    abs_mul, abs_mul (2 * π) R]
  ring

/-! The derivative of a path is expressed in terms of `Path.extend`. -/

theorem extend_circlePath_apply (c : ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ unitInterval) :
    (circlePath c R).extend t = circleMap c R (2 * π * t) := by
  simp [ht]

theorem eqOn_extend_circlePath (c : ℂ) (R : ℝ) :
    EqOn (circlePath c R).extend (fun t ↦ circleMap c R (2 * π * t)) unitInterval :=
  fun _ ↦ extend_circlePath_apply c R

theorem contDiffOn_extend_circlePath (c : ℂ) (R : ℝ) {n : WithTop ℕ∞} :
    ContDiffOn ℝ n (circlePath c R).extend unitInterval :=
  ContDiff.contDiffOn (by fun_prop) |>.congr (eqOn_extend_circlePath c R)

theorem hasDerivWithinAt_extend_circlePath (c : ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ unitInterval) :
    HasDerivWithinAt (circlePath c R).extend (2 * π * (circleMap 0 R (2 * π * t) * I))
      unitInterval t := by
  have h := (hasDerivAt_circleMap c R (2 * π * t)).scomp t ((hasDerivAt_id t).const_mul (2 * π))
  simpa using h.hasDerivWithinAt.congr (eqOn_extend_circlePath c R) (extend_circlePath_apply c R ht)

theorem derivWithin_extend_circlePath (c : ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ unitInterval) :
    derivWithin (circlePath c R).extend unitInterval t =
      2 * π * (circleMap 0 R (2 * π * t) * I) :=
  (hasDerivWithinAt_extend_circlePath c R ht).derivWithin (uniqueDiffOn_Icc_zero_one t ht)

theorem derivWithin_extend_circlePath_eq_zero_iff {t : ℝ} (ht : t ∈ unitInterval) :
    derivWithin (circlePath c R).extend unitInterval t = 0 ↔ R = 0 := by
  simp [derivWithin_extend_circlePath c R ht, Real.pi_ne_zero]

theorem derivWithin_extend_circlePath_ne_zero (hR : R ≠ 0) {t : ℝ} (ht : t ∈ unitInterval) :
    derivWithin (circlePath c R).extend unitInterval t ≠ 0 :=
  mt (derivWithin_extend_circlePath_eq_zero_iff ht).1 hR

theorem hasDerivAt_extend_circlePath (c : ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    HasDerivAt (circlePath c R).extend (2 * π * (circleMap 0 R (2 * π * t) * I)) t :=
  (hasDerivWithinAt_extend_circlePath c R (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)

theorem deriv_extend_circlePath (c : ℂ) (R : ℝ) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (circlePath c R).extend t = 2 * π * (circleMap 0 R (2 * π * t) * I) :=
  (hasDerivAt_extend_circlePath c R ht).deriv

theorem deriv_extend_circlePath_ne_zero (hR : R ≠ 0) {t : ℝ} (ht : t ∈ Ioo 0 1) :
    deriv (circlePath c R).extend t ≠ 0 := by
  rw [← derivWithin_of_mem_nhds (Icc_mem_nhds ht.1 ht.2)]
  exact derivWithin_extend_circlePath_ne_zero hR (Ioo_subset_Icc_self ht)

end circlePath
