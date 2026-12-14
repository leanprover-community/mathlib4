/-
Copyright (c) 2021 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä
-/
module

public import Mathlib.Analysis.Normed.Operator.NormedSpace
public import Mathlib.Analysis.RCLike.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Normed spaces over R or C

This file is about results on normed spaces over the fields `ℝ` and `ℂ`.

## Main definitions

None.

## Main theorems

* `ContinuousLinearMap.opNorm_bound_of_ball_bound`: A bound on the norms of values of a linear
  map in a ball yields a bound on the operator norm.

## Implementation notes

This file exists mainly to avoid importing `RCLike` in the main normed space theory files.
-/

public section

open Metric

variable {𝕜 : Type*} [RCLike 𝕜] {E : Type*} [NormedAddCommGroup E]

theorem RCLike.norm_coe_norm {z : E} : ‖(‖z‖ : 𝕜)‖ = ‖z‖ := by simp

variable [NormedSpace 𝕜 E]

/-- Lemma to normalize a vector in a normed space `E` over either `ℂ` or `ℝ` to unit length. -/
@[simp]
theorem norm_smul_inv_norm {x : E} (hx : x ≠ 0) : ‖(‖x‖⁻¹ : 𝕜) • x‖ = 1 := by
  have : ‖x‖ ≠ 0 := by simp [hx]
  simp [field, norm_smul]

/-- Lemma to normalize a vector in a normed space `E` over either `ℂ` or `ℝ` to length `r`. -/
theorem norm_smul_inv_norm' {r : ℝ} (r_nonneg : 0 ≤ r) {x : E} (hx : x ≠ 0) :
    ‖((r : 𝕜) * (‖x‖ : 𝕜)⁻¹) • x‖ = r := by
  have : ‖x‖ ≠ 0 := by simp [hx]
  simp [field, norm_smul, r_nonneg, rclike_simps]

theorem ContinuousLinearEquiv.coord_norm' {x : E} (h : x ≠ 0) :
    ‖(‖x‖ : 𝕜) • ContinuousLinearEquiv.coord 𝕜 x h‖ = 1 := by
  simp only [norm_smul, RCLike.norm_coe_norm, coord_norm, mul_inv_cancel₀ (mt norm_eq_zero.mp h)]

theorem LinearMap.bound_of_sphere_bound {r : ℝ} (r_pos : 0 < r) (c : ℝ) (f : E →ₗ[𝕜] 𝕜)
    (h : ∀ z ∈ sphere (0 : E) r, ‖f z‖ ≤ c) (z : E) : ‖f z‖ ≤ c / r * ‖z‖ := by
  by_cases z_zero : z = 0
  · rw [z_zero]
    simp only [map_zero, norm_zero, mul_zero]
    exact le_rfl
  set z₁ := ((r : 𝕜) * (‖z‖ : 𝕜)⁻¹) • z with hz₁
  have norm_f_z₁ : ‖f z₁‖ ≤ c := by
    apply h
    rw [mem_sphere_zero_iff_norm]
    exact norm_smul_inv_norm' r_pos.le z_zero
  have r_ne_zero : (r : 𝕜) ≠ 0 := RCLike.ofReal_ne_zero.mpr r_pos.ne'
  have eq : f z = ‖z‖ / r * f z₁ := by
    rw [hz₁, map_smul, smul_eq_mul]
    rw [← mul_assoc, ← mul_assoc, div_mul_cancel₀ _ r_ne_zero, mul_inv_cancel₀, one_mul]
    simp only [z_zero, RCLike.ofReal_eq_zero, norm_eq_zero, Ne, not_false_iff]
  rw [eq, norm_mul, norm_div, RCLike.norm_coe_norm, RCLike.norm_of_nonneg r_pos.le,
    div_mul_eq_mul_div, div_mul_eq_mul_div, mul_comm]
  apply div_le_div₀ _ _ r_pos rfl.ge
  · exact mul_nonneg ((norm_nonneg _).trans norm_f_z₁) (norm_nonneg z)
  apply mul_le_mul norm_f_z₁ rfl.le (norm_nonneg z) ((norm_nonneg _).trans norm_f_z₁)

/-- `LinearMap.bound_of_ball_bound` is a version of this over arbitrary nontrivially normed fields.
It produces a less precise bound so we keep both versions. -/
theorem LinearMap.bound_of_ball_bound' {r : ℝ} (r_pos : 0 < r) (c : ℝ) (f : E →ₗ[𝕜] 𝕜)
    (h : ∀ z ∈ closedBall (0 : E) r, ‖f z‖ ≤ c) (z : E) : ‖f z‖ ≤ c / r * ‖z‖ :=
  f.bound_of_sphere_bound r_pos c (fun z hz => h z hz.le) z

theorem ContinuousLinearMap.opNorm_bound_of_ball_bound {r : ℝ} (r_pos : 0 < r) (c : ℝ)
    (f : StrongDual 𝕜 E) (h : ∀ z ∈ closedBall (0 : E) r, ‖f z‖ ≤ c) : ‖f‖ ≤ c / r := by
  apply ContinuousLinearMap.opNorm_le_bound
  · apply div_nonneg _ r_pos.le
    exact
      (norm_nonneg _).trans
        (h 0 (by simp only [norm_zero, mem_closedBall, dist_zero_left, r_pos.le]))
  apply LinearMap.bound_of_ball_bound' r_pos
  exact fun z hz => h z hz

/-- If a map `f` over an `RCLike` space satisfies `‖x‖ = 1 → 1 ≤ K * ‖f x‖`, then
`f` is antilipschitz with constant `K`.
We require that the map is an additive monoid homomorphism, and acts as a multiplicative action:
in practice this means `f` is a linear map, but we allow the flexibility so it is convenient
to apply for eg continuous linear maps also, without a coercion in the goal.
-/
lemma antilipschitz_of_bound_of_norm_one {𝓕 E F : Type*}
    [NormedAddCommGroup E] [NormedAddCommGroup F] [NormedSpace 𝕜 E] [NormedSpace 𝕜 F]
    [FunLike 𝓕 E F] [AddMonoidHomClass 𝓕 E F] [MulActionHomClass 𝓕 𝕜 E F]
    (f : 𝓕) {K : NNReal} (h : ∀ x, ‖x‖ = 1 → 1 ≤ K * ‖f x‖) :
    AntilipschitzWith K f :=
  AddMonoidHomClass.antilipschitz_of_bound f fun x ↦ by
    obtain rfl | hx := eq_or_ne x 0
    · simp
    simpa [norm_smul, field] using h ((‖x‖⁻¹ : 𝕜) • x) (norm_smul_inv_norm hx)

lemma Balanced.ofReal_norm_mem_iff {s : Set 𝕜} (hs : Balanced 𝕜 s) {z : 𝕜} :
    (‖z‖ : 𝕜) ∈ s ↔ z ∈ s := by
  simpa using hs.smul_mem_iff (x := (1 : 𝕜)) (a := (‖z‖ : 𝕜)) (b := z) (by simp)

lemma Balanced.preimage_ofReal_norm {s : Set 𝕜} (hs : Balanced 𝕜 s) :
    (fun z : 𝕜 ↦ (‖z‖ : 𝕜)) ⁻¹' s = s :=
  Set.ext fun _ ↦ hs.ofReal_norm_mem_iff

lemma Balanced.forall_ofReal_norm {s : Set 𝕜} (hs : Balanced 𝕜 s)
    {P : 𝕜 → Prop} (h : ∀ z ∈ s, P z) : ∀ z ∈ s, P ‖z‖ :=
  fun _ hz ↦ h _ (hs.ofReal_norm_mem_iff.mpr hz)

lemma Balanced.forall_re_iff_forall_norm {s : Set 𝕜} (hs : Balanced 𝕜 s) {P : ℝ → Prop}
    (hP : Antitone P) : (∀ z ∈ s, P (RCLike.re z)) ↔ ∀ z ∈ s, P ‖z‖ :=
  ⟨fun h ↦ by simpa using hs.forall_ofReal_norm h,
    fun h z hz ↦ hP (RCLike.re_le_norm z) (h z hz)⟩

/-- A version of `ContinuousLinearMap.exists_lt_apply_of_lt_opNorm` for the real part of a
continuous linear functional. -/
lemma StrongDual.exists_lt_re_apply_of_lt_opNorm (φ : StrongDual 𝕜 E) {r : ℝ} (hr : r < ‖φ‖) :
    ∃ x : E, ‖x‖ < 1 ∧ r < RCLike.re (φ x) := by
  obtain ⟨x, hx, hφx⟩ := φ.exists_lt_apply_of_lt_opNorm hr
  obtain ⟨y, hy, hφy⟩ := (balanced_ball_zero.image (φ : E →ₗ[𝕜] 𝕜)).ofReal_norm_mem_iff.mpr
    ⟨x, by simpa using hx, rfl⟩
  exact ⟨y, by simpa using hy, by rwa [← ContinuousLinearMap.coe_coe, hφy, RCLike.ofReal_re]⟩

variable (𝕜)
include 𝕜 in
theorem NormedSpace.sphere_nonempty_rclike [Nontrivial E] {r : ℝ} (hr : 0 ≤ r) :
    Nonempty (sphere (0 : E) r) :=
  letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
  (NormedSpace.sphere_nonempty.mpr hr).coe_sort
