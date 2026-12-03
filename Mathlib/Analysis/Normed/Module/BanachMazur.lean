/-
Copyright (c) 2026 David Muñoz-Lahoz, Jesús Illescas-Fiorito. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Muñoz-Lahoz, Jesús Illescas-Fiorito
-/
module

public import Mathlib.Analysis.Normed.Lp.lpHolder
public import Mathlib.Analysis.Normed.Operator.Mul

import Mathlib.Analysis.Normed.Module.Ball.Homeomorph
import Mathlib.Analysis.Normed.Operator.Banach

/-!
# The classical and generalized Banach-Mazur theorems

Given a real or complex Banach space `X`, every bounded family `x : ℓ^∞(ι, X)` defines
a canonical continuous linear map `lp.tsumSMul 𝕜 x` from `ℓ¹(ι, 𝕜)` to `X` by means
of `a ↦ ∑' i, a i • x i`. If `x ≠ 0` and the closure of its range contains the open ball
`ball (0 : X) ‖x‖`, then `lp.tsumSMul 𝕜 x` sends the open unit ball `ball 0 1` onto
`ball (0 : X) ‖x‖`.

As a consequence, every separable real or complex Banach space `X` is the image of `ℓ¹(ℕ, 𝕜)`
under a continuous linear map that, moreover, sends the open unit ball `ball (0 : ℓ¹(ℕ, 𝕜)) 1`
onto the open unit ball `ball (0 : X) 1`.

## Main definitions

* `lp.tsumSMul`: Given a bounded family `x : ℓ^∞(ι, X)`, constructs the continuous
  linear operator from `ℓ¹(ι, 𝕜)` to `X` given by `a ↦ ∑' i, a i • x i`.

## Main results

* `BanachMazur.exists_image_ball_eq_ball_of_denseRange`: The generalized Banach-Mazur theorem:
  if `X` is a real or complex Banach space and `v : ι → X` has dense range,
  then there exists an operator `ℓ¹(ι, 𝕜) →L[𝕜] X` sending the unit ball onto the unit ball.
* `BanachMazur.exists_image_ball_eq_ball_of_separableSpace`: The classical Banach-Mazur theorem:
  a separable real or complex Banach space `X` is the image of `ℓ¹(ℕ, 𝕜)`
  under a continuous linear map sending `ball 0 1` onto `ball (0 : X) 1`.

## References

* [Albiac, Fernando, and Kalton, Nigel J., Topics in Banach Space Theory][Albiac_Kalton_2016],
  Theorem 2.3.1.
* [Banach, Stefan and Mazur, Stanisław, Zur Theorie der linearen Dimension][banach_mazur1933]
-/

open Set TopologicalSpace Metric ContinuousLinearMap lp
open scoped ENNReal NNReal

@[expose] public section

noncomputable section

variable {𝕜 : Type*} [RCLike 𝕜]
variable {X : Type*} [NormedAddCommGroup X] [NormedSpace 𝕜 X] [CompleteSpace X]
variable {ι : Type*}

namespace lp

variable (𝕜) in
/-- A bounded family `x : ℓ^∞(ι, X)` induces a continuous linear map `ℓ¹(ι, 𝕜) →L[𝕜] X`,
given by `f ↦ ∑' i, f i • x i`. -/
def tsumSMul : ℓ^∞(ι, X) →L[𝕜] ℓ¹(ι, 𝕜) →L[𝕜] X :=
  dualPairing ∞ 1 (fun _ ↦ (toSpanSingletonLIE 𝕜 X : X →L[𝕜] 𝕜 →L[𝕜] X)) (K := 1)
    fun _ ↦ (toSpanSingletonLIE 𝕜 X).toLinearIsometry.norm_toContinuousLinearMap_le

theorem tsumSMul_apply (x : ℓ^∞(ι, X)) (f : ℓ¹(ι, 𝕜)) : tsumSMul 𝕜 x f = ∑' i, f i • x i :=
  rfl

theorem norm_tsumSMul_le : ‖tsumSMul 𝕜 (ι := ι) (X := X)‖ ≤ 1 :=
  (norm_dualPairing (p := ∞) (q := 1) _ _).trans_eq NNReal.coe_one

theorem norm_tsumSMul_apply_le (x : ℓ^∞(ι, X)) : ‖tsumSMul 𝕜 x‖ ≤ ‖x‖ := by
  simpa using (tsumSMul 𝕜 (ι := ι) (X := X)).le_of_opNorm_le norm_tsumSMul_le x

@[simp]
theorem tsumSMul_single [DecidableEq ι] (x : ℓ^∞(ι, X)) (i : ι) (a : 𝕜) :
    tsumSMul 𝕜 x (lp.single 1 i a) = a • x i := by
  simp [tsumSMul_apply, Pi.single_apply, ite_smul, tsum_ite_eq]

theorem norm_tsumSMul_apply (x : ℓ^∞(ι, X)) : ‖tsumSMul 𝕜 x‖ = ‖x‖ := by
  classical
  refine (norm_tsumSMul_apply_le x).antisymm <| norm_le_of_forall_le (norm_nonneg _) fun i ↦ ?_
  simpa using (tsumSMul 𝕜 x).unit_le_opNorm (lp.single 1 i 1) (by simp [lp.norm_single])

/-- If `x ≠ 0` and `range x` is dense in `ball (0 : X) ‖x‖`,
then `tsumSMul 𝕜 x` maps the open unit ball of `ℓ¹(ι, 𝕜)` onto `ball 0 ‖x‖` in `X`. -/
theorem image_tsumSMul_ball (x : ℓ^∞(ι, X)) (hx : x ≠ 0)
    (hd : ball (0 : X) ‖x‖ ⊆ closure (range x)) :
    (tsumSMul 𝕜 x)'' ball 0 1 = ball 0 ‖x‖ := by
  classical
  have : (tsumSMul 𝕜 x)'' ball 0 1 ⊆ ball 0 ‖x‖ := by
    rintro _ ⟨z, hz, rfl⟩
    rw [mem_ball_zero_iff]
    calc
      ‖tsumSMul 𝕜 x z‖ ≤ ‖x‖ * ‖z‖ := (tsumSMul 𝕜 x).le_of_opNorm_le (norm_tsumSMul_apply_le x) z
      _ < ‖x‖ := mul_lt_of_lt_one_right (norm_pos_iff.mpr hx) (mem_ball_zero_iff.mp hz)
  refine this.antisymm ?_
  have hd' : closedBall (0 : X) ‖x‖ ⊆ closure (range x) := by
    let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
    rw [← closure_ball 0 (norm_ne_zero_iff.2 hx)]
    exact closure_minimal hd isClosed_closure
  have approx (ε : ℝ) (hε_pos : 0 < ε) (y : X) :
      ∃ z : ℓ¹(ι, 𝕜), dist (tsumSMul 𝕜 x z) y ≤ ε * ‖y‖ ∧ ‖z‖ ≤ ‖x‖⁻¹ * ‖y‖ := by
    rcases eq_or_ne y 0 with rfl | hy
    · exact ⟨0, by simp⟩
    · let w : X := (‖y‖⁻¹ * ‖x‖ : 𝕜) • y
      have hw : w ∈ closure (range x) := hd' <| by
        simp [w, norm_smul, mul_right_comm _ ‖x‖, hy]
      obtain ⟨i, hi⟩ := mem_closure_range_iff.1 hw _ (mul_pos hε_pos (norm_pos_iff.2 hx))
      rw [dist_eq_norm'] at hi
      refine ⟨lp.single 1 i (‖x‖⁻¹ * ‖y‖ : 𝕜), ?_, ?_⟩
      · rw [tsumSMul_single, dist_eq_norm]
        apply (mul_le_mul_iff_right₀
          (mul_pos (inv_pos.mpr (norm_pos_iff.mpr hy)) (norm_pos_iff.mpr hx))).mp
        conv_lhs =>
          rw [show ‖y‖⁻¹ * ‖x‖ = ‖(‖y‖⁻¹ * ‖x‖ : 𝕜)‖ by simp, ← norm_smul]
          simp [smul_sub, smul_smul, mul_assoc, hx, hy]
          rw [← RCLike.ofReal_inv]
        conv_rhs => simp [mul_comm, mul_left_comm, mul_assoc, hy]
        exact hi.le
      · simp [lp.norm_single]
  intro y hy
  obtain ⟨n, hn⟩ : ∃ n : ℕ, (1 / 2 : ℝ) ^ n < 1 - ‖x‖⁻¹ * ‖y‖ := by
    apply exists_pow_lt_of_lt_one ?_ (by norm_num)
    have : ‖y‖ < ‖x‖ := mem_ball_zero_iff.mp hy
    rwa [sub_pos, inv_mul_lt_iff₀ (norm_pos_iff.mpr hx), mul_one]
  have hn_lt : (1 / 2 : ℝ) ^ n < 1 := hn.trans_le (sub_le_self _ (by positivity))
  obtain ⟨z, hz, hz_norm⟩ := (tsumSMul 𝕜 x).exists_preimage_norm_le_of_approx
    ((1 / 2 : ℝ) ^ n) (‖x‖⁻¹) (by positivity) hn_lt (by positivity) (approx _ (by positivity)) y
  refine ⟨z, ?_, hz⟩
  rw [mem_ball_zero_iff]
  calc
    ‖z‖ ≤ ‖x‖⁻¹ / (1 - (1 / 2 : ℝ) ^ n) * ‖y‖ := hz_norm
    _ = (‖x‖⁻¹ * ‖y‖) / (1 - (1 / 2 : ℝ) ^ n) := div_mul_eq_mul_div _ _ _
    _ < 1 := (div_lt_one (sub_pos.mpr hn_lt)).2 (lt_sub_comm.mp hn)

end lp

namespace BanachMazur

/-- The **generalized Banach-Mazur theorem**: If `X` is a Banach space and `v : ι → X` has
dense range, then there exists an operator `ℓ¹(ι, 𝕜) →L[𝕜] X` sending the unit ball onto
the unit ball. -/
theorem exists_image_ball_eq_ball_of_denseRange {v : ι → X} (hv : DenseRange v) :
    ∃ T : ℓ¹(ι, 𝕜) →L[𝕜] X, T '' ball 0 1 = ball 0 1 := by
  rcases subsingleton_or_nontrivial X with hX | hX
  · exact ⟨0, by simp [Subsingleton.eq_univ_of_nonempty]⟩
  · -- we will use `tsumSMul 𝕜 x`, where `x` is a normalized version of `v`,
    -- which is dense in `ball 0 1`
    let : NormedSpace ℝ X := .restrictScalars ℝ 𝕜 X
    let w : ι → ball (0 : X) 1 := fun i ↦ Homeomorph.unitBall (v i)
    have hw : DenseRange w := Homeomorph.unitBall.surjective.denseRange.comp
      hv Homeomorph.unitBall.continuous
    have hle (i : ι) : ‖(w i : X)‖ ≤ 1 := (mem_ball_zero_iff.1 (w i).property).le
    let x : ℓ^∞(ι, X) := ⟨fun i ↦ w i, memℓp_infty ⟨1, forall_mem_range.2 hle⟩⟩
    have hd : ball (0 : X) 1 ⊆ closure (range x) := by
      have := Subtype.dense_iff.1 hw
      rwa [← range_comp] at this
    have x_norm : ‖x‖ = 1 := by
      refine (norm_le_of_forall_le zero_le_one hle).antisymm ?_
      have : closedBall (0 : X) 1 ⊆ closedBall 0 ‖x‖ := by
        rw [← closure_ball (0 : X) one_ne_zero]
        refine closure_minimal (subset_trans hd ?_) isClosed_closedBall
        refine closure_minimal ?_ isClosed_closedBall
        exact range_subset_iff.2
          (fun n ↦ mem_closedBall_zero_iff.2 (norm_apply_le_norm ENNReal.top_ne_zero x n))
      obtain ⟨y, hy⟩ := exists_norm_eq X zero_le_one
      simpa [hy] using this (mem_closedBall_zero_iff.2 hy.le)
    have hx : x ≠ 0 := norm_ne_zero_iff.1 (by simp [x_norm])
    exact ⟨tsumSMul 𝕜 x, by simpa [x_norm] using image_tsumSMul_ball x hx (by rwa [x_norm])⟩

/-- The **classical Banach-Mazur theorem**: If `X` is a separable Banach space,
then there exists an operator `ℓ¹ →L[𝕜] X` sending the unit ball onto the unit ball. -/
theorem exists_image_ball_eq_ball_of_separableSpace [SeparableSpace X] :
    ∃ T : ℓ¹(ℕ, 𝕜) →L[𝕜] X, T '' ball 0 1 = ball 0 1 :=
  exists_image_ball_eq_ball_of_denseRange (exists_dense_seq X).choose_spec

end BanachMazur
