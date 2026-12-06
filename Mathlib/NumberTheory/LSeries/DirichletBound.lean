/-
Copyright (c) 2026 Vladislav Ivanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vladislav Ivanov
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.MellinTransform
import Mathlib.MeasureTheory.Function.Floor
import Mathlib.NumberTheory.LSeries.SumCoeff

/-!
# A bound for Dirichlet `L`-functions in the half-plane `re s > 0`

Let `χ` be a nontrivial Dirichlet character modulo `N`. We show that for `re s > 0`
`L(χ, s) = s ∫₁^∞ A(t) t ^ (-s - 1) dt`, where `A(t) = ∑_{1 ≤ n ≤ t} χ n`, and deduce the bound
`‖L(χ, s)‖ ≤ (N + 1) ‖s‖ / re s`.

## Main results

* `DirichletCharacter.LFunction_eq_mul_integral`: the integral representation above.
* `DirichletCharacter.norm_LFunction_le`: the bound above.

## Implementation notes

For `re s > 1` the integral representation is `LSeries_eq_mul_integral` (Abel summation). The
partial sums `A(t)` are bounded by `N + 1`, so the integral is a Mellin transform of a bounded
function and hence holomorphic on `re s > 0`. The identity theorem then extends the
representation to `re s > 0`.
-/

public section

open Finset Complex Filter Asymptotics MeasureTheory Set Topology

namespace DirichletCharacter

variable {N : ℕ} [NeZero N]

private lemma sum_range_natCast_eq_sum (f : ZMod N → ℂ) :
    ∑ k ∈ range N, f (k : ZMod N) = ∑ a : ZMod N, f a := by
  obtain ⟨n, rfl⟩ : ∃ n, N = n + 1 := ⟨N - 1, (Nat.succ_pred_eq_of_ne_zero (NeZero.ne N)).symm⟩
  rw [← Fin.sum_univ_eq_sum_range (fun k ↦ f (k : ZMod (n + 1)))]
  exact Fintype.sum_congr _ _ fun i ↦ congrArg f (Fin.cast_val_eq_self i)

/-- Partial sums of an `N`-periodic sequence with mean zero and values of norm at most `1` are
bounded by `N`. -/
private lemma norm_sum_range_le_of_sum_eq_zero (f : ZMod N → ℂ) (hf : ∑ a, f a = 0)
    (hf1 : ∀ a, ‖f a‖ ≤ 1) (n : ℕ) : ‖∑ k ∈ range n, f (k : ZMod N)‖ ≤ N := by
  induction n using Nat.strong_induction_on with
  | _ n ih =>
    by_cases hn : n < N
    · calc ‖∑ k ∈ range n, f k‖ ≤ ∑ k ∈ range n, ‖f k‖ := norm_sum_le _ _
        _ ≤ ∑ k ∈ range n, (1 : ℝ) := sum_le_sum fun k _ ↦ hf1 _
        _ = n := by simp
        _ ≤ N := by exact_mod_cast hn.le
    · obtain ⟨m, rfl⟩ : ∃ m, n = N + m := ⟨n - N, by omega⟩
      rw [sum_range_add, sum_range_natCast_eq_sum, hf, zero_add]
      simpa using ih m (by have := NeZero.pos N; omega)

private lemma norm_sum_Icc_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (n : ℕ) :
    ‖∑ k ∈ Icc 1 n, χ k‖ ≤ N + 1 := by
  have h1 : ∑ k ∈ Icc 1 n, χ k = ∑ k ∈ range (n + 1), χ k - ∑ k ∈ range 1, χ k := by
    rw [← Finset.sum_Ico_eq_sub _ (by omega : 1 ≤ n + 1)]
    rfl
  rw [h1]
  refine (norm_sub_le _ _).trans ?_
  gcongr
  · exact norm_sum_range_le_of_sum_eq_zero (fun a ↦ χ a) (MulChar.sum_eq_zero_of_ne_one hχ)
      (fun a ↦ χ.norm_le_one a) _
  · simpa using χ.norm_le_one 0

/-- The function `t ↦ ∑_{1 ≤ n ≤ t} χ n` on `(1, ∞)`, and `0` elsewhere. -/
private noncomputable def partialSum (χ : DirichletCharacter ℂ N) : ℝ → ℂ :=
  (Ioi (1 : ℝ)).indicator fun t ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, χ k

private lemma norm_partialSum_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) (t : ℝ) :
    ‖partialSum χ t‖ ≤ N + 1 := by
  by_cases ht : t ∈ Ioi (1 : ℝ)
  · rw [partialSum, indicator_of_mem ht]
    exact norm_sum_Icc_le hχ _
  · rw [partialSum, indicator_of_notMem ht, norm_zero]
    positivity

omit [NeZero N] in
private lemma integral_eq_mellin (χ : DirichletCharacter ℂ N) (s : ℂ) :
    ∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) =
      mellin (partialSum χ) (-s) := by
  rw [mellin, partialSum]
  have (t : ℝ) : (t : ℂ) ^ (-s - 1) • (Ioi (1 : ℝ)).indicator (fun t ↦ ∑ k ∈ Icc 1 ⌊t⌋₊, χ k) t =
      (Ioi (1 : ℝ)).indicator (fun t ↦ (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))) t := by
    by_cases ht : t ∈ Ioi (1 : ℝ)
    · rw [indicator_of_mem ht, indicator_of_mem ht, smul_eq_mul, mul_comm, neg_add']
    · simp [indicator_of_notMem ht]
  simp_rw [this]
  rw [setIntegral_indicator measurableSet_Ioi,
    Set.inter_eq_right.mpr (Set.Ioi_subset_Ioi zero_le_one)]

private lemma differentiableAt_mul_mellin_partialSum {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1)
    {s : ℂ} (hs : 0 < s.re) :
    DifferentiableAt ℂ (fun s ↦ s * mellin (partialSum χ) (-s)) s := by
  have hmeas : Measurable (partialSum χ) :=
    ((measurable_from_nat (f := fun n ↦ ∑ k ∈ Icc 1 n, χ k)).comp Nat.measurable_floor).indicator
      measurableSet_Ioi
  have hloc : LocallyIntegrableOn (partialSum χ) (Ioi 0) := by
    refine LocallyIntegrable.locallyIntegrableOn (fun x ↦ ?_) _
    refine ⟨Metric.ball x 1, Metric.ball_mem_nhds x one_pos, ?_⟩
    exact Measure.integrableOn_of_bounded (M := N + 1) (by simp [Real.volume_ball])
      hmeas.aestronglyMeasurable (Eventually.of_forall (norm_partialSum_le hχ))
  have hmel : DifferentiableAt ℂ (mellin (partialSum χ)) (-s) := by
    refine mellin_differentiableAt_of_isBigO_rpow (a := 0) (b := -s.re - 1) hloc ?_ ?_ ?_ ?_
    · exact IsBigO.of_bound (N + 1) (Eventually.of_forall fun t ↦ by
        simpa using norm_partialSum_le hχ t)
    · simpa using hs
    · refine (isBigO_zero _ _).congr' ?_ EventuallyEq.rfl
      filter_upwards [Ioo_mem_nhdsGT (show (0 : ℝ) < 1 by norm_num)] with t ht
      rw [partialSum, indicator_of_notMem (by simpa using ht.2.le)]
    · simp
  exact differentiableAt_id.mul (hmel.comp s differentiableAt_id.neg)

/-- For a nontrivial Dirichlet character `χ` and `re s > 0`,
`L(χ, s) = s ∫₁^∞ A(t) t ^ (-s - 1) dt`, where `A(t) = ∑_{1 ≤ n ≤ t} χ n`. -/
theorem LFunction_eq_mul_integral {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ}
    (hs : 0 < s.re) :
    LFunction χ s = s * ∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1)) := by
  rw [integral_eq_mellin]
  set U : Set ℂ := {s | 0 < s.re}
  have hU : IsOpen U := isOpen_lt continuous_const continuous_re
  have hL : AnalyticOnNhd ℂ (LFunction χ) U :=
    (differentiable_LFunction hχ).differentiableOn.analyticOnNhd hU
  have hA' : DifferentiableOn ℂ (fun s ↦ s * mellin (partialSum χ) (-s)) U :=
    fun z hz ↦ (differentiableAt_mul_mellin_partialSum hχ hz).differentiableWithinAt
  have hA := hA'.analyticOnNhd hU
  refine hL.eqOn_of_preconnected_of_eventuallyEq hA (convex_halfSpace_re_gt 0).isPreconnected
    (show (2 : ℂ) ∈ U by simp [U]) ?_ hs
  filter_upwards [(isOpen_lt continuous_const continuous_re).mem_nhds
    (show (1 : ℝ) < (2 : ℂ).re by norm_num)] with z hz
  rw [← integral_eq_mellin, LFunction_eq_LSeries χ hz]
  refine LSeries_eq_mul_integral _ le_rfl (by linarith) (χ.LSeriesSummable_of_one_lt_re hz) ?_
  exact IsBigO.of_bound (N + 1) (Eventually.of_forall fun n ↦ by simpa using norm_sum_Icc_le hχ n)

/-- A bound for the `L`-function of a nontrivial Dirichlet character `χ` modulo `N` in the
half-plane `re s > 0`: `‖L(χ, s)‖ ≤ (N + 1) ‖s‖ / re s`. -/
theorem norm_LFunction_le {χ : DirichletCharacter ℂ N} (hχ : χ ≠ 1) {s : ℂ} (hs : 0 < s.re) :
    ‖LFunction χ s‖ ≤ (N + 1) * ‖s‖ / s.re := by
  rw [LFunction_eq_mul_integral hχ hs, norm_mul]
  have hint : IntegrableOn (fun t : ℝ ↦ t ^ (-s.re - 1)) (Ioi 1) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) one_pos
  have hval : ∫ t in Ioi (1 : ℝ), t ^ (-s.re - 1) = 1 / s.re := by
    rw [integral_Ioi_rpow_of_lt (by linarith) one_pos]
    simp
  have hle : ‖∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖ ≤
      (N + 1) * (1 / s.re) := by
    rw [← hval, ← integral_const_mul]
    refine norm_integral_le_of_norm_le (hint.const_mul _) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [norm_mul, norm_cpow_eq_rpow_re_of_pos (one_pos.trans ht),
      show (-(s + 1)).re = -s.re - 1 by simp; ring]
    exact mul_le_mul_of_nonneg_right (norm_sum_Icc_le hχ _)
      (Real.rpow_nonneg (zero_le_one.trans (le_of_lt ht)) _)
  calc ‖s‖ * ‖∫ t in Ioi (1 : ℝ), (∑ k ∈ Icc 1 ⌊t⌋₊, χ k) * (t : ℂ) ^ (-(s + 1))‖
      ≤ ‖s‖ * ((N + 1) * (1 / s.re)) := by gcongr
    _ = (N + 1) * ‖s‖ / s.re := by ring

end DirichletCharacter
