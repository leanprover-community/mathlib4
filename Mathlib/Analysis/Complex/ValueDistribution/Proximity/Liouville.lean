/-
Copyright (c) 2026 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Analysis.Complex.ValueDistribution.Proximity.Basic

import Mathlib.Analysis.Asymptotics.SpecificAsymptotics
import Mathlib.Analysis.Complex.JensenFormula
import Mathlib.Analysis.Complex.Liouville
import Mathlib.Analysis.Polynomial.Basic
import Mathlib.Topology.Algebra.Polynomial

/-!
# Liouville-Type Results for the Proximity Function

This file establishes two Liouville-type results for the proximity function.

- `ValueDistribution.proximity_isBigO_one_iff_isConst`: An entire function `f : ℂ → ℂ` is constant
  if and only if `proximity f ⊤` is `O(1)` along `atTop`

- `ValueDistribution.proximity_isBigO_log_iff_exists_eq_polynomial`: An entire function `f : ℂ → ℂ`
  is a polynomial if and only if `proximity f ⊤` is `O(log)` along `atTop`.
-/

public section

open Asymptotics Bornology Complex Filter Metric Real Set

variable {f : ℂ → ℂ} {w : ℂ}

namespace ValueDistribution

/-!
## Value-Distribution-Theoretic Form of Liouville's Theorem
-/

/--
Special case of the Poisson–Jensen Estimate,
`AnalyticOnNhd.log_norm_le_mul_circleAverage_posLog_norm`: For an entire function `f`, `log ‖f w‖`
is bounded by three times the proximity function evaluated at `2 * ‖w‖`.
-/
lemma _root_.AnalyticOnNhd.log_norm_le_three_mul_proximity (h₁f : AnalyticOnNhd ℂ f univ) :
    Real.log ‖f w‖ ≤ 3 * proximity f ⊤ (2 * ‖w‖) := by
  rw [proximity_top]
  obtain rfl | hw := eq_or_ne w 0
  · simp only [norm_zero, mul_zero, circleAverage_zero]
    linarith [Real.log_le_posLog ‖f 0‖, posLog_nonneg (x := ‖f 0‖)]
  convert (h₁f.mono (subset_univ _)).log_norm_le_mul_circleAverage_posLog_norm (c := 0)
    (R := 2 * ‖w‖) (w := w) (by simp [hw]) using 2
  rw [sub_zero]
  field_simp
  ring

/--
The Liouville theorem: An entire function `ℂ → ℂ` has bounded proximity function if and only if it
is constant. This is a value-distribution-theoretic form of Liouville's theorem. See
`Differentiable.isConst_of_isBounded` for the classic version.
-/
theorem proximity_isBigO_one_iff_isConst (h₁f : AnalyticOnNhd ℂ f univ) :
    proximity f ⊤ =O[atTop] (1 : ℝ → ℝ) ↔ f.IsConst := by
  have hcont : Continuous f := h₁f.continuous
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · rw [← Continuous.isBounded_range_iff_isBigO_atTop_of_even (by fun_prop) proximity_even,
      isBounded_iff_forall_norm_le] at h
    obtain ⟨C, hC⟩ := h
    refine (analyticOnNhd_univ_iff_differentiable.1 h₁f).isConst_of_isBounded
      (isBounded_iff_forall_norm_le.2 ⟨exp (3 * C), ?_⟩)
    rintro _ ⟨y, rfl⟩
    obtain hy | hy := eq_or_ne (f y) 0
    · rw [hy, norm_zero]
      positivity
    rw [← Real.log_le_log_iff (norm_pos_iff.2 hy) (Real.exp_pos _), Real.log_exp]
    calc Real.log ‖f y‖
      _ ≤ 3 * proximity f ⊤ (2 * ‖y‖) := h₁f.log_norm_le_three_mul_proximity
      _ ≤ 3 * C := by
        gcongr
        exact (Real.le_norm_self _).trans (hC _ ⟨2 * ‖y‖, rfl⟩)
  · obtain ⟨c, rfl⟩ := h.exists_eq_const
    refine .of_bound (log⁺ ‖c‖) ?_
    unfold Function.const
    simp [abs_of_nonneg posLog_nonneg]

/-!
## Value-Distribution-Theoretic Form of Liouville's Theorem, at Log-Scale
-/

/-- The proximity function of a polynomial is `O(log)`. -/
lemma proximity_polynomial_isBigO_log (p : Polynomial ℂ) :
    proximity p.eval ⊤ =O[atTop] Real.log := by
  obtain ⟨C, hC⟩ := p.isBigO_cobounded_pow_natDegree.bound
  obtain ⟨R, -, hR⟩ := (hasBasis_cobounded_compl_closedBall (0 : ℂ)).eventually_iff.1 hC
  have hcont : Continuous (log⁺ ‖p.eval ·‖) := by fun_prop
  set g : ℝ → ℝ := (log⁺ C + p.natDegree * Real.log ·)
  have hg_isBigO : g =O[atTop] Real.log :=
    isLittleO_const_log_atTop.isBigO.add (isBigO_const_mul_self _ _ _)
  refine IsBigO.trans (.of_bound 1 ?_) hg_isBigO
  filter_upwards [eventually_ge_atTop 1, eventually_gt_atTop R] with r hr hRr
  have habs : |r| = r := abs_of_nonneg (by linarith)
  have hgr : 0 ≤ g r :=
    add_nonneg posLog_nonneg (mul_nonneg (Nat.cast_nonneg _) (Real.log_nonneg hr))
  rw [one_mul, Real.norm_of_nonneg (proximity_nonneg _), Real.norm_of_nonneg hgr, proximity_top]
  refine circleAverage_mono_on_of_le_circle hcont.continuousOn.circleIntegrable' fun x hx ↦ ?_
  rw [mem_sphere_zero_iff_norm, habs] at hx
  calc log⁺ ‖p.eval x‖
    _ ≤ log⁺ (C * r ^ p.natDegree) := by
      refine posLog_le_posLog (neg_one_lt_zero.le.trans (norm_nonneg _)) ?_
      have hxR : x ∈ (closedBall (0 : ℂ) R)ᶜ := by simpa [hx] using hRr
      simpa only [norm_pow, hx] using hR hxR
    _ ≤ log⁺ C + log⁺ (r ^ p.natDegree) := posLog_mul
    _ = log⁺ C + p.natDegree * log⁺ r := by rw [posLog_pow]
    _ = g r := by rw [posLog_eq_log (x := r) (by rwa [habs])]

/--
The log-scale Liouville theorem: an entire function `ℂ → ℂ` has proximity function `O(log)` if and
only if it is a polynomial. See `Differentiable.exists_eq_polynomial_eval_of_isBigO_pow` for the
classic version.
-/
theorem proximity_isBigO_log_iff_exists_eq_polynomial (h₁f : AnalyticOnNhd ℂ f univ) :
    proximity f ⊤ =O[atTop] Real.log ↔ ∃ p : Polynomial ℂ, f = p.eval := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · obtain ⟨C, hC⟩ := h.bound
    refine ((analyticOnNhd_univ_iff_differentiable.1 h₁f).exists_eq_polynomial_eval_of_isBigO_pow
      (n := ⌈3 * C⌉₊) (.of_bound (Real.exp (3 * C * Real.log 2)) ?_)).imp fun p hp ↦ hp.2
    simp only [norm_pow]
    have htend : Tendsto (2 * ‖·‖) (cobounded ℂ) atTop :=
      tendsto_norm_cobounded_atTop.const_mul_atTop two_pos
    filter_upwards [htend.eventually hC, eventually_cobounded_le_norm 1,
      htend.eventually (eventually_ge_atTop 1)] with w hCw hw1 hw2
    obtain hfw | hfw := eq_or_ne (f w) 0
    · rw [hfw, norm_zero]
      positivity
    have hwpos : 0 < ‖w‖ := by linarith
    rw [Real.norm_of_nonneg (proximity_nonneg _), Real.norm_of_nonneg (Real.log_nonneg hw2),
      Real.log_mul two_ne_zero hwpos.ne'] at hCw
    have hlog : Real.log ‖f w‖ ≤ 3 * C * Real.log 2 + ⌈3 * C⌉₊ * Real.log ‖w‖ :=
      calc Real.log ‖f w‖
        _ ≤ 3 * proximity f ⊤ (2 * ‖w‖) := h₁f.log_norm_le_three_mul_proximity
        _ ≤ 3 * (C * (Real.log 2 + Real.log ‖w‖)) := by gcongr
        _ = 3 * C * Real.log 2 + 3 * C * Real.log ‖w‖ := by ring
        _ ≤ 3 * C * Real.log 2 + ⌈3 * C⌉₊ * Real.log ‖w‖ := by
          gcongr
          · exact Real.log_nonneg hw1
          · exact Nat.le_ceil _
    calc ‖f w‖
      _ = Real.exp (Real.log ‖f w‖) := (Real.exp_log (norm_pos_iff.2 hfw)).symm
      _ ≤ Real.exp (3 * C * Real.log 2 + ⌈3 * C⌉₊ * Real.log ‖w‖) := Real.exp_le_exp.2 hlog
      _ = Real.exp (3 * C * Real.log 2) * ‖w‖ ^ ⌈3 * C⌉₊ := by
        rw [Real.exp_add, ← Real.log_pow, Real.exp_log (by positivity)]
  · rintro ⟨p, rfl⟩
    exact proximity_polynomial_isBigO_log p

end ValueDistribution
