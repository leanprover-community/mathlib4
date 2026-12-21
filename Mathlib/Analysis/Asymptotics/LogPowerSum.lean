/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Analysis.Calculus.Deriv.Comp
public import Mathlib.Analysis.Calculus.Deriv.MeanValue
public import Mathlib.Analysis.PSeries
public import Mathlib.Analysis.SpecialFunctions.Log.Deriv
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv

/-!
# Discrete Logarithmic-Power Sum Asymptotics via Mean-Value Telescoping

This file establishes `MeasureTheory`-free discrete sum asymptotics using elementary 1D Mean-Value
Theorem telescoping on `(log x)^(k + 1) / (k + 1)`, `log (log x)`, and `x^δ (log x)^k / δ`:

* `Asymptotics.summable_log_rpow_div_of_lt_neg_one`: for `k < -1`, `∑ u, (log u)^k / u` converges.
* `Asymptotics.isTheta_sum_log_rpow_div`: for `k > -1`,
  `∑_{u < n} (log u)^k / u = Θ((log n)^(k + 1))`.
* `Asymptotics.isTheta_sum_inv_mul_log`: at critical `k = -1`,
  `∑_{u < n} 1 / (u * log u) = Θ(log (log n))`.
* `Asymptotics.isBigO_sum_rpow_mul_log_rpow`: for `δ > 0` and any `k : ℝ`,
  `∑_{u < n} u^(δ - 1) * (log u)^k = O(n^δ * (log n)^k)`.
-/

public section

open Finset Real Filter
open scoped Topology

namespace Asymptotics

/-- Telescoping sum `∑ u ∈ Finset.Ico m n, (F (u + 1) - F u) = F n - F m` for `m ≤ n`. -/
lemma sum_Ico_sub_succ (F : ℕ → ℝ) {m n : ℕ} (hmn : m ≤ n) :
    ∑ u ∈ Finset.Ico m n, (F (u + 1) - F u) = F n - F m := by
  induction n, hmn using Nat.le_induction with
  | base => simp
  | succ k hmk ih =>
    rw [Finset.sum_Ico_succ_top hmk, ih]
    ring

/-- Mean-value step for `(log x)^(k + 1) / (k + 1)` on `[u, u + 1]` (`u ≥ 2`, `k ≠ -1`). -/
lemma mvt_log_rpow_step (k : ℝ) (hk : k ≠ -1) {u : ℕ} (hu : 2 ≤ u) :
    (min 1 ((2 : ℝ) ^ k) / 2) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) ≤
      (Real.log ((u + 1 : ℕ) : ℝ)) ^ (k + 1) / (k + 1) -
        (Real.log (u : ℝ)) ^ (k + 1) / (k + 1) ∧
    (Real.log ((u + 1 : ℕ) : ℝ)) ^ (k + 1) / (k + 1) -
        (Real.log (u : ℝ)) ^ (k + 1) / (k + 1) ≤
      max 1 ((2 : ℝ) ^ k) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
  let F : ℝ → ℝ := fun x => (Real.log x) ^ (k + 1) / (k + 1)
  have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
  have hu_gt1 : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
  have hu1_eq : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
  have hk1 : k + 1 ≠ 0 := by intro h; apply hk; linarith
  have hderiv : ∀ x ∈ Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ),
      HasDerivAt F ((Real.log x) ^ k / x) x := by
    intro x hx
    have hx_gt1 : 1 < x := lt_of_lt_of_le hu_gt1 hx.1
    have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
    have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
    have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx_pos)
    have hd2 : HasDerivAt (fun y : ℝ => y ^ (k + 1)) ((k + 1) * (Real.log x) ^ (k + 1 - 1))
        (Real.log x) := Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlog_pos))
    have hd3 : HasDerivAt F (((k + 1) * (Real.log x) ^ (k + 1 - 1) * x⁻¹) / (k + 1)) x :=
      (hd2.comp x hd1).div_const (k + 1)
    have hval : ((k + 1) * (Real.log x) ^ (k + 1 - 1) * x⁻¹) / (k + 1) =
        (Real.log x) ^ k / x := by
      have hsub : k + 1 - 1 = k := by ring
      rw [hsub]; field_simp [hk1, ne_of_gt hx_pos]
    rwa [hval] at hd3
  have hcont : ContinuousOn F (Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ)) :=
    fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
  have hab : (u : ℝ) < ((u + 1 : ℕ) : ℝ) := by rw [hu1_eq]; linarith
  obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F (fun x => (Real.log x) ^ k / x)
    hab hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
  have hlen : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by rw [hu1_eq]; ring
  rw [hlen, div_one] at hc_eq
  change (min 1 ((2 : ℝ) ^ k) / 2) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) ≤
      F ((u + 1 : ℕ) : ℝ) - F (u : ℝ) ∧
    F ((u + 1 : ℕ) : ℝ) - F (u : ℝ) ≤ max 1 ((2 : ℝ) ^ k) * ((Real.log (u : ℝ)) ^ k / (u : ℝ))
  rw [← hc_eq]
  have hc_pos : 0 < c := lt_trans hu_pos hc_mem.1
  have hc_le_2u : c ≤ 2 * (u : ℝ) := by
    have : ((u + 1 : ℕ) : ℝ) ≤ 2 * (u : ℝ) := by
      rw [hu1_eq]; exact_mod_cast (by omega : u + 1 ≤ 2 * u)
    exact le_trans (le_of_lt hc_mem.2) this
  have hc_le_sq : c ≤ (u : ℝ) ^ 2 := by
    have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
    nlinarith
  have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos hu_gt1
  have hlog_c_ge : Real.log (u : ℝ) ≤ Real.log c := Real.log_le_log hu_pos (le_of_lt hc_mem.1)
  have hlog_c_le : Real.log c ≤ 2 * Real.log (u : ℝ) := by
    calc Real.log c ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hc_pos hc_le_sq
      _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
  have hlog_c_pos : 0 < Real.log c := lt_of_lt_of_le hlog_u_pos hlog_c_ge
  have hrpow_bounds :
      min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k ≤ (Real.log c) ^ k ∧
      (Real.log c) ^ k ≤ max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k := by
    rcases le_or_gt 0 k with hk_nonneg | hk_neg
    · constructor
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ 1 * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_left _ _
          _ = (Real.log (u : ℝ)) ^ k := one_mul _
          _ ≤ (Real.log c) ^ k := Real.rpow_le_rpow (le_of_lt hlog_u_pos) hlog_c_ge hk_nonneg
      · calc (Real.log c) ^ k ≤ (2 * Real.log (u : ℝ)) ^ k :=
              Real.rpow_le_rpow (le_of_lt hlog_c_pos) hlog_c_le hk_nonneg
          _ = (2 : ℝ) ^ k * (Real.log (u : ℝ)) ^ k :=
              Real.mul_rpow zero_le_two (le_of_lt hlog_u_pos)
          _ ≤ max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k := by gcongr; exact le_max_right _ _
    · constructor
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ (2 : ℝ) ^ k * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_right _ _
          _ = (2 * Real.log (u : ℝ)) ^ k :=
              (Real.mul_rpow zero_le_two (le_of_lt hlog_u_pos)).symm
          _ ≤ (Real.log c) ^ k :=
              Real.rpow_le_rpow_of_nonpos hlog_c_pos hlog_c_le (le_of_lt hk_neg)
      · calc (Real.log c) ^ k ≤ (Real.log (u : ℝ)) ^ k :=
              Real.rpow_le_rpow_of_nonpos hlog_u_pos hlog_c_ge (le_of_lt hk_neg)
          _ = 1 * (Real.log (u : ℝ)) ^ k := (one_mul _).symm
          _ ≤ max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k := by gcongr; exact le_max_left _ _
  constructor
  · have hc_inv : 1 / (2 * (u : ℝ)) ≤ 1 / c := one_div_le_one_div_of_le hc_pos hc_le_2u
    calc (min 1 ((2 : ℝ) ^ k) / 2) * ((Real.log (u : ℝ)) ^ k / (u : ℝ))
        = (min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k) * (1 / (2 * (u : ℝ))) := by ring
      _ ≤ (Real.log c) ^ k * (1 / c) :=
          mul_le_mul hrpow_bounds.1 hc_inv (by positivity)
            (Real.rpow_nonneg (le_of_lt hlog_c_pos) k)
      _ = (Real.log c) ^ k / c := by ring
  · have hc_inv : 1 / c ≤ 1 / (u : ℝ) := one_div_le_one_div_of_le hu_pos (le_of_lt hc_mem.1)
    calc (Real.log c) ^ k / c = (Real.log c) ^ k * (1 / c) := by ring
      _ ≤ (max 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k) * (1 / (u : ℝ)) :=
          mul_le_mul hrpow_bounds.2 hc_inv (by positivity)
            (mul_nonneg (le_trans zero_le_one (le_max_left _ _)) (by positivity))
      _ = max 1 ((2 : ℝ) ^ k) * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by ring

/-- For every `k < -1`, the logarithmic series `∑ u, (log u)^k / u` converges. -/
theorem summable_log_rpow_div_of_lt_neg_one {k : ℝ} (hk : k < -1) :
    Summable (fun u : ℕ => (Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
  have hk_ne : k ≠ -1 := by linarith
  have hk1_neg : k + 1 < 0 := by linarith
  let c_min : ℝ := min 1 ((2 : ℝ) ^ k) / 2
  have hc_min_pos : 0 < c_min := by
    dsimp [c_min]
    have : 0 < min 1 ((2 : ℝ) ^ k) := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two k)
    linarith
  suffices hshift : Summable (fun m : ℕ => (Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ)) by
    exact (summable_nat_add_iff 2).mp hshift
  refine summable_of_sum_range_le (c := -((Real.log (2 : ℝ)) ^ (k + 1) / (k + 1)) / c_min)
    (fun m => ?_) (fun N => ?_)
  · have hm2 : (1 : ℝ) < ((m + 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 < m + 2)
    have hlog_pos : 0 < Real.log ((m + 2 : ℕ) : ℝ) := Real.log_pos hm2
    positivity
  · let F : ℕ → ℝ := fun u => (Real.log (u : ℝ)) ^ (k + 1) / (k + 1)
    have hsum_bound : c_min * ∑ m ∈ Finset.range N,
        (Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ) ≤ F (N + 2) - F 2 := by
      rw [Finset.mul_sum]
      calc ∑ m ∈ Finset.range N, c_min * ((Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ))
          ≤ ∑ m ∈ Finset.range N, (F (m + 2 + 1) - F (m + 2)) := by
            gcongr with m _
            exact (mvt_log_rpow_step k hk_ne (u := m + 2) (by omega)).1
        _ = ∑ u ∈ Finset.Ico 2 (N + 2), (F (u + 1) - F u) := by
            rw [← Finset.sum_Ico_add' (fun u => F (u + 1) - F u) 0 N 2]; simp
        _ = F (N + 2) - F 2 := sum_Ico_sub_succ F (by omega)
    have hFN_nonpos : F (N + 2) ≤ 0 := by
      dsimp [F]
      have hlog_pos : 0 < Real.log ((N + 2 : ℕ) : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < N + 2))
      exact div_nonpos_of_nonneg_of_nonpos
        (Real.rpow_nonneg (le_of_lt hlog_pos) _) (le_of_lt hk1_neg)
    have hle : c_min * ∑ m ∈ Finset.range N,
        (Real.log ((m + 2 : ℕ) : ℝ)) ^ k / ((m + 2 : ℕ) : ℝ) ≤ -F 2 := by linarith
    exact (le_div_iff₀' hc_min_pos).mpr hle

/-- For every real `k > -1`, `∑_{u < n} (log u)^k / u = Θ((log n)^(k + 1))`. -/
theorem isTheta_sum_log_rpow_div {k : ℝ} (hk : -1 < k) :
    (fun n : ℕ => ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ)) =Θ[atTop]
      fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1) := by
  have hk_ne : k ≠ -1 := by linarith
  have hk1_pos : 0 < k + 1 := by linarith
  let F : ℕ → ℝ := fun u => (Real.log (u : ℝ)) ^ (k + 1) / (k + 1)
  let c_min : ℝ := min 1 ((2 : ℝ) ^ k) / 2
  let c_max : ℝ := max 1 ((2 : ℝ) ^ k)
  have hc_min_pos : 0 < c_min := by
    dsimp [c_min]
    have : 0 < min 1 ((2 : ℝ) ^ k) := lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two k)
    linarith
  have hc_max_pos : 0 < c_max := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let S2 : ℝ := ∑ u ∈ Finset.range 2, (Real.log (u : ℝ)) ^ k / (u : ℝ)
  have h_tendsto : Tendsto (fun n : ℕ => (Real.log (n : ℝ)) ^ (k + 1)) atTop atTop :=
    (tendsto_rpow_atTop hk1_pos).comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  constructor
  · refine IsBigO.of_bound (|S2| + 1 / ((k + 1) * c_min)) ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop 1)] with n hn hpow_ge1
    have hsplit : ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) =
        S2 + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ hn).symm
    have hIco_nonneg : 0 ≤ ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      refine Finset.sum_nonneg fun u hu => ?_
      rw [Finset.mem_Ico] at hu
      have hlog_pos : 0 < Real.log (u : ℝ) :=
        Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      positivity
    have hIco_ub : c_min * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) ≤
        F n - F 2 := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ Finset.Ico 2 n, c_min * ((Real.log (u : ℝ)) ^ k / (u : ℝ))
          ≤ ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) := by
            gcongr with u hu; rw [Finset.mem_Ico] at hu
            exact (mvt_log_rpow_step k hk_ne hu.1).1
        _ = F n - F 2 := sum_Ico_sub_succ F hn
    have hF2_nonneg : 0 ≤ F 2 := by
      dsimp [F]
      have : 0 < Real.log (2 : ℝ) := Real.log_pos one_lt_two
      positivity
    have hIco_le : ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) ≤
        (1 / ((k + 1) * c_min)) * (Real.log (n : ℝ)) ^ (k + 1) := by
      have h1 : ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) ≤ F n / c_min :=
        (le_div_iff₀' hc_min_pos).mpr (by linarith)
      calc ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)
          ≤ F n / c_min := h1
        _ = (1 / ((k + 1) * c_min)) * (Real.log (n : ℝ)) ^ (k + 1) := by
          dsimp [F]; rw [div_div, one_div_mul_eq_div]
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hpow_ge1), hsplit]
    have hS2_mul : |S2| ≤ |S2| * (Real.log (n : ℝ)) ^ (k + 1) :=
      le_mul_of_one_le_right (abs_nonneg S2) hpow_ge1
    calc |S2 + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)|
        ≤ |S2| + |∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)| := abs_add_le _ _
      _ = |S2| + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
          rw [abs_of_nonneg hIco_nonneg]
      _ ≤ (|S2| + 1 / ((k + 1) * c_min)) * (Real.log (n : ℝ)) ^ (k + 1) := by linarith
  · refine IsBigO.of_bound (2 * (k + 1) * c_max) ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop
        (max 1 (2 * ((Real.log (2 : ℝ)) ^ (k + 1) + (k + 1) * c_max * |S2|))))] with n hn hlarge
    have hpow_ge1 : 1 ≤ (Real.log (n : ℝ)) ^ (k + 1) := le_trans (le_max_left _ _) hlarge
    have hpow_pos : 0 < (Real.log (n : ℝ)) ^ (k + 1) := lt_of_lt_of_le zero_lt_one hpow_ge1
    have hlarge2 : 2 * ((Real.log (2 : ℝ)) ^ (k + 1) + (k + 1) * c_max * |S2|) ≤
        (Real.log (n : ℝ)) ^ (k + 1) := le_trans (le_max_right _ _) hlarge
    have hsplit : ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) =
        S2 + ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) :=
      (Finset.sum_range_add_sum_Ico _ hn).symm
    have hIco_lb : F n - F 2 ≤
        c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      rw [Finset.mul_sum]
      calc F n - F 2 = ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) :=
            (sum_Ico_sub_succ F hn).symm
        _ ≤ ∑ u ∈ Finset.Ico 2 n, c_max * ((Real.log (u : ℝ)) ^ k / (u : ℝ)) := by
            gcongr with u hu; rw [Finset.mem_Ico] at hu
            exact (mvt_log_rpow_step k hk_ne hu.1).2
    have hdiff : (k + 1) * (F n - F 2) =
        (Real.log (n : ℝ)) ^ (k + 1) - (Real.log (2 : ℝ)) ^ (k + 1) := by
      dsimp [F]; field_simp [ne_of_gt hk1_pos]
    have hstep1 : (Real.log (n : ℝ)) ^ (k + 1) - (Real.log (2 : ℝ)) ^ (k + 1) ≤
        (k + 1) * c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      calc (Real.log (n : ℝ)) ^ (k + 1) - (Real.log (2 : ℝ)) ^ (k + 1)
          = (k + 1) * (F n - F 2) := hdiff.symm
        _ ≤ (k + 1) * (c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ)) :=
            mul_le_mul_of_nonneg_left hIco_lb (le_of_lt hk1_pos)
        _ = (k + 1) * c_max * ∑ u ∈ Finset.Ico 2 n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by ring
    have hkc_pos : 0 < (k + 1) * c_max := mul_pos hk1_pos hc_max_pos
    have hS2_term : -((k + 1) * c_max * |S2|) ≤ (k + 1) * c_max * S2 := by
      have := mul_le_mul_of_nonneg_left (neg_abs_le S2) (le_of_lt hkc_pos); linarith
    have hfull_bound : (Real.log (n : ℝ)) ^ (k + 1) ≤
        (2 * (k + 1) * c_max) * ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      rw [hsplit]; linarith
    have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) := by
      by_contra hneg; push Not at hneg
      have : (2 * (k + 1) * c_max) * ∑ u ∈ Finset.range n, (Real.log (u : ℝ)) ^ k / (u : ℝ) < 0 :=
        mul_neg_of_pos_of_neg (by positivity) hneg
      linarith
    simp only [Real.norm_eq_abs, abs_of_pos hpow_pos, abs_of_nonneg hsum_nonneg]
    exact hfull_bound

/-- At critical `k = -1`, `∑_{u < n} 1 / (u * log u) = Θ(log (log n))`. -/
theorem isTheta_sum_inv_mul_log :
    (fun n : ℕ => ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ))) =Θ[atTop]
      fun n : ℕ => Real.log (Real.log (n : ℝ)) := by
  let F : ℕ → ℝ := fun u => Real.log (Real.log (u : ℝ))
  have hS2_zero : ∑ u ∈ Finset.range 2, 1 / ((u : ℝ) * Real.log (u : ℝ)) = 0 := by
    rw [Finset.sum_range_succ, Finset.sum_range_one]; simp
  have hstep : ∀ {u : ℕ}, 2 ≤ u →
      (1 / 4 : ℝ) * (1 / ((u : ℝ) * Real.log (u : ℝ))) ≤ F (u + 1) - F u ∧
      F (u + 1) - F u ≤ 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
    intro u hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_gt1 : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
    have hu1_eq : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
    let G : ℝ → ℝ := fun x => Real.log (Real.log x)
    have hderiv : ∀ x ∈ Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ),
        HasDerivAt G (1 / (x * Real.log x)) x := by
      intro x hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le hu_gt1 hx.1
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have hd1 : HasDerivAt Real.log x⁻¹ x := Real.hasDerivAt_log (ne_of_gt hx_pos)
      have hd2 : HasDerivAt Real.log (Real.log x)⁻¹ (Real.log x) :=
        Real.hasDerivAt_log (ne_of_gt hlog_pos)
      have hd3 : HasDerivAt G ((Real.log x)⁻¹ * x⁻¹) x := hd2.comp x hd1
      have hval : (Real.log x)⁻¹ * x⁻¹ = 1 / (x * Real.log x) := by
        field_simp [ne_of_gt hx_pos, ne_of_gt hlog_pos]
      rwa [hval] at hd3
    have hcont : ContinuousOn G (Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hab : (u : ℝ) < ((u + 1 : ℕ) : ℝ) := by rw [hu1_eq]; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G (fun x => 1 / (x * Real.log x))
      hab hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hlen : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by rw [hu1_eq]; ring
    rw [hlen, div_one] at hc_eq
    have hFG : F (u + 1) - F u = 1 / (c * Real.log c) := hc_eq.symm
    rw [hFG]
    have hc_pos : 0 < c := lt_trans hu_pos hc_mem.1
    have hc_le_2u : c ≤ 2 * (u : ℝ) := by
      rw [hu1_eq] at hc_mem
      have : (u : ℝ) + 1 ≤ 2 * (u : ℝ) := by exact_mod_cast (by omega : u + 1 ≤ 2 * u)
      linarith [hc_mem.2]
    have hc_le_sq : c ≤ (u : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu
      nlinarith
    have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos hu_gt1
    have hlog_c_ge : Real.log (u : ℝ) ≤ Real.log c := Real.log_le_log hu_pos (le_of_lt hc_mem.1)
    have hlog_c_le : Real.log c ≤ 2 * Real.log (u : ℝ) := by
      calc Real.log c ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hc_pos hc_le_sq
        _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
    constructor
    · have hprod_le : c * Real.log c ≤ 4 * ((u : ℝ) * Real.log (u : ℝ)) := by
        calc c * Real.log c ≤ (2 * (u : ℝ)) * (2 * Real.log (u : ℝ)) :=
              mul_le_mul hc_le_2u hlog_c_le (le_trans (le_of_lt hlog_u_pos) hlog_c_ge)
                (by positivity)
          _ = 4 * ((u : ℝ) * Real.log (u : ℝ)) := by ring
      have := one_div_le_one_div_of_le
        (mul_pos hc_pos (lt_of_lt_of_le hlog_u_pos hlog_c_ge)) hprod_le
      linarith [show (1 : ℝ) / (4 * ((u : ℝ) * Real.log (u : ℝ))) =
          (1 / 4) * (1 / ((u : ℝ) * Real.log (u : ℝ))) by ring]
    · apply one_div_le_one_div_of_le (mul_pos hu_pos hlog_u_pos)
      exact mul_le_mul (le_of_lt hc_mem.1) hlog_c_ge (le_of_lt hlog_u_pos) (le_of_lt hc_pos)
  have h_tendsto : Tendsto (fun n : ℕ => F n) atTop atTop :=
    Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  constructor
  · refine IsBigO.of_bound (4 + 4 * |F 2|) ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop 1)] with n hn hFn_ge1
    have hsplit : ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) =
        ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hn, hS2_zero, zero_add]
    have hIco_ub : (1 / 4 : ℝ) * ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) ≤
        F n - F 2 := by
      rw [Finset.mul_sum]
      calc ∑ u ∈ Finset.Ico 2 n, (1 / 4 : ℝ) * (1 / ((u : ℝ) * Real.log (u : ℝ)))
          ≤ ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) := by
            gcongr with u hu; rw [Finset.mem_Ico] at hu; exact (hstep hu.1).1
        _ = F n - F 2 := sum_Ico_sub_succ F hn
    have hIco_nonneg : 0 ≤ ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      refine Finset.sum_nonneg fun u hu => ?_
      rw [Finset.mem_Ico] at hu
      have : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
      positivity
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hFn_ge1), hsplit, abs_of_nonneg hIco_nonneg]
    have hneg_F2 : -F 2 ≤ |F 2| := neg_le_abs (F 2)
    have habs_Fn : |F 2| ≤ |F 2| * F n := le_mul_of_one_le_right (abs_nonneg _) hFn_ge1
    linarith
  · refine IsBigO.of_bound 2 ?_
    filter_upwards [eventually_ge_atTop 2,
      h_tendsto.eventually (eventually_ge_atTop (max 1 (2 * F 2)))] with n hn hFn
    have hFn_ge1 : 1 ≤ F n := le_trans (le_max_left _ _) hFn
    have hFn_ge2F2 : 2 * F 2 ≤ F n := le_trans (le_max_right _ _) hFn
    have hsplit : ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) =
        ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      rw [← Finset.sum_range_add_sum_Ico _ hn, hS2_zero, zero_add]
    have hIco_lb : F n - F 2 ≤ ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      calc F n - F 2 = ∑ u ∈ Finset.Ico 2 n, (F (u + 1) - F u) := (sum_Ico_sub_succ F hn).symm
        _ ≤ ∑ u ∈ Finset.Ico 2 n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
            gcongr with u hu; rw [Finset.mem_Ico] at hu; exact (hstep hu.1).2
    have hsum_ge : F n / 2 ≤ ∑ u ∈ Finset.range n, 1 / ((u : ℝ) * Real.log (u : ℝ)) := by
      rw [hsplit]; linarith
    simp only [Real.norm_eq_abs]
    rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hFn_ge1),
      abs_of_nonneg (le_trans (by linarith) hsum_ge)]
    linarith

/-- Root-dominated sum estimate: for `δ > 0` and any `k : ℝ`,
`∑_{u < n} u^(δ - 1) * (log u)^k = O(n^δ * (log n)^k)`. -/
theorem isBigO_sum_rpow_mul_log_rpow {δ : ℝ} (hδ : 0 < δ) (k : ℝ) :
    (fun n : ℕ => ∑ u ∈ Finset.range n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k) =O[atTop]
      fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
  let F : ℝ → ℝ := fun x => x ^ δ * (Real.log x) ^ k / δ
  obtain ⟨u₀, hu₀_ge2, hu₀_log⟩ :
      ∃ u₀ : ℕ, 2 ≤ u₀ ∧ 2 * |k| / δ + 1 ≤ Real.log (u₀ : ℝ) := by
    have ht := (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop).eventually
      (eventually_ge_atTop (2 * |k| / δ + 1))
    obtain ⟨N, hN⟩ := Filter.eventually_atTop.mp ht
    exact ⟨max N 2, le_max_right _ _, hN (max N 2) (le_max_left _ _)⟩
  let c_low : ℝ := (1 / 2) * min 1 ((2 : ℝ) ^ (δ - 1)) * min 1 ((2 : ℝ) ^ k)
  have hc_low_pos : 0 < c_low := by
    dsimp [c_low]
    have h1 : 0 < min 1 ((2 : ℝ) ^ (δ - 1)) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
    have h2 : 0 < min 1 ((2 : ℝ) ^ k) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
    positivity
  have hstep : ∀ {u : ℕ}, u₀ ≤ u →
      c_low * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k) ≤
        F ((u + 1 : ℕ) : ℝ) - F (u : ℝ) := by
    intro u hu
    have hu2 : 2 ≤ u := le_trans hu₀_ge2 hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu_gt1 : (1 : ℝ) < (u : ℝ) := by exact_mod_cast (by omega : 1 < u)
    have hu1_eq : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
    let F' : ℝ → ℝ := fun x =>
      x ^ (δ - 1) * (Real.log x) ^ k * (1 + k / (δ * Real.log x))
    have hderiv : ∀ x ∈ Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ), HasDerivAt F (F' x) x := by
      intro x hx
      have hx_gt1 : 1 < x := lt_of_lt_of_le hu_gt1 hx.1
      have hx_pos : 0 < x := lt_trans zero_lt_one hx_gt1
      have hlog_pos : 0 < Real.log x := Real.log_pos hx_gt1
      have hd_pow : HasDerivAt (fun y : ℝ => y ^ δ) (δ * x ^ (δ - 1)) x :=
        Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hx_pos))
      have hd_log : HasDerivAt (fun y : ℝ => (Real.log y) ^ k)
          (k * (Real.log x) ^ (k - 1) * x⁻¹) x := by
        have h1 : HasDerivAt (fun z : ℝ => z ^ k) (k * (Real.log x) ^ (k - 1)) (Real.log x) :=
          Real.hasDerivAt_rpow_const (Or.inl (ne_of_gt hlog_pos))
        exact h1.comp x (Real.hasDerivAt_log (ne_of_gt hx_pos))
      have hd_mul : HasDerivAt F
          ((δ * x ^ (δ - 1) * (Real.log x) ^ k +
            x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹)) / δ) x :=
        (hd_pow.mul hd_log).div_const δ
      have hval : (δ * x ^ (δ - 1) * (Real.log x) ^ k +
            x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹)) / δ = F' x := by
        dsimp [F']
        have hlog_pow : (Real.log x) ^ k = (Real.log x) ^ (k - 1) * Real.log x := by
          rw [← Real.rpow_add_one (ne_of_gt hlog_pos) (k - 1)]; ring_nf
        have hx_pow : x ^ δ * x⁻¹ = x ^ (δ - 1) := by
          rw [← Real.rpow_neg_one x, ← Real.rpow_add hx_pos, sub_eq_add_neg]
        have hterm : x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹) =
            k * x ^ (δ - 1) * (Real.log x) ^ (k - 1) := by
          calc x ^ δ * (k * (Real.log x) ^ (k - 1) * x⁻¹)
              = k * (x ^ δ * x⁻¹) * (Real.log x) ^ (k - 1) := by ring
            _ = k * x ^ (δ - 1) * (Real.log x) ^ (k - 1) := by rw [hx_pow]
        rw [hterm, hlog_pow]; field_simp [ne_of_gt hδ, ne_of_gt hlog_pos]
      rwa [hval] at hd_mul
    have hcont : ContinuousOn F (Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ)) :=
      fun x hx => (hderiv x hx).continuousAt.continuousWithinAt
    have hab : (u : ℝ) < ((u + 1 : ℕ) : ℝ) := by rw [hu1_eq]; linarith
    obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope F F'
      hab hcont (fun x hx => hderiv x ⟨le_of_lt hx.1, le_of_lt hx.2⟩)
    have hlen : ((u + 1 : ℕ) : ℝ) - (u : ℝ) = 1 := by rw [hu1_eq]; ring
    rw [hlen, div_one] at hc_eq; rw [← hc_eq]; dsimp [F']
    have hc_pos : 0 < c := lt_trans hu_pos hc_mem.1
    have hc_le_2u : c ≤ 2 * (u : ℝ) := by
      rw [hu1_eq] at hc_mem
      have : (u : ℝ) + 1 ≤ 2 * (u : ℝ) := by exact_mod_cast (by omega : u + 1 ≤ 2 * u)
      linarith [hc_mem.2]
    have hc_le_sq : c ≤ (u : ℝ) ^ 2 := by
      have : (2 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu2
      nlinarith
    have hlog_u_ge : 2 * |k| / δ + 1 ≤ Real.log (u : ℝ) :=
      le_trans hu₀_log (Real.log_le_log (by positivity) (by exact_mod_cast hu))
    have hlog_u_pos : 0 < Real.log (u : ℝ) := Real.log_pos hu_gt1
    have hlog_c_ge : Real.log (u : ℝ) ≤ Real.log c := Real.log_le_log hu_pos (le_of_lt hc_mem.1)
    have hlog_c_pos : 0 < Real.log c := lt_of_lt_of_le hlog_u_pos hlog_c_ge
    have hlog_c_le : Real.log c ≤ 2 * Real.log (u : ℝ) := by
      calc Real.log c ≤ Real.log ((u : ℝ) ^ 2) := Real.log_le_log hc_pos hc_le_sq
        _ = 2 * Real.log (u : ℝ) := by rw [Real.log_pow]; norm_num
    have hfactor : (1 / 2 : ℝ) ≤ 1 + k / (δ * Real.log c) := by
      have habs_le : |k| / (δ * Real.log c) ≤ 1 / 2 := by
        rw [div_le_div_iff₀ (mul_pos hδ hlog_c_pos) zero_lt_two]
        have h1 : 2 * |k| ≤ δ * Real.log (u : ℝ) := by
          have := (div_le_iff₀ hδ).mp (by linarith : 2 * |k| / δ ≤ Real.log (u : ℝ)); linarith
        have h2 : δ * Real.log (u : ℝ) ≤ δ * Real.log c :=
          mul_le_mul_of_nonneg_left hlog_c_ge (le_of_lt hδ)
        linarith
      have hneg : -( |k| / (δ * Real.log c) ) ≤ k / (δ * Real.log c) := by
        rw [← neg_div]; exact div_le_div_of_nonneg_right (neg_abs_le k) (by positivity)
      linarith
    have hc_pow : min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1) ≤ c ^ (δ - 1) := by
      rcases le_or_gt 0 (δ - 1) with hge | hlt
      · calc min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)
            ≤ 1 * (u : ℝ) ^ (δ - 1) := by gcongr; exact min_le_left _ _
          _ = (u : ℝ) ^ (δ - 1) := one_mul _
          _ ≤ c ^ (δ - 1) := Real.rpow_le_rpow (le_of_lt hu_pos) (le_of_lt hc_mem.1) hge
      · calc min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)
            ≤ (2 : ℝ) ^ (δ - 1) * (u : ℝ) ^ (δ - 1) := by gcongr; exact min_le_right _ _
          _ = (2 * (u : ℝ)) ^ (δ - 1) := (Real.mul_rpow zero_le_two (le_of_lt hu_pos)).symm
          _ ≤ c ^ (δ - 1) := Real.rpow_le_rpow_of_nonpos hc_pos hc_le_2u (le_of_lt hlt)
    have hlog_pow : min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k ≤ (Real.log c) ^ k := by
      rcases le_or_gt 0 k with hge | hlt
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ 1 * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_left _ _
          _ = (Real.log (u : ℝ)) ^ k := one_mul _
          _ ≤ (Real.log c) ^ k := Real.rpow_le_rpow (le_of_lt hlog_u_pos) hlog_c_ge hge
      · calc min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k
            ≤ (2 : ℝ) ^ k * (Real.log (u : ℝ)) ^ k := by gcongr; exact min_le_right _ _
          _ = (2 * Real.log (u : ℝ)) ^ k := (Real.mul_rpow zero_le_two (le_of_lt hlog_u_pos)).symm
          _ ≤ (Real.log c) ^ k := Real.rpow_le_rpow_of_nonpos hlog_c_pos hlog_c_le (le_of_lt hlt)
    have hprod12 :
        (min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)) *
          (min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k) ≤
          c ^ (δ - 1) * (Real.log c) ^ k :=
      mul_le_mul hc_pow hlog_pow
        (mul_nonneg (le_min zero_le_one (by positivity)) (by positivity))
        (Real.rpow_nonneg (le_of_lt hc_pos) _)
    calc c_low * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k)
        = ((min 1 ((2 : ℝ) ^ (δ - 1)) * (u : ℝ) ^ (δ - 1)) *
            (min 1 ((2 : ℝ) ^ k) * (Real.log (u : ℝ)) ^ k)) * (1 / 2) := by
          dsimp [c_low]; ring
      _ ≤ (c ^ (δ - 1) * (Real.log c) ^ k) * (1 + k / (δ * Real.log c)) :=
          mul_le_mul hprod12 hfactor (by norm_num) (by positivity)
  let Su₀ : ℝ := ∑ u ∈ Finset.range u₀, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k
  have h_tendsto : Tendsto (fun n : ℕ => (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) atTop atTop := by
    have hlo := (isLittleO_log_rpow_rpow_atTop (-k) (half_pos hδ)).comp_tendsto
      tendsto_natCast_atTop_atTop
    have hev : ∀ᶠ n : ℕ in atTop, (n : ℝ) ^ (δ / 2) ≤ (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
      filter_upwards [hlo.eventuallyLE, eventually_ge_atTop 2] with n hn hn2
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.mpr (by omega)
      have hlog_pos : 0 < Real.log (n : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < n))
      simp only [Function.comp_def, Real.norm_eq_abs,
        abs_of_pos (Real.rpow_pos_of_pos hlog_pos (-k)),
        abs_of_pos (Real.rpow_pos_of_pos hn_pos (δ / 2))] at hn
      have hinv : 1 ≤ (n : ℝ) ^ (δ / 2) * (Real.log (n : ℝ)) ^ k := by
        have h1 := mul_le_mul_of_nonneg_right hn (Real.rpow_nonneg (le_of_lt hlog_pos) k)
        rw [← Real.rpow_add hlog_pos (-k) k, neg_add_cancel, Real.rpow_zero] at h1
        exact h1
      calc (n : ℝ) ^ (δ / 2) = (n : ℝ) ^ (δ / 2) * 1 := (mul_one _).symm
        _ ≤ (n : ℝ) ^ (δ / 2) * ((n : ℝ) ^ (δ / 2) * (Real.log (n : ℝ)) ^ k) :=
            mul_le_mul_of_nonneg_left hinv (by positivity)
        _ = ((n : ℝ) ^ (δ / 2) * (n : ℝ) ^ (δ / 2)) * (Real.log (n : ℝ)) ^ k := by ring
        _ = (n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k := by
            rw [← Real.rpow_add hn_pos]; ring_nf
    exact tendsto_atTop_mono' atTop hev
      ((tendsto_rpow_atTop (half_pos hδ)).comp tendsto_natCast_atTop_atTop)
  refine IsBigO.of_bound (|Su₀| + 1 / (δ * c_low)) ?_
  filter_upwards [eventually_ge_atTop u₀,
    h_tendsto.eventually (eventually_ge_atTop 1)] with n hn hge1
  have hsplit : ∑ u ∈ Finset.range n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k =
      Su₀ + ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k :=
    (Finset.sum_range_add_sum_Ico _ hn).symm
  have hIco_nonneg : 0 ≤ ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k := by
    refine Finset.sum_nonneg fun u hu => ?_
    rw [Finset.mem_Ico] at hu
    have hu2 : 2 ≤ u := le_trans hu₀_ge2 hu.1
    have hlog_pos : 0 < Real.log (u : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u))
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hIco_ub : c_low * ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k ≤
      F (n : ℝ) - F (u₀ : ℝ) := by
    rw [Finset.mul_sum]
    let FN : ℕ → ℝ := fun m => F (m : ℝ)
    calc ∑ u ∈ Finset.Ico u₀ n, c_low * ((u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k)
        ≤ ∑ u ∈ Finset.Ico u₀ n, (FN (u + 1) - FN u) := by
          gcongr with u hu; rw [Finset.mem_Ico] at hu; exact hstep hu.1
      _ = FN n - FN u₀ := sum_Ico_sub_succ FN hn
  have hFu₀_nonneg : 0 ≤ F (u₀ : ℝ) := by
    dsimp [F]
    have hlog_pos : 0 < Real.log (u₀ : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < u₀))
    have hu₀_pos : (0 : ℝ) < (u₀ : ℝ) := Nat.cast_pos.mpr (by omega)
    positivity
  have hIco_le : ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k ≤
      (1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by
    have h1 : ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k ≤
        F (n : ℝ) / c_low := (le_div_iff₀' hc_low_pos).mpr (by linarith)
    calc ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k
        ≤ F (n : ℝ) / c_low := h1
      _ = (1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by
          dsimp [F]; rw [div_div, one_div_mul_eq_div]
  simp only [Real.norm_eq_abs]
  rw [abs_of_pos (lt_of_lt_of_le zero_lt_one hge1), hsplit]
  calc |Su₀ + ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k|
      ≤ |Su₀| + |∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k| :=
          abs_add_le _ _
    _ = |Su₀| + ∑ u ∈ Finset.Ico u₀ n, (u : ℝ) ^ (δ - 1) * (Real.log (u : ℝ)) ^ k := by
          rw [abs_of_nonneg hIco_nonneg]
    _ ≤ |Su₀| * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) +
          (1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by
          gcongr; exact le_mul_of_one_le_right (abs_nonneg Su₀) hge1
    _ = (|Su₀| + 1 / (δ * c_low)) * ((n : ℝ) ^ δ * (Real.log (n : ℝ)) ^ k) := by ring

end Asymptotics
