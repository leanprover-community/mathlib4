/-
Copyright (c) 2026 Tyler Wildberger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tyler Wildberger
-/
module

public import Mathlib.Computability.AkraBazzi.AkraBazzi
public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Continuous Integral-Form Akra–Bazzi Theorem

This file proves the continuous integral formulation of the Akra–Bazzi theorem, discharging the
integral-form `TODO` in `Mathlib.Computability.AkraBazzi.AkraBazzi`:
`T(n) ∈ Θ(n^p * (1 + ∫ x in 1..n, g(x) / x^(p + 1)))`.

Unlike textbook derivations that assume monotonicity of `g`, we derive the sum-to-integral
equivalence directly from `AkraBazziRecurrence.GrowsPolynomially g` on unit intervals `[u, u + 1]`.

## Main results

* `AkraBazziRecurrence.isTheta_integral_asympBound`: For any locally interval-integrable weighted
  driving function `x ↦ g x / x ^ (p a b + 1)` on `[1, ∞)`,
  `T =Θ[atTop] fun n => n ^ p a b * (1 + ∫ x in 1..n, g x / x ^ (p a b + 1))`.
* `AkraBazziRecurrence.isTheta_integral_asympBound_of_continuousOn`: Specialization when `g` is
  continuous on `[1, ∞)`.
-/

@[expose] public section

open Finset Real Filter Asymptotics MeasureTheory
open scoped Topology

namespace AkraBazziRecurrence

variable {α : Type*} [Fintype α] [Nonempty α]
variable {T : ℕ → ℝ} {g : ℝ → ℝ} {a b : α → ℝ} {r : α → ℕ → ℕ}

/-- Continuous integral formulation of the Akra–Bazzi theorem: for any
`R : AkraBazziRecurrence T g a b r` whose weighted integrand `x ↦ g x / x ^ (p a b + 1)`
is locally interval-integrable on `[1, ∞)`,
`T(n) ∈ Θ(n^p * (1 + ∫ x in 1..n, g(x) / x^(p + 1)))`. -/
theorem isTheta_integral_asympBound (R : AkraBazziRecurrence T g a b r)
    (hint : ∀ u : ℕ, 1 ≤ u →
      IntervalIntegrable (fun x : ℝ => g x / x ^ (p a b + 1))
        volume (u : ℝ) ((u + 1 : ℕ) : ℝ)) :
    T =Θ[atTop] fun n : ℕ =>
      (n : ℝ) ^ p a b * (1 + ∫ x in (1 : ℝ)..(n : ℝ), g x / x ^ (p a b + 1)) := by
  refine R.isTheta_asympBound.trans ?_
  set p₀ := p a b
  let h : ℝ → ℝ := fun x => g x / x ^ (p₀ + 1)
  have hh_nonneg_nat : ∀ u : ℕ, 0 ≤ h (u : ℝ) := fun u =>
    div_nonneg (R.g_nonneg u (Nat.cast_nonneg u)) (Real.rpow_nonneg (Nat.cast_nonneg u) _)
  have hh_nonneg : ∀ x : ℝ, 0 < x → 0 ≤ h x := fun x hx =>
    div_nonneg (R.g_nonneg x (le_of_lt hx)) (Real.rpow_nonneg (le_of_lt hx) _)
  obtain ⟨c₁, hc₁_pos, c₂, hc₂_pos, hgp⟩ :=
    R.g_grows_poly (1 / 2) ⟨by norm_num, by norm_num⟩
  obtain ⟨X₀, hX₀⟩ := Filter.eventually_atTop.mp hgp
  let U₀ : ℕ := max 1 (⌈X₀⌉₊ + 1)
  have hU₀_ge1 : 1 ≤ U₀ := le_max_left _ _
  let k_low : ℝ := (c₁ / c₂) * min 1 ((2 : ℝ) ^ (-(p₀ + 1)))
  let k_high : ℝ := (c₂ / c₁) * max 1 ((2 : ℝ) ^ (-(p₀ + 1)))
  have hk_low_pos : 0 < k_low := by
    dsimp [k_low]
    have : 0 < min 1 ((2 : ℝ) ^ (-(p₀ + 1))) :=
      lt_min zero_lt_one (Real.rpow_pos_of_pos zero_lt_two _)
    positivity
  have hk_high_pos : 0 < k_high := by
    dsimp [k_high]
    have : 0 < max 1 ((2 : ℝ) ^ (-(p₀ + 1))) := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    positivity
  have hunit_cmp : ∀ u : ℕ, U₀ ≤ u →
      k_low * h (u : ℝ) ≤ ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x ∧
      (∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x) ≤ k_high * h (u : ℝ) := by
    intro u hu
    have hu1 : 1 ≤ u := le_trans hU₀_ge1 hu
    have hu_pos : (0 : ℝ) < (u : ℝ) := Nat.cast_pos.mpr (by omega)
    have hu1_eq : ((u + 1 : ℕ) : ℝ) = (u : ℝ) + 1 := by push_cast; ring
    have hy_ge : X₀ ≤ ((u + 1 : ℕ) : ℝ) := by
      have : ⌈X₀⌉₊ + 1 ≤ u := le_trans (le_max_right _ _) hu
      calc X₀ ≤ (⌈X₀⌉₊ : ℝ) := Nat.le_ceil X₀
        _ ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : ⌈X₀⌉₊ ≤ u + 1)
    have hbounds := hX₀ ((u + 1 : ℕ) : ℝ) hy_ge
    have hu_mem : (u : ℝ) ∈ Set.Icc ((1 / 2 : ℝ) * ((u + 1 : ℕ) : ℝ)) ((u + 1 : ℕ) : ℝ) := by
      rw [hu1_eq]; constructor
      · have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        linarith
      · linarith
    have hgu := hbounds (u : ℝ) hu_mem
    have hab : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := hu_mem.2
    have hpoint : ∀ x ∈ Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ),
        k_low * h (u : ℝ) ≤ h x ∧ h x ≤ k_high * h (u : ℝ) := by
      intro x hx
      have hx_pos : 0 < x := lt_of_lt_of_le hu_pos hx.1
      have hx_le_2u : x ≤ 2 * (u : ℝ) := by
        rw [hu1_eq] at hx
        have : (1 : ℝ) ≤ (u : ℝ) := by exact_mod_cast hu1
        linarith [hx.2]
      have hx_mem : x ∈ Set.Icc ((1 / 2 : ℝ) * ((u + 1 : ℕ) : ℝ)) ((u + 1 : ℕ) : ℝ) :=
        ⟨le_trans hu_mem.1 hx.1, hx.2⟩
      have hgx := hbounds x hx_mem
      have hgx_low : (c₁ / c₂) * g (u : ℝ) ≤ g x := by
        have h1 : g (u : ℝ) / c₂ ≤ g ((u + 1 : ℕ) : ℝ) := (div_le_iff₀' hc₂_pos).mpr hgu.2
        calc (c₁ / c₂) * g (u : ℝ) = c₁ * (g (u : ℝ) / c₂) := by ring
          _ ≤ c₁ * g ((u + 1 : ℕ) : ℝ) := mul_le_mul_of_nonneg_left h1 (le_of_lt hc₁_pos)
          _ ≤ g x := hgx.1
      have hgx_high : g x ≤ (c₂ / c₁) * g (u : ℝ) := by
        have h1 : g ((u + 1 : ℕ) : ℝ) ≤ g (u : ℝ) / c₁ := (le_div_iff₀' hc₁_pos).mpr hgu.1
        calc g x ≤ c₂ * g ((u + 1 : ℕ) : ℝ) := hgx.2
          _ ≤ c₂ * (g (u : ℝ) / c₁) := mul_le_mul_of_nonneg_left h1 (le_of_lt hc₂_pos)
          _ = (c₂ / c₁) * g (u : ℝ) := by ring
      have hpow_bounds :
          min 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1)) ≤ x ^ (-(p₀ + 1)) ∧
          x ^ (-(p₀ + 1)) ≤ max 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1)) := by
        rcases le_or_gt 0 (-(p₀ + 1)) with hge | hlt
        · constructor
          · calc min 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1))
                ≤ 1 * (u : ℝ) ^ (-(p₀ + 1)) := by gcongr; exact min_le_left _ _
              _ = (u : ℝ) ^ (-(p₀ + 1)) := one_mul _
              _ ≤ x ^ (-(p₀ + 1)) := Real.rpow_le_rpow (le_of_lt hu_pos) hx.1 hge
          · calc x ^ (-(p₀ + 1)) ≤ (2 * (u : ℝ)) ^ (-(p₀ + 1)) :=
                  Real.rpow_le_rpow (le_of_lt hx_pos) hx_le_2u hge
              _ = (2 : ℝ) ^ (-(p₀ + 1)) * (u : ℝ) ^ (-(p₀ + 1)) :=
                  Real.mul_rpow zero_le_two (le_of_lt hu_pos)
              _ ≤ max 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1)) := by
                  gcongr; exact le_max_right _ _
        · constructor
          · calc min 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1))
                ≤ (2 : ℝ) ^ (-(p₀ + 1)) * (u : ℝ) ^ (-(p₀ + 1)) := by
                  gcongr; exact min_le_right _ _
              _ = (2 * (u : ℝ)) ^ (-(p₀ + 1)) :=
                  (Real.mul_rpow zero_le_two (le_of_lt hu_pos)).symm
              _ ≤ x ^ (-(p₀ + 1)) :=
                  Real.rpow_le_rpow_of_nonpos hx_pos hx_le_2u (le_of_lt hlt)
          · calc x ^ (-(p₀ + 1)) ≤ (u : ℝ) ^ (-(p₀ + 1)) :=
                  Real.rpow_le_rpow_of_nonpos hu_pos hx.1 (le_of_lt hlt)
              _ = 1 * (u : ℝ) ^ (-(p₀ + 1)) := (one_mul _).symm
              _ ≤ max 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1)) := by
                  gcongr; exact le_max_left _ _
      have hdiv_u : h (u : ℝ) = g (u : ℝ) * (u : ℝ) ^ (-(p₀ + 1)) := by
        dsimp [h]; rw [Real.rpow_neg (le_of_lt hu_pos), div_eq_mul_inv]
      have hdiv_x : h x = g x * x ^ (-(p₀ + 1)) := by
        dsimp [h]; rw [Real.rpow_neg (le_of_lt hx_pos), div_eq_mul_inv]
      have hgu_nn : 0 ≤ g (u : ℝ) := R.g_nonneg (u : ℝ) (le_of_lt hu_pos)
      have hgx_nn : 0 ≤ g x := R.g_nonneg x (le_of_lt hx_pos)
      rw [hdiv_u, hdiv_x]
      constructor
      · calc k_low * (g (u : ℝ) * (u : ℝ) ^ (-(p₀ + 1)))
            = ((c₁ / c₂) * g (u : ℝ)) *
                (min 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1))) := by
              dsimp [k_low]; ring
          _ ≤ g x * x ^ (-(p₀ + 1)) :=
              mul_le_mul hgx_low hpow_bounds.1
                (mul_nonneg (le_min zero_le_one (by positivity)) (by positivity)) hgx_nn
      · calc g x * x ^ (-(p₀ + 1))
            ≤ ((c₂ / c₁) * g (u : ℝ)) *
                (max 1 ((2 : ℝ) ^ (-(p₀ + 1))) * (u : ℝ) ^ (-(p₀ + 1))) :=
              mul_le_mul hgx_high hpow_bounds.2 (by positivity) (by positivity)
          _ = k_high * (g (u : ℝ) * (u : ℝ) ^ (-(p₀ + 1))) := by
              dsimp [k_high]; ring
    have hconst_len : ∀ C : ℝ, (∫ _ in (u : ℝ)..((u + 1 : ℕ) : ℝ), C) = C := by
      intro C
      rw [intervalIntegral.integral_const, smul_eq_mul, hu1_eq]
      ring
    constructor
    · rw [← hconst_len (k_low * h (u : ℝ))]
      exact intervalIntegral.integral_mono_on hab intervalIntegrable_const (hint u hu1)
        (fun x hx => (hpoint x hx).1)
    · rw [← hconst_len (k_high * h (u : ℝ))]
      exact intervalIntegral.integral_mono_on hab (hint u hu1) intervalIntegrable_const
        (fun x hx => (hpoint x hx).2)
  have h1_theta :
      (fun n : ℕ => 1 + ∑ u ∈ Finset.range n, h (u : ℝ)) =Θ[atTop]
        fun n : ℕ => 1 + ∫ x in (1 : ℝ)..(n : ℝ), h x := by
    let S0 : ℝ := ∑ u ∈ Finset.range U₀, h (u : ℝ)
    let I0 : ℝ := ∫ x in (1 : ℝ)..(U₀ : ℝ), h x
    have hS0_nonneg : 0 ≤ S0 := Finset.sum_nonneg fun u _ => hh_nonneg_nat u
    have hI0_nonneg : 0 ≤ I0 := by
      dsimp [I0]
      have hadj := intervalIntegral.sum_integral_adjacent_intervals_Ico
        (a := fun k : ℕ => (k : ℝ)) hU₀_ge1 (fun k hk => hint k hk.1)
      simp only [Nat.cast_one] at hadj
      rw [← hadj]
      refine Finset.sum_nonneg fun k hk => ?_
      rw [Finset.mem_Ico] at hk
      have hk_le : (k : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ k
      rw [← intervalIntegral.integral_zero (a := (k : ℝ)) (b := ((k + 1 : ℕ) : ℝ))]
      exact intervalIntegral.integral_mono_on hk_le intervalIntegrable_const (hint k hk.1)
        (fun x hx => hh_nonneg x (lt_of_lt_of_le (Nat.cast_pos.mpr (by omega)) hx.1))
    constructor
    · refine IsBigO.of_bound (1 + S0 + 1 / k_low) ?_
      filter_upwards [eventually_ge_atTop U₀] with n hn
      have hadj : (∫ x in (1 : ℝ)..(n : ℝ), h x) =
          I0 + ∑ u ∈ Finset.Ico U₀ n, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x := by
        have h1n : 1 ≤ n := le_trans hU₀_ge1 hn
        have hfull := (intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun k : ℕ => (k : ℝ)) h1n (fun k hk => hint k hk.1)).symm
        have hpre := (intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun k : ℕ => (k : ℝ)) hU₀_ge1 (fun k hk => hint k hk.1)).symm
        simp only [Nat.cast_one] at hfull hpre
        rw [hfull, ← Finset.sum_Ico_consecutive _ hU₀_ge1 hn, ← hpre]
      have hIco_nonneg :
          0 ≤ ∑ u ∈ Finset.Ico U₀ n, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x := by
        refine Finset.sum_nonneg fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        exact le_trans (mul_nonneg (le_of_lt hk_low_pos) (hh_nonneg_nat u))
          (hunit_cmp u hu.1).1
      have hint_nonneg : 0 ≤ ∫ x in (1 : ℝ)..(n : ℝ), h x := by rw [hadj]; linarith
      have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range n, h (u : ℝ) :=
        Finset.sum_nonneg fun u _ => hh_nonneg_nat u
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, h (u : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ 1 + ∫ x in (1 : ℝ)..(n : ℝ), h x)]
      rw [← Finset.sum_range_add_sum_Ico (fun u : ℕ => h (u : ℝ)) hn]
      have hIco_le : ∑ u ∈ Finset.Ico U₀ n, h (u : ℝ) ≤
          (1 / k_low) * ∫ x in (1 : ℝ)..(n : ℝ), h x := by
        have h1 : k_low * ∑ u ∈ Finset.Ico U₀ n, h (u : ℝ) ≤
            ∑ u ∈ Finset.Ico U₀ n, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x := by
          rw [Finset.mul_sum]
          gcongr with u hu
          rw [Finset.mem_Ico] at hu
          exact (hunit_cmp u hu.1).1
        have h2 : k_low * ∑ u ∈ Finset.Ico U₀ n, h (u : ℝ) ≤
            ∫ x in (1 : ℝ)..(n : ℝ), h x := by
          rw [hadj]; linarith
        have := (le_div_iff₀' hk_low_pos).mpr h2
        linarith [show (∫ x in (1 : ℝ)..(n : ℝ), h x) / k_low =
          (1 / k_low) * ∫ x in (1 : ℝ)..(n : ℝ), h x by ring]
      have : 0 < 1 / k_low := one_div_pos.mpr hk_low_pos
      nlinarith
    · refine IsBigO.of_bound (1 + I0 + k_high) ?_
      filter_upwards [eventually_ge_atTop U₀] with n hn
      have hadj : (∫ x in (1 : ℝ)..(n : ℝ), h x) =
          I0 + ∑ u ∈ Finset.Ico U₀ n, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x := by
        have h1n : 1 ≤ n := le_trans hU₀_ge1 hn
        have hfull := (intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun k : ℕ => (k : ℝ)) h1n (fun k hk => hint k hk.1)).symm
        have hpre := (intervalIntegral.sum_integral_adjacent_intervals_Ico
          (a := fun k : ℕ => (k : ℝ)) hU₀_ge1 (fun k hk => hint k hk.1)).symm
        simp only [Nat.cast_one] at hfull hpre
        rw [hfull, ← Finset.sum_Ico_consecutive _ hU₀_ge1 hn, ← hpre]
      have hIco_nonneg :
          0 ≤ ∑ u ∈ Finset.Ico U₀ n, ∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x := by
        refine Finset.sum_nonneg fun u hu => ?_
        rw [Finset.mem_Ico] at hu
        exact le_trans (mul_nonneg (le_of_lt hk_low_pos) (hh_nonneg_nat u))
          (hunit_cmp u hu.1).1
      have hint_nonneg : 0 ≤ ∫ x in (1 : ℝ)..(n : ℝ), h x := by rw [hadj]; linarith
      have hsum_nonneg : 0 ≤ ∑ u ∈ Finset.range n, h (u : ℝ) :=
        Finset.sum_nonneg fun u _ => hh_nonneg_nat u
      simp only [Real.norm_eq_abs,
        abs_of_nonneg (by linarith : 0 ≤ 1 + ∑ u ∈ Finset.range n, h (u : ℝ)),
        abs_of_nonneg (by linarith : 0 ≤ 1 + ∫ x in (1 : ℝ)..(n : ℝ), h x)]
      have hIco_le_range :
          ∑ u ∈ Finset.Ico U₀ n, h (u : ℝ) ≤ ∑ u ∈ Finset.range n, h (u : ℝ) :=
        Finset.sum_le_sum_of_subset_of_nonneg
          (fun u hu => Finset.mem_range.mpr (Finset.mem_Ico.mp hu).2)
          (fun u _ _ => hh_nonneg_nat u)
      have hIco_ub : ∑ u ∈ Finset.Ico U₀ n, (∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x) ≤
          k_high * ∑ u ∈ Finset.range n, h (u : ℝ) := by
        calc ∑ u ∈ Finset.Ico U₀ n, (∫ x in (u : ℝ)..((u + 1 : ℕ) : ℝ), h x)
            ≤ ∑ u ∈ Finset.Ico U₀ n, k_high * h (u : ℝ) := by
              gcongr with u hu
              rw [Finset.mem_Ico] at hu
              exact (hunit_cmp u hu.1).2
          _ = k_high * ∑ u ∈ Finset.Ico U₀ n, h (u : ℝ) := (Finset.mul_sum _ _ _).symm
          _ ≤ k_high * ∑ u ∈ Finset.range n, h (u : ℝ) :=
              mul_le_mul_of_nonneg_left hIco_le_range (le_of_lt hk_high_pos)
      rw [hadj]
      nlinarith
  have hasymp_eq : asympBound g a b =
      fun n : ℕ => (n : ℝ) ^ p₀ * (1 + ∑ u ∈ Finset.range n, h (u : ℝ)) := by
    ext n; exact asympBound_def' a b
  rw [hasymp_eq]
  exact isTheta_rfl.mul h1_theta

/-- Specialization of `isTheta_integral_asympBound` when `g` is continuous on `[1, ∞)`. -/
theorem isTheta_integral_asympBound_of_continuousOn (R : AkraBazziRecurrence T g a b r)
    (hg_cont : ContinuousOn g (Set.Ici 1)) :
    T =Θ[atTop] fun n : ℕ =>
      (n : ℝ) ^ p a b * (1 + ∫ x in (1 : ℝ)..(n : ℝ), g x / x ^ (p a b + 1)) := by
  refine R.isTheta_integral_asympBound fun u hu => ?_
  apply ContinuousOn.intervalIntegrable
  have hu_le : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.le_succ u
  rw [Set.uIcc_of_le hu_le]
  have hsub : Set.Icc (u : ℝ) ((u + 1 : ℕ) : ℝ) ⊆ Set.Ici (1 : ℝ) := by
    intro x hx
    exact le_trans (by exact_mod_cast hu) hx.1
  refine (hg_cont.mono hsub).div ?_ ?_
  · intro x hx
    have hx_pos : 0 < x := lt_of_lt_of_le zero_lt_one (hsub hx)
    exact (Real.continuousAt_rpow_const x _ (Or.inl (ne_of_gt hx_pos))).continuousWithinAt
  · intro x hx
    exact ne_of_gt (Real.rpow_pos_of_pos (lt_of_lt_of_le zero_lt_one (hsub hx)) _)

end AkraBazziRecurrence
