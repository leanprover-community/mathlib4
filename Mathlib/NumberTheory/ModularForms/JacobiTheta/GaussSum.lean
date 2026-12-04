/-
Copyright (c) 2026 Antonio Machuca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Antonio Machuca
-/
module

public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic

/-!
# Exact Sign of the Complex Quadratic Gauss Sum

This file determines the exact value (including sign) of the complex quadratic Gauss sum
associated with a rank-1 even positive-definite lattice of determinant `2m`:
$$\sum_{r = 0}^{2m - 1} \exp\!\left(\frac{\pi i r^2}{2m}\right)
  = \sqrt{m}\,(1 + i) = \sqrt{2m}\,e^{\pi i / 4}.$$

## Main results

* `gauss_sum_even_rank1`: for `0 < m`,
  `∑ r ∈ Finset.range (2 * m), Complex.exp (π * I * r ^ 2 / (2 * m)) = √m * (1 + I)`.
* `gauss_sum_even_rank1_polar`: polar form `√(2 * m) * Complex.exp (π * I / 4)`.
* `gauss_sum_4m'` and `gauss_sum_4m`: classical Gauss sum `G(1, 4m)` over `Finset.range (4 * m)`.

## Implementation notes

The proof evaluates the limit
`lim_{ε → 0⁺} (2 * m * √ε) * jacobiTheta (1 / (2 * m) + I * ε)`
in two ways and applies `tendsto_nhds_unique`:
1. Splitting `ℤ` into residue classes modulo `2 * m` and applying Poisson summation
   (`Complex.tsum_exp_neg_quadratic`) yields the quadratic Gauss sum.
2. Applying Jacobi's functional equation (`jacobiTheta₂_functional_equation`) twice with a
   translation by `-2 * m` yields `√m * (1 + I)`.

## References

* J. Milnor and D. Husemoller, *Symmetric Bilinear Forms*, Appendix 4.
* H. Davenport, *Multiplicative Number Theory*, Chapter 2.
-/

@[expose] public section

open Complex Real Filter Topology
open scoped Real

section Helpers

private lemma ofReal_mul_cpow {a : ℝ} (ha : 0 < a) {z : ℂ} (hz : z ≠ 0) (r : ℂ) :
    ((a : ℂ) * z) ^ r = (a : ℂ) ^ r * z ^ r := by
  have ha' : (a : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr ha.ne'
  rw [Complex.cpow_def_of_ne_zero (mul_ne_zero ha' hz), Complex.log_ofReal_mul ha hz,
    Complex.ofReal_log ha.le, add_mul, Complex.exp_add,
    ← Complex.cpow_def_of_ne_zero ha', ← Complex.cpow_def_of_ne_zero hz]

private lemma ofReal_cpow_one_half {a : ℝ} (ha : 0 ≤ a) :
    (a : ℂ) ^ (1 / 2 : ℂ) = (Real.sqrt a : ℂ) := by
  rw [show (1 / 2 : ℂ) = ((1 / 2 : ℝ) : ℂ) by norm_num,
    ← Complex.ofReal_cpow ha, ← Real.sqrt_eq_rpow]

private lemma neg_I_div_two_mul_cpow_one_half {m : ℕ} (hm : 0 < m) :
    (-I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ) = (1 - I) / (2 * (Real.sqrt m : ℂ)) := by
  have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm
  have hsqrt_pos : 0 < Real.sqrt (m : ℝ) := Real.sqrt_pos.mpr hm_pos
  set w : ℂ := (1 - I) / (2 * (Real.sqrt m : ℂ)) with hw_def
  have hw_re : 0 < w.re := by
    rw [hw_def,
      show (2 * (Real.sqrt m : ℂ)) = ((2 * Real.sqrt m : ℝ) : ℂ) by push_cast; rfl,
      Complex.div_ofReal_re]
    simp only [sub_re, one_re, I_re, sub_zero]
    positivity
  have hw_sq : w ^ (2 : ℕ) = -I / (2 * (m : ℂ)) := by
    rw [hw_def, div_pow, mul_pow]
    have hsq : (Real.sqrt (m : ℝ) : ℂ) ^ 2 = (m : ℂ) := by
      rw [← Complex.ofReal_pow, Real.sq_sqrt hm_pos.le, Complex.ofReal_natCast]
    have h1I : (1 - I) ^ 2 = -2 * I := by
      ring_nf
      rw [I_sq]
      ring
    rw [hsq, h1I]
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
  rw [← hw_sq, one_div]
  exact Complex.sq_cpow_two_inv hw_re

private lemma sqrt_mul_one_add_I_eq_polar (m : ℕ) :
    (Real.sqrt m : ℂ) * (1 + I) = (Real.sqrt (2 * m) : ℂ) * Complex.exp (π * I / 4) := by
  rw [show (π * I / 4 : ℂ) = ((π / 4 : ℝ) : ℂ) * I by push_cast; ring, Complex.exp_mul_I]
  rw [← Complex.ofReal_cos, ← Complex.ofReal_sin, Real.cos_pi_div_four, Real.sin_pi_div_four]
  rw [Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 2)]
  push_cast
  have h2 : (Real.sqrt 2 : ℂ) * (Real.sqrt 2 : ℂ) = 2 := by
    rw [← Complex.ofReal_mul, Real.mul_self_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    norm_num
  have h2_ne : (2 : ℂ) ≠ 0 := two_ne_zero
  calc
    (Real.sqrt m : ℂ) * (1 + I)
        = (Real.sqrt m : ℂ) * ((2 : ℂ) / 2) * (1 + I) := by rw [div_self h2_ne, mul_one]
    _ = (Real.sqrt 2 : ℂ) * (Real.sqrt m : ℂ) *
          ((Real.sqrt 2 : ℂ) / 2 + (Real.sqrt 2 : ℂ) / 2 * I) := by
        rw [← h2]; ring

private def splitIntEquiv (m : ℕ) (hm : 0 < m) : Fin (2 * m) × ℤ ≃ ℤ where
  toFun p := (2 * (m : ℤ)) * p.2 + (p.1 : ℤ)
  invFun k :=
    (⟨(k % (2 * (m : ℤ))).toNat, by
      have hpos : (0 : ℤ) < 2 * (m : ℤ) := by omega
      have hnn : 0 ≤ k % (2 * (m : ℤ)) := Int.emod_nonneg k hpos.ne'
      have hlt : k % (2 * (m : ℤ)) < 2 * (m : ℤ) := Int.emod_lt_of_pos k hpos
      omega⟩,
     k / (2 * (m : ℤ)))
  left_inv p := by
    rcases p with ⟨⟨r, hr⟩, q⟩
    have hpos : (0 : ℤ) < 2 * (m : ℤ) := by omega
    have hr0 : (0 : ℤ) ≤ r := Nat.cast_nonneg r
    have hrlt : (r : ℤ) < 2 * (m : ℤ) := by omega
    ext
    · dsimp
      rw [Int.mul_add_emod_self_left, Int.emod_eq_of_lt hr0 hrlt, Int.toNat_natCast]
    · dsimp
      rw [Int.mul_add_ediv_left _ _ hpos.ne', Int.ediv_eq_zero_of_lt hr0 hrlt, add_zero]
  right_inv k := by
    have hpos : (0 : ℤ) < 2 * (m : ℤ) := by omega
    have hnn : 0 ≤ k % (2 * (m : ℤ)) := Int.emod_nonneg k hpos.ne'
    dsimp
    rw [Int.toNat_of_nonneg hnn, add_comm]
    exact Int.emod_add_mul_ediv k (2 * (m : ℤ))

private lemma norm_jacobiTheta₂_term_real_le (y : ℝ) {T : ℝ} (hT : 0 < T) (n : ℤ) :
    ‖jacobiTheta₂_term n (y : ℂ) (I * (T : ℂ))‖ ≤ Real.exp (-π * T) ^ n.natAbs := by
  rw [norm_jacobiTheta₂_term]
  simp only [Complex.mul_im, I_re, I_im, one_mul, ofReal_re, ofReal_im, zero_add, mul_zero,
    sub_zero]
  have hq : Real.exp (-π * T) < 1 :=
    Real.exp_lt_one_iff.mpr (mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hT)
  have hsq : (-π * (n : ℝ) ^ 2 * T) = (-π * T) * ((n.natAbs ^ 2 : ℕ) : ℝ) := by
    have : (n : ℝ) ^ 2 = ((n.natAbs ^ 2 : ℕ) : ℝ) := by
      rw [← Int.cast_pow, ← Int.natAbs_sq, Int.cast_pow, Int.cast_natCast, Nat.cast_pow]
    rw [this]; ring
  rw [hsq, Real.exp_mul, Real.rpow_natCast]
  exact pow_le_pow_of_le_one (Real.exp_pos _).le hq.le
    (by simpa [sq] using Nat.le_mul_self n.natAbs)

private lemma norm_jacobiTheta₂_real_sub_one_le (y : ℝ) {T : ℝ} (hT : 0 < T) :
    ‖jacobiTheta₂ (y : ℂ) (I * (T : ℂ)) - 1‖ ≤
      2 * (Real.exp (-π * T) / (1 - Real.exp (-π * T))) := by
  have hτ : 0 < (I * (T : ℂ)).im := by simp [hT]
  have hs := (hasSum_jacobiTheta₂_term (y : ℂ) hτ).nat_add_neg
  rw [← hasSum_nat_add_iff' 1] at hs
  simp only [Finset.sum_range_one] at hs
  have hterm0 : jacobiTheta₂_term 0 (y : ℂ) (I * (T : ℂ)) = 1 := by
    simp [jacobiTheta₂_term]
  have hsub : HasSum
      (fun n : ℕ ↦ jacobiTheta₂_term (↑(n + 1)) (y : ℂ) (I * (T : ℂ)) +
                    jacobiTheta₂_term (-↑(n + 1)) (y : ℂ) (I * (T : ℂ)))
      (jacobiTheta₂ (y : ℂ) (I * (T : ℂ)) - 1) := by
    have hval : jacobiTheta₂ (y : ℂ) (I * (T : ℂ)) + jacobiTheta₂_term 0 (y : ℂ) (I * (T : ℂ)) -
        (jacobiTheta₂_term (↑(0 : ℕ)) (y : ℂ) (I * (T : ℂ)) +
          jacobiTheta₂_term (-↑(0 : ℕ)) (y : ℂ) (I * (T : ℂ))) =
        jacobiTheta₂ (y : ℂ) (I * (T : ℂ)) - 1 := by
      simp [hterm0]
    rwa [hval] at hs
  have hbound : ∀ n : ℕ,
      ‖jacobiTheta₂_term (↑(n + 1)) (y : ℂ) (I * (T : ℂ)) +
        jacobiTheta₂_term (-↑(n + 1)) (y : ℂ) (I * (T : ℂ))‖ ≤
        2 * Real.exp (-π * T) ^ (n + 1) := by
    intro n
    have h1 := norm_jacobiTheta₂_term_real_le y hT (↑(n + 1))
    have h2 := norm_jacobiTheta₂_term_real_le y hT (-↑(n + 1))
    rw [Int.natAbs_natCast] at h1
    rw [Int.natAbs_neg, Int.natAbs_natCast] at h2
    calc
      ‖jacobiTheta₂_term (↑(n + 1)) (y : ℂ) (I * (T : ℂ)) +
          jacobiTheta₂_term (-↑(n + 1)) (y : ℂ) (I * (T : ℂ))‖
          ≤ ‖jacobiTheta₂_term (↑(n + 1)) (y : ℂ) (I * (T : ℂ))‖ +
            ‖jacobiTheta₂_term (-↑(n + 1)) (y : ℂ) (I * (T : ℂ))‖ := norm_add_le _ _
      _ ≤ Real.exp (-π * T) ^ (n + 1) + Real.exp (-π * T) ^ (n + 1) := add_le_add h1 h2
      _ = 2 * Real.exp (-π * T) ^ (n + 1) := by ring
  have hgeom : HasSum (fun n : ℕ ↦ 2 * Real.exp (-π * T) ^ (n + 1))
      (2 * (Real.exp (-π * T) / (1 - Real.exp (-π * T)))) := by
    have h1 : HasSum (fun n : ℕ ↦ Real.exp (-π * T) ^ (n + 1))
        (Real.exp (-π * T) / (1 - Real.exp (-π * T))) := by
      simp_rw [pow_succ', div_eq_mul_inv, hasSum_mul_left_iff (Real.exp_ne_zero _)]
      exact hasSum_geometric_of_lt_one (Real.exp_pos _).le
        (Real.exp_lt_one_iff.mpr <| mul_neg_of_neg_of_pos (neg_lt_zero.mpr pi_pos) hT)
    exact h1.mul_left 2
  have hsum_norm : Summable (fun n : ℕ ↦
      ‖jacobiTheta₂_term (↑(n + 1)) (y : ℂ) (I * (T : ℂ)) +
        jacobiTheta₂_term (-↑(n + 1)) (y : ℂ) (I * (T : ℂ))‖) :=
    .of_nonneg_of_le (fun _ ↦ norm_nonneg _) hbound hgeom.summable
  rw [← hsub.tsum_eq]
  exact (norm_tsum_le_tsum_norm hsum_norm).trans
    ((hsum_norm.tsum_mono hgeom.summable hbound).trans_eq hgeom.tsum_eq)

private lemma tendsto_tail_bound {m : ℕ} (hm : 0 < m) :
    Tendsto (fun ε : ℝ ↦
        2 * (Real.exp (-π / (4 * (m : ℝ) ^ 2 * ε)) /
          (1 - Real.exp (-π / (4 * (m : ℝ) ^ 2 * ε)))))
      (𝓝[>] (0 : ℝ)) (𝓝 0) := by
  have hm_pos : (0 : ℝ) < 4 * (m : ℝ) ^ 2 := by positivity
  have hinv : Tendsto (fun ε : ℝ ↦ (4 * (m : ℝ) ^ 2 * ε)⁻¹) (𝓝[>] 0) atTop := by
    refine tendsto_inv_nhdsGT_zero.comp ?_
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have h0 : Tendsto (fun ε : ℝ ↦ 4 * (m : ℝ) ^ 2 * ε)
          (𝓝[>] 0) (𝓝 (4 * (m : ℝ) ^ 2 * 0)) :=
        (continuous_const.mul continuous_id).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
      simpa using h0
    · filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
      exact mul_pos hm_pos hε
  have hexp : Tendsto (fun ε : ℝ ↦ Real.exp (-π / (4 * (m : ℝ) ^ 2 * ε))) (𝓝[>] 0) (𝓝 0) := by
    have hneg : Tendsto (fun ε : ℝ ↦ -π / (4 * (m : ℝ) ^ 2 * ε)) (𝓝[>] 0) atBot := by
      simp_rw [div_eq_mul_inv]
      exact hinv.const_mul_atTop_of_neg (neg_lt_zero.mpr pi_pos)
    exact Real.tendsto_exp_atBot.comp hneg
  have hquot : Tendsto
      (fun ε : ℝ ↦ 2 * (Real.exp (-π / (4 * (m : ℝ) ^ 2 * ε)) /
        (1 - Real.exp (-π / (4 * (m : ℝ) ^ 2 * ε)))))
      (𝓝[>] 0) (𝓝 (2 * (0 / (1 - 0)))) :=
    tendsto_const_nhds.mul (hexp.div (tendsto_const_nhds.sub hexp) (by norm_num))
  simpa using hquot

private lemma tendsto_jacobiTheta₂_real {m : ℕ} (hm : 0 < m) (y : ℝ) :
    Tendsto (fun ε : ℝ ↦ jacobiTheta₂ (y : ℂ) (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (tendsto_tail_bound hm)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  have hT : 0 < 1 / (4 * (m : ℝ) ^ 2 * ε) := by positivity
  have hle := norm_jacobiTheta₂_real_sub_one_le y hT
  have heq : -π * (1 / (4 * (m : ℝ) ^ 2 * ε)) = -π / (4 * (m : ℝ) ^ 2 * ε) := by ring
  rw [heq] at hle
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hle

private lemma jacobiTheta_split_mod {m : ℕ} (hm : 0 < m) {τ : ℂ} (hτ : 0 < τ.im) :
    jacobiTheta τ =
      ∑ r : Fin (2 * m), ∑' q : ℤ,
        Complex.exp (π * I * ((2 * (m : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2 * τ) := by
  have hsumm : Summable (fun k : ℤ ↦ Complex.exp (π * I * (k : ℂ) ^ 2 * τ)) := by
    simpa [jacobiTheta₂_term] using (summable_jacobiTheta₂_term_iff 0 τ).mpr hτ
  let e := splitIntEquiv m hm
  have hsumm_prod : Summable (fun p : Fin (2 * m) × ℤ ↦
      Complex.exp (π * I * (e p : ℂ) ^ 2 * τ)) :=
    (e.summable_iff).mpr hsumm
  unfold jacobiTheta
  rw [← e.tsum_eq,
    hsumm_prod.tsum_prod' (fun r ↦ hsumm_prod.comp_injective fun _ _ h ↦ (Prod.mk.inj h).2),
    tsum_fintype]
  rfl

private lemma jacobiTheta_mod_term_eq {m : ℕ} (hm : 0 < m) {ε : ℝ} (r : Fin (2 * m)) (q : ℤ) :
    Complex.exp (π * I * ((2 * (m : ℤ) * q + (r : ℤ) : ℤ) : ℂ) ^ 2 *
        (1 / (2 * (m : ℂ)) + I * (ε : ℂ))) =
      Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) *
        Complex.exp (-π * ((4 * (m : ℝ) ^ 2 * ε : ℝ) : ℂ) *
          ((q : ℂ) + (r : ℂ) / (2 * (m : ℂ))) ^ 2) := by
  rw [← Complex.exp_add]
  have hperiod : Complex.exp ((((m : ℤ) * q ^ 2 + q * (r : ℤ) : ℤ) : ℂ) * (2 * π * I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  conv_rhs => rw [← mul_one (Complex.exp _), ← hperiod, ← Complex.exp_add]
  congr 1
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  push_cast
  field_simp
  ring_nf
  rw [I_sq]
  ring

private lemma poisson_shifted_gaussian {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε)
    (r : Fin (2 * m)) :
    (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) *
        (∑' q : ℤ, Complex.exp (-π * ((4 * (m : ℝ) ^ 2 * ε : ℝ) : ℂ) *
          ((q : ℂ) + (r : ℂ) / (2 * (m : ℂ))) ^ 2)) =
      jacobiTheta₂ ((-(r : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ)
        (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ)) := by
  set a : ℝ := 1 / (4 * (m : ℝ) ^ 2 * ε) with ha_def
  have ha_pos : 0 < a := by positivity
  have ha_re : 0 < (a : ℂ).re := by simpa using ha_pos
  set b : ℂ := -I * ((r : ℂ) / (2 * (m : ℂ))) with hb_def
  have hpois := Complex.tsum_exp_neg_quadratic ha_re b
  have ha_sqrt : 1 / (a : ℂ) ^ (1 / 2 : ℂ) = 2 * (m : ℂ) * (Real.sqrt ε : ℂ) := by
    rw [ofReal_cpow_one_half ha_pos.le, ha_def]
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    have hsq : Real.sqrt (1 / (4 * (m : ℝ) ^ 2 * ε)) = 1 / (2 * (m : ℝ) * Real.sqrt ε) := by
      rw [Real.sqrt_div zero_le_one, Real.sqrt_one,
        Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2),
        Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, Real.sqrt_sq (Nat.cast_nonneg m)]
    rw [hsq]
    push_cast
    have hne : (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
        (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne')
    field_simp
  have hlhs_eq :
      (∑' n : ℤ, Complex.exp (-π * (a : ℂ) * (n : ℂ) ^ 2 + 2 * π * b * (n : ℂ))) =
        jacobiTheta₂ ((-(r : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ) (I * (a : ℂ)) := by
    unfold jacobiTheta₂ jacobiTheta₂_term
    refine tsum_congr fun n ↦ ?_
    congr 1; rw [hb_def]; push_cast; ring_nf; rw [I_sq]; ring
  have hrhs_eq :
      (∑' q : ℤ, Complex.exp (-π / (a : ℂ) * ((q : ℂ) + I * b) ^ 2)) =
        (∑' q : ℤ, Complex.exp (-π * ((4 * (m : ℝ) ^ 2 * ε : ℝ) : ℂ) *
          ((q : ℂ) + (r : ℂ) / (2 * (m : ℂ))) ^ 2)) := by
    refine tsum_congr fun q ↦ ?_
    congr 1
    have hdiv : (-π : ℂ) / (a : ℂ) = -π * ((4 * (m : ℝ) ^ 2 * ε : ℝ) : ℂ) := by
      rw [ha_def]; push_cast
      have hne : (4 * (m : ℂ) ^ 2 * (ε : ℂ)) ≠ 0 :=
        mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 (Nat.cast_ne_zero.mpr hm.ne')))
          (Complex.ofReal_ne_zero.mpr hε.ne')
      field_simp
    have hIb : I * b = (r : ℂ) / (2 * (m : ℂ)) := by
      rw [hb_def]; ring_nf; rw [I_sq]; ring
    rw [hdiv, hIb]
  rw [hlhs_eq, ha_sqrt, hrhs_eq] at hpois
  exact hpois.symm

private lemma scaled_jacobiTheta_eq_sum {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) * jacobiTheta (1 / (2 * (m : ℂ)) + I * (ε : ℂ)) =
      ∑ r ∈ Finset.range (2 * m),
        Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) *
          jacobiTheta₂ ((-(r : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ)
            (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ)) := by
  have hτ_im : 0 < (1 / (2 * (m : ℂ)) + I * (ε : ℂ)).im := by
    have h1 : (1 / (2 * (m : ℂ))).im = 0 := by
      rw [show (1 / (2 * (m : ℂ))) = ((1 / (2 * (m : ℝ)) : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    rw [add_im, h1, zero_add, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    linarith
  rw [jacobiTheta_split_mod hm hτ_im, Finset.mul_sum, ← Fin.sum_univ_eq_sum_range
    (fun r : ℕ ↦ Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) *
      jacobiTheta₂ ((-(r : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ)
        (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ)))]
  refine Finset.sum_congr rfl fun r _ ↦ ?_
  simp_rw [jacobiTheta_mod_term_eq hm r, tsum_mul_left]
  rw [← mul_assoc, mul_comm (2 * (m : ℂ) * (Real.sqrt ε : ℂ)), mul_assoc,
    poisson_shifted_gaussian hm hε r]

private lemma tendsto_scaled_jacobiTheta_lhs {m : ℕ} (hm : 0 < m) :
    Tendsto
      (fun ε : ℝ ↦ (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) *
        jacobiTheta (1 / (2 * (m : ℂ)) + I * (ε : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ r ∈ Finset.range (2 * m), Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))))) := by
  have hev : (fun ε : ℝ ↦ (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) *
      jacobiTheta (1 / (2 * (m : ℂ)) + I * (ε : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦ ∑ r ∈ Finset.range (2 * m),
        Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) *
          jacobiTheta₂ ((-(r : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ)
            (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact scaled_jacobiTheta_eq_sum hm hε
  refine Tendsto.congr' hev.symm ?_
  have hsum : Tendsto
      (fun ε : ℝ ↦ ∑ r ∈ Finset.range (2 * m),
        Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) *
          jacobiTheta₂ ((-(r : ℝ) / (2 * (m : ℝ)) : ℝ) : ℂ)
            (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ)))
      (𝓝[>] (0 : ℝ))
      (𝓝 (∑ r ∈ Finset.range (2 * m),
        Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) * 1)) :=
    tendsto_finsetSum _ fun r _ ↦
      tendsto_const_nhds.mul (tendsto_jacobiTheta₂_real hm (-(r : ℝ) / (2 * (m : ℝ))))
  simpa only [mul_one] using hsum

private lemma jacobiTheta_sub_two_mul (τ : ℂ) (m : ℕ) :
    jacobiTheta (τ - 2 * (m : ℂ)) = jacobiTheta τ := by
  unfold jacobiTheta
  refine tsum_congr fun n ↦ ?_
  have hperiod : Complex.exp (((-(m : ℤ) * n ^ 2 : ℤ) : ℂ) * (2 * π * I)) = 1 :=
    Complex.exp_int_mul_two_pi_mul_I _
  rw [show π * I * (n : ℂ) ^ 2 * (τ - 2 * (m : ℂ)) =
        π * I * (n : ℂ) ^ 2 * τ + (((-(m : ℤ) * n ^ 2 : ℤ) : ℂ) * (2 * π * I)) by
      push_cast; ring,
    Complex.exp_add, hperiod, mul_one]

private lemma jacobiTheta_inv (τ : ℂ) :
    jacobiTheta τ = 1 / (-I * τ) ^ (1 / 2 : ℂ) * jacobiTheta (-1 / τ) := by
  have h := jacobiTheta₂_functional_equation 0 τ
  simp only [← jacobiTheta_eq_jacobiTheta₂, zero_pow two_ne_zero, mul_zero, zero_div,
    Complex.exp_zero, mul_one] at h
  exact h

private lemma scaled_jacobiTheta_eq_rhs {m : ℕ} (hm : 0 < m) {ε : ℝ} (hε : 0 < ε) :
    (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) * jacobiTheta (1 / (2 * (m : ℂ)) + I * (ε : ℂ)) =
      (1 / (((ε : ℂ) - I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ) *
        (1 / (1 + 2 * (m : ℂ) * I * (ε : ℂ))) ^ (1 / 2 : ℂ))) *
        jacobiTheta (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ) - 1 / (2 * (m : ℂ))) := by
  have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
  have hε_ne : (ε : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hε.ne'
  set τ : ℂ := 1 / (2 * (m : ℂ)) + I * (ε : ℂ) with hτ_def
  set d : ℂ := 1 + 2 * (m : ℂ) * I * (ε : ℂ) with hd_def
  have hd_ne : d ≠ 0 := by
    intro h
    have hre : d.re = 1 := by rw [hd_def]; simp [Complex.mul_re, Complex.add_re]
    rw [h, zero_re] at hre
    exact one_ne_zero hre.symm
  set τ₁ : ℂ := 4 * (m : ℂ) ^ 2 * I * (ε : ℂ) / d with hτ₁_def
  have hinv1 : -1 / τ = τ₁ - 2 * (m : ℂ) := by
    have hd_ne' : 1 + 2 * (m : ℂ) * I * (ε : ℂ) ≠ 0 := hd_ne
    rw [hτ_def, hτ₁_def, hd_def]
    have hτ' : 1 / (2 * (m : ℂ)) + I * (ε : ℂ) =
        (1 + 2 * (m : ℂ) * I * (ε : ℂ)) / (2 * (m : ℂ)) := by field_simp [hm_ne]
    rw [hτ']; field_simp [hd_ne', hm_ne]; ring
  have hinv2 : -1 / τ₁ = I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ) - 1 / (2 * (m : ℂ)) := by
    have hd_ne' : 1 + 2 * (m : ℂ) * I * (ε : ℂ) ≠ 0 := hd_ne
    rw [hτ₁_def, hd_def]; push_cast
    field_simp [hd_ne', (by norm_num : (4 : ℂ) ≠ 0), hm_ne, hε_ne, I_ne_zero]
    ring_nf; rw [I_sq]; ring
  have htheta : jacobiTheta τ =
      (1 / (-I * τ) ^ (1 / 2 : ℂ)) * (1 / (-I * τ₁) ^ (1 / 2 : ℂ)) *
        jacobiTheta (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ) - 1 / (2 * (m : ℂ))) := by
    rw [jacobiTheta_inv τ, hinv1, jacobiTheta_sub_two_mul τ₁ m, jacobiTheta_inv τ₁, hinv2,
      ← mul_assoc]
  have harg1 : -I * τ = (ε : ℂ) - I / (2 * (m : ℂ)) := by
    rw [hτ_def]; field_simp [hm_ne]; ring_nf; rw [I_sq]; ring
  have harg2 : -I * τ₁ = ((4 * (m : ℝ) ^ 2 * ε : ℝ) : ℂ) * (1 / d) := by
    rw [hτ₁_def]; push_cast; field_simp [hd_ne]; ring_nf; rw [I_sq]; ring
  have hc_pos : 0 < 4 * (m : ℝ) ^ 2 * ε := by positivity
  have hcpow2 : (-I * τ₁) ^ (1 / 2 : ℂ) =
      (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) * (1 / d) ^ (1 / 2 : ℂ) := by
    rw [harg2, ofReal_mul_cpow hc_pos (one_div_ne_zero hd_ne), ofReal_cpow_one_half hc_pos.le]
    congr 1
    have h4 : Real.sqrt (4 : ℝ) = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]
    rw [Real.sqrt_mul (by positivity : (0 : ℝ) ≤ 4 * (m : ℝ) ^ 2),
      Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4), h4, Real.sqrt_sq (Nat.cast_nonneg m)]
    push_cast; rfl
  rw [htheta, harg1, hcpow2]
  have hscale_ne : (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) ≠ 0 :=
    mul_ne_zero (mul_ne_zero two_ne_zero hm_ne)
      (Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr hε).ne')
  set s : ℂ := 2 * (m : ℂ) * (Real.sqrt ε : ℂ)
  set p1 : ℂ := ((ε : ℂ) - I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ)
  set p2 : ℂ := (1 / d) ^ (1 / 2 : ℂ)
  set th : ℂ := jacobiTheta (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ) - 1 / (2 * (m : ℂ)))
  calc
    s * (1 / p1 * (1 / (s * p2)) * th)
        = (s * (1 / (s * p2))) * (1 / p1) * th := by ring
    _ = (1 / p2) * (1 / p1) * th := by
        congr 2
        rw [one_div, mul_inv, ← mul_assoc, mul_inv_cancel₀ hscale_ne, one_mul, one_div]
    _ = 1 / (p1 * p2) * th := by rw [one_div_mul_one_div, mul_comm p2 p1]

private lemma tendsto_dual_jacobiTheta {m : ℕ} (hm : 0 < m) :
    Tendsto
      (fun ε : ℝ ↦
        jacobiTheta (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ) - 1 / (2 * (m : ℂ))))
      (𝓝[>] (0 : ℝ)) (𝓝 1) := by
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero_norm' ?_ (tendsto_tail_bound hm)
  filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
  set τ' : ℂ := I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ) - 1 / (2 * (m : ℂ))
  have hτ'_im : τ'.im = 1 / (4 * (m : ℝ) ^ 2 * ε) := by
    have h1 : (1 / (2 * (m : ℂ))).im = 0 := by
      rw [show (1 / (2 * (m : ℂ))) = ((1 / (2 * (m : ℝ)) : ℝ) : ℂ) by push_cast; rfl, ofReal_im]
    rw [show τ'.im = (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ)).im -
        (1 / (2 * (m : ℂ))).im from rfl, h1, sub_zero, mul_im, I_re, I_im, ofReal_re, ofReal_im]
    ring
  have hpos : 0 < τ'.im := by rw [hτ'_im]; positivity
  have hle := norm_jacobiTheta_sub_one_le hpos
  rw [hτ'_im] at hle
  have heq : 2 / (1 - Real.exp (-π * (1 / (4 * (m : ℝ) ^ 2 * ε)))) *
        Real.exp (-π * (1 / (4 * (m : ℝ) ^ 2 * ε))) =
      2 * (Real.exp (-π / (4 * (m : ℝ) ^ 2 * ε)) /
        (1 - Real.exp (-π / (4 * (m : ℝ) ^ 2 * ε)))) := by
    rw [show -π * (1 / (4 * (m : ℝ) ^ 2 * ε)) = -π / (4 * (m : ℝ) ^ 2 * ε) by ring]
    ring
  rw [heq] at hle
  simpa [Real.norm_eq_abs, abs_of_nonneg (norm_nonneg _)] using hle

private lemma tendsto_prefactor_rhs {m : ℕ} (hm : 0 < m) :
    Tendsto
      (fun ε : ℝ ↦ 1 / (((ε : ℂ) - I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ) *
        (1 / (1 + 2 * (m : ℂ) * I * (ε : ℂ))) ^ (1 / 2 : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt m : ℂ) * (1 + I))) := by
  have h1_in : (-I / (2 * (m : ℂ))) ∈ Complex.slitPlane := by
    right
    have him : (-I / (2 * (m : ℂ))).im = -(1 / (2 * (m : ℝ))) := by
      rw [show (-I / (2 * (m : ℂ))) = I * ((-(1 / (2 * (m : ℝ))) : ℝ) : ℂ) by push_cast; ring,
        mul_im, I_re, I_im, ofReal_re, ofReal_im]
      ring
    rw [him]
    exact neg_ne_zero.mpr (div_pos one_pos (mul_pos two_pos (Nat.cast_pos.mpr hm))).ne'
  have h1_base : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - I / (2 * (m : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (-I / (2 * (m : ℂ)))) := by
    have h : Tendsto (fun ε : ℝ ↦ (ε : ℂ) - I / (2 * (m : ℂ)))
        (𝓝 (0 : ℝ)) (𝓝 (((0 : ℝ) : ℂ) - I / (2 * (m : ℂ)))) :=
      (Complex.continuous_ofReal.sub continuous_const).continuousAt.tendsto
    simpa [neg_div] using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
  have h1 : Tendsto (fun ε : ℝ ↦ ((ε : ℂ) - I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 ((-I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ))) :=
    (continuousAt_cpow_const h1_in).tendsto.comp h1_base
  have h2_base : Tendsto (fun ε : ℝ ↦ 1 / (1 + 2 * (m : ℂ) * I * (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    have hden : Tendsto (fun ε : ℝ ↦ 1 + 2 * (m : ℂ) * I * (ε : ℂ))
        (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
      have h : Tendsto (fun ε : ℝ ↦ 1 + 2 * (m : ℂ) * I * (ε : ℂ))
          (𝓝 (0 : ℝ)) (𝓝 (1 + 2 * (m : ℂ) * I * ((0 : ℝ) : ℂ))) :=
        (continuous_const.add (continuous_const.mul Complex.continuous_ofReal)).continuousAt.tendsto
      simpa using h.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))
    simpa [one_div] using hden.inv₀ one_ne_zero
  have h2 : Tendsto (fun ε : ℝ ↦ (1 / (1 + 2 * (m : ℂ) * I * (ε : ℂ))) ^ (1 / 2 : ℂ))
      (𝓝[>] (0 : ℝ)) (𝓝 (1 : ℂ)) := by
    simpa [Function.comp_def, Complex.one_cpow] using
      (continuousAt_cpow_const (Or.inl zero_lt_one)).tendsto.comp h2_base
  have hdenom_ne : (-I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ) * 1 ≠ 0 := by
    rw [mul_one, Ne, cpow_eq_zero_iff, not_and_or]
    exact Or.inl <| div_ne_zero (neg_ne_zero.mpr I_ne_zero)
      (mul_ne_zero two_ne_zero (Nat.cast_ne_zero.mpr hm.ne'))
  have hval : 1 / ((-I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ) * 1) = (Real.sqrt m : ℂ) * (1 + I) := by
    rw [mul_one, neg_I_div_two_mul_cpow_one_half hm]
    have h1I_ne : (1 - I : ℂ) ≠ 0 := fun h ↦ by simpa using congrArg Complex.re h
    have hsqrt_ne : (Real.sqrt m : ℂ) ≠ 0 :=
      Complex.ofReal_ne_zero.mpr (Real.sqrt_pos.mpr (Nat.cast_pos.mpr hm)).ne'
    field_simp [h1I_ne, hsqrt_ne]
    ring_nf; rw [I_sq]; ring
  rw [← hval]
  exact tendsto_const_nhds.div (h1.mul h2) hdenom_ne

private lemma tendsto_scaled_jacobiTheta_rhs {m : ℕ} (hm : 0 < m) :
    Tendsto
      (fun ε : ℝ ↦ (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) *
        jacobiTheta (1 / (2 * (m : ℂ)) + I * (ε : ℂ)))
      (𝓝[>] (0 : ℝ)) (𝓝 ((Real.sqrt m : ℂ) * (1 + I))) := by
  have hev : (fun ε : ℝ ↦ (2 * (m : ℂ) * (Real.sqrt ε : ℂ)) *
      jacobiTheta (1 / (2 * (m : ℂ)) + I * (ε : ℂ))) =ᶠ[𝓝[>] (0 : ℝ)]
      (fun ε : ℝ ↦
        (1 / (((ε : ℂ) - I / (2 * (m : ℂ))) ^ (1 / 2 : ℂ) *
          (1 / (1 + 2 * (m : ℂ) * I * (ε : ℂ))) ^ (1 / 2 : ℂ))) *
          jacobiTheta (I * ((1 / (4 * (m : ℝ) ^ 2 * ε) : ℝ) : ℂ) - 1 / (2 * (m : ℂ)))) := by
    filter_upwards [self_mem_nhdsWithin] with ε (hε : 0 < ε)
    exact scaled_jacobiTheta_eq_rhs hm hε
  refine Tendsto.congr' hev.symm ?_
  simpa only [mul_one] using (tendsto_prefactor_rhs hm).mul (tendsto_dual_jacobiTheta hm)

end Helpers

/-! ### Main theorems -/

/-- Exact value (including sign) of the rank-1 even-lattice quadratic Gauss sum in Cartesian form:
`∑ r ∈ Finset.range (2 * m), exp (π * I * r ^ 2 / (2 * m)) = √m * (1 + I)`. -/
theorem gauss_sum_even_rank1 {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range (2 * m), Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) =
      (Real.sqrt m : ℂ) * (1 + I) :=
  tendsto_nhds_unique (tendsto_scaled_jacobiTheta_lhs hm) (tendsto_scaled_jacobiTheta_rhs hm)

/-- Polar (Milgram) form of the rank-1 even-lattice quadratic Gauss sum:
`∑ r ∈ Finset.range (2 * m), exp (π * I * r ^ 2 / (2 * m)) = √(2 * m) * exp (π * I / 4)`. -/
theorem gauss_sum_even_rank1_polar {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range (2 * m), Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) =
      (Real.sqrt (2 * m) : ℂ) * Complex.exp (π * I / 4) := by
  rw [gauss_sum_even_rank1 hm, sqrt_mul_one_add_I_eq_polar m]

/-- Classical quadratic Gauss sum `G(1, 4m)` in `2 * √m * (1 + I)` form. -/
theorem gauss_sum_4m' {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range (4 * m), Complex.exp (2 * π * I * (r : ℂ) ^ 2 / (4 * (m : ℂ))) =
      2 * (Real.sqrt m : ℂ) * (1 + I) := by
  have hsimp : ∀ r : ℕ,
      Complex.exp (2 * π * I * (r : ℂ) ^ 2 / (4 * (m : ℂ))) =
        Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) := by
    intro r
    congr 1
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    field_simp
    ring
  simp_rw [hsimp]
  rw [show 4 * m = 2 * m + 2 * m by omega, Finset.sum_range_add]
  have hshift : ∀ r : ℕ,
      Complex.exp (π * I * ((2 * m + r : ℕ) : ℂ) ^ 2 / (2 * (m : ℂ))) =
        Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ))) := by
    intro r
    have hperiod : Complex.exp ((((m : ℤ) + (r : ℤ) : ℤ) : ℂ) * (2 * π * I)) = 1 :=
      Complex.exp_int_mul_two_pi_mul_I _
    rw [← mul_one (Complex.exp (π * I * (r : ℂ) ^ 2 / (2 * (m : ℂ)))), ← hperiod,
      ← Complex.exp_add]
    congr 1
    have hm_ne : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hm.ne'
    push_cast
    field_simp
    ring
  simp_rw [hshift, ← two_mul, gauss_sum_even_rank1 hm]
  ring

/-- Classical quadratic Gauss sum `G(1, 4m)` in `√(4 * m) * (1 + I)` form. -/
theorem gauss_sum_4m {m : ℕ} (hm : 0 < m) :
    ∑ r ∈ Finset.range (4 * m), Complex.exp (2 * π * I * (r : ℂ) ^ 2 / (4 * (m : ℂ))) =
      (Real.sqrt (4 * m) : ℂ) * (1 + I) := by
  rw [gauss_sum_4m' hm, Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 4),
    show Real.sqrt (4 : ℝ) = 2 by rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq zero_le_two]]
  push_cast
  ring
