/-
Copyright (c) 2026 Muhammed Miraç Özer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Muhammed Miraç Özer
-/
module

public import Mathlib.NumberTheory.LSeries.DirichletContinuation
public import Mathlib.NumberTheory.LSeries.Nonvanishing
public import Mathlib.NumberTheory.LSeries.RiemannZeta

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Star

/-!
# Imprimitive Dirichlet `L`-functions and Critical-Strip Reflection

This file provides a self-contained, minimal-import bridge between primitive-character
nonvanishing in the open right half-plane `Re s > 1 / 2` and the full critical-strip
statements for all (possibly imprimitive) Dirichlet characters as well as Mathlib's
`RiemannHypothesis`.

## Main results

* `zero_re_eq_half_of_symmetric_right_nonvanishing`: abstract reflection lemma for functions
  whose open-strip zeros are symmetric under `s ↦ 1 - conj s`.
* `eulerFactor_ne_zero_of_re_pos`: every local Euler factor `1 - c * p ^ (-s)` with `‖c‖ ≤ 1`
  and prime `p` is nonzero for `Re s > 0`.
* `DirichletCharacter.LFunction_eq_zero_iff_primitive_of_re_pos`: for any `N ≥ 1`, any
  `χ : DirichletCharacter ℂ N`, and any `s` with `0 < Re s` and `s ≠ 1`,
  `χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0`.
* `DirichletCharacter.conj_LFunction_eq_inv`: by analytic continuation on `ℂ \ {1}`,
  `conj (ψ.LFunction s) = (ψ⁻¹).LFunction (conj s)`.
* `DirichletCharacter.imprimitive_GRH_of_primitive_right_half_plane`: primitive right-half-plane
  nonvanishing implies that every zero of every Dirichlet `L`-function in `0 < Re s < 1`
  lies on `Re s = 1 / 2`.
* `riemannHypothesis_of_primitive_right_half_plane`: the same hypothesis implies Mathlib's
  `RiemannHypothesis`.
-/

@[expose] public section

open Complex

/-- Abstract reflection lemma: if a complex function `f` has open-strip zeros symmetric under
`s ↦ 1 - conj s` and no zeros in `1 / 2 < Re s < 1`, then every zero of `f` in `0 < Re s < 1`
lies on the critical line `Re s = 1 / 2`. -/
theorem zero_re_eq_half_of_symmetric_right_nonvanishing (f : ℂ → ℂ)
    (hsym : ∀ s : ℂ, 0 < s.re → s.re < 1 → f s = 0 → f (1 - starRingEnd ℂ s) = 0)
    (hright : ∀ s : ℂ, 1 / 2 < s.re → s.re < 1 → f s ≠ 0)
    {s : ℂ} (h0 : 0 < s.re) (h1 : s.re < 1) (hz : f s = 0) :
    s.re = 1 / 2 := by
  by_contra hne
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hre : (1 - starRingEnd ℂ s).re = 1 - s.re := by simp
    exact hright (1 - starRingEnd ℂ s) (by linarith) (by linarith) (hsym s h0 h1 hz)
  · exact hright s hgt h1 hz

/-- Every local Euler factor `1 - c * p ^ (-s)` with `‖c‖ ≤ 1` and prime `p` is nonzero
in the open right half-plane `Re s > 0`. -/
theorem eulerFactor_ne_zero_of_re_pos {p : ℕ} (hp : p.Prime) {c s : ℂ}
    (hc : ‖c‖ ≤ 1) (hs : 0 < s.re) :
    1 - c * (p : ℂ) ^ (-s) ≠ 0 := by
  intro hzero
  have heq : c * (p : ℂ) ^ (-s) = 1 := (sub_eq_zero.mp hzero).symm
  have hp_one : (1 : ℝ) < (p : ℝ) := by exact_mod_cast hp.one_lt
  have hnorm_pow : ‖(p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_natCast_cpow_of_pos hp.pos, neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg hp_one (by linarith)
  have hnorm_prod : ‖c * (p : ℂ) ^ (-s)‖ < 1 := by
    rw [norm_mul]
    calc ‖c‖ * ‖(p : ℂ) ^ (-s)‖
        ≤ 1 * ‖(p : ℂ) ^ (-s)‖ := by gcongr
      _ = ‖(p : ℂ) ^ (-s)‖ := one_mul _
      _ < 1 := hnorm_pow
  rw [heq, norm_one] at hnorm_prod
  exact lt_irrefl 1 hnorm_prod

namespace DirichletCharacter

/-- Every value of a complex Dirichlet character satisfies `‖χ a‖ ≤ 1`. -/
private lemma norm_apply_le_one {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) (a : ZMod N) : ‖χ a‖ ≤ 1 := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    exact (Complex.norm_eq_one_of_pow_eq_one (by
      rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one, Units.val_one, map_one] :
        χ u ^ Fintype.card (ZMod N)ˣ = 1)
      Fintype.card_ne_zero).le
  · rw [χ.map_nonunit ha, norm_zero]
    exact zero_le_one

/-- For every modulus `N ≥ 1`, every Dirichlet character `χ` mod `N`, and every `s ∈ ℂ`
with `0 < Re s` and `s ≠ 1`, `χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0`. -/
theorem LFunction_eq_zero_iff_primitive_of_re_pos {N : ℕ} [NeZero N]
    (χ : DirichletCharacter ℂ N) [NeZero χ.conductor] {s : ℂ} (hs : 0 < s.re) (h1 : s ≠ 1) :
    χ.LFunction s = 0 ↔ χ.primitiveCharacter.LFunction s = 0 := by
  have hfac := DirichletCharacter.LFunction_changeLevel χ.conductor_dvd_level
    χ.primitiveCharacter (Or.inr h1)
  rw [χ.changeLevel_primitiveCharacter] at hfac
  have hprod_ne : (∏ p ∈ N.primeFactors,
      (1 - χ.primitiveCharacter p * (p : ℂ) ^ (-s))) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun p hp =>
      eulerFactor_ne_zero_of_re_pos (Nat.prime_of_mem_primeFactors hp)
        (norm_apply_le_one χ.primitiveCharacter p) hs
  rw [hfac, mul_eq_zero, or_iff_left hprod_ne]

/-- On `1 < Re s`, conjugating a Dirichlet `L`-series maps `(ψ, s)` to `(ψ⁻¹, conj s)`. -/
private lemma conj_LFunction_eq_inv_of_one_lt_re {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 1 < s.re) :
    starRingEnd ℂ (ψ.LFunction s) = (ψ⁻¹).LFunction (starRingEnd ℂ s) := by
  have hcs : 1 < (starRingEnd ℂ s).re := by simpa using hs
  rw [DirichletCharacter.LFunction_eq_LSeries ψ hs,
      DirichletCharacter.LFunction_eq_LSeries ψ⁻¹ hcs,
      LSeries, LSeries, Complex.conj_tsum]
  refine tsum_congr fun n => ?_
  by_cases hn : n = 0
  · simp [hn]
  · simp only [LSeries.term_of_ne_zero hn, map_div₀]
    congr 1
    · by_cases hu : IsUnit (n : ZMod N)
      · obtain ⟨u, hu_eq⟩ := hu
        rw [← hu_eq]
        have hnorm : ‖ψ u‖ = 1 :=
          Complex.norm_eq_one_of_pow_eq_one
            (by
              rw [← map_pow, ← Units.val_pow_eq_pow_val, pow_card_eq_one,
                Units.val_one, map_one] :
              ψ u ^ Fintype.card (ZMod N)ˣ = 1)
            Fintype.card_ne_zero
        have hmul : ψ u * starRingEnd ℂ (ψ u) = 1 := by
          rw [mul_conj', hnorm]; norm_num
        have hinv_apply : ψ⁻¹ u = (ψ u)⁻¹ :=
          eq_inv_of_mul_eq_one_left (by
            rw [← MulChar.mul_apply, inv_mul_cancel, MulChar.one_apply_coe])
        rw [hinv_apply]
        exact eq_inv_of_mul_eq_one_right hmul
      · rw [ψ.map_nonunit hu, ψ⁻¹.map_nonunit hu, map_zero]
    · have hnC : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn
      rw [Complex.cpow_def_of_ne_zero hnC, Complex.cpow_def_of_ne_zero hnC,
          ← Complex.exp_conj, map_mul,
          ← Complex.ofReal_natCast, ← Complex.ofReal_log (Nat.cast_nonneg n),
          Complex.conj_ofReal]

/-- By analytic continuation on `ℂ \ {1}`, `conj (ψ.LFunction s) = (ψ⁻¹).LFunction (conj s)`
for every `s ≠ 1`. -/
theorem conj_LFunction_eq_inv {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : s ≠ 1) :
    starRingEnd ℂ (ψ.LFunction s) = (ψ⁻¹).LFunction (starRingEnd ℂ s) := by
  have hopen : IsOpen ({1}ᶜ : Set ℂ) := isOpen_compl_singleton
  have hconn : IsPreconnected ({1}ᶜ : Set ℂ) :=
    (isConnected_compl_singleton_of_one_lt_rank
      (by rw [Complex.rank_real_complex]; norm_num) (1 : ℂ)).isPreconnected
  have hf :
      AnalyticOnNhd ℂ (fun z : ℂ => starRingEnd ℂ (ψ.LFunction (starRingEnd ℂ z))) {1}ᶜ := by
    intro z hz
    have hd :
        DifferentiableOn ℂ (fun w : ℂ => starRingEnd ℂ (ψ.LFunction (starRingEnd ℂ w))) {1}ᶜ := by
      intro w hw
      have hcw : starRingEnd ℂ w ≠ 1 := by
        intro h; apply hw; simpa using congrArg (starRingEnd ℂ) h
      have hdiff : DifferentiableAt ℂ ψ.LFunction (starRingEnd ℂ w) :=
        differentiableAt_LFunction ψ (starRingEnd ℂ w) (Or.inl hcw)
      simpa [Function.comp_def] using hdiff.conj_conj.differentiableWithinAt
    exact (hd.analyticOnNhd hopen) z hz
  have hg : AnalyticOnNhd ℂ (ψ⁻¹).LFunction {1}ᶜ := by
    have hd : DifferentiableOn ℂ (ψ⁻¹).LFunction {1}ᶜ := fun z hz =>
      (differentiableAt_LFunction ψ⁻¹ z (Or.inl hz)).differentiableWithinAt
    exact hd.analyticOnNhd hopen
  have hev :
      (fun z : ℂ => starRingEnd ℂ (ψ.LFunction (starRingEnd ℂ z))) =ᶠ[nhds (2 : ℂ)]
        (ψ⁻¹).LFunction := by
    have hnh : ∀ᶠ z : ℂ in nhds (2 : ℂ), 1 < z.re :=
      Complex.continuous_re.continuousAt.eventually (eventually_gt_nhds (by norm_num))
    filter_upwards [hnh] with z hz
    have hcz : 1 < (starRingEnd ℂ z).re := by simpa using hz
    have := conj_LFunction_eq_inv_of_one_lt_re ψ hcz
    simpa using this
  have hEq :
      Set.EqOn (fun z : ℂ => starRingEnd ℂ (ψ.LFunction (starRingEnd ℂ z)))
        (ψ⁻¹).LFunction {1}ᶜ :=
    AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq hf hg hconn
      (show (2 : ℂ) ∈ {1}ᶜ by norm_num) hev
  have hcs : starRingEnd ℂ s ∈ ({(1 : ℂ)}ᶜ : Set ℂ) := by
    intro h; apply hs; simpa using congrArg (starRingEnd ℂ) h
  simpa using hEq hcs

/-- The `gammaFactor` of a Dirichlet character does not vanish in `Re s > 0`. -/
private lemma gammaFactor_ne_zero_of_re_pos {N : ℕ} [NeZero N]
    (ψ : DirichletCharacter ℂ N) {s : ℂ} (hs : 0 < s.re) :
    ψ.gammaFactor s ≠ 0 := by
  intro h
  rcases ψ.even_or_odd with he | ho
  · obtain ⟨n, hn⟩ := (gammaFactor_eq_zero_iff_of_even he).mp h
    rw [hn] at hs
    simp only [neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero, sub_zero] at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]
  · obtain ⟨n, hn⟩ := (gammaFactor_eq_zero_iff_of_odd ho).mp h
    have hs_eq : s = -(2 * (n : ℂ)) - 1 := by linear_combination hn
    rw [hs_eq] at hs
    simp only [sub_re, neg_re, mul_re, re_ofNat, natCast_re, im_ofNat, natCast_im, mul_zero,
      sub_zero, one_re] at hs
    linarith [Nat.cast_nonneg (α := ℝ) n]

/-- Primitive right-half-plane nonvanishing implies critical-strip GRH for every modulus
`N ≥ 1` and every (possibly imprimitive) Dirichlet character `χ` mod `N`. -/
theorem imprimitive_GRH_of_primitive_right_half_plane
    (hprim : ∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M), ψ.IsPrimitive →
      ∀ s : ℂ, 1 / 2 < s.re → (ψ ≠ 1 ∨ s ≠ 1) → ψ.LFunction s ≠ 0) :
    ∀ (N : ℕ) [NeZero N] (χ : DirichletCharacter ℂ N) (s : ℂ),
      0 < s.re → s.re < 1 → χ.LFunction s = 0 → s.re = 1 / 2 := by
  intro N _ χ s h0 h1 hz
  have hs1 : s ≠ 1 := by rintro rfl; simp at h1
  have : NeZero χ.conductor := ⟨χ.conductor_ne_zero⟩
  let ψ := χ.primitiveCharacter
  have hψp : ψ.IsPrimitive := χ.primitiveCharacter_isPrimitive
  have hψz : ψ.LFunction s = 0 :=
    (LFunction_eq_zero_iff_primitive_of_re_pos χ h0 hs1).mp hz
  refine zero_re_eq_half_of_symmetric_right_nonvanishing ψ.LFunction ?_ ?_ h0 h1 hψz
  · intro z hz0 hz1 hzz
    have hz_ne0 : z ≠ 0 := by rintro rfl; simp at hz0
    have h1z_ne0 : 1 - z ≠ 0 := by
      intro h; have : z = 1 := (sub_eq_zero.mp h).symm; rw [this, one_re] at hz1; linarith
    have h1z_ne1 : 1 - z ≠ 1 := by
      intro h; have : z = 0 := by linear_combination -h
      rw [this, zero_re] at hz0; linarith
    have hcomp_z : completedLFunction ψ z = 0 := by
      rw [LFunction_eq_completed_div_gammaFactor ψ z (Or.inl hz_ne0), div_eq_zero_iff] at hzz
      exact hzz.resolve_right (gammaFactor_ne_zero_of_re_pos ψ hz0)
    have hinv_p : ψ⁻¹.IsPrimitive := by
      rw [IsPrimitive, conductor_inv]; exact hψp
    have hcomp_1z : completedLFunction ψ⁻¹ (1 - z) = 0 := by
      rw [hinv_p.completedLFunction_one_sub z, inv_inv, hcomp_z, mul_zero]
    have hL_1z : (ψ⁻¹).LFunction (1 - z) = 0 := by
      rw [LFunction_eq_completed_div_gammaFactor ψ⁻¹ (1 - z) (Or.inl h1z_ne0),
          hcomp_1z, zero_div]
    have hconj := conj_LFunction_eq_inv ψ⁻¹ h1z_ne1
    rw [inv_inv, hL_1z, map_zero] at hconj
    simpa [map_sub, map_one] using hconj.symm
  · intro z hz_gt hz_lt
    have hz_ne1 : z ≠ 1 := by rintro rfl; simp at hz_lt
    exact hprim χ.conductor ψ hψp z hz_gt (Or.inr hz_ne1)

end DirichletCharacter

/-- Primitive right-half-plane nonvanishing for Dirichlet `L`-functions implies Mathlib's
`RiemannHypothesis`. -/
theorem riemannHypothesis_of_primitive_right_half_plane
    (hprim : ∀ (M : ℕ) [NeZero M] (ψ : DirichletCharacter ℂ M), ψ.IsPrimitive →
      ∀ s : ℂ, 1 / 2 < s.re → (ψ ≠ 1 ∨ s ≠ 1) → ψ.LFunction s ≠ 0) :
    RiemannHypothesis := by
  intro s hz hnt hs1
  have hlt : s.re < 1 :=
    lt_of_not_ge fun h => riemannZeta_ne_zero_of_one_le_re h hz
  have h0 : 0 < s.re := by
    by_contra! h
    have hzero : s ≠ 0 := by
      rintro rfl
      rw [riemannZeta_zero] at hz
      norm_num at hz
    have hone : 1 - s ≠ 0 := sub_ne_zero.mpr (by rintro rfl; simp at hlt)
    have hGamma : Complex.Gammaℝ s ≠ 0 := by
      intro hbad
      obtain ⟨_ | n, heq⟩ := Complex.Gammaℝ_eq_zero_iff.mp hbad
      · exact hzero (by simpa using heq)
      · exact hnt ⟨n, by simpa [neg_mul] using heq⟩
    rw [riemannZeta_def_of_ne_zero hzero, div_eq_zero_iff] at hz
    apply riemannZeta_ne_zero_of_one_le_re (s := 1 - s) (by simpa using h)
    rw [riemannZeta_def_of_ne_zero hone, completedRiemannZeta_one_sub,
      hz.resolve_right hGamma, zero_div]
  have hmod1 : (1 : DirichletCharacter ℂ 1).LFunction s = 0 := by
    simpa only [DirichletCharacter.LFunction_modOne_eq] using hz
  exact DirichletCharacter.imprimitive_GRH_of_primitive_right_half_plane hprim 1 1 s h0 hlt hmod1
