/-
Copyright (c) 2026 Brad Dennis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Brad Dennis
-/
module

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Complex
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Analysis.Complex.Arg
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Data.Nat.Choose.Multinomial
import Mathlib.Data.Nat.Factorization.PrimePow
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic

/-!
# Kronecker's Approximation Theorem

This file proves two foundational results used across analytic number theory and Diophantine
approximation:

1. `Real.linearIndependent_log_primes`: the logarithms `Real.log p` of the prime numbers `p` are
   linearly independent over `ℚ`, proved directly from unique prime factorization.
2. `Complex.exists_norm_exp_mul_I_sub_lt`: **Kronecker's approximation theorem** (in exponential
   unit-circle form), proved via Harald Bohr's elementary 1914 mean-value method using the
   multinomial expansion of `(1 + ∑ i, exp (I * (t * ω i - θ i))) ^ p`.
3. `Complex.exists_norm_natCast_cpow_neg_mul_I_sub_lt`: the prime-power specialization showing that
   `(p : ℂ) ^ (-t * I)` simultaneously approximates arbitrary unit-modulus targets on any finite
   set of primes, for arbitrarily large `t : ℝ`.

## Main statements

* `Real.linearIndependent_log_primes`: `ℚ`-linear independence of `{Real.log p | p prime}`.
* `Complex.exists_norm_exp_mul_I_sub_lt`: Bohr's proof of Kronecker's approximation theorem.
* `Complex.exists_norm_natCast_cpow_neg_mul_I_sub_lt`: simultaneous approximation of `p ^ (-t * I)`
  on a finite set of primes.

## References

* H. Bohr, *Zur Theorie der Riemann'schen Zetafunktion im kritischen Streifen*,
  Acta Math. 40 (1915), 67–100.
* E. C. Titchmarsh, *The Theory of the Riemann Zeta-Function*, 2nd ed., Chapter VIII.

## Tags

Kronecker's theorem, Diophantine approximation, linear independence of logarithms, Bohr's method
-/

public section

open Filter Topology

namespace Real

/-- The logarithms of prime numbers are linearly independent over `ℚ`. -/
theorem linearIndependent_log_primes :
    LinearIndependent ℚ (fun p : Nat.Primes ↦ Real.log (p : ℝ)) := by
  rw [linearIndependent_iff']
  intro s g hg p hp
  let D : ℕ := ∏ q ∈ s, (g q).den
  have hD_pos : 0 < D := Finset.prod_pos fun q _ ↦ (g q).pos
  have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD_pos.ne'
  let c : Nat.Primes → ℤ := fun q ↦ (g q).num * (∏ r ∈ s.erase q, (g r).den : ℕ)
  have hc_eq : ∀ q ∈ s, (D : ℝ) * (g q : ℝ) = (c q : ℝ) := by
    intro q hq
    have hD_split : D = (g q).den * ∏ r ∈ s.erase q, (g r).den :=
      (Finset.mul_prod_erase s (fun r ↦ (g r).den) hq).symm
    have hden_ne : ((g q).den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (g q).pos.ne'
    have hq_cast : (g q : ℝ) = ((g q).num : ℝ) / ((g q).den : ℝ) := by
      exact_mod_cast (Rat.num_div_den (g q)).symm
    rw [hD_split, hq_cast]
    simp only [c, Nat.cast_mul, Int.cast_mul, Int.cast_natCast]
    field_simp [hden_ne]
  have hsum_c : ∑ q ∈ s, (c q : ℝ) * Real.log (q : ℝ) = 0 := by
    have h0 : (D : ℝ) * ∑ q ∈ s, (g q : ℝ) * Real.log (q : ℝ) = 0 := by
      have hg' : ∑ q ∈ s, (g q : ℝ) * Real.log (q : ℝ) = 0 := by
        simpa [Rat.smul_def] using hg
      rw [hg', mul_zero]
    rw [Finset.mul_sum] at h0
    refine (Finset.sum_congr rfl fun q hq ↦ ?_).symm.trans h0
    rw [← mul_assoc, hc_eq q hq]
  let sPos := s.filter (fun q ↦ 0 ≤ c q)
  let sNeg := s.filter (fun q ↦ c q < 0)
  let A : ℕ := ∏ q ∈ sPos, (q : ℕ) ^ (c q).toNat
  let B : ℕ := ∏ q ∈ sNeg, (q : ℕ) ^ (-c q).toNat
  have hA_pos : 0 < A :=
    Finset.prod_pos fun q _ ↦ pow_pos q.property.pos _
  have hB_pos : 0 < B :=
    Finset.prod_pos fun q _ ↦ pow_pos q.property.pos _
  have hlogA : Real.log (A : ℝ) = ∑ q ∈ sPos, (c q : ℝ) * Real.log (q : ℝ) := by
    simp only [A, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod fun q _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr q.property.ne_zero)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Real.log_pow]
    have hnn : 0 ≤ c q := (Finset.mem_filter.mp hq).2
    have hto : ((c q).toNat : ℝ) = (c q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hnn
    rw [hto]
  have hlogB : Real.log (B : ℝ) = ∑ q ∈ sNeg, (-c q : ℝ) * Real.log (q : ℝ) := by
    simp only [B, Nat.cast_prod, Nat.cast_pow]
    rw [Real.log_prod fun q _ ↦ pow_ne_zero _ (Nat.cast_ne_zero.mpr q.property.ne_zero)]
    refine Finset.sum_congr rfl fun q hq ↦ ?_
    rw [Real.log_pow]
    have hlt : c q < 0 := (Finset.mem_filter.mp hq).2
    have hto : ((-c q).toNat : ℝ) = (-c q : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg (by omega)
    rw [hto]
  have hsplit : ∑ q ∈ sPos, (c q : ℝ) * Real.log (q : ℝ) +
      ∑ q ∈ sNeg, (c q : ℝ) * Real.log (q : ℝ) = 0 := by
    have h := Finset.sum_filter_add_sum_filter_not s (fun q ↦ 0 ≤ c q)
      (fun q ↦ (c q : ℝ) * Real.log (q : ℝ))
    have hneg_eq : s.filter (fun q ↦ ¬ 0 ≤ c q) = sNeg := by
      ext q
      simp [sNeg, not_le]
    rw [hneg_eq] at h
    exact h.trans hsum_c
  have hlog_eq : Real.log (A : ℝ) = Real.log (B : ℝ) := by
    rw [hlogA, hlogB]
    have : ∑ q ∈ sNeg, (-c q : ℝ) * Real.log (q : ℝ) =
        -(∑ q ∈ sNeg, (c q : ℝ) * Real.log (q : ℝ)) := by
      rw [← Finset.sum_neg_distrib]
      refine Finset.sum_congr rfl fun q _ ↦ by ring
    linarith
  have hAB : A = B := by
    have hR : (A : ℝ) = (B : ℝ) :=
      Real.log_injOn_pos (Nat.cast_pos.mpr hA_pos) (Nat.cast_pos.mpr hB_pos) hlog_eq
    exact_mod_cast hR
  have hfac_prod : ∀ (t : Finset Nat.Primes) (e : Nat.Primes → ℕ),
      (∏ q ∈ t, (q : ℕ) ^ e q).factorization (p : ℕ) = if p ∈ t then e p else 0 := by
    intro t e
    rw [Nat.factorization_prod fun q _ ↦ pow_ne_zero _ q.property.ne_zero]
    change (FunLike.evalAddMonoidHom (ℕ →₀ ℕ) (p : ℕ))
      (∑ q ∈ t, ((q : ℕ) ^ e q).factorization) = _
    rw [map_sum]
    simp only [FunLike.evalAddMonoidHom_apply]
    have hterm : ∀ q ∈ t, ((q : ℕ) ^ e q).factorization (p : ℕ) = if q = p then e q else 0 := by
      intro q _
      rw [Nat.factorization_pow, FunLike.coe_smul, Pi.smul_apply, smul_eq_mul,
        q.property.factorization]
      by_cases hqp : q = p
      · subst hqp
        simp [Finsupp.single_eq_same]
      · have hne : (q : ℕ) ≠ (p : ℕ) := fun h ↦ hqp (Subtype.ext h)
        simp [hqp, Finsupp.single_eq_of_ne hne.symm]
    rw [Finset.sum_congr rfl hterm, Finset.sum_ite_eq']
  have hfacA := hfac_prod sPos (fun q ↦ (c q).toNat)
  have hfacB := hfac_prod sNeg (fun q ↦ (-c q).toNat)
  have hfac_eq : (if p ∈ sPos then (c p).toNat else 0) =
      (if p ∈ sNeg then (-c p).toNat else 0) :=
    hfacA.symm.trans ((congrArg (fun n : ℕ ↦ n.factorization (p : ℕ)) hAB).trans hfacB)
  have hcp0 : c p = 0 := by
    by_cases hnn : 0 ≤ c p
    · have h1 : p ∈ sPos := Finset.mem_filter.mpr ⟨hp, hnn⟩
      have h2 : p ∉ sNeg := fun h ↦ by
        have := (Finset.mem_filter.mp h).2
        omega
      simp only [h1, h2, ↓reduceIte] at hfac_eq
      omega
    · have h1 : p ∉ sPos := fun h ↦ hnn (Finset.mem_filter.mp h).2
      have h2 : p ∈ sNeg := Finset.mem_filter.mpr ⟨hp, not_le.mp hnn⟩
      simp only [h1, h2, ↓reduceIte] at hfac_eq
      omega
  have hgpR : (g p : ℝ) = 0 := by
    have := hc_eq p hp
    rw [hcp0, Int.cast_zero] at this
    exact (mul_eq_zero.mp this).resolve_left hD_ne
  exact_mod_cast hgpR

end Real

namespace Complex

section KroneckerAux

private lemma norm_sub_one_sq_of_norm_eq_one {z : ℂ} (hz : ‖z‖ = 1) :
    ‖z - 1‖ ^ 2 = 2 * (1 - z.re) := by
  have hsq : ‖z‖ ^ 2 = z.re ^ 2 + z.im ^ 2 := by
    rw [Complex.sq_norm, Complex.normSq_apply]
    ring
  rw [hz, one_pow] at hsq
  rw [Complex.sq_norm, Complex.normSq_apply]
  simp only [sub_re, one_re, sub_im, one_im, sub_zero]
  nlinarith

/-- If `‖1 + ∑ i, z i‖` is close to `card ι + 1` with `‖z i‖ = 1`, then every `z i` is close to `1`.
-/
private lemma norm_sub_one_lt_of_sum_norm_gt {ι : Type*} [Fintype ι] {z : ι → ℂ}
    (hz : ∀ i, ‖z i‖ = 1) {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1 / 2)
    (hsum : (Fintype.card ι : ℝ) + 1 - δ < ‖(1 : ℂ) + ∑ i : ι, z i‖) :
    ∀ i : ι, ‖z i - 1‖ < 2 * Real.sqrt (2 * δ) := by
  set S : ℂ := 1 + ∑ i : ι, z i
  have hS_pos : 0 < ‖S‖ := by
    have hcard : (0 : ℝ) ≤ (Fintype.card ι : ℝ) := Nat.cast_nonneg _
    linarith
  set u : ℂ := S / (‖S‖ : ℂ)
  have hu_norm : ‖u‖ = 1 := by
    simp only [u, norm_div, Complex.norm_real, Real.norm_of_nonneg hS_pos.le]
    exact div_self hS_pos.ne'
  have hcu_norm : ‖starRingEnd ℂ u‖ = 1 := by
    simpa [RCLike.norm_conj] using hu_norm
  have hS_re : ‖S‖ = (starRingEnd ℂ u * S).re := by
    have hprod : starRingEnd ℂ u * S = (‖S‖ : ℂ) := by
      simp only [u, map_div₀, Complex.conj_ofReal]
      have hmul : starRingEnd ℂ S * S = ((‖S‖ ^ 2 : ℝ) : ℂ) := by
        rw [mul_comm, Complex.mul_conj, ← Complex.sq_norm]
      have hS_ne : (‖S‖ : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hS_pos.ne'
      rw [div_mul_eq_mul_div, hmul, Complex.ofReal_pow, sq, mul_div_cancel_right₀ _ hS_ne]
    rw [hprod, Complex.ofReal_re]
  have hdecomp : (1 - (starRingEnd ℂ u).re) +
      ∑ i : ι, (1 - (starRingEnd ℂ u * z i).re) =
      (Fintype.card ι : ℝ) + 1 - ‖S‖ := by
    have hre : ‖S‖ = (starRingEnd ℂ u).re + ∑ i : ι, (starRingEnd ℂ u * z i).re := by
      rw [hS_re]
      simp only [S, mul_add, Finset.mul_sum, mul_one, add_re, Complex.re_sum]
    rw [hre, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul, mul_one]
    ring
  have hterm_nn : ∀ i : ι, 0 ≤ 1 - (starRingEnd ℂ u * z i).re := by
    intro i
    have hle : (starRingEnd ℂ u * z i).re ≤ ‖starRingEnd ℂ u * z i‖ := Complex.re_le_norm _
    rw [norm_mul, hcu_norm, hz i, mul_one] at hle
    linarith
  have hu_nn : 0 ≤ 1 - (starRingEnd ℂ u).re := by
    have hle : (starRingEnd ℂ u).re ≤ ‖starRingEnd ℂ u‖ := Complex.re_le_norm _
    rw [hcu_norm] at hle
    linarith
  have htot_lt : (1 - (starRingEnd ℂ u).re) +
      ∑ i : ι, (1 - (starRingEnd ℂ u * z i).re) < δ := by
    rw [hdecomp]
    linarith
  have hu_lt : 1 - (starRingEnd ℂ u).re < δ := by
    have hsum_nn : 0 ≤ ∑ i : ι, (1 - (starRingEnd ℂ u * z i).re) :=
      Finset.sum_nonneg fun i _ ↦ hterm_nn i
    linarith
  have hu_sub : ‖u - 1‖ < Real.sqrt (2 * δ) := by
    have h1 : ‖starRingEnd ℂ u - 1‖ ^ 2 < 2 * δ := by
      rw [norm_sub_one_sq_of_norm_eq_one hcu_norm]
      linarith
    have h2 : ‖u - 1‖ = ‖starRingEnd ℂ u - 1‖ := by
      have : starRingEnd ℂ (u - 1) = starRingEnd ℂ u - 1 := by simp
      rw [← this, Complex.norm_conj]
    rw [← h2] at h1
    exact Real.lt_sqrt_of_sq_lt h1
  intro i
  have hi_lt : 1 - (starRingEnd ℂ u * z i).re < δ := by
    have hle : 1 - (starRingEnd ℂ u * z i).re ≤
        ∑ j : ι, (1 - (starRingEnd ℂ u * z j).re) :=
      Finset.single_le_sum (fun j _ ↦ hterm_nn j) (Finset.mem_univ i)
    linarith
  have hiz_norm : ‖starRingEnd ℂ u * z i‖ = 1 := by
    rw [norm_mul, hcu_norm, hz i, mul_one]
  have hi_sub : ‖z i - u‖ < Real.sqrt (2 * δ) := by
    have h1 : ‖starRingEnd ℂ u * z i - 1‖ ^ 2 < 2 * δ := by
      rw [norm_sub_one_sq_of_norm_eq_one hiz_norm]
      linarith
    have h2 : ‖z i - u‖ = ‖starRingEnd ℂ u * z i - 1‖ := by
      have hmul : starRingEnd ℂ u * (z i - u) = starRingEnd ℂ u * z i - 1 := by
        rw [mul_sub, mul_comm (starRingEnd ℂ u) u, Complex.mul_conj,
          ← Complex.sq_norm, hu_norm]
        simp
      rw [← hmul, norm_mul, hcu_norm, one_mul]
    rw [← h2] at h1
    exact Real.lt_sqrt_of_sq_lt h1
  calc ‖z i - 1‖ = ‖(z i - u) + (u - 1)‖ := by ring_nf
    _ ≤ ‖z i - u‖ + ‖u - 1‖ := norm_add_le _ _
    _ < Real.sqrt (2 * δ) + Real.sqrt (2 * δ) := add_lt_add hi_sub hu_sub
    _ = 2 * Real.sqrt (2 * δ) := by ring

/-- Mean-value Parseval inequality for finite exponential sums with distinct real frequencies:
if `‖∑ k ∈ P, A k * exp (I * (t * Ω k))‖ ≤ M` for all `t ≥ T` and `Ω` is injective on `P`,
then `∑ k ∈ P, ‖A k‖ ^ 2 ≤ M ^ 2`. -/
private lemma sum_norm_sq_le_sq_of_norm_sum_exp_le {α : Type*}
    (P : Finset α) (A : α → ℂ) (Ω : α → ℝ) (hΩ : Set.InjOn Ω (P : Set α))
    {T M : ℝ}
    (hle : ∀ t : ℝ, T ≤ t → ‖∑ k ∈ P, A k * exp (I * ((t * Ω k : ℝ) : ℂ))‖ ≤ M) :
    ∑ k ∈ P, ‖A k‖ ^ 2 ≤ M ^ 2 := by
  classical
  let G : ℝ → ℂ := fun t ↦ ∑ k ∈ P, A k * exp (I * ((t * Ω k : ℝ) : ℂ))
  have hG_cont : Continuous G := by fun_prop
  have hnorm_sq : ∀ t : ℝ, ((‖G t‖ ^ 2 : ℝ) : ℂ) =
      ∑ k₁ ∈ P, ∑ k₂ ∈ P,
        (A k₁ * starRingEnd ℂ (A k₂)) * exp ((I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ)) * (t : ℂ)) := by
    intro t
    have hlhs : ((‖G t‖ ^ 2 : ℝ) : ℂ) = G t * starRingEnd ℂ (G t) := by
      rw [Complex.mul_conj, ← Complex.sq_norm]
    rw [hlhs]
    simp only [G, map_sum, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
    rw [map_mul, ← Complex.exp_conj]
    have hconj : starRingEnd ℂ (I * ((t * Ω k₂ : ℝ) : ℂ)) = -(I * ((t * Ω k₂ : ℝ) : ℂ)) := by
      simp [Complex.conj_I, Complex.conj_ofReal]
    rw [hconj]
    calc A k₁ * exp (I * ((t * Ω k₁ : ℝ) : ℂ)) *
            (starRingEnd ℂ (A k₂) * exp (-(I * ((t * Ω k₂ : ℝ) : ℂ))))
        = (A k₁ * starRingEnd ℂ (A k₂)) *
            (exp (I * ((t * Ω k₁ : ℝ) : ℂ)) * exp (-(I * ((t * Ω k₂ : ℝ) : ℂ)))) := by ring
      _ = (A k₁ * starRingEnd ℂ (A k₂)) *
            exp ((I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ)) * (t : ℂ)) := by
          rw [← Complex.exp_add]
          congr 2
          push_cast
          ring
  let D : ℝ := ∑ k ∈ P, ‖A k‖ ^ 2
  let E : ℝ := ∑ k₁ ∈ P, ∑ k₂ ∈ P,
    if k₁ = k₂ then 0 else ‖A k₁ * starRingEnd ℂ (A k₂)‖ * (2 / |Ω k₁ - Ω k₂|)
  have hE_nn : 0 ≤ E := by
    refine Finset.sum_nonneg fun k₁ _ ↦ Finset.sum_nonneg fun k₂ _ ↦ ?_
    split_ifs <;> positivity
  have hL : ∀ L : ℝ, 0 < L → L * D - E ≤ L * M ^ 2 := by
    intro L hL
    have hI_le : ∫ t in T..(T + L), ‖G t‖ ^ 2 ≤ L * M ^ 2 := by
      have h1 : ∫ t in T..(T + L), ‖G t‖ ^ 2 ≤ ∫ _ in T..(T + L), M ^ 2 := by
        refine intervalIntegral.integral_mono_on (by linarith) ?_ ?_ fun t ht ↦ ?_
        · exact (hG_cont.norm.pow 2).intervalIntegrable _ _
        · exact continuous_const.intervalIntegrable _ _
        · exact pow_le_pow_left₀ (norm_nonneg _) (hle t ht.1) _
      simpa [intervalIntegral.integral_const, smul_eq_mul, add_sub_cancel_left] using h1
    have hI_eq : ((∫ t in T..(T + L), ‖G t‖ ^ 2 : ℝ) : ℂ) =
        ∑ k₁ ∈ P, ∑ k₂ ∈ P,
          (A k₁ * starRingEnd ℂ (A k₂)) *
            ∫ t in T..(T + L), exp ((I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ)) * (t : ℂ)) := by
      rw [← intervalIntegral.integral_ofReal]
      simp_rw [hnorm_sq]
      rw [intervalIntegral.integral_finsetSum]
      · refine Finset.sum_congr rfl fun k₁ _ ↦ ?_
        rw [intervalIntegral.integral_finsetSum]
        · refine Finset.sum_congr rfl fun k₂ _ ↦ ?_
          rw [intervalIntegral.integral_const_mul]
        · intro k₂ _
          exact Continuous.intervalIntegrable (by fun_prop) _ _
      · intro k₁ _
        exact Continuous.intervalIntegrable (by fun_prop) _ _
    let offDiag : ℂ := ∑ k₁ ∈ P, ∑ k₂ ∈ P,
      if k₁ = k₂ then 0 else
        (A k₁ * starRingEnd ℂ (A k₂)) *
          ∫ t in T..(T + L), exp ((I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ)) * (t : ℂ))
    have hsplit_int : ((∫ t in T..(T + L), ‖G t‖ ^ 2 : ℝ) : ℂ) =
        ((L * D : ℝ) : ℂ) + offDiag := by
      rw [hI_eq]
      have hdiag : ((L * D : ℝ) : ℂ) =
          ∑ k₁ ∈ P, ∑ k₂ ∈ P,
            if k₁ = k₂ then
              (A k₁ * starRingEnd ℂ (A k₂)) *
                ∫ t in T..(T + L), exp ((I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ)) * (t : ℂ))
            else 0 := by
        simp only [D, Complex.ofReal_mul, Complex.ofReal_sum, Complex.ofReal_pow, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k₁ hk₁ ↦ ?_
        rw [Finset.sum_ite_eq P k₁]
        simp only [hk₁, ↓reduceIte, sub_self, ofReal_zero, mul_zero, zero_mul, exp_zero,
          intervalIntegral.integral_const, add_sub_cancel_left, real_smul, mul_one,
          Complex.mul_conj, ← Complex.sq_norm, Complex.ofReal_pow]
        ring
      rw [hdiag]
      simp only [offDiag, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k₁ _ ↦ Finset.sum_congr rfl fun k₂ _ ↦ ?_
      split_ifs <;> simp
    have hoff_norm : ‖offDiag‖ ≤ E := by
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k₁ hk₁ ↦ ?_
      refine (norm_sum_le _ _).trans <| Finset.sum_le_sum fun k₂ hk₂ ↦ ?_
      split_ifs with heq
      · simp
      · have hωne : Ω k₁ - Ω k₂ ≠ 0 := sub_ne_zero.mpr fun h ↦ heq (hΩ hk₁ hk₂ h)
        have hcne : I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ) ≠ 0 :=
          mul_ne_zero Complex.I_ne_zero (Complex.ofReal_ne_zero.mpr hωne)
        rw [integral_exp_mul_complex hcne, norm_mul, norm_div]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg _)
        have hnum : ‖exp (I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ) * ((T + L : ℝ) : ℂ)) -
            exp (I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ) * (T : ℂ))‖ ≤ 2 := by
          have h1 : ‖exp (I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ) * ((T + L : ℝ) : ℂ))‖ = 1 := by
            have : I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ) * ((T + L : ℝ) : ℂ) =
                (((Ω k₁ - Ω k₂) * (T + L) : ℝ) : ℂ) * I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          have h2 : ‖exp (I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ) * (T : ℂ))‖ = 1 := by
            have : I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ) * (T : ℂ) =
                (((Ω k₁ - Ω k₂) * T : ℝ) : ℂ) * I := by push_cast; ring
            rw [this, Complex.norm_exp_ofReal_mul_I]
          calc ‖exp _ - exp _‖ ≤ ‖exp _‖ + ‖exp _‖ := norm_sub_le _ _
            _ = 2 := by rw [h1, h2]; norm_num
        have hden : ‖I * ((Ω k₁ - Ω k₂ : ℝ) : ℂ)‖ = |Ω k₁ - Ω k₂| := by
          rw [norm_mul, Complex.norm_I, one_mul, Complex.norm_real, Real.norm_eq_abs]
        rw [hden]
        exact div_le_div_of_nonneg_right hnum (abs_nonneg _)
    have hre := congrArg Complex.re hsplit_int
    simp only [Complex.ofReal_re, Complex.add_re] at hre
    have habs : -E ≤ offDiag.re :=
      neg_le_of_abs_le ((Complex.abs_re_le_norm offDiag).trans hoff_norm)
    linarith
  by_contra hgt
  push Not at hgt
  have hdiff : 0 < D - M ^ 2 := sub_pos.mpr hgt
  set L : ℝ := (E + 1) / (D - M ^ 2)
  have hL_pos : 0 < L := div_pos (by linarith) hdiff
  have h1 := hL L hL_pos
  have h2 : L * (D - M ^ 2) = E + 1 := div_mul_cancel₀ _ hdiff.ne'
  linarith

/-- Bohr's mean-value lower bound: for `ℚ`-linearly independent frequencies `ω : ι → ℝ`,
the exponential sum `1 + ∑ i, exp (I * (t * ω i - θ i))` attains norm arbitrarily close to
`Fintype.card ι + 1` for arbitrarily large `t > T`. -/
private lemma exists_norm_one_add_sum_exp_gt {ι : Type*} [Fintype ι] {ω : ι → ℝ}
    (hω : LinearIndependent ℚ ω) (θ : ι → ℝ) (T : ℝ) {δ : ℝ} (hδ : 0 < δ) :
    ∃ t : ℝ, T < t ∧
      (Fintype.card ι : ℝ) + 1 - δ < ‖(1 : ℂ) + ∑ i : ι, exp (I * (t * ω i - θ i))‖ := by
  classical
  let F : ℝ → ℂ := fun t ↦ 1 + ∑ i : ι, exp (I * (t * ω i - θ i))
  by_contra hno
  push Not at hno
  set M : ℝ := max 0 ((Fintype.card ι : ℝ) + 1 - δ)
  have hM_nn : 0 ≤ M := le_max_left _ _
  have hM_lt : M < (Fintype.card ι : ℝ) + 1 := by
    have hpos : (0 : ℝ) < (Fintype.card ι : ℝ) + 1 := by positivity
    exact max_lt hpos (by linarith)
  have hF_le : ∀ t : ℝ, T < t → ‖F t‖ ≤ M := fun t ht ↦
    (hno t ht).trans (le_max_right _ _)
  have hF_cont : Continuous F := by fun_prop
  have hF_le_ge : ∀ t : ℝ, T ≤ t → ‖F t‖ ≤ M := by
    intro t ht
    rcases eq_or_lt_of_le ht with rfl | hlt
    · have hlim : Tendsto (fun n : ℕ ↦ ‖F (T + 1 / ((n : ℝ) + 1))‖) atTop (𝓝 ‖F T‖) := by
        refine (hF_cont.norm.tendsto T).comp ?_
        simpa using tendsto_const_nhds.add (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ))
      refine le_of_tendsto hlim <| Eventually.of_forall fun n ↦ hF_le _ ?_
      have hpos : (0 : ℝ) < 1 / ((n : ℝ) + 1) := by positivity
      linarith
    · exact hF_le t hlt
  let c : Option ι → ℂ := fun j ↦
    match j with
    | none => 1
    | some i => exp (-(I * (θ i : ℂ)))
  let ω' : Option ι → ℝ := fun j ↦
    match j with
    | none => 0
    | some i => ω i
  have hc_norm : ∀ j : Option ι, ‖c j‖ = 1 := by
    intro j
    cases j with
    | none => simp [c]
    | some i =>
      have harg : -(I * (θ i : ℂ)) = ((-θ i : ℝ) : ℂ) * I := by push_cast; ring
      change ‖exp (-(I * (θ i : ℂ)))‖ = 1
      rw [harg, Complex.norm_exp_ofReal_mul_I]
  have hF_eq : ∀ t : ℝ, F t = ∑ j : Option ι, c j * exp (I * ((t * ω' j : ℝ) : ℂ)) := by
    intro t
    rw [Fintype.sum_option]
    simp only [F, c, ω', mul_zero, ofReal_zero, exp_zero, mul_one]
    congr 1
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Complex.exp_add]
    congr 1
    push_cast
    ring
  have hmain_bound : ∀ p : ℕ,
      (((Fintype.card ι : ℝ) + 1) ^ p) ^ 2 ≤
        ((p + 1 : ℝ) ^ (Fintype.card ι + 1)) * M ^ (2 * p) := by
    intro p
    let s : Finset (Option ι) := Finset.univ
    let P : Finset (Option ι → ℕ) := s.piAntidiag p
    let A : (Option ι → ℕ) → ℂ := fun k ↦
      (Nat.multinomial s k : ℂ) * ∏ j : Option ι, c j ^ k j
    let Ω : (Option ι → ℕ) → ℝ := fun k ↦ ∑ j : Option ι, (k j : ℝ) * ω' j
    have hA_norm : ∀ k : Option ι → ℕ, ‖A k‖ = (Nat.multinomial s k : ℝ) := by
      intro k
      simp only [A, norm_mul, Complex.norm_natCast, norm_prod, norm_pow, hc_norm, one_pow,
        Finset.prod_const_one, mul_one]
    have hΩ_inj : Set.InjOn Ω (P : Set (Option ι → ℕ)) := by
      intro k₁ hk₁ k₂ hk₂ hΩeq
      have hsum1 : ∑ j : Option ι, k₁ j = p := (Finset.mem_piAntidiag.mp hk₁).1
      have hsum2 : ∑ j : Option ι, k₂ j = p := (Finset.mem_piAntidiag.mp hk₂).1
      have hlin : ∑ i : ι, (((k₁ (some i) : ℚ) - (k₂ (some i) : ℚ)) • ω i) = 0 := by
        have h1 : Ω k₁ = ∑ i : ι, (k₁ (some i) : ℝ) * ω i := by
          simp [Ω, ω', Fintype.sum_option]
        have h2 : Ω k₂ = ∑ i : ι, (k₂ (some i) : ℝ) * ω i := by
          simp [Ω, ω', Fintype.sum_option]
        have hdiff : ∑ i : ι, ((k₁ (some i) : ℝ) - (k₂ (some i) : ℝ)) * ω i = 0 := by
          simp_rw [sub_mul, Finset.sum_sub_distrib, ← h1, ← h2, hΩeq, sub_self]
        simpa [Rat.smul_def] using hdiff
      have hsome : ∀ i : ι, k₁ (some i) = k₂ (some i) := by
        intro i
        have h0 := (linearIndependent_iff'.mp hω) Finset.univ
          (fun i ↦ (k₁ (some i) : ℚ) - (k₂ (some i) : ℚ)) hlin i (Finset.mem_univ i)
        exact_mod_cast sub_eq_zero.mp h0
      ext j
      cases j with
      | some i => exact hsome i
      | none =>
        rw [Fintype.sum_option] at hsum1 hsum2
        have hsum_eq : ∑ i : ι, k₁ (some i) = ∑ i : ι, k₂ (some i) :=
          Finset.sum_congr rfl fun i _ ↦ hsome i
        omega
    have hFp : ∀ t : ℝ, F t ^ p = ∑ k ∈ P, A k * exp (I * ((t * Ω k : ℝ) : ℂ)) := by
      intro t
      rw [hF_eq t, Finset.sum_pow_eq_sum_piAntidiag]
      refine Finset.sum_congr rfl fun k _ ↦ ?_
      simp only [A, Ω]
      simp_rw [mul_pow]
      rw [Finset.prod_mul_distrib, mul_assoc]
      congr 1
      congr 1
      rw [Finset.prod_congr rfl fun j _ ↦ (Complex.exp_natCast_mul _ _).symm, ← Complex.exp_sum]
      refine congrArg Complex.exp ?_
      push_cast
      rw [Finset.mul_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    let D : ℝ := ∑ k ∈ P, (Nat.multinomial s k : ℝ) ^ 2
    have hDM : D ≤ M ^ (2 * p) := by
      have hparseval := sum_norm_sq_le_sq_of_norm_sum_exp_le P A Ω hΩ_inj (T := T) (M := M ^ p)
        fun t ht ↦ by
          rw [← hFp t, norm_pow]
          exact pow_le_pow_left₀ (norm_nonneg _) (hF_le_ge t ht) p
      simpa only [D, hA_norm, ← pow_mul, mul_comm p 2] using hparseval
    have hsum_mult : ∑ k ∈ P, (Nat.multinomial s k : ℝ) = ((Fintype.card ι : ℝ) + 1) ^ p := by
      have h := Finset.sum_pow_eq_sum_piAntidiag s (fun _ ↦ (1 : ℝ)) p
      simp only [s, Finset.sum_const, Finset.card_univ, Fintype.card_option, nsmul_eq_mul,
        mul_one, one_pow, Finset.prod_const_one, Nat.cast_add, Nat.cast_one] at h
      exact h.symm
    have hcard_P : (P.card : ℝ) ≤ (p + 1 : ℝ) ^ (Fintype.card ι + 1) := by
      have hsub : P ⊆ Fintype.piFinset (fun _ : Option ι ↦ Finset.range (p + 1)) := by
        intro k hk
        rw [Fintype.mem_piFinset]
        intro j
        rw [Finset.mem_range]
        have hsum_k : ∑ r : Option ι, k r = p := (Finset.mem_piAntidiag.mp hk).1
        have hle : k j ≤ ∑ r : Option ι, k r :=
          Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ j)
        omega
      have hcard_nat : P.card ≤ (p + 1) ^ (Fintype.card ι + 1) := by
        calc P.card ≤ (Fintype.piFinset (fun _ : Option ι ↦ Finset.range (p + 1))).card :=
              Finset.card_le_card hsub
          _ = (p + 1) ^ Fintype.card (Option ι) := by
              simp [Fintype.card_piFinset]
          _ = (p + 1) ^ (Fintype.card ι + 1) := by rw [Fintype.card_option]
      exact_mod_cast hcard_nat
    have hcs : (((Fintype.card ι : ℝ) + 1) ^ p) ^ 2 ≤ (P.card : ℝ) * D := by
      rw [← hsum_mult]
      exact sq_sum_le_card_mul_sum_sq
    have hD_nn : 0 ≤ D := Finset.sum_nonneg fun k _ ↦ sq_nonneg _
    calc (((Fintype.card ι : ℝ) + 1) ^ p) ^ 2
        ≤ (P.card : ℝ) * D := hcs
      _ ≤ (p + 1 : ℝ) ^ (Fintype.card ι + 1) * D :=
          mul_le_mul_of_nonneg_right hcard_P hD_nn
      _ ≤ (p + 1 : ℝ) ^ (Fintype.card ι + 1) * M ^ (2 * p) :=
          mul_le_mul_of_nonneg_left hDM (by positivity)
  set K : ℝ := (Fintype.card ι : ℝ) + 1
  have hK_pos : 0 < K := by positivity
  set r : ℝ := (M / K) ^ 2
  have hr_nn : 0 ≤ r := sq_nonneg _
  have hr_lt : r < 1 := by
    have h1 : M / K < 1 := (div_lt_one hK_pos).mpr hM_lt
    have h0 : 0 ≤ M / K := div_nonneg hM_nn hK_pos.le
    nlinarith
  have hone_le : ∀ p : ℕ, 1 ≤ (p + 1 : ℝ) ^ (Fintype.card ι + 1) * r ^ p := by
    intro p
    have hb := hmain_bound p
    have hK2p : 0 < K ^ (2 * p) := pow_pos hK_pos _
    have h1 : K ^ (2 * p) ≤ (p + 1 : ℝ) ^ (Fintype.card ι + 1) * M ^ (2 * p) := by
      simpa [K, ← pow_mul, mul_comm p 2] using hb
    have h2 : 1 ≤ ((p + 1 : ℝ) ^ (Fintype.card ι + 1) * M ^ (2 * p)) / K ^ (2 * p) :=
      (one_le_div hK2p).mpr h1
    have hrp : M ^ (2 * p) / K ^ (2 * p) = r ^ p := by
      rw [← div_pow, pow_mul]
    rw [mul_div_assoc, hrp] at h2
    exact h2
  have htend : Tendsto (fun p : ℕ ↦ (p + 1 : ℝ) ^ (Fintype.card ι + 1) * r ^ p) atTop (𝓝 0) := by
    have h0 := tendsto_pow_const_mul_const_pow_of_lt_one (Fintype.card ι + 1) hr_nn hr_lt
    have hshift : Tendsto (fun p : ℕ ↦ ((p + 1 : ℕ) : ℝ) ^ (Fintype.card ι + 1) * r ^ (p + 1))
        atTop (𝓝 0) := h0.comp (tendsto_add_atTop_nat 1)
    by_cases hr0 : r = 0
    · refine tendsto_const_nhds.congr' ?_
      filter_upwards [eventually_ge_atTop 1] with p hp
      have hp0 : p ≠ 0 := by omega
      simp [hr0, zero_pow hp0]
    · have hdiv := hshift.div_const r
      rw [zero_div] at hdiv
      refine hdiv.congr fun p ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, pow_succ r p]
      field_simp [hr0]
  have hlt1 : ∀ᶠ p : ℕ in atTop, (p + 1 : ℝ) ^ (Fintype.card ι + 1) * r ^ p < 1 :=
    htend.eventually (gt_mem_nhds zero_lt_one)
  obtain ⟨p, hp⟩ := hlt1.exists
  linarith [hone_le p]

end KroneckerAux

/-- **Kronecker's approximation theorem** (exponential form, via Bohr's 1914 proof):
if `ω : ι → ℝ` is `ℚ`-linearly independent on a finite index type `ι`, then for any target
phases `θ : ι → ℝ`, lower bound `T : ℝ`, and tolerance `0 < ε`, there exists `t > T` such that
`‖exp (I * (t * ω i)) - exp (I * θ i)‖ < ε` for all `i : ι`. -/
theorem exists_norm_exp_mul_I_sub_lt {ι : Type*} [Finite ι] {ω : ι → ℝ}
    (hω : LinearIndependent ℚ ω) (θ : ι → ℝ) (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, T < t ∧
      ∀ i : ι, ‖exp (I * (t * ω i)) - exp (I * θ i)‖ < ε := by
  have : Fintype ι := Fintype.ofFinite ι
  set δ : ℝ := min (1 / 2) (ε ^ 2 / 8)
  have hδ0 : 0 < δ := lt_min (by norm_num) (by positivity)
  have hδ1 : δ ≤ 1 / 2 := min_le_left _ _
  have hδ2 : 2 * δ ≤ ε ^ 2 / 4 := by
    have := min_le_right (1 / 2) (ε ^ 2 / 8)
    linarith
  obtain ⟨t, ht, hsum⟩ := exists_norm_one_add_sum_exp_gt hω θ T hδ0
  refine ⟨t, ht, fun i ↦ ?_⟩
  let z : ι → ℂ := fun j ↦ exp (I * (t * ω j - θ j))
  have hz : ∀ j : ι, ‖z j‖ = 1 := by
    intro j
    have : I * ((t : ℂ) * (ω j : ℂ) - (θ j : ℂ)) = ((t * ω j - θ j : ℝ) : ℂ) * I := by
      push_cast; ring
    simp only [z, this, Complex.norm_exp_ofReal_mul_I]
  have hzi : ‖z i - 1‖ < 2 * Real.sqrt (2 * δ) :=
    norm_sub_one_lt_of_sum_norm_gt hz hδ0 hδ1 hsum i
  have hsqrt : 2 * Real.sqrt (2 * δ) ≤ ε := by
    have hle : Real.sqrt (2 * δ) ≤ Real.sqrt (ε ^ 2 / 4) := Real.sqrt_le_sqrt hδ2
    have hsq : Real.sqrt (ε ^ 2 / 4) = ε / 2 := by
      rw [show ε ^ 2 / 4 = (ε / 2) ^ 2 by ring, Real.sqrt_sq (by linarith)]
    linarith
  have heq : ‖exp (I * (t * ω i)) - exp (I * θ i)‖ = ‖z i - 1‖ := by
    have hfac : exp (I * (t * ω i)) - exp (I * θ i) = exp (I * θ i) * (z i - 1) := by
      rw [mul_sub, mul_one, ← Complex.exp_add]
      congr 2
      ring
    have hθnorm : ‖exp (I * (θ i : ℂ))‖ = 1 := by
      rw [mul_comm, Complex.norm_exp_ofReal_mul_I]
    rw [hfac, norm_mul, hθnorm, one_mul]
  rw [heq]
  exact hzi.trans_le hsqrt

/-- **Kronecker's approximation theorem for prime powers**: given a finite set `S` of prime
numbers and unit-modulus targets `u p` for `p ∈ S`, for any `T : ℝ` and `0 < ε` there exists
`t > T` such that `‖(p : ℂ) ^ (-(t : ℂ) * I) - u p‖ < ε` for all `p ∈ S`. -/
theorem exists_norm_natCast_cpow_neg_mul_I_sub_lt {S : Finset ℕ}
    (hS : ∀ p ∈ S, p.Prime) {u : ℕ → ℂ} (hu : ∀ p ∈ S, ‖u p‖ = 1)
    (T : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∃ t : ℝ, T < t ∧
      ∀ p ∈ S, ‖(p : ℂ) ^ (-(t : ℂ) * I) - u p‖ < ε := by
  let ι := {p : ℕ // p ∈ S}
  let f : ι → Nat.Primes := fun p ↦ ⟨p.val, hS p.val p.property⟩
  have hf_inj : Function.Injective f := fun a b h ↦
    Subtype.ext (show a.val = b.val from congrArg (fun x : Nat.Primes ↦ (x : ℕ)) h)
  let ω : ι → ℝ := fun p ↦ -Real.log (p.val : ℝ)
  have hω : LinearIndependent ℚ ω := by
    have h1 : LinearIndependent ℚ (fun p : ι ↦ Real.log (p.val : ℝ)) :=
      Real.linearIndependent_log_primes.comp f hf_inj
    have hneg : ω = (fun p : ι ↦ (Units.mk0 (-1 : ℚ) (by norm_num)) • Real.log (p.val : ℝ)) := by
      ext p
      simp [ω]
    rw [hneg]
    exact h1.units_smul (fun _ ↦ Units.mk0 (-1 : ℚ) (by norm_num))
  let θ : ι → ℝ := fun p ↦ Complex.arg (u p.val)
  obtain ⟨t, ht, happrox⟩ := exists_norm_exp_mul_I_sub_lt hω θ T hε
  refine ⟨t, ht, fun p hp ↦ ?_⟩
  have hp_pos : (0 : ℝ) < (p : ℝ) := Nat.cast_pos.mpr (hS p hp).pos
  have hcpow : (p : ℂ) ^ (-(t : ℂ) * I) = exp (I * (t * ω ⟨p, hp⟩)) := by
    rw [Complex.cpow_def_of_ne_zero (Nat.cast_ne_zero.mpr (hS p hp).ne_zero),
      ← Complex.ofReal_natCast, ← Complex.ofReal_log hp_pos.le]
    congr 1
    simp only [ω, Complex.ofReal_neg]
    ring
  have hu_eq : u p = exp (I * θ ⟨p, hp⟩) := by
    have h := Complex.norm_mul_exp_arg_mul_I (u p)
    rw [hu p hp, Complex.ofReal_one, one_mul, mul_comm] at h
    exact h.symm
  rw [hcpow, hu_eq]
  exact happrox ⟨p, hp⟩

end Complex
