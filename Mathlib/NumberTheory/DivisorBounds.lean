/-
Copyright (c) 2026 Nour Eddine Nouar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nour Eddine Nouar
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.ArithmeticFunction.Misc

import Mathlib.Analysis.SpecialFunctions.Pow.NNReal

/-!
# Asymptotic bounds for divisor-counting and divisor-sum functions

For every real `δ > 0`, the number of divisors of a natural number `n` is `O(n ^ δ)`.
The proof separates the finitely many primes `p` with `p ^ δ < 2` from the remaining primes.
For the latter, each prime power contributes a factor `e + 1 ≤ 2 ^ e ≤ (p ^ δ) ^ e`.

As an immediate consequence, the sum-of-powers divisor function `σ k` satisfies
`σ k n = O(n ^ (k + δ))` for every `k : ℕ` and `δ > 0`.

## Main statements

* `Nat.exists_card_divisors_le_mul_rpow`: the bound with a constant depending only on `δ`.
* `Nat.card_divisors_isBigO_rpow`: the corresponding asymptotic statement.
* `ArithmeticFunction.sigma_zero_isBigO_rpow`: the same statement for `σ 0`.
* `ArithmeticFunction.sigma_isBigO_rpow`: the bound `σ k n = O(n ^ (k + δ))` for every `k : ℕ`.

## Tags

divisor function, number of divisors, arithmetic functions
-/

public section

open Filter Asymptotics

namespace Nat

/-- A uniform bound for the factors `e + 1` when the base is strictly larger than `1`.

The constant depends on `r`, but not on the natural number `e`. -/
private lemma exists_const_succ_le_pow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ e : ℕ, (e : ℝ) + 1 ≤ C * ((2 : ℝ) ^ δ) ^ e := by
  set r : ℝ := (2 : ℝ) ^ δ
  have hr : 1 < r := Real.one_lt_rpow (by norm_num) hδ
  have hr1 : 0 < r - 1 := sub_pos.mpr hr
  let C : ℝ := max 1 (1 / (r - 1))
  have hC1 : 1 ≤ C := le_max_left _ _
  have hCmul : 1 ≤ C * (r - 1) := by
    apply (div_le_iff₀ hr1).mp
    dsimp [C]
    exact le_max_right _ _
  refine ⟨C, hC1, fun e ↦ ?_⟩
  have hbern : 1 + (e : ℝ) * (r - 1) ≤ r ^ e := by
    simpa using one_add_mul_le_pow (a := r - 1) (by linarith) e
  calc
    (e : ℝ) + 1 = 1 + (e : ℝ) * 1 := by ring
    _ ≤ C + (e : ℝ) * (C * (r - 1)) := by
      gcongr
    _ = C * (1 + (e : ℝ) * (r - 1)) := by ring
    _ ≤ C * r ^ e := mul_le_mul_of_nonneg_left hbern (by linarith)

/-- For nonzero `n`, express `n ^ δ` as a product over the prime factorization of `n`.

This isolates the real-power manipulation from the divisor-counting argument. -/
private lemma rpow_eq_prod_factorization {n : ℕ} (hn : n ≠ 0) (δ : ℝ) :
    (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ n.factorization p := by
  have hn_eq : (∏ p ∈ n.primeFactors, p ^ n.factorization p) = n :=
    prod_factorization_pow_eq_self hn
  calc
    (n : ℝ) ^ δ = ((∏ p ∈ n.primeFactors, p ^ n.factorization p : ℕ) : ℝ) ^ δ := by
      rw [hn_eq]
    _ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ n.factorization p) ^ δ := by
      rw [cast_prod, Real.finsetProd_rpow _ _ (fun p _ ↦ by positivity)]
      simp
    _ = ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ n.factorization p := by
      refine Finset.prod_congr rfl fun p _ ↦ ?_
      rw [← Real.rpow_natCast, ← Real.rpow_mul (cast_nonneg p), mul_comm,
        Real.rpow_mul (cast_nonneg p), Real.rpow_natCast]

/-- Bound the contribution of one prime to the divisor-counting product.

Primes below `N` are handled using the uniform constant `C`; for primes at least `N`,
we have `p ^ δ ≥ 2`, so the elementary bound `e + 1 ≤ 2 ^ e` suffices. -/
private lemma factorization_succ_le_mul_rpow {δ : ℝ} (hδ : 0 < δ)
    {C : ℝ} (hC : 1 ≤ C)
    (hCbound : ∀ e : ℕ, (e : ℝ) + 1 ≤ C * ((2 : ℝ) ^ δ) ^ e)
    {N n p : ℕ} (hN : (2 : ℝ) ^ (1 / δ) < N) (hp : p ∈ n.primeFactors) :
    (n.factorization p : ℝ) + 1 ≤
      (if p < N then C else 1) * ((p : ℝ) ^ δ) ^ n.factorization p := by
  have hp2 : (2 : ℝ) ≤ p := by
    exact_mod_cast (prime_of_mem_primeFactors hp).two_le
  set e : ℕ := n.factorization p
  by_cases hpN : p < N
  · have hbase : ((2 : ℝ) ^ δ) ≤ ((p : ℝ) ^ δ) :=
      Real.rpow_le_rpow (by norm_num) hp2 hδ.le
    have hpow : ((2 : ℝ) ^ δ) ^ e ≤ ((p : ℝ) ^ δ) ^ e :=
      pow_le_pow_left₀ (by positivity) hbase e
    simpa [hpN] using
      (hCbound e).trans (mul_le_mul_of_nonneg_left hpow (by linarith))
  · have hple : (2 : ℝ) ^ (1 / δ) ≤ p :=
      hN.le.trans (by exact_mod_cast le_of_not_gt hpN)
    have hpδ : (2 : ℝ) ≤ (p : ℝ) ^ δ := by
      calc
        (2 : ℝ) = ((2 : ℝ) ^ (1 / δ)) ^ δ := by
          rw [← Real.rpow_mul (by norm_num), one_div, inv_mul_cancel₀ hδ.ne',
            Real.rpow_one]
        _ ≤ (p : ℝ) ^ δ := Real.rpow_le_rpow (by positivity) hple hδ.le
    have hpow : (2 : ℝ) ^ e ≤ ((p : ℝ) ^ δ) ^ e :=
      pow_le_pow_left₀ (by norm_num) hpδ e
    have he : (e : ℝ) + 1 ≤ (2 : ℝ) ^ e := by
      exact_mod_cast Nat.lt_two_pow_self (n := e)
    simpa [hpN] using he.trans hpow

/-- For every `δ > 0`, there is a constant `C ≥ 1` such that the number of divisors of `n`
is at most `C * n ^ δ` for every natural number `n`.

The statement includes `n = 0`, using Mathlib's convention that `Nat.divisors 0 = ∅`. -/
theorem exists_card_divisors_le_mul_rpow {δ : ℝ} (hδ : 0 < δ) :
    ∃ C : ℝ, 1 ≤ C ∧ ∀ n : ℕ, (n.divisors.card : ℝ) ≤ C * (n : ℝ) ^ δ := by
  obtain ⟨C, hC, hCbound⟩ := exists_const_succ_le_pow hδ
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 : ℝ) ^ (1 / δ))
  refine ⟨C ^ N, one_le_pow₀ hC, fun n ↦ ?_⟩
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [divisors_zero, Finset.card_empty, cast_zero]
    positivity
  have hcard : (n.divisors.card : ℝ) =
      ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := by
    simp [card_divisors hn]
  have hnpow : (n : ℝ) ^ δ =
      ∏ p ∈ n.primeFactors, ((p : ℝ) ^ δ) ^ n.factorization p :=
    rpow_eq_prod_factorization hn δ
  have hfactor : ∀ p ∈ n.primeFactors,
      (n.factorization p : ℝ) + 1 ≤
        (if p < N then C else 1) * ((p : ℝ) ^ δ) ^ n.factorization p := by
    intro p hp
    exact factorization_succ_le_mul_rpow hδ hC hCbound hN hp
  calc
    (n.divisors.card : ℝ) =
        ∏ p ∈ n.primeFactors, ((n.factorization p : ℝ) + 1) := hcard
    _ ≤ ∏ p ∈ n.primeFactors,
        (if p < N then C else 1) * ((p : ℝ) ^ δ) ^ n.factorization p :=
      Finset.prod_le_prod₀ (fun p _ ↦ by positivity) hfactor
    _ = C ^ (n.primeFactors.filter (· < N)).card * (n : ℝ) ^ δ := by
      rw [Finset.prod_mul_distrib, ← hnpow, ← Finset.prod_const, Finset.prod_filter]
    _ ≤ C ^ N * (n : ℝ) ^ δ := by
      refine mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hC ?_) (by positivity)
      simpa using Finset.card_le_card (s := n.primeFactors.filter (· < N)) (t := Finset.range N)
        (fun p hp ↦ Finset.mem_range.mpr (Finset.mem_filter.mp hp).2)

/-- The number of divisors of `n` is `O(n ^ δ)` as `n → ∞`, for every `δ > 0`. -/
theorem card_divisors_isBigO_rpow {δ : ℝ} (hδ : 0 < δ) :
    (fun n : ℕ ↦ (n.divisors.card : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ δ := by
  obtain ⟨C, -, hC⟩ := exists_card_divisors_le_mul_rpow hδ
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (cast_nonneg n) δ)]
  exact hC n

end Nat

namespace ArithmeticFunction

/-- Each divisor of `n` is at most `n`, so `σ k n ≤ n.divisors.card * n ^ k`. -/
private lemma sigma_le_card_divisors_mul_pow (k n : ℕ) :
    sigma k n ≤ n.divisors.card * n ^ k := by
  rw [sigma_apply]
  calc
    ∑ d ∈ n.divisors, d ^ k ≤ ∑ _d ∈ n.divisors, n ^ k := by
      refine Finset.sum_le_sum fun d hd ↦ ?_
      obtain ⟨hdvd, hn⟩ := Nat.mem_divisors.mp hd
      exact Nat.pow_le_pow_left (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hdvd) k
    _ = n.divisors.card * n ^ k := by
      simp [Finset.sum_const]

/-- The divisor function `σ 0 n` is `O(n ^ δ)` as `n → ∞`, for every `δ > 0`. -/
theorem sigma_zero_isBigO_rpow {δ : ℝ} (hδ : 0 < δ) :
    (fun n : ℕ ↦ (sigma 0 n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ δ := by
  simpa only [sigma_zero_apply] using Nat.card_divisors_isBigO_rpow hδ

/-- For every `k : ℕ` and `δ > 0`, the divisor function `σ k n` is `O(n ^ (k + δ))`
as `n → ∞`. -/
theorem sigma_isBigO_rpow (k : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    (fun n : ℕ ↦ (sigma k n : ℝ)) =O[atTop] fun n : ℕ ↦ (n : ℝ) ^ ((k : ℝ) + δ) := by
  obtain ⟨C, hC, hbound⟩ := Nat.exists_card_divisors_le_mul_rpow hδ
  refine IsBigO.of_bound C (Eventually.of_forall fun n ↦ ?_)
  rw [Real.norm_of_nonneg (Nat.cast_nonneg _),
    Real.norm_of_nonneg (Real.rpow_nonneg (Nat.cast_nonneg n) _)]
  rcases eq_or_ne n 0 with rfl | hn
  · simp only [map_zero, Nat.cast_zero]
    positivity
  have hle : (sigma k n : ℝ) ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ k := by
    exact_mod_cast sigma_le_card_divisors_mul_pow k n
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)
  calc
    (sigma k n : ℝ) ≤ (n.divisors.card : ℝ) * (n : ℝ) ^ k := hle
    _ ≤ (C * (n : ℝ) ^ δ) * (n : ℝ) ^ k := by
      gcongr
      exact hbound n
    _ = C * ((n : ℝ) ^ (k : ℝ) * (n : ℝ) ^ δ) := by
      rw [Real.rpow_natCast]
      ring
    _ = C * (n : ℝ) ^ ((k : ℝ) + δ) := by
      rw [← Real.rpow_add hn_pos]

end ArithmeticFunction
