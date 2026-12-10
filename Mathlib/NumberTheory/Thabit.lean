/-
Copyright (c) 2026 Yoonchan Koh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonchan Koh
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Euler's rule and Thabit ibn Qurra's theorem on amicable numbers

Two numbers `a` and `b` are amicable when `σ₁ a = σ₁ b = a + b`.

* `Nat.euler_amicable`: **Euler's rule**. Let `0 < m < n` and `g = 2 ^ (n - m) + 1`.
  If `p = g * 2 ^ m - 1`, `q = g * 2 ^ n - 1` and `r = g ^ 2 * 2 ^ (m + n) - 1` are prime,
  then `2 ^ n * p * q` and `2 ^ n * r` are amicable.
* `Nat.thabit_ibn_qurra`: **Thabit ibn Qurra's theorem**, the case `m = n - 1` of Euler's rule.
  If `n ≥ 2` and `3 * 2 ^ (n - 1) - 1`, `3 * 2 ^ n - 1`, `9 * 2 ^ (2 * n - 1) - 1` are prime,
  then `2 ^ n * p * q` and `2 ^ n * r` are amicable. For `n = 2` this gives `220` and `284`.
-/

public section

open ArithmeticFunction
open scoped ArithmeticFunction.sigma

namespace Nat

/-- The geometric sum `1 + 2 + ⋯ + 2 ^ i` equals `2 ^ (i + 1) - 1`. -/
lemma sum_range_two_pow_add_one (i : ℕ) :
    ∑ k ∈ Finset.range (i + 1), 2 ^ k + 1 = 2 ^ (i + 1) := by
  induction i with
  | zero => simp
  | succ i ih => rw [Finset.sum_range_succ, add_right_comm, ih]; ring

/-- The sum of divisors of `2 ^ i` is `2 ^ (i + 1) - 1`. -/
lemma sigma_one_two_pow_add_one (i : ℕ) : σ 1 (2 ^ i) + 1 = 2 ^ (i + 1) := by
  rw [sigma_one_apply_prime_pow Nat.prime_two, sum_range_two_pow_add_one]

/-- The sum of divisors of a prime `p` is `p + 1`. -/
lemma sigma_one_prime {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  have := sigma_one_apply_prime_pow (i := 1) hp
  rw [pow_one] at this
  rw [this, Finset.sum_range_succ, Finset.sum_range_one]
  ring

/-- **Euler's rule** for amicable numbers: if `0 < m < n`, `g = 2 ^ (n - m) + 1`, and
`p = g * 2 ^ m - 1`, `q = g * 2 ^ n - 1`, `r = g ^ 2 * 2 ^ (m + n) - 1` are prime,
then `2 ^ n * p * q` and `2 ^ n * r` are amicable. -/
theorem euler_amicable {m n p q r : ℕ} (hm : 0 < m) (hmn : m < n)
    (hp : p = (2 ^ (n - m) + 1) * 2 ^ m - 1) (hq : q = (2 ^ (n - m) + 1) * 2 ^ n - 1)
    (hr : r = (2 ^ (n - m) + 1) ^ 2 * 2 ^ (m + n) - 1)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) :
    σ 1 (2 ^ n * p * q) = 2 ^ n * p * q + 2 ^ n * r ∧
    σ 1 (2 ^ n * r) = 2 ^ n * p * q + 2 ^ n * r := by
  obtain ⟨k, rfl⟩ : ∃ k, n = m + k := ⟨n - m, by omega⟩
  have hk : 0 < k := by omega
  rw [show m + k - m = k by omega] at hp hq hr
  set a := 2 ^ m with ha
  set b := 2 ^ k with hb
  have a2 : 2 ≤ a := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ m := Nat.pow_le_pow_right (by norm_num) hm
  have b2 : 2 ≤ b := by
    calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by norm_num) hk
  have e1 : 2 ^ (m + k) = a * b := pow_add 2 m k
  have e2 : 2 ^ (m + (m + k)) = a * a * b := by rw [pow_add, e1]; ring
  rw [e1] at hq; rw [e2] at hr
  have hp1 : p + 1 = (b + 1) * a := by
    have : 1 ≤ (b + 1) * a := by nlinarith
    omega
  have hq1 : q + 1 = (b + 1) * (a * b) := by
    have : 1 ≤ (b + 1) * (a * b) := by nlinarith
    omega
  have hr1 : r + 1 = (b + 1) ^ 2 * (a * a * b) := by
    have : 1 ≤ (b + 1) ^ 2 * (a * a * b) := by
      have : 1 ≤ a * a * b := by nlinarith
      nlinarith
    omega
  have hs := sigma_one_two_pow_add_one (m + k)
  rw [pow_succ] at hs
  -- the primes are odd and distinct
  have p2 : p ≠ 2 := by intro h; subst h; nlinarith
  have q2 : q ≠ 2 := by intro h; subst h; nlinarith
  have r2 : r ≠ 2 := by intro h; subst h; nlinarith
  have pq : p ≠ q := by intro h; subst h; nlinarith
  have c2p : Nat.Coprime (2 ^ (m + k)) p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two pp).mpr (Ne.symm p2))
  have c2q : Nat.Coprime (2 ^ (m + k)) q :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2))
  have c2r : Nat.Coprime (2 ^ (m + k)) r :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two rp).mpr (Ne.symm r2))
  have cpq : Nat.Coprime p q := (Nat.coprime_primes pp qp).mpr pq
  have c2pq : Nat.Coprime (2 ^ (m + k) * p) q := Nat.Coprime.mul_left c2q cpq
  have mult := isMultiplicative_sigma (k := 1)
  rw [mult.map_mul_of_coprime c2pq, mult.map_mul_of_coprime c2p,
    mult.map_mul_of_coprime c2r, sigma_one_prime pp, sigma_one_prime qp, sigma_one_prime rp]
  -- now pure arithmetic
  set S := σ 1 (2 ^ (m + k))
  rw [e1]
  have hS : (S : ℤ) = a * b * 2 - 1 := by
    have : ((S + 1 : ℕ) : ℤ) = ((a * b * 2 : ℕ) : ℤ) := by rw [hs, e1]
    push_cast at this; linarith
  have hP : (p : ℤ) = (b + 1) * a - 1 := by
    have : ((p + 1 : ℕ) : ℤ) = (((b + 1) * a : ℕ) : ℤ) := by rw [hp1]
    push_cast at this; linarith
  have hQ : (q : ℤ) = (b + 1) * (a * b) - 1 := by
    have : ((q + 1 : ℕ) : ℤ) = (((b + 1) * (a * b) : ℕ) : ℤ) := by rw [hq1]
    push_cast at this; linarith
  have hR : (r : ℤ) = (b + 1) ^ 2 * (a * a * b) - 1 := by
    have : ((r + 1 : ℕ) : ℤ) = (((b + 1) ^ 2 * (a * a * b) : ℕ) : ℤ) := by rw [hr1]
    push_cast at this; linarith
  constructor <;> zify <;> rw [hS, hP, hQ, hR] <;> ring

/-- **Thabit ibn Qurra's theorem**: if `p = 3 * 2 ^ (n - 1) - 1`, `q = 3 * 2 ^ n - 1` and
`r = 9 * 2 ^ (2 * n - 1) - 1` are prime, then `2 ^ n * p * q` and `2 ^ n * r` are amicable.
This is the case `m = n - 1` of `Nat.euler_amicable`. -/
theorem thabit_ibn_qurra {n p q r : ℕ} (hn : 2 ≤ n)
    (hp : p = 3 * 2 ^ (n - 1) - 1) (hq : q = 3 * 2 ^ n - 1) (hr : r = 9 * 2 ^ (2 * n - 1) - 1)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) :
    σ 1 (2 ^ n * p * q) = 2 ^ n * p * q + 2 ^ n * r ∧
    σ 1 (2 ^ n * r) = 2 ^ n * p * q + 2 ^ n * r := by
  have h1 : n - (n - 1) = 1 := by omega
  refine euler_amicable (m := n - 1) (by omega) (by omega) ?_ ?_ ?_ pp qp rp
  · rw [h1, hp]; norm_num
  · rw [h1, hq]; norm_num
  · rw [h1, hr, show n - 1 + n = 2 * n - 1 by omega]; norm_num

end Nat
