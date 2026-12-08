/-
Copyright (c) 2026 Yoonchan Koh. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yoonchan Koh
-/
module

public import Mathlib.NumberTheory.ArithmeticFunction.Misc

/-!
# Thabit ibn Qurra's theorem

If `n ≥ 2` and `p = 3 * 2 ^ (n - 1) - 1`, `q = 3 * 2 ^ n - 1`, `r = 9 * 2 ^ (2 * n - 1) - 1`
are all prime, then `2 ^ n * p * q` and `2 ^ n * r` form an amicable pair:
each number's sum of divisors equals the sum of the two numbers.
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

/-- **Thabit ibn Qurra's theorem**: if `p = 3 * 2 ^ (n - 1) - 1`, `q = 3 * 2 ^ n - 1` and
`r = 9 * 2 ^ (2 * n - 1) - 1` are prime, then `2 ^ n * p * q` and `2 ^ n * r` are amicable. -/
theorem thabit_ibn_qurra {n p q r : ℕ} (hn : 2 ≤ n)
    (hp : p = 3 * 2 ^ (n - 1) - 1) (hq : q = 3 * 2 ^ n - 1) (hr : r = 9 * 2 ^ (2 * n - 1) - 1)
    (pp : p.Prime) (qp : q.Prime) (rp : r.Prime) :
    σ 1 (2 ^ n * p * q) = 2 ^ n * p * q + 2 ^ n * r ∧
    σ 1 (2 ^ n * r) = 2 ^ n * p * q + 2 ^ n * r := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 2 := ⟨n - 2, by omega⟩
  set x := 2 ^ m
  have x1 : 1 ≤ x := Nat.one_le_two_pow
  have e1 : 2 ^ (m + 2 - 1) = 2 * x := by rw [show m + 2 - 1 = m + 1 by omega, pow_succ]; ring
  have e2 : 2 ^ (m + 2) = 4 * x := by rw [pow_add]; ring
  have e3 : 2 ^ (2 * (m + 2) - 1) = 8 * x ^ 2 := by
    rw [show 2 * (m + 2) - 1 = m + m + 3 by omega, pow_add, pow_add]; ring
  have e4 : 2 ^ (m + 2 + 1) = 8 * x := by rw [pow_add]; ring
  rw [e1] at hp; rw [e2] at hq; rw [e3] at hr
  have hp1 : p + 1 = 6 * x := by omega
  have hq1 : q + 1 = 12 * x := by omega
  have hr1 : r + 1 = 72 * x ^ 2 := by
    have : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ x1
    omega
  have hs := sigma_one_two_pow_add_one (m + 2)
  rw [e4] at hs
  -- coprimality
  have p2 : p ≠ 2 := by omega
  have q2 : q ≠ 2 := by omega
  have r2 : r ≠ 2 := by
    have : 1 ≤ x ^ 2 := Nat.one_le_pow _ _ x1
    omega
  have pq : p ≠ q := by omega
  have c2p : Nat.Coprime (2 ^ (m + 2)) p :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two pp).mpr (Ne.symm p2))
  have c2q : Nat.Coprime (2 ^ (m + 2)) q :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two qp).mpr (Ne.symm q2))
  have c2r : Nat.Coprime (2 ^ (m + 2)) r :=
    Nat.Coprime.pow_left _ ((Nat.coprime_primes Nat.prime_two rp).mpr (Ne.symm r2))
  have cpq : Nat.Coprime p q := (Nat.coprime_primes pp qp).mpr pq
  have c2pq : Nat.Coprime (2 ^ (m + 2) * p) q := Nat.Coprime.mul_left c2q cpq
  have mult := isMultiplicative_sigma (k := 1)
  rw [mult.map_mul_of_coprime c2pq, mult.map_mul_of_coprime c2p,
    mult.map_mul_of_coprime c2r, sigma_one_prime pp, sigma_one_prime qp, sigma_one_prime rp]
  -- now pure arithmetic
  set S := σ 1 (2 ^ (m + 2))
  rw [e2]
  have hS : (S : ℤ) = 8 * x - 1 := by omega
  have hP : (p : ℤ) = 6 * x - 1 := by omega
  have hQ : (q : ℤ) = 12 * x - 1 := by omega
  have hR : (r : ℤ) = 72 * x ^ 2 - 1 := by
    have : ((r + 1 : ℕ) : ℤ) = ((72 * x ^ 2 : ℕ) : ℤ) := by rw [hr1]
    push_cast at this; linarith
  constructor <;> zify <;> rw [hS, hP, hQ, hR] <;> ring

end Nat
