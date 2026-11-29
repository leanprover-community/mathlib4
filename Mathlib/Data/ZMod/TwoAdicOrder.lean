/-
Copyright (c) 2026 Ezzeldin Ashraf Mohamed Shafey Wahba. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ezzeldin Ashraf Mohamed Shafey Wahba
-/
module

public import Mathlib.Data.ZMod.Units
public import Mathlib.Tactic.Ring

/-!
# Two-Adic Order Bounds on Unit Groups `(ZMod (2 ^ n))ˣ`

This file proves the universal power-of-two exponent bound for the unit groups
of modular rings with power-of-two characteristic `ZMod (2 ^ n)`.

## Main Results

* `odd_sq_mod_eight`: Every odd natural number squared is congruent to `1` modulo `8`.
* `pow_two_succ_sub_one`: The algebraic factorization
  `a^(2^(k+1)) - 1 = (a^(2^k) - 1) * (a^(2^k) + 1)`.
* `sq_mod_two_pow_succ`: The quadratic Hensel lifting step
  `(1 + c * 2^m)^2 ≡ 1 [MOD 2^(m+1)]` for `m ≥ 3`.
* `unit_mod_two_pow_order_bound`: For any odd natural number `a` and `n ≥ 3`,
  `a^(2^(n-2)) ≡ 1 [MOD 2^n]`.
* `ZMod.unit_order_mod_two_pow_dvd`: For `n ≥ 3`, any unit `u ∈ (ZMod (2 ^ n))ˣ` satisfies
  `u ^ (2 ^ (n - 2)) = 1`. In particular, the exponent of `(ZMod (2 ^ n))ˣ` divides `2 ^ (n - 2)`,
  so the unit group is never cyclic for `n ≥ 3`.
-/

namespace ZMod

/-- Every odd natural number squared is congruent to `1` modulo `8`. -/
theorem odd_sq_mod_eight (a : ℕ) (ha : a % 2 = 1) : (a ^ 2) % 8 = 1 := by
  have ha8 : a % 8 = 1 ∨ a % 8 = 3 ∨ a % 8 = 5 ∨ a % 8 = 7 := by omega
  have hsq : a ^ 2 % 8 = (a % 8 * (a % 8)) % 8 := by
    rw [Nat.pow_two, Nat.mul_mod]
  rcases ha8 with h | h | h | h
  · rw [hsq, h]
  · rw [hsq, h]
  · rw [hsq, h]
  · rw [hsq, h]

/-- Difference of squares factoring for natural numbers:
`(X + 1)^2 - 1 = ((X + 1) - 1) * ((X + 1) + 1)`. -/
theorem nat_diff_sq (X : ℕ) : (X + 1) * (X + 1) - 1 = ((X + 1) - 1) * ((X + 1) + 1) := by
  have h1 : (X + 1) * (X + 1) = X * (X + 2) + 1 := by ring
  have h2 : ((X + 1) - 1) * ((X + 1) + 1) = X * (X + 2) := by
    rw [Nat.add_sub_cancel]
  rw [h1, Nat.add_sub_cancel, h2]

/-- Difference of squares decomposition for power-of-two exponents:
`a^(2^(k+1)) - 1 = (a^(2^k) - 1) * (a^(2^k) + 1)`. -/
theorem pow_two_succ_sub_one (a k : ℕ) :
    a ^ (2 ^ (k + 1)) - 1 = (a ^ (2 ^ k) - 1) * (a ^ (2 ^ k) + 1) := by
  have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by
    rw [Nat.pow_succ, Nat.mul_comm]
  rw [hpow, Nat.pow_mul]
  have hsq : (a ^ (2 ^ k)) ^ 2 = (a ^ (2 ^ k)) * (a ^ (2 ^ k)) := Nat.pow_two _
  rw [hsq]
  generalize a ^ (2 ^ k) = X
  cases X with
  | zero => rfl
  | succ X =>
    exact nat_diff_sq X

/-- Modulo quotient representation: If `X % M = 1`, then `X = 1 + c * M` for some `c`. -/
theorem eq_one_add_mul_of_mod_one (X M : ℕ) (hX : X % M = 1) : ∃ c, X = 1 + c * M := by
  use X / M
  have h := (Nat.div_add_mod X M).symm
  rw [hX] at h
  have h2 : M * (X / M) + 1 = 1 + (X / M) * M := by
    rw [Nat.add_comm, Nat.mul_comm]
  exact h.trans h2

/-- Quadratic Hensel lifting step: `(1 + c * 2^m)^2 ≡ 1 [MOD 2^(m+1)]` for any `m ≥ 3`. -/
theorem sq_mod_two_pow_succ (c m : ℕ) (hm : 3 ≤ m) :
    (1 + c * 2 ^ m) ^ 2 % (2 ^ (m + 1)) = 1 := by
  have hsq : (1 + c * 2 ^ m) ^ 2 = (1 + c * 2 ^ m) * (1 + c * 2 ^ m) := Nat.pow_two _
  rw [hsq]
  have h1 : (2 ^ m) * (2 ^ m) = 2 ^ (2 * m) := by
    rw [← Nat.pow_add]
    have : m + m = 2 * m := by omega
    rw [this]
  have h2 : 2 * (c * 2 ^ m) = c * 2 ^ (m + 1) := by
    calc
      2 * (c * 2 ^ m) = c * (2 ^ m * 2) := by ring
      _ = c * 2 ^ (m + 1) := by rfl
  have hmul : (1 + c * 2 ^ m) * (1 + c * 2 ^ m) = 1 + c * 2 ^ (m + 1) + c ^ 2 * 2 ^ (2 * m) := by
    calc
      (1 + c * 2 ^ m) * (1 + c * 2 ^ m)
        = 1 + 2 * (c * 2 ^ m) + c ^ 2 * (2 ^ m * 2 ^ m) := by ring
      _ = 1 + c * 2 ^ (m + 1) + c ^ 2 * 2 ^ (2 * m) := by rw [h2, h1]
  rw [hmul]
  have hle : m + 1 ≤ 2 * m := by omega
  have hdvd : 2 ^ (m + 1) ∣ 2 ^ (2 * m) := Nat.pow_dvd_pow 2 hle
  rcases hdvd with ⟨d, hd⟩
  rw [hd]
  have : 1 + c * 2 ^ (m + 1) + c ^ 2 * (2 ^ (m + 1) * d) =
         1 + (c + c ^ 2 * d) * 2 ^ (m + 1) := by ring
  rw [this, Nat.add_mul_mod_self_right]
  have hpos : 2 ^ (m + 1) > 1 := Nat.one_lt_two_pow (by omega)
  exact Nat.mod_eq_of_lt hpos

/-- Universal order bound for odd integers modulo `2^n`:
For every odd `a` and `n ≥ 3`, `a^(2^(n-2)) ≡ 1 [MOD 2^n]`. -/
theorem unit_mod_two_pow_order_bound (a : ℕ) (ha : a % 2 = 1) :
    ∀ n ≥ 3, (a ^ (2 ^ (n - 2))) % (2 ^ n) = 1 := by
  intro n hn
  induction n, hn using Nat.le_induction with
  | base =>
    exact odd_sq_mod_eight a ha
  | succ m hm ih =>
    have hsub : m + 1 - 2 = (m - 2) + 1 := by omega
    have hpow_succ : 2 ^ (m + 1 - 2) = 2 ^ (m - 2) * 2 := by
      rw [hsub, Nat.pow_succ, Nat.mul_comm]
    have hpow_sq : a ^ (2 ^ (m + 1 - 2)) = (a ^ (2 ^ (m - 2))) ^ 2 := by
      rw [hpow_succ, Nat.pow_mul]
    have h_c := eq_one_add_mul_of_mod_one (a ^ (2 ^ (m - 2))) (2 ^ m) ih
    rcases h_c with ⟨c, hc⟩
    rw [hpow_sq, hc]
    exact sq_mod_two_pow_succ c m hm

/-- For `n ≥ 3`, any unit `u ∈ (ZMod (2^n))ˣ` satisfies `u^(2^(n-2)) = 1`.
Consequently, the exponent of the group `(ZMod (2^n))ˣ` divides `2^(n-2)`,
proving that `(ZMod (2^n))ˣ` is not cyclic for any `n ≥ 3`. -/
theorem unit_order_mod_two_pow_dvd {n : ℕ} (hn : 3 ≤ n) (u : (ZMod (2 ^ n))ˣ) :
    u ^ (2 ^ (n - 2)) = 1 := by
  have : NeZero (2 ^ n) := ⟨ne_of_gt (Nat.two_pow_pos n)⟩
  haveI : Fact (1 < 2 ^ n) := ⟨Nat.one_lt_two_pow (by omega)⟩
  have h_coprime := val_coe_unit_coprime u
  have h_odd : u.val.val % 2 = 1 := by
    have h2dvd : 2 ∣ 2 ^ n := by
      have hpow : 2 ^ n = 2 * 2 ^ (n - 1) := by
        have : 2 ^ n = 2 ^ 1 * 2 ^ (n - 1) := by
          rw [← Nat.pow_add]
          have : 1 + (n - 1) = n := by omega
          rw [this]
        rw [Nat.pow_one] at this
        exact this
      exact ⟨2 ^ (n - 1), hpow⟩
    have h_coprime2 := Nat.Coprime.coprime_dvd_right h2dvd h_coprime
    have : u.val.val % 2 ≠ 0 := by
      intro heq
      have : 2 ∣ u.val.val := Nat.dvd_of_mod_eq_zero heq
      have : 2 ∣ Nat.gcd u.val.val 2 := Nat.dvd_gcd this (dvd_refl 2)
      rw [Nat.Coprime.gcd_eq_one h_coprime2] at this
      contradiction
    omega
  have h_mod := unit_mod_two_pow_order_bound u.val.val h_odd n hn
  apply Units.ext
  apply ZMod.val_injective
  simp only [Units.val_pow_eq_pow_val, Units.val_one]
  have hval : (u.val ^ (2 ^ (n - 2))).val = (u.val.val ^ (2 ^ (n - 2))) % (2 ^ n) := by
    rw [← ZMod.val_natCast, Nat.cast_pow, ZMod.natCast_zmod_val]
  rw [hval, h_mod]
  exact (ZMod.val_one (2 ^ n)).symm

end ZMod
