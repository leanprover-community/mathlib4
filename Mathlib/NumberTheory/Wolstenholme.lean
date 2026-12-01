/-
Copyright (c) 2026 Landin Weaver. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Landin Weaver
-/
module

public import Mathlib.FieldTheory.Finite.Basic

import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Choose.Vandermonde
import Mathlib.Tactic.LinearCombination

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Wolstenholme's theorem

We prove Wolstenholme's theorem: for a prime `p ≥ 5`,
`(2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3]`.

## Main results

* `Nat.Prime.choose_two_mul_sub_one_modEq_one`: Wolstenholme's theorem.
* `Nat.Prime.natCast_choose_sub_one`: modulo `p`, `(p - 1).choose j = (-1) ^ j` for `j < p`.
* `ZMod.sum_range_inv_sq`: for a prime `p ≥ 5`, `∑_{k < p} k⁻² = 0` in `ZMod p`.

## Proof sketch

By Vandermonde's identity, `(2p).choose p - 2 = ∑_{0 < k < p} (p.choose k) ^ 2`. For `0 < k < p`
write `p.choose k = p * m k`. Then `k * m k = (p - 1).choose (k - 1) ≡ ±1 (mod p)`, so
`m k ^ 2 ≡ k⁻² (mod p)`, and `∑_{0 < k < p} k⁻² ≡ ∑_{0 < k < p} k² ≡ 0 (mod p)` since `p - 1 ∤ 2`.
Hence `p ^ 3 ∣ (2p).choose p - 2`, and we conclude using
`(2p).choose p = 2 * (2p - 1).choose (p - 1)`.

## References

* J. Wolstenholme, On certain properties of prime numbers, Quarterly Journal of Pure and
  Applied Mathematics 5 (1862), 35–39.
* [Wolstenholme's theorem](https://en.wikipedia.org/wiki/Wolstenholme%27s_theorem)
-/

public section

open Finset

namespace ZMod

/-- Summing a function over `range n` is the same as summing it over `ZMod n`. -/
theorem sum_range_natCast {R : Type*} [AddCommMonoid R] (n : ℕ) [NeZero n] (g : ZMod n → R) :
    ∑ k ∈ range n, g k = ∑ y : ZMod n, g y :=
  sum_nbij' (fun k => (k : ZMod n)) (fun y => y.val) (by simp)
    (fun y _ => by simpa using ZMod.val_lt y)
    (fun _ hk => ZMod.val_cast_of_lt (by simpa using hk))
    (fun y _ => ZMod.natCast_zmod_val y) (fun _ _ => rfl)

/-- For a prime `p ≥ 5`, the sum of the inverse squares of the nonzero residues vanishes
in `ZMod p`. -/
theorem sum_range_inv_sq {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    ∑ k ∈ range p, ((k : ZMod p)⁻¹) ^ 2 = 0 := by
  have := Fact.mk hp
  rw [sum_range_natCast p (fun y => y⁻¹ ^ 2),
    Fintype.sum_equiv (Equiv.inv (ZMod p)) (fun y => y⁻¹ ^ 2) (fun y => y ^ 2) fun _ => rfl]
  exact FiniteField.sum_pow_lt_card_sub_one (ZMod p) 2 (by rw [ZMod.card]; omega)

end ZMod

namespace Nat

/-- Modulo a prime `p`, `(p - 1).choose j ≡ (-1) ^ j` for `j < p`. -/
theorem Prime.natCast_choose_sub_one {p : ℕ} (hp : p.Prime) {j : ℕ} (hj : j < p) :
    ((p - 1).choose j : ZMod p) = (-1) ^ j := by
  induction j with
  | zero => simp
  | succ j ih =>
    have hpas : p.choose (j + 1) = (p - 1).choose j + (p - 1).choose (j + 1) := by
      simpa [Nat.sub_add_cancel hp.one_le] using Nat.choose_succ_succ' (p - 1) j
    have h0 : (p.choose (j + 1) : ZMod p) = 0 :=
      (ZMod.natCast_eq_zero_iff _ _).2 (hp.dvd_choose_self (by omega) hj)
    rw [hpas, Nat.cast_add, ih (by omega)] at h0
    rw [pow_succ]
    linear_combination h0

/-- `(2n).choose n = 2 * (2n - 1).choose (n - 1)` for `0 < n`. -/
theorem choose_two_mul_eq_two_mul_choose {n : ℕ} (hn : 0 < n) :
    (2 * n).choose n = 2 * (2 * n - 1).choose (n - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, n = m + 1 := ⟨n - 1, by omega⟩
  rw [show 2 * (m + 1) - 1 = 2 * m + 1 by omega, Nat.add_sub_cancel,
    show 2 * (m + 1) = (2 * m + 1) + 1 by ring, Nat.choose_succ_succ', Nat.choose_symm_half m]
  ring

/-- **Wolstenholme's theorem**: for a prime `p ≥ 5`,
`(2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3]`. -/
theorem Prime.choose_two_mul_sub_one_modEq_one {p : ℕ} (hp : p.Prime) (h5 : 5 ≤ p) :
    (2 * p - 1).choose (p - 1) ≡ 1 [MOD p ^ 3] := by
  have := Fact.mk hp
  set m : ℕ → ℕ := fun k => p.choose k / p
  have hmul : ∀ k ∈ Ico 1 p, p.choose k = p * m k := fun k hk => by
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    exact (Nat.mul_div_cancel' (hp.dvd_choose_self (by omega) hkp)).symm
  -- `m k ^ 2 = k⁻² (mod p)`, since `k * m k = (p - 1).choose (k - 1) = ±1 (mod p)`
  have hsq : ∀ k ∈ Ico 1 p, (m k : ZMod p) ^ 2 = ((k : ZMod p)⁻¹) ^ 2 := fun k hk => by
    obtain ⟨hk1, hkp⟩ := mem_Ico.1 hk
    have hrel : (p - 1).choose (k - 1) = m k * k := by
      have h := Nat.add_one_mul_choose_eq (p - 1) (k - 1)
      rw [Nat.sub_add_cancel hp.one_le, Nat.sub_add_cancel hk1, hmul k hk, mul_assoc] at h
      exact Nat.eq_of_mul_eq_mul_left hp.pos h
    have hc := hp.natCast_choose_sub_one (j := k - 1) (by omega)
    rw [hrel, Nat.cast_mul] at hc
    have h1 : ((m k : ZMod p) * k) ^ 2 = 1 := by
      rw [hc, ← pow_mul, mul_comm, pow_mul]
      simp
    rw [inv_pow]
    exact eq_inv_of_mul_eq_one_left (by rw [← mul_pow]; exact h1)
  -- hence `p ∣ ∑ m k ^ 2`
  obtain ⟨t, ht⟩ : p ∣ ∑ k ∈ Ico 1 p, m k ^ 2 := by
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [sum_congr rfl hsq]
    have h := ZMod.sum_range_inv_sq hp h5
    rw [range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega)] at h
    simpa using h
  -- so `(2p).choose p = 2 + p ^ 3 * t`
  have hc2 : (2 * p).choose p = 2 + p ^ 3 * t := by
    rw [← Nat.sum_range_choose_sq, range_eq_Ico, sum_eq_sum_Ico_succ_bot (by omega),
      sum_Ico_succ_top (by omega), sum_congr rfl fun k hk => by rw [hmul k hk]]
    simp only [mul_pow, ← mul_sum, ht, Nat.choose_zero_right, Nat.choose_self]
    ring
  rw [choose_two_mul_eq_two_mul_choose hp.pos] at hc2
  have hcop : Nat.Coprime (p ^ 3) 2 :=
    Nat.Coprime.pow_left 3 ((Nat.coprime_primes hp Nat.prime_two).2 (by omega))
  refine Nat.ModEq.cancel_left_of_coprime (c := 2) hcop ?_
  rw [hc2, mul_one]
  exact ((Nat.modEq_iff_dvd' (by omega)).2 (by simp)).symm

end Nat
