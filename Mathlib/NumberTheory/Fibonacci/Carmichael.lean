/-
Copyright (c) 2026 Hieu Le. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Hieu Le
-/
module

public import Mathlib.Data.Nat.Factorization.Defs
public import Mathlib.Data.Nat.Fib.Basic

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Dvd
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
import Mathlib.NumberTheory.ArithmeticFunction.Totient
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.NormNum.NatFib
import Mathlib.Tactic.NormNum.Prime

/-!
# Carmichael's theorem for Fibonacci numbers

This file proves Carmichael's primitive-divisor theorem for the Fibonacci sequence: for every
positive integer `n ∉ {1, 2, 6, 12}`, the `n`-th Fibonacci number `Nat.fib n` has a prime divisor
that divides no earlier positive-index Fibonacci number `Nat.fib m` (`0 < m < n`).

Along the way, we establish two classical divisibility properties of the Fibonacci sequence:
- Every nonzero natural number `d` has a *rank of apparition* `r > 0` (with `r ≤ d ^ 2`) such that
  `d ∣ Nat.fib n ↔ r ∣ n`.
- Exact prime-power valuation lifting (Lengyel's formulas): for an odd prime `p ∣ Nat.fib m` with
  `m ≠ 0` and `k ≠ 0`, `(Nat.fib (m * k)).factorization p = (Nat.fib m).factorization p +
  k.factorization p`; for `p = 2`, `2 ∣ Nat.fib n ↔ 3 ∣ n`, `(Nat.fib n).factorization 2 = 1` when
  `3 ∣ n` and `¬ 2 ∣ n`, and `(Nat.fib n).factorization 2 = n.factorization 2 + 2` when `6 ∣ n` and
  `n ≠ 0`.

## Main results

- `Nat.exists_pos_dvd_fib_le_sq`: every nonzero `d` divides `Nat.fib n` for some `0 < n ≤ d ^ 2`.
- `Nat.exists_dvd_fib_iff`: every nonzero `d` has a positive rank of apparition `r` satisfying
  `∀ n, d ∣ Nat.fib n ↔ r ∣ n`.
- `Nat.factorization_fib_mul`: exact `p`-adic valuation of `Nat.fib (m * k)` for an odd prime
  `p ∣ Nat.fib m`.
- `Nat.two_dvd_fib_iff`, `Nat.factorization_fib_two_of_odd`,
  `Nat.factorization_fib_two_of_six_dvd`: exact `2`-adic valuation of `Nat.fib n`.
- `Nat.exists_primitive_prime_dvd_fib`: Carmichael's theorem for `n ≥ 3`, `n ≠ 6, 12`.
- `Nat.exists_primitive_prime_dvd_fib_iff`: exact characterization for all `0 < n`.

## Implementation notes

The proof for general `n` follows Yabuta's elementary version of Carmichael's argument:
1. Partition the squarefree-quotient divisors of `n` according to the sign of `μ (n / d)` into
   sets `E` (where `μ (n / d) = 1`) and `O` (where `μ (n / d) = -1`), and compare the products
   `A = ∏ d ∈ E, fib d` and `B = ∏ d ∈ O, fib d`.
2. By Möbius inversion (`μ * id = φ`), `∑ d ∈ E, d = ∑ d ∈ O, d + n.totient`, which combines with
   `fib u * fib v ≤ fib (u + v) ≤ 3 * fib u * fib v` to yield
   `fib n.totient * B ≤ 3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * A`.
3. By Möbius cancellation (`μ * ζ = 1`) and prime-power rank lifting, every prime `q` dividing some
   earlier `fib j` (`0 < j < n`) satisfies `A.factorization q ≤ (R * B).factorization q` when
   `n ≠ 6`, where `R = ∏ p ∈ n.primeFactors, p`.
4. Whenever `3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * R < fib n.totient`, we have `R * B < A`, so
   some prime `q` has `(R * B).factorization q < A.factorization q`, and `q` must be a primitive
   prime divisor of `fib n`.
5. This analytic inequality holds for every `n ≥ 3` outside the 13 small indices
   `{3, 4, 5, 6, 10, 12, 14, 15, 18, 20, 22, 30, 42}`. The 11 non-exceptional indices are verified
   directly via explicit small prime witnesses.

## References

- R. D. Carmichael, *On the numerical factors of the arithmetic forms αⁿ ± βⁿ*,
  Annals of Mathematics **15** (1913–1914), 30–70.
- M. Yabuta, *A simple proof of Carmichael's theorem on primitive divisors*,
  Fibonacci Quarterly **39** (2001), 439–443.

## Tags

Fibonacci numbers, Carmichael's theorem, primitive prime divisor, rank of apparition
-/

public section

open scoped ArithmeticFunction.Moebius

namespace Nat

/-! ### Rank of apparition -/

private lemma fib_zmod_rewind {d i j : ℕ} (hij : i ≤ j)
    (h1 : (fib i : ZMod d) = fib j) (h2 : (fib (i + 1) : ZMod d) = fib (j + 1)) :
    (fib (j - i) : ZMod d) = 0 := by
  induction i generalizing j with
  | zero => simpa using h1.symm
  | succ i ih =>
    cases j with
    | zero => omega
    | succ j =>
      have h0 : (fib i : ZMod d) = fib j := by
        have hstep : (fib i : ZMod d) + fib (i + 1) = fib j + fib (j + 1) := by
          rw [← Nat.cast_add, ← Nat.cast_add, ← fib_add_two, ← fib_add_two]
          exact h2
        exact add_right_cancel (h1 ▸ hstep)
      simpa [Nat.succ_sub_succ_eq_sub] using ih (Nat.le_of_succ_le_succ hij) h0 h1

/-- Every nonzero natural number `d` divides `Nat.fib n` for some positive `n ≤ d ^ 2`. -/
theorem exists_pos_dvd_fib_le_sq {d : ℕ} (hd : d ≠ 0) :
    ∃ n, 0 < n ∧ n ≤ d ^ 2 ∧ d ∣ fib n := by
  have : NeZero d := ⟨hd⟩
  let f : Fin (d ^ 2 + 1) → ZMod d × ZMod d := fun i ↦ (fib i, fib (i + 1))
  have hcard : Fintype.card (ZMod d × ZMod d) < Fintype.card (Fin (d ^ 2 + 1)) := by
    simp [pow_two]
  obtain ⟨a, b, hab, hfab⟩ := Fintype.exists_ne_map_eq_of_card_lt f hcard
  wlog hlt : a < b generalizing a b
  · exact this b a hab.symm hfab.symm (lt_of_le_of_ne (not_lt.mp hlt) hab.symm)
  have h1 : (fib a : ZMod d) = fib b := congrArg Prod.fst hfab
  have h2 : (fib (a + 1) : ZMod d) = fib (b + 1) := congrArg Prod.snd hfab
  have hzero : (fib (b - a) : ZMod d) = 0 := fib_zmod_rewind (le_of_lt hlt) h1 h2
  refine ⟨b - a, Nat.sub_pos_of_lt hlt, ?_, (ZMod.natCast_eq_zero_iff _ _).mp hzero⟩
  omega

/-- Every nonzero natural number divides `Nat.fib n` for some positive `n`. -/
theorem exists_pos_dvd_fib {d : ℕ} (hd : d ≠ 0) : ∃ n, 0 < n ∧ d ∣ fib n := by
  obtain ⟨n, hn, _, hdvd⟩ := exists_pos_dvd_fib_le_sq hd
  exact ⟨n, hn, hdvd⟩

/-- Every nonzero natural number `d` has a positive rank of apparition `r`, i.e.,
`d ∣ Nat.fib n ↔ r ∣ n` for all `n`. -/
theorem exists_dvd_fib_iff {d : ℕ} (hd : d ≠ 0) :
    ∃ r, 0 < r ∧ ∀ n, d ∣ fib n ↔ r ∣ n := by
  classical
  have hex := exists_pos_dvd_fib hd
  let r := Nat.find hex
  have hr_pos : 0 < r := (Nat.find_spec hex).1
  have hr_dvd : d ∣ fib r := (Nat.find_spec hex).2
  refine ⟨r, hr_pos, fun n ↦ ⟨fun hdn ↦ ?_, fun hrn ↦ hr_dvd.trans (fib_dvd r n hrn)⟩⟩
  rcases eq_or_ne n 0 with rfl | hn
  · exact dvd_zero r
  have hg_pos : 0 < r.gcd n := Nat.gcd_pos_of_pos_left n hr_pos
  have hg_dvd : d ∣ fib (r.gcd n) := by
    rw [fib_gcd]
    exact Nat.dvd_gcd hr_dvd hdn
  have hle : r ≤ r.gcd n := Nat.find_min' hex ⟨hg_pos, hg_dvd⟩
  have hge : r.gcd n ≤ r := Nat.gcd_le_left n hr_pos
  exact Nat.gcd_eq_left_iff_dvd.mp (le_antisymm hge hle)

/-! ### Prime-power valuation lifting -/

private lemma fib_mul_first_order (m k : ℕ) :
    (∃ t, fib ((m + 1) * (k + 1)) =
      fib (m + 1) * ((k + 1) * fib m ^ k + fib (m + 1) * t)) ∧
    (∃ u, fib ((m + 1) * (k + 1) + 1) =
      fib m ^ (k + 1) + fib (m + 1) * ((k + 1) * fib m ^ k + fib (m + 1) * u)) := by
  induction k with
  | zero =>
    exact ⟨⟨0, by simp⟩, ⟨0, by simp [fib_add_two]⟩⟩
  | succ k ih =>
    obtain ⟨⟨t, ht⟩, ⟨u, hu⟩⟩ := ih
    have h1 : (m + 1) * (k + 2) = m + (m + 1) * (k + 1) + 1 := by ring
    have h2 : (m + 1) * (k + 2) + 1 = (m + 1) + (m + 1) * (k + 1) + 1 := by ring
    refine ⟨⟨fib m * t + ((k + 1) * fib m ^ k + fib (m + 1) * u), ?_⟩,
      ⟨((k + 1) * fib m ^ k + fib (m + 1) * t) + fib m * u +
        ((k + 1) * fib m ^ k + fib (m + 1) * u), ?_⟩⟩
    · rw [h1, fib_add, ht, hu]
      ring
    · rw [h2, fib_add, fib_add_two (n := m), ht, hu]
      ring

private lemma fib_mul_second_order (m k : ℕ) :
    ∃ t, fib ((m + 1) * (k + 2)) =
      fib (m + 1) * ((k + 2) * fib m ^ (k + 1) +
        fib (m + 1) * ((k + 2).choose 2 * fib m ^ k + fib (m + 1) * t)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    rw [show (m + 1) * 2 = m + (m + 1) + 1 by ring, fib_add, fib_add_two (n := m)]
    simp
    ring
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    obtain ⟨u, hu⟩ := (fib_mul_first_order m (k + 1)).2
    refine ⟨fib m * t + u, ?_⟩
    have hstep : (m + 1) * (k + 3) = m + (m + 1) * (k + 2) + 1 := by ring
    have hch : (k + 3).choose 2 = (k + 2).choose 2 + (k + 2) := by
      rw [Nat.choose_succ_succ' (k + 2) 1, Nat.choose_one_right, add_comm]
    rw [hstep, fib_add, ht, hu, hch]
    ring

/-- Multiplying an occurrence index by a multiplier not divisible by `p` preserves the `p`-adic
valuation of `Nat.fib`. -/
theorem factorization_fib_mul_of_not_dvd {p m k : ℕ} (hp : p.Prime) (hm : m ≠ 0)
    (hpm : p ∣ fib m) (hpk : ¬ p ∣ k) :
    (fib (m * k)).factorization p = (fib m).factorization p := by
  have hk : k ≠ 0 := by rintro rfl; exact hpk (dvd_zero p)
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hk
  obtain ⟨t, ht⟩ := (fib_mul_first_order m k).1
  set u := (k + 1) * fib m ^ k + fib (m + 1) * t
  have hfm : fib (m + 1) ≠ 0 := (fib_pos.mpr (succ_pos m)).ne'
  have hu0 : u ≠ 0 := by
    intro hu
    have : fib ((m + 1) * (k + 1)) = 0 := by rw [ht, hu, mul_zero]
    exact (fib_pos.mpr (mul_pos (succ_pos m) (succ_pos k))).ne' this
  have hcop : ¬ p ∣ fib m := fun h ↦
    hp.not_dvd_one ((fib_coprime_fib_succ m).gcd_eq_one ▸ Nat.dvd_gcd h hpm)
  have hpu : ¬ p ∣ u := by
    intro h
    have h1 : p ∣ (k + 1) * fib m ^ k :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left hpm t)).mp h
    rcases hp.dvd_mul.mp h1 with hpk' | hpow
    · exact hpk hpk'
    · exact hcop (hp.dvd_of_dvd_pow hpow)
  rw [ht, Nat.factorization_mul hfm hu0, Finsupp.add_apply,
    Nat.factorization_eq_zero_of_not_dvd hpu, add_zero]

/-- Multiplying an occurrence index by an odd prime `p` increases the `p`-adic valuation of
`Nat.fib` by `1`. -/
theorem factorization_fib_mul_prime {p m : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m ≠ 0) (hpm : p ∣ fib m) :
    (fib (m * p)).factorization p = (fib m).factorization p + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  have hp3 : 2 < p := lt_of_le_of_ne hp.two_le hp2.symm
  obtain ⟨k, hk⟩ : ∃ k, p = k + 2 := ⟨p - 2, by omega⟩
  obtain ⟨c, hc⟩ := hpm
  obtain ⟨d, hd⟩ := hp.dvd_choose_self two_ne_zero hp3
  obtain ⟨t, ht⟩ := fib_mul_second_order m k
  set u := fib m ^ (k + 1) + p * c * (d * fib m ^ k + c * t)
  have hfac : fib ((m + 1) * p) = (p * fib (m + 1)) * u := by
    rw [hk, ht, ← hk, hd, hc]
    dsimp [u]
    ring
  have hfm : fib (m + 1) ≠ 0 := (fib_pos.mpr (succ_pos m)).ne'
  have hpfm : p * fib (m + 1) ≠ 0 := mul_ne_zero hp.ne_zero hfm
  have hu0 : u ≠ 0 := by
    intro hu
    have : fib ((m + 1) * p) = 0 := by rw [hfac, hu, mul_zero]
    exact (fib_pos.mpr (mul_pos (succ_pos m) hp.pos)).ne' this
  have hcop : ¬ p ∣ fib m := fun h ↦
    hp.not_dvd_one ((fib_coprime_fib_succ m).gcd_eq_one ▸ Nat.dvd_gcd h ⟨c, hc⟩)
  have hpu : ¬ p ∣ u := by
    intro h
    have h1 : p ∣ fib m ^ (k + 1) :=
      (Nat.dvd_add_left (dvd_mul_of_dvd_left (dvd_mul_right p c) _)).mp h
    exact hcop (hp.dvd_of_dvd_pow h1)
  rw [hfac, Nat.factorization_mul hpfm hu0, Nat.factorization_mul hp.ne_zero hfm,
    Finsupp.add_apply, Finsupp.add_apply, hp.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hpu, add_zero, add_comm]

/-- Lifting-the-exponent formula for Fibonacci numbers at an odd prime `p`: if `p ∣ Nat.fib m`
with `m ≠ 0` and `k ≠ 0`, then
`(Nat.fib (m * k)).factorization p = (Nat.fib m).factorization p + k.factorization p`. -/
theorem factorization_fib_mul {p m k : ℕ} (hp : p.Prime) (hp2 : p ≠ 2)
    (hm : m ≠ 0) (hk : k ≠ 0) (hpm : p ∣ fib m) :
    (fib (m * k)).factorization p = (fib m).factorization p + k.factorization p := by
  have hpow : ∀ e : ℕ, (fib (m * p ^ e)).factorization p = (fib m).factorization p + e := by
    intro e
    induction e with
    | zero => simp
    | succ e ih =>
      rw [pow_succ, ← mul_assoc, factorization_fib_mul_prime hp hp2
        (mul_ne_zero hm (pow_ne_zero e hp.ne_zero))
        (hpm.trans (fib_dvd m (m * p ^ e) (dvd_mul_right m _))), ih, add_assoc]
  set e := k.factorization p
  set b := k / p ^ e
  have hkb : p ^ e * b = k := Nat.ordProj_mul_ordCompl_eq_self k p
  have hpb : ¬ p ∣ b := Nat.not_dvd_ordCompl hp hk
  rw [← hkb, ← mul_assoc, factorization_fib_mul_of_not_dvd hp
    (mul_ne_zero hm (pow_ne_zero e hp.ne_zero))
    (hpm.trans (fib_dvd m (m * p ^ e) (dvd_mul_right m _))) hpb, hpow e]

/-- A Fibonacci number `Nat.fib n` is even if and only if `3 ∣ n`. -/
theorem two_dvd_fib_iff {n : ℕ} : 2 ∣ fib n ↔ 3 ∣ n := by
  match n with
  | 0 => simp
  | 1 => simp
  | 2 => simp
  | n + 3 =>
    have hstep : fib (n + 3) = fib n + 2 * fib (n + 1) := by
      rw [fib_add_two (n := n + 1), fib_add_two (n := n)]
      ring
    rw [hstep, Nat.dvd_add_left (dvd_mul_right 2 _), two_dvd_fib_iff,
      Nat.dvd_add_left (dvd_refl 3)]

/-- At an odd multiple of `3`, `Nat.fib n` has `2`-adic valuation `1`. -/
theorem factorization_fib_two_of_odd {n : ℕ} (h3 : 3 ∣ n) (h2 : ¬ 2 ∣ n) :
    (fib n).factorization 2 = 1 := by
  obtain ⟨k, rfl⟩ := h3
  have hk2 : ¬ 2 ∣ k := fun h ↦ h2 (dvd_mul_of_dvd_right h 3)
  rw [factorization_fib_mul_of_not_dvd prime_two (by decide) (by norm_num : 2 ∣ fib 3) hk2]
  norm_num

private lemma factorization_fib_mul_two_of_four_dvd {m : ℕ} (hm : m ≠ 0) (h4 : 4 ∣ fib m) :
    (fib (m * 2)).factorization 2 = (fib m).factorization 2 + 1 := by
  obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hm
  obtain ⟨d, hd⟩ := h4
  have hdouble : fib ((m + 1) * 2) = (2 * fib (m + 1)) * (fib m + 2 * d) := by
    rw [show (m + 1) * 2 = 2 * m + 2 by ring, fib_two_mul_add_two]
    calc
      fib (m + 1) * (2 * fib m + fib (m + 1))
        = fib (m + 1) * (2 * fib m + 4 * d) := by rw [hd]
      _ = (2 * fib (m + 1)) * (fib m + 2 * d) := by ring
  have hfm : fib (m + 1) ≠ 0 := (fib_pos.mpr (succ_pos m)).ne'
  have h2fm : 2 * fib (m + 1) ≠ 0 := mul_ne_zero two_ne_zero hfm
  have hu0 : fib m + 2 * d ≠ 0 := by
    intro hu
    have : fib ((m + 1) * 2) = 0 := by rw [hdouble, hu, mul_zero]
    exact (fib_pos.mpr (mul_pos (succ_pos m) two_pos)).ne' this
  have hcop : ¬ 2 ∣ fib m := fun h ↦
    prime_two.not_dvd_one ((fib_coprime_fib_succ m).gcd_eq_one ▸
      Nat.dvd_gcd h (dvd_trans (by decide : 2 ∣ 4) ⟨d, hd⟩))
  have hodd : ¬ 2 ∣ fib m + 2 * d := fun h ↦
    hcop ((Nat.dvd_add_left (dvd_mul_right 2 d)).mp h)
  rw [hdouble, Nat.factorization_mul h2fm hu0, Nat.factorization_mul two_ne_zero hfm,
    Finsupp.add_apply, Finsupp.add_apply, prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd hodd, add_zero, add_comm]

private lemma factorization_six_two : (6 : ℕ).factorization 2 = 1 := by
  rw [show (6 : ℕ) = 2 * 3 by norm_num, Nat.factorization_mul two_ne_zero (by decide),
    Finsupp.add_apply, prime_two.factorization_self,
    Nat.factorization_eq_zero_of_not_dvd (by decide : ¬ 2 ∣ 3)]

/-- For a nonzero multiple `n` of `6`, `(Nat.fib n).factorization 2 = n.factorization 2 + 2`. -/
theorem factorization_fib_two_of_six_dvd {n : ℕ} (hn : n ≠ 0) (h6 : 6 ∣ n) :
    (fib n).factorization 2 = n.factorization 2 + 2 := by
  have hpow : ∀ e : ℕ, (fib (6 * 2 ^ e)).factorization 2 = e + 3 := by
    intro e
    induction e with
    | zero =>
      rw [pow_zero, mul_one, show fib 6 = 2 ^ 3 by norm_num, prime_two.factorization_pow]
      simp
    | succ e ih =>
      have h4 : 4 ∣ fib (6 * 2 ^ e) := by
        have h1 : 2 ^ 2 ∣ fib (6 * 2 ^ e) :=
          (prime_two.pow_dvd_iff_le_factorization
            (fib_pos.mpr (mul_pos (by decide) (pow_pos two_pos e))).ne').mpr (by omega)
        simpa using h1
      rw [pow_succ, ← mul_assoc,
        factorization_fib_mul_two_of_four_dvd (mul_ne_zero (by decide) (pow_ne_zero e two_ne_zero))
          h4, ih]
  obtain ⟨k, rfl⟩ := h6
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  set e := k.factorization 2
  set b := k / 2 ^ e
  have hkb : 2 ^ e * b = k := Nat.ordProj_mul_ordCompl_eq_self k 2
  have h2b : ¬ 2 ∣ b := Nat.not_dvd_ordCompl prime_two hk
  have hval : (fib (6 * k)).factorization 2 = e + 3 := by
    rw [← hkb, ← mul_assoc, factorization_fib_mul_of_not_dvd prime_two
      (mul_ne_zero (by decide) (pow_ne_zero e two_ne_zero))
      (dvd_trans (by norm_num : 2 ∣ fib 6) (fib_dvd 6 (6 * 2 ^ e) (dvd_mul_right 6 _))) h2b,
      hpow e]
  have h6k : (6 * k).factorization 2 = e + 1 := by
    rw [Nat.factorization_mul (by decide) hk, Finsupp.add_apply, factorization_six_two]
    omega
  omega

/-! ### Prime-power ranks -/

private lemma fib_rank_unique {m r₁ r₂ : ℕ}
    (h₁ : ∀ n, m ∣ fib n ↔ r₁ ∣ n) (h₂ : ∀ n, m ∣ fib n ↔ r₂ ∣ n) : r₁ = r₂ :=
  Nat.dvd_antisymm ((h₁ r₂).mp ((h₂ r₂).mpr dvd_rfl)) ((h₂ r₁).mp ((h₁ r₁).mpr dvd_rfl))

private lemma odd_prime_power_rank_eq {q e r : ℕ} (hq : q.Prime) (hq2 : q ≠ 2) (he : 0 < e)
    (hr : 0 < r) (hrank : ∀ n, q ∣ fib n ↔ r ∣ n)
    {re : ℕ} (hre : ∀ n, q ^ e ∣ fib n ↔ re ∣ n) :
    re = r * q ^ (e - (fib r).factorization q) := by
  set s := (fib r).factorization q
  refine fib_rank_unique hre (fun n ↦ ?_)
  constructor
  · intro h
    have hq1 : q ∣ fib n := dvd_trans (dvd_pow_self q he.ne') h
    obtain ⟨k, rfl⟩ := (hrank n).mp hq1
    rcases eq_or_ne k 0 with rfl | hk
    · exact dvd_zero _
    have hle : e ≤ (fib (r * k)).factorization q :=
      (hq.pow_dvd_iff_le_factorization (fib_pos.mpr (mul_pos hr (Nat.pos_of_ne_zero hk))).ne').mp h
    rw [factorization_fib_mul hq hq2 hr.ne' hk ((hrank r).mpr dvd_rfl)] at hle
    exact mul_dvd_mul_left r ((hq.pow_dvd_iff_le_factorization hk).mpr (by omega))
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    rw [mul_assoc]
    have hne : r * (q ^ (e - s) * k) ≠ 0 :=
      mul_ne_zero hr.ne' (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hk)
    refine (hq.pow_dvd_iff_le_factorization (fib_pos.mpr (Nat.pos_of_ne_zero hne)).ne').mpr ?_
    rw [factorization_fib_mul hq hq2 hr.ne' (mul_ne_zero (pow_ne_zero _ hq.ne_zero) hk)
      ((hrank r).mpr dvd_rfl), Nat.factorization_mul (pow_ne_zero _ hq.ne_zero) hk,
      Finsupp.add_apply, hq.factorization_pow, Finsupp.single_eq_same]
    omega

private lemma two_power_rank_eq {e : ℕ} (he : 2 ≤ e)
    {re : ℕ} (hre : ∀ n, 2 ^ e ∣ fib n ↔ re ∣ n) :
    re = 6 * 2 ^ (e - 3) := by
  refine fib_rank_unique hre (fun n ↦ ?_)
  constructor
  · intro h
    rcases eq_or_ne n 0 with rfl | hn
    · exact dvd_zero _
    have h2 : 2 ∣ fib n := dvd_trans (dvd_pow_self 2 (by omega)) h
    have h3 : 3 ∣ n := two_dvd_fib_iff.mp h2
    have h2n : 2 ∣ n := by
      by_contra hodd
      have hle : e ≤ (fib n).factorization 2 :=
        (prime_two.pow_dvd_iff_le_factorization (fib_pos.mpr (Nat.pos_of_ne_zero hn)).ne').mp h
      rw [factorization_fib_two_of_odd h3 hodd] at hle
      omega
    have h6 : 6 ∣ n := by
      have hcop : Nat.Coprime 2 3 := by decide
      simpa using hcop.mul_dvd_of_dvd_of_dvd h2n h3
    obtain ⟨k, rfl⟩ := h6
    have hk : k ≠ 0 := right_ne_zero_of_mul hn
    have hle : e ≤ (fib (6 * k)).factorization 2 :=
      (prime_two.pow_dvd_iff_le_factorization (fib_pos.mpr (Nat.pos_of_ne_zero hn)).ne').mp h
    rw [factorization_fib_two_of_six_dvd hn (dvd_mul_right 6 k),
      Nat.factorization_mul (by decide) hk, Finsupp.add_apply, factorization_six_two] at hle
    exact mul_dvd_mul_left 6 ((prime_two.pow_dvd_iff_le_factorization hk).mpr (by omega))
  · rintro ⟨k, rfl⟩
    rcases eq_or_ne k 0 with rfl | hk
    · simp
    have hn : 6 * 2 ^ (e - 3) * k ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by decide) (pow_ne_zero _ two_ne_zero)) hk
    refine (prime_two.pow_dvd_iff_le_factorization
      (fib_pos.mpr (Nat.pos_of_ne_zero hn)).ne').mpr ?_
    rw [factorization_fib_two_of_six_dvd hn (by rw [mul_assoc]; exact dvd_mul_right 6 _),
      mul_assoc, Nat.factorization_mul (by decide) (mul_ne_zero (pow_ne_zero _ two_ne_zero) hk),
      Nat.factorization_mul (pow_ne_zero _ two_ne_zero) hk, Finsupp.add_apply, Finsupp.add_apply,
      factorization_six_two, prime_two.factorization_pow, Finsupp.single_eq_same]
    omega

private lemma prime_power_rank_dvd_and_unique {q n : ℕ} {ranks : ℕ → ℕ}
    (hq : q.Prime) (hn6 : n ≠ 6)
    (hrpos : ∀ e, 0 < ranks e) (hrank : ∀ e m, q ^ e ∣ fib m ↔ ranks e ∣ m)
    (hrlt : ranks 1 < n) :
    (∀ e, 0 < e → ranks e = n → q ∣ n) ∧
    (∀ e₁ e₂, 0 < e₁ → 0 < e₂ → ranks e₁ = n → ranks e₂ = n → e₁ = e₂) := by
  have h1 : ∀ m, q ∣ fib m ↔ ranks 1 ∣ m := fun m ↦ by simpa using hrank 1 m
  by_cases hq2 : q = 2
  · subst hq2
    have hr1 : ranks 1 = 3 := fib_rank_unique h1 (fun _ ↦ two_dvd_fib_iff)
    have hge2 : ∀ e, 0 < e → ranks e = n → 2 ≤ e := by
      intro e he hre
      by_contra hlt
      have : e = 1 := by omega
      subst this
      omega
    have hge4 : ∀ e, 0 < e → ranks e = n → 4 ≤ e := by
      intro e he hre
      have he2 := hge2 e he hre
      have heq := two_power_rank_eq he2 (hrank e)
      rw [hre] at heq
      by_contra hlt
      have : e - 3 = 0 := by omega
      rw [this, pow_zero, mul_one] at heq
      exact hn6 heq
    refine ⟨fun e he hre ↦ ?_, fun e₁ e₂ he₁ he₂ hre₁ hre₂ ↦ ?_⟩
    · have heq := two_power_rank_eq (hge2 e he hre) (hrank e)
      rw [hre] at heq
      rw [heq]
      exact dvd_mul_of_dvd_left (by decide : 2 ∣ 6) _
    · have heq₁ := two_power_rank_eq (hge2 e₁ he₁ hre₁) (hrank e₁)
      have heq₂ := two_power_rank_eq (hge2 e₂ he₂ hre₂) (hrank e₂)
      rw [hre₁] at heq₁
      rw [hre₂] at heq₂
      have hpow : 2 ^ (e₁ - 3) = 2 ^ (e₂ - 3) :=
        Nat.eq_of_mul_eq_mul_left (by decide : 0 < 6) (heq₁.symm.trans heq₂)
      have hexp : e₁ - 3 = e₂ - 3 := (Nat.pow_right_inj (by decide : 1 < 2)).mp hpow
      have h4₁ := hge4 e₁ he₁ hre₁
      have h4₂ := hge4 e₂ he₂ hre₂
      omega
  · set s := (fib (ranks 1)).factorization q
    have hgt : ∀ e, 0 < e → ranks e = n → s < e := by
      intro e he hre
      have heq := odd_prime_power_rank_eq hq hq2 he (hrpos 1) h1 (hrank e)
      rw [hre] at heq
      by_contra hle
      have : e - s = 0 := by omega
      rw [this, pow_zero, mul_one] at heq
      omega
    refine ⟨fun e he hre ↦ ?_, fun e₁ e₂ he₁ he₂ hre₁ hre₂ ↦ ?_⟩
    · have heq := odd_prime_power_rank_eq hq hq2 he (hrpos 1) h1 (hrank e)
      have hse := hgt e he hre
      rw [hre] at heq
      rw [heq]
      exact dvd_mul_of_dvd_right (dvd_pow_self q (by omega)) _
    · have heq₁ := odd_prime_power_rank_eq hq hq2 he₁ (hrpos 1) h1 (hrank e₁)
      have heq₂ := odd_prime_power_rank_eq hq hq2 he₂ (hrpos 1) h1 (hrank e₂)
      rw [hre₁] at heq₁
      rw [hre₂] at heq₂
      have hpow : q ^ (e₁ - s) = q ^ (e₂ - s) :=
        Nat.eq_of_mul_eq_mul_left (hrpos 1) (heq₁.symm.trans heq₂)
      have hexp : e₁ - s = e₂ - s := (Nat.pow_right_inj hq.one_lt).mp hpow
      have hs₁ := hgt e₁ he₁ hre₁
      have hs₂ := hgt e₂ he₂ hre₂
      omega

/-! ### Möbius products and bounds -/

private lemma fib_succ_le_two_mul {n : ℕ} (hn : 0 < n) : fib (n + 1) ≤ 2 * fib n := by
  obtain ⟨n, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [fib_add_two, two_mul]
  exact Nat.add_le_add_right (fib_mono (Nat.le_succ n)) _

private lemma fib_add_bounds {a b : ℕ} (ha : 0 < a) (hb : 0 < b) :
    fib a * fib b ≤ fib (a + b) ∧ fib (a + b) ≤ 3 * (fib a * fib b) := by
  obtain ⟨a, rfl⟩ := Nat.exists_eq_succ_of_ne_zero ha.ne'
  have hadd : fib (a + 1 + b) = fib a * fib b + fib (a + 1) * fib (b + 1) := by
    rw [show a + 1 + b = a + b + 1 by omega, fib_add]
  refine ⟨?_, ?_⟩
  · rw [hadd]
    exact (Nat.mul_le_mul_left _ (fib_mono (Nat.le_succ b))).trans (Nat.le_add_left _ _)
  · rw [hadd]
    calc
      fib a * fib b + fib (a + 1) * fib (b + 1)
        ≤ fib (a + 1) * fib b + fib (a + 1) * (2 * fib b) :=
          Nat.add_le_add (Nat.mul_le_mul_right _ (fib_mono (Nat.le_succ a)))
            (Nat.mul_le_mul_left _ (fib_succ_le_two_mul hb))
      _ = 3 * (fib (a + 1) * fib b) := by ring

private lemma fib_prod_bounds {s : Finset ℕ} (hs : s.Nonempty) (hpos : ∀ d ∈ s, 0 < d) :
    (∏ d ∈ s, fib d) ≤ fib (∑ d ∈ s, d) ∧
      fib (∑ d ∈ s, d) ≤ 3 ^ (s.card - 1) * ∏ d ∈ s, fib d := by
  induction hs using Finset.Nonempty.cons_induction with
  | singleton a => simp
  | cons a t ha ht ih =>
    have hta : ∀ d ∈ t, 0 < d := fun d hd ↦ hpos d (Finset.mem_cons_of_mem hd)
    obtain ⟨hlow, hhigh⟩ := ih hta
    have ha_pos : 0 < a := hpos a (Finset.mem_cons_self a t)
    have ht_sum : 0 < ∑ d ∈ t, d := by
      obtain ⟨x, hx⟩ := ht
      exact lt_of_lt_of_le (hta x hx)
        (Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) hx)
    obtain ⟨hadd_low, hadd_high⟩ := fib_add_bounds ha_pos ht_sum
    rw [Finset.prod_cons, Finset.sum_cons, Finset.card_cons]
    refine ⟨(Nat.mul_le_mul_left _ hlow).trans hadd_low, ?_⟩
    have hcard : t.card = (t.card - 1) + 1 := (Nat.sub_add_cancel ht.card_pos).symm
    calc
      fib (a + ∑ d ∈ t, d) ≤ 3 * (fib a * fib (∑ d ∈ t, d)) := hadd_high
      _ ≤ 3 * (fib a * (3 ^ (t.card - 1) * ∏ d ∈ t, fib d)) :=
        Nat.mul_le_mul_left 3 (Nat.mul_le_mul_left _ hhigh)
      _ = 3 ^ ((t.card - 1) + 1) * (fib a * ∏ d ∈ t, fib d) := by rw [pow_succ]; ring
      _ = 3 ^ (t.card + 1 - 1) * (fib a * ∏ d ∈ t, fib d) := by rw [← hcard, Nat.add_sub_cancel]

private lemma sum_moebius_div_mul (n : ℕ) (f : ℕ → ℤ) :
    ∑ d ∈ n.divisors, μ (n / d) * f d =
      (∑ d ∈ n.divisors.filter (fun d ↦ μ (n / d) = 1), f d) -
      (∑ d ∈ n.divisors.filter (fun d ↦ μ (n / d) = -1), f d) := by
  rw [Finset.sum_filter, Finset.sum_filter, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  rcases ArithmeticFunction.moebius_eq_or (n / d) with h | h | h <;> simp [h]

private lemma sum_divisors_moebius_mul_id (n : ℕ) :
    ∑ d ∈ n.divisors, μ (n / d) * (d : ℤ) = (n.totient : ℤ) := by
  have h1 : (μ * ArithmeticFunction.id : ArithmeticFunction ℤ) n = (n.totient : ℤ) := by
    rw [ArithmeticFunction.moebius_mul_coe_id]
    simp
  rw [← h1, ArithmeticFunction.mul_apply, ← Nat.sum_divisorsAntidiagonal' (fun a b ↦ μ a * (b : ℤ))]
  refine Finset.sum_congr rfl fun d _ ↦ ?_
  simp

private lemma sum_divisors_moebius_div (n : ℕ) :
    ∑ d ∈ n.divisors, μ (n / d) = if n = 1 then 1 else 0 := by
  have h1 : (μ * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) n =
      (1 : ArithmeticFunction ℤ) n := by
    rw [ArithmeticFunction.moebius_mul_coe_zeta]
  have h2 : ∑ d ∈ n.divisors, μ (n / d) =
      (μ * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ)) n := by
    rw [ArithmeticFunction.mul_apply,
      Nat.sum_divisorsAntidiagonal' (f := fun a b ↦
        μ a * ((ArithmeticFunction.zeta : ArithmeticFunction ℕ) : ArithmeticFunction ℤ) b)]
    refine Finset.sum_congr rfl fun d hd ↦ ?_
    have hd0 : d ≠ 0 := (Nat.pos_of_mem_divisors hd).ne'
    simp [ArithmeticFunction.zeta_apply_ne hd0]
  rw [h2, h1, ArithmeticFunction.one_apply]

private lemma card_squarefree_divisors {n : ℕ} (hn : n ≠ 0) :
    (n.divisors.filter (fun d ↦ Squarefree (n / d))).card = 2 ^ n.primeFactors.card := by
  rw [← Finset.card_powerset]
  refine Finset.card_bij (fun d _ ↦ (n / d).primeFactors) ?_ ?_ ?_
  · intro d hd
    rw [Finset.mem_filter] at hd
    rw [Finset.mem_powerset]
    exact Nat.primeFactors_mono (Nat.div_dvd_of_dvd (Nat.dvd_of_mem_divisors hd.1)) hn
  · intro d₁ hd₁ d₂ hd₂ heq
    rw [Finset.mem_filter] at hd₁ hd₂
    have hq : n / d₁ = n / d₂ := by
      rw [← Nat.prod_primeFactors_of_squarefree hd₁.2, ← Nat.prod_primeFactors_of_squarefree hd₂.2,
        heq]
    have hd₁_dvd := Nat.dvd_of_mem_divisors hd₁.1
    have hd₂_dvd := Nat.dvd_of_mem_divisors hd₂.1
    have hq_pos : 0 < n / d₁ :=
      Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) hd₁_dvd) (Nat.pos_of_mem_divisors hd₁.1)
    have hmul : d₁ * (n / d₁) = d₂ * (n / d₁) := by
      rw [Nat.mul_div_cancel' hd₁_dvd, hq, Nat.mul_div_cancel' hd₂_dvd]
    exact Nat.eq_of_mul_eq_mul_right hq_pos hmul
  · intro s hs
    rw [Finset.mem_powerset] at hs
    set m := ∏ p ∈ s, p
    have hm_prime : ∀ p ∈ s, p.Prime := fun p hp ↦ Nat.prime_of_mem_primeFactors (hs hp)
    have hm_dvd : m ∣ n :=
      (Finset.prod_dvd_prod_of_subset _ _ _ hs).trans (Nat.prod_primeFactors_dvd n)
    have hm_pos : 0 < m := Finset.prod_pos fun p hp ↦ (hm_prime p hp).pos
    have hm_sq : Squarefree m :=
      n.squarefree_prod_primeFactors.squarefree_of_dvd (Finset.prod_dvd_prod_of_subset _ _ _ hs)
    have hdiv : n / (n / m) = m := Nat.div_div_self hm_dvd hn
    refine ⟨n / m, ?_, ?_⟩
    · rw [Finset.mem_filter]
      exact ⟨Nat.mem_divisors.mpr ⟨Nat.div_dvd_of_dvd hm_dvd, hn⟩, by rwa [hdiv]⟩
    · rw [hdiv]
      ext p
      rw [Nat.mem_primeFactors_of_ne_zero hm_pos.ne']
      constructor
      · rintro ⟨hp, hpm⟩
        obtain ⟨q, hqs, hpq⟩ := hp.prime.exists_mem_finset_dvd hpm
        rwa [(Nat.prime_dvd_prime_iff_eq hp (hm_prime q hqs)).mp hpq]
      · intro hps
        exact ⟨hm_prime p hps, Finset.dvd_prod_of_mem id hps⟩

private lemma card_moebius_div_eq {n : ℕ} (hn : 1 < n) :
    (n.divisors.filter (fun d ↦ μ (n / d) = 1)).card = 2 ^ (n.primeFactors.card - 1) ∧
    (n.divisors.filter (fun d ↦ μ (n / d) = -1)).card = 2 ^ (n.primeFactors.card - 1) := by
  set E := n.divisors.filter (fun d ↦ μ (n / d) = 1)
  set O := n.divisors.filter (fun d ↦ μ (n / d) = -1)
  have hdiff : (E.card : ℤ) - (O.card : ℤ) = 0 := by
    have h := sum_moebius_div_mul n (fun _ ↦ 1)
    simp only [mul_one, Finset.sum_const, nsmul_eq_mul, sum_divisors_moebius_div,
      ite_eq_right hn.ne'] at h
    exact h.symm
  have heq : E.card = O.card := by omega
  have hdisj : Disjoint E O := by
    rw [Finset.disjoint_filter]
    intro _ _ h1 h2
    omega
  have hunion : E ∪ O = n.divisors.filter (fun d ↦ Squarefree (n / d)) := by
    ext d
    simp only [E, O, Finset.mem_union, Finset.mem_filter,
      ← ArithmeticFunction.moebius_ne_zero_iff_squarefree,
      ArithmeticFunction.moebius_ne_zero_iff_eq_or]
    tauto
  have hsum : E.card + O.card = 2 ^ n.primeFactors.card := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, card_squarefree_divisors (by omega)]
  have hk : 1 ≤ n.primeFactors.card := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd hn.ne'
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩⟩
  have hpow : 2 ^ n.primeFactors.card = 2 * 2 ^ (n.primeFactors.card - 1) := by
    conv_lhs => rw [← Nat.sub_add_cancel hk, pow_succ, mul_comm]
  omega

private lemma moebius_rank_indicator {n r : ℕ} (hn : 0 < n) (hr : 0 < r) :
    ∑ d ∈ n.divisors, μ (n / d) * (if r ∣ d then (1 : ℤ) else 0) =
      if r = n then 1 else 0 := by
  by_cases hrn : r ∣ n
  · obtain ⟨m, rfl⟩ := hrn
    have hm : 0 < m := Nat.pos_of_mul_pos_left hn
    have hmul_ite : ∀ d ∈ (r * m).divisors,
        μ (r * m / d) * (if r ∣ d then (1 : ℤ) else 0) =
          if r ∣ d then μ (r * m / d) else 0 := fun d _ ↦ by split_ifs <;> simp
    rw [Finset.sum_congr rfl hmul_ite, ← Finset.sum_filter]
    have hsum : ∑ d ∈ (r * m).divisors.filter (r ∣ ·), μ (r * m / d) =
        ∑ k ∈ m.divisors, μ (m / k) := by
      refine Finset.sum_bij (fun d _ ↦ d / r) ?_ ?_ ?_ ?_
      · intro d hd
        rw [Finset.mem_filter, Nat.mem_divisors] at hd
        obtain ⟨⟨hdvd, _⟩, hrd⟩ := hd
        refine Nat.mem_divisors.mpr ⟨?_, hm.ne'⟩
        obtain ⟨k, rfl⟩ := hrd
        rw [Nat.mul_div_cancel_left k hr]
        exact (mul_dvd_mul_iff_left hr.ne').mp hdvd
      · intro d₁ hd₁ d₂ hd₂ heq
        rw [Finset.mem_filter] at hd₁ hd₂
        rw [← Nat.mul_div_cancel' hd₁.2, ← Nat.mul_div_cancel' hd₂.2, heq]
      · intro k hk
        refine ⟨r * k, ?_, Nat.mul_div_cancel_left k hr⟩
        rw [Finset.mem_filter, Nat.mem_divisors]
        exact ⟨⟨mul_dvd_mul_left r (Nat.dvd_of_mem_divisors hk), hn.ne'⟩, dvd_mul_right r k⟩
      · intro d hd
        rw [Finset.mem_filter] at hd
        obtain ⟨k, rfl⟩ := hd.2
        rw [Nat.mul_div_cancel_left k hr, Nat.mul_div_mul_left m k hr]
    rw [hsum, sum_divisors_moebius_div]
    have hiff : m = 1 ↔ r = r * m := by
      constructor
      · rintro rfl; simp
      · intro h; exact (Nat.eq_of_mul_eq_mul_left hr (by simpa using h)).symm
    simp [hiff]
  · have hne : r ≠ n := fun h ↦ hrn (h ▸ dvd_rfl)
    rw [ite_eq_right hne]
    refine Finset.sum_eq_zero fun d hd ↦ ?_
    have hnd : ¬ r ∣ d := fun h ↦ hrn (h.trans (Nat.dvd_of_mem_divisors hd))
    simp [hnd]

private lemma exists_primitive_prime_of_totient_bound {n : ℕ} (hn : 1 < n) (hn6 : n ≠ 6)
    (hbound : 3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (∏ p ∈ n.primeFactors, p) <
      fib n.totient) :
    ∃ q, q.Prime ∧ q ∣ fib n ∧ ∀ j, 0 < j → j < n → ¬ q ∣ fib j := by
  set E := n.divisors.filter (fun d ↦ μ (n / d) = 1)
  set O := n.divisors.filter (fun d ↦ μ (n / d) = -1)
  set A := ∏ d ∈ E, fib d
  set B := ∏ d ∈ O, fib d
  set R := ∏ p ∈ n.primeFactors, p
  have hn0 : 0 < n := by omega
  have hE_pos : ∀ d ∈ E, 0 < d := fun d hd ↦ Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  have hO_pos : ∀ d ∈ O, 0 < d := fun d hd ↦ Nat.pos_of_mem_divisors (Finset.mem_filter.mp hd).1
  obtain ⟨hE_card, hO_card⟩ := card_moebius_div_eq hn
  have hE_ne : E.Nonempty := Finset.card_pos.mp (by rw [hE_card]; positivity)
  have hO_ne : O.Nonempty := Finset.card_pos.mp (by rw [hO_card]; positivity)
  have hA_pos : 0 < A := Finset.prod_pos fun d hd ↦ fib_pos.mpr (hE_pos d hd)
  have hB_pos : 0 < B := Finset.prod_pos fun d hd ↦ fib_pos.mpr (hO_pos d hd)
  have hR_pos : 0 < R := Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos
  have hsum : ∑ d ∈ E, d = (∑ d ∈ O, d) + n.totient := by
    have h := sum_moebius_div_mul n (fun d ↦ (d : ℤ))
    rw [sum_divisors_moebius_mul_id] at h
    have hcast : ((∑ d ∈ E, d : ℕ) : ℤ) - ((∑ d ∈ O, d : ℕ) : ℤ) = (n.totient : ℤ) := by
      simpa using h.symm
    omega
  have hphi_pos : 0 < n.totient := Nat.totient_pos.mpr hn0
  have hO_sum_pos : 0 < ∑ d ∈ O, d := by
    obtain ⟨x, hx⟩ := hO_ne
    exact lt_of_lt_of_le (hO_pos x hx)
      (Finset.single_le_sum (f := fun d ↦ d) (fun _ _ ↦ Nat.zero_le _) hx)
  have hratio : fib n.totient * B ≤ 3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * A := by
    calc
      fib n.totient * B ≤ fib n.totient * fib (∑ d ∈ O, d) :=
        Nat.mul_le_mul_left _ (fib_prod_bounds hO_ne hO_pos).1
      _ = fib (∑ d ∈ O, d) * fib n.totient := mul_comm _ _
      _ ≤ fib ((∑ d ∈ O, d) + n.totient) := (fib_add_bounds hO_sum_pos hphi_pos).1
      _ = fib (∑ d ∈ E, d) := by rw [hsum]
      _ ≤ 3 ^ (E.card - 1) * A := (fib_prod_bounds hE_ne hE_pos).2
      _ = 3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * A := by rw [hE_card]
  have hRB_lt_A : R * B < A := by
    have hmul : 3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (R * B) <
        3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * A := by
      calc
        3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (R * B)
          = (3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * R) * B := by ring
        _ < fib n.totient * B := Nat.mul_lt_mul_of_pos_right hbound hB_pos
        _ ≤ 3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * A := hratio
    exact Nat.lt_of_mul_lt_mul_left hmul
  have hnot_dvd : ¬ A ∣ R * B := Nat.not_dvd_of_pos_of_lt (mul_pos hR_pos hB_pos) hRB_lt_A
  have hnot_le : ¬ A.factorization ≤ (R * B).factorization := by
    rwa [Nat.factorization_le_iff_dvd hA_pos.ne' (mul_pos hR_pos hB_pos).ne']
  rw [Finsupp.le_def] at hnot_le
  push Not at hnot_le
  obtain ⟨q, hq_lt⟩ := hnot_le
  have hq_pos : 0 < A.factorization q := lt_of_le_of_lt (Nat.zero_le _) hq_lt
  have hq_prime : q.Prime := Nat.prime_of_mem_primeFactors (Finsupp.mem_support_iff.mpr hq_pos.ne')
  have hq_dvd_A : q ∣ A := (hq_prime.dvd_iff_one_le_factorization hA_pos.ne').mpr hq_pos
  have hq_dvd_fib : q ∣ fib n := by
    obtain ⟨d, hd, hqd⟩ := hq_prime.prime.exists_mem_finset_dvd hq_dvd_A
    exact hqd.trans (fib_dvd d n (Nat.dvd_of_mem_divisors (Finset.mem_filter.mp hd).1))
  refine ⟨q, hq_prime, hq_dvd_fib, fun j hj hjlt hqj ↦ ?_⟩
  choose ranks hrpos hrank using
    fun e : ℕ ↦ exists_dvd_fib_iff (d := q ^ e) (pow_ne_zero e hq_prime.ne_zero)
  set M := (fib n).factorization q
  have hfac_eq : ∀ d ∈ n.divisors, ((fib d).factorization q : ℤ) =
      ∑ e ∈ Finset.Icc 1 M, if ranks e ∣ d then (1 : ℤ) else 0 := by
    intro d hd
    have hd_pos : 0 < d := Nat.pos_of_mem_divisors hd
    have hle : (fib d).factorization q ≤ M :=
      (Nat.factorization_le_iff_dvd (fib_pos.mpr hd_pos).ne' (fib_pos.mpr hn0).ne').mpr
        (fib_dvd d n (Nat.dvd_of_mem_divisors hd)) q
    have hcongr : ∀ e ∈ Finset.Icc 1 M,
        (if ranks e ∣ d then (1 : ℤ) else 0) =
        (if e ≤ (fib d).factorization q then (1 : ℤ) else 0) := by
      intro e _
      have hiff : ranks e ∣ d ↔ e ≤ (fib d).factorization q :=
        (hrank e d).symm.trans (hq_prime.pow_dvd_iff_le_factorization (fib_pos.mpr hd_pos).ne')
      simp [hiff]
    rw [Finset.sum_congr rfl hcongr, ← Finset.sum_filter]
    have hfilt : (Finset.Icc 1 M).filter (· ≤ (fib d).factorization q) =
        Finset.Icc 1 ((fib d).factorization q) := by
      ext e
      simp only [Finset.mem_filter, Finset.mem_Icc]
      omega
    rw [hfilt]
    simp
  have hA_val : (A.factorization q : ℤ) = ∑ d ∈ E, ((fib d).factorization q : ℤ) := by
    rw [Nat.factorization_prod_apply (fun d hd ↦ (fib_pos.mpr (hE_pos d hd)).ne'), Nat.cast_sum]
  have hB_val : (B.factorization q : ℤ) = ∑ d ∈ O, ((fib d).factorization q : ℤ) := by
    rw [Nat.factorization_prod_apply (fun d hd ↦ (fib_pos.mpr (hO_pos d hd)).ne'), Nat.cast_sum]
  have hdiff : (A.factorization q : ℤ) - (B.factorization q : ℤ) =
      ∑ e ∈ Finset.Icc 1 M, if ranks e = n then (1 : ℤ) else 0 := by
    rw [hA_val, hB_val, ← sum_moebius_div_mul]
    calc
      ∑ d ∈ n.divisors, μ (n / d) * ((fib d).factorization q : ℤ)
        = ∑ d ∈ n.divisors, μ (n / d) *
            ∑ e ∈ Finset.Icc 1 M, (if ranks e ∣ d then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun d hd ↦ by rw [hfac_eq d hd]
      _ = ∑ d ∈ n.divisors, ∑ e ∈ Finset.Icc 1 M,
            μ (n / d) * (if ranks e ∣ d then (1 : ℤ) else 0) :=
          Finset.sum_congr rfl fun _ _ ↦ Finset.mul_sum _ _ _
      _ = ∑ e ∈ Finset.Icc 1 M, ∑ d ∈ n.divisors,
            μ (n / d) * (if ranks e ∣ d then (1 : ℤ) else 0) := Finset.sum_comm
      _ = ∑ e ∈ Finset.Icc 1 M, if ranks e = n then (1 : ℤ) else 0 :=
          Finset.sum_congr rfl fun e _ ↦ moebius_rank_indicator hn0 (hrpos e)
  have hrlt : ranks 1 < n := by
    have h1 : ranks 1 ∣ j := (hrank 1 j).mp (by simpa using hqj)
    exact (Nat.le_of_dvd hj h1).trans_lt hjlt
  obtain ⟨hdvd_n, hinj⟩ := prime_power_rank_dvd_and_unique hq_prime hn6 hrpos hrank hrlt
  rw [Nat.factorization_mul hR_pos.ne' hB_pos.ne', Finsupp.add_apply] at hq_lt
  by_cases hhit : ∃ e ∈ Finset.Icc 1 M, ranks e = n
  · obtain ⟨e, he, hre⟩ := hhit
    have he_pos : 0 < e := (Finset.mem_Icc.mp he).1
    have hsum_eq : (∑ i ∈ Finset.Icc 1 M, if ranks i = n then (1 : ℤ) else 0) = 1 := by
      rw [Finset.sum_eq_single e]
      · simp [hre]
      · intro i hi hne
        have hi_pos : 0 < i := (Finset.mem_Icc.mp hi).1
        rw [ite_eq_right fun hri ↦ hne (hinj i e hi_pos he_pos hri hre)]
      · intro h; exact (h he).elim
    have hq_dvd_R : q ∣ R :=
      Finset.dvd_prod_of_mem id (Nat.mem_primeFactors.mpr ⟨hq_prime, hdvd_n e he_pos hre, hn0.ne'⟩)
    have hqR : 1 ≤ R.factorization q :=
      (hq_prime.dvd_iff_one_le_factorization hR_pos.ne').mp hq_dvd_R
    omega
  · have hsum_zero : (∑ i ∈ Finset.Icc 1 M, if ranks i = n then (1 : ℤ) else 0) = 0 :=
      Finset.sum_eq_zero fun i hi ↦ ite_eq_right fun hri ↦ hhit ⟨i, hi, hri⟩
    omega

/-! ### Growth bounds and small indices -/

private lemma fib_sq_le_fib_two_mul (d : ℕ) : fib d ^ 2 ≤ fib (2 * d) := by
  cases d with
  | zero => simp
  | succ d =>
    rw [show 2 * (d + 1) = d + (d + 1) + 1 by omega, fib_add, pow_two]
    exact (Nat.mul_le_mul_left _ (fib_mono (Nat.le_succ _))).trans (Nat.le_add_left _ _)

private lemma mul_lt_fib_mono {c m n : ℕ} (hm : 2 ≤ m) (h : c * m < fib m) (hmn : m ≤ n) :
    c * n < fib n := by
  induction hmn with
  | refl => exact h
  | @step b hmb ih =>
    have hb : 2 ≤ b := hm.trans hmb
    obtain ⟨b, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : b ≠ 0)
    have ih' : c * (b + 1) < fib (b + 1) := ih
    have hc : c < fib b := by
      by_contra hle
      push Not at hle
      have h1 : fib (b + 1) ≤ 2 * fib b := fib_succ_le_two_mul (by omega)
      have h2 : 2 * fib b ≤ 2 * c := Nat.mul_le_mul_left 2 hle
      have h3 : 2 * c ≤ c * (b + 1) := by rw [mul_comm]; exact Nat.mul_le_mul_left c hb
      omega
    calc
      c * (b + 2) = c * (b + 1) + c := by ring
      _ < fib (b + 1) + fib b := Nat.add_lt_add_of_lt_of_le ih' hc.le
      _ = fib (b + 2) := by rw [fib_add_two, add_comm]

private lemma add_one_lt_fib {m : ℕ} (hm : 6 ≤ m) : m + 1 < fib m := by
  induction hm with
  | refl => norm_num
  | @step k hk ih =>
    have hk6 : 6 ≤ k := hk
    calc
      k + 1 + 1 < fib k + 1 := Nat.add_lt_add_right ih 1
      _ ≤ fib k + fib (k - 1) := Nat.add_le_add_left (fib_pos.mpr (by omega)) _
      _ = fib (k + 1) := by rw [add_comm, ← fib_add_one (by omega)]

private lemma cyclotomic_binary_baseline {k : ℕ} (hk : 4 ≤ k) :
    3 ^ (2 ^ (k - 1) - 1) * 2 ^ k * (3 * 2 ^ k) < fib (3 * 2 ^ k) := by
  induction hk with
  | refl => norm_num
  | @step k hk ih =>
    have hk4 : 4 ≤ k := hk
    set r := 2 ^ k
    set d := 3 * r
    set a := 3 ^ (2 ^ (k - 1) - 1)
    set t := r * d
    have hr : 2 ≤ r := by
      calc 2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ k := Nat.pow_le_pow_right (by decide) (by omega)
    have ht : 12 ≤ t := by
      dsimp [t, d]
      nlinarith
    have hlt : a * t < fib d := by
      simpa [t, mul_assoc] using ih
    have hexp : 2 ^ (k + 1 - 1) - 1 = 2 * (2 ^ (k - 1) - 1) + 1 := by
      have hk1 : 1 ≤ 2 ^ (k - 1) := Nat.one_le_pow _ _ two_pos
      have hpow : 2 ^ (k + 1 - 1) = 2 * 2 ^ (k - 1) := by
        rw [Nat.add_sub_cancel]
        conv_lhs => rw [show k = (k - 1) + 1 by omega, pow_succ, mul_comm]
      omega
    have ha : 3 ^ (2 ^ (k + 1 - 1) - 1) = 3 * a ^ 2 := by
      rw [hexp, pow_succ, mul_comm _ 3, pow_mul']
    have hr' : 2 ^ (k + 1) = 2 * r := by rw [pow_succ, mul_comm]
    have hd' : 3 * 2 ^ (k + 1) = 2 * d := by rw [hr']; ring
    rw [hd', ha, hr']
    calc
      3 * a ^ 2 * (2 * r) * (2 * d) = a ^ 2 * (12 * t) := by dsimp [t]; ring
      _ ≤ a ^ 2 * (t * t) := Nat.mul_le_mul_left _ (Nat.mul_le_mul_right t ht)
      _ = (a * t) ^ 2 := by ring
      _ < fib d ^ 2 := Nat.pow_lt_pow_left hlt two_ne_zero
      _ ≤ fib (2 * d) := fib_sq_le_fib_two_mul d

private lemma prod_primeFactors_le (n : ℕ) :
    ∏ p ∈ n.primeFactors, p ≤ 2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
  calc
    ∏ p ∈ n.primeFactors, p ≤ ∏ p ∈ n.primeFactors, (2 * (p - 1)) := by
      refine Finset.prod_le_prod fun p hp ↦ ?_
      have hp2 := (Nat.prime_of_mem_primeFactors hp).two_le
      omega
    _ = 2 ^ n.primeFactors.card * ∏ p ∈ n.primeFactors, (p - 1) := by
      rw [Finset.prod_mul_distrib, Finset.prod_const]

private lemma prod_primeFactors_sub_one_le_totient {n : ℕ} (hn : n ≠ 0) :
    ∏ p ∈ n.primeFactors, (p - 1) ≤ n.totient := by
  rw [Nat.totient_eq_div_primeFactors_mul]
  have hpos : 0 < n / ∏ p ∈ n.primeFactors, p :=
    Nat.div_pos (Nat.le_of_dvd (Nat.pos_of_ne_zero hn) (Nat.prod_primeFactors_dvd n))
      (Finset.prod_pos fun p hp ↦ (Nat.prime_of_mem_primeFactors hp).pos)
  exact Nat.le_mul_of_pos_left _ hpos

private lemma pow_two_le_list_prod_sub_one : ∀ {l : List ℕ},
    (∀ q ∈ l, 3 ≤ q) → 2 ^ l.length ≤ (l.map (· - 1)).prod
  | [], _ => by simp
  | q :: qs, h => by
    simp only [List.length_cons, List.map_cons, List.prod_cons, pow_succ, mul_comm _ 2]
    exact Nat.mul_le_mul (by have := h q (by simp); omega)
      (pow_two_le_list_prod_sub_one fun r hr ↦ h r (List.mem_cons_of_mem q hr))

private lemma three_mul_two_pow_le_prod_sub_one {s : Finset ℕ}
    (hprime : ∀ p ∈ s, p.Prime) (hcard : 4 ≤ s.card) :
    3 * 2 ^ s.card ≤ ∏ p ∈ s, (p - 1) := by
  let l := s.sort (· ≤ ·)
  have hlen : 4 ≤ l.length := by simpa [l] using hcard
  have hprod : ∏ p ∈ s, (p - 1) = (l.map (· - 1)).prod := by
    change (s.val.map (· - 1)).prod = _
    rw [← s.sort_eq (· ≤ ·), Multiset.map_coe, Multiset.prod_coe]
  have hsorted : l.Pairwise (· < ·) := by
    have hle := s.pairwise_sort (· ≤ ·)
    have hnd := s.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have hl_prime : ∀ p ∈ l, p.Prime := fun p hp ↦ hprime p ((s.mem_sort (· ≤ ·)).mp hp)
  rw [hprod, show s.card = l.length by simp [l]]
  match l with
  | [] | [_] | [_, _] | [_, _, _] => simp at hlen
  | a :: b :: c :: d :: rest =>
    have ha : a.Prime := hl_prime a (by simp)
    have hb : b.Prime := hl_prime b (by simp)
    have hc : c.Prime := hl_prime c (by simp)
    have hd : d.Prime := hl_prime d (by simp)
    simp only [List.pairwise_cons, List.mem_cons, forall_eq_or_imp] at hsorted
    obtain ⟨⟨hab, _, _, _⟩, ⟨hbc, _, _⟩, ⟨hcd, _⟩, ⟨hd_rest, _⟩⟩ := hsorted
    have ha2 : 2 ≤ a := ha.two_le
    have hb3 : 3 ≤ b := by omega
    have hc5 : 5 ≤ c := by
      have : c ≠ 4 := fun h ↦ by subst h; norm_num at hc
      omega
    have hd7 : 7 ≤ d := by
      have : d ≠ 6 := fun h ↦ by subst h; norm_num at hd
      omega
    have hrest : 2 ^ rest.length ≤ (rest.map (· - 1)).prod :=
      pow_two_le_list_prod_sub_one fun q hq ↦ by have := hd_rest q hq; omega
    simp only [List.length_cons, List.map_cons, List.prod_cons]
    have hpow : 3 * 2 ^ (rest.length + 1 + 1 + 1 + 1) = 1 * (2 * (4 * (6 * 2 ^ rest.length))) := by
      ring
    rw [hpow]
    exact Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega)
      (Nat.mul_le_mul (by omega) (Nat.mul_le_mul (by omega) hrest)))

private lemma totient_bound_of_ge_four_primeFactors {n : ℕ} (hn : n ≠ 0)
    (hk : 4 ≤ n.primeFactors.card) :
    3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (∏ p ∈ n.primeFactors, p) < fib n.totient := by
  set k := n.primeFactors.card
  have hphi : 3 * 2 ^ k ≤ n.totient :=
    (three_mul_two_pow_le_prod_sub_one (fun _ h ↦ Nat.prime_of_mem_primeFactors h) hk).trans
      (prod_primeFactors_sub_one_le_totient hn)
  have h2le : 2 ≤ 3 * 2 ^ k := by
    have : 1 ≤ 2 ^ k := Nat.one_le_pow _ _ two_pos
    omega
  calc
    3 ^ (2 ^ (k - 1) - 1) * (∏ p ∈ n.primeFactors, p)
      ≤ 3 ^ (2 ^ (k - 1) - 1) * (2 ^ k * ∏ p ∈ n.primeFactors, (p - 1)) :=
        Nat.mul_le_mul_left _ (prod_primeFactors_le n)
    _ ≤ 3 ^ (2 ^ (k - 1) - 1) * (2 ^ k * n.totient) :=
        Nat.mul_le_mul_left _ (Nat.mul_le_mul_left _ (prod_primeFactors_sub_one_le_totient hn))
    _ = (3 ^ (2 ^ (k - 1) - 1) * 2 ^ k) * n.totient := by ring
    _ < fib n.totient := mul_lt_fib_mono h2le (cyclotomic_binary_baseline hk) hphi

private lemma totient_bound_of_card_one {n : ℕ} (hn : 3 ≤ n) (hc : n.primeFactors.card = 1)
    (hnot : n ∉ ({3, 4, 5, 6, 10, 12, 14, 15, 18, 20, 22, 30, 42} : Finset ℕ)) :
    3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (∏ p ∈ n.primeFactors, p) < fib n.totient := by
  rw [hc]
  simp only [Nat.sub_self, pow_zero, one_mul]
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hp_eq]; simp)
  rw [hp_eq, Finset.prod_singleton]
  have hn_eq : n = p ^ n.factorization p := by
    have h := Nat.prod_primeFactors_pow_factorization (by omega : n ≠ 0)
    rw [hp_eq, Finset.prod_singleton] at h
    exact h
  have ha : 1 ≤ n.factorization p := by
    have : p ∈ n.primeFactors := by rw [hp_eq]; simp
    exact Nat.pos_of_ne_zero (Finsupp.mem_support_iff.mp this)
  have hphi : n.totient = p ^ (n.factorization p - 1) * (p - 1) := by
    conv_lhs => rw [hn_eq]
    exact Nat.totient_prime_pow hp ha
  by_cases hp7 : 7 ≤ p
  · have hle : p - 1 ≤ n.totient := by
      rw [hphi]
      exact Nat.le_mul_of_pos_left _ (pow_pos hp.pos _)
    calc
      p = (p - 1) + 1 := by omega
      _ < fib (p - 1) := add_one_lt_fib (by omega)
      _ ≤ fib n.totient := fib_mono hle
  · have hp_le : p ≤ 6 := by omega
    have hp2 : 2 ≤ p := hp.two_le
    interval_cases p
    · have ha3 : 3 ≤ n.factorization 2 := by
        by_contra hlt
        have : n.factorization 2 ≤ 2 := by omega
        interval_cases n.factorization 2
        · omega
        · simp [hn_eq] at hnot
      have h4 : 4 ≤ n.totient := by
        rw [hphi]
        calc 4 = 2 ^ 2 * 1 := by norm_num
        _ ≤ 2 ^ (n.factorization 2 - 1) * (2 - 1) :=
          Nat.mul_le_mul_right 1 (Nat.pow_le_pow_right (by decide) (by omega))
      exact lt_of_lt_of_le (by norm_num : 2 < fib 4) (fib_mono h4)
    · have ha2 : 2 ≤ n.factorization 3 := by
        by_contra hlt
        have : n.factorization 3 = 1 := by omega
        rw [this] at hn_eq
        simp [hn_eq] at hnot
      have h6 : 6 ≤ n.totient := by
        rw [hphi]
        calc 6 = 3 ^ 1 * 2 := by norm_num
        _ ≤ 3 ^ (n.factorization 3 - 1) * (3 - 1) :=
          Nat.mul_le_mul_right 2 (Nat.pow_le_pow_right (by decide) (by omega))
      exact lt_of_lt_of_le (by norm_num : 3 < fib 6) (fib_mono h6)
    · norm_num at hp
    · have ha2 : 2 ≤ n.factorization 5 := by
        by_contra hlt
        have : n.factorization 5 = 1 := by omega
        rw [this] at hn_eq
        simp [hn_eq] at hnot
      have h20 : 20 ≤ n.totient := by
        rw [hphi]
        calc 20 = 5 ^ 1 * 4 := by norm_num
        _ ≤ 5 ^ (n.factorization 5 - 1) * (5 - 1) :=
          Nat.mul_le_mul_right 4 (Nat.pow_le_pow_right (by decide) (by omega))
      exact lt_of_lt_of_le (by norm_num : 5 < fib 20) (fib_mono h20)
    · norm_num at hp

private lemma totient_bound_of_card_two {n : ℕ} (hn : 3 ≤ n) (hc : n.primeFactors.card = 2)
    (hnot : n ∉ ({3, 4, 5, 6, 10, 12, 14, 15, 18, 20, 22, 30, 42} : Finset ℕ)) :
    3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (∏ p ∈ n.primeFactors, p) < fib n.totient := by
  obtain ⟨p, q, hpq, hset⟩ := Finset.card_eq_two.mp hc
  wlog hlt : p < q generalizing p q
  · exact this q p hpq.symm (by rw [hset, Finset.pair_comm])
      (lt_of_le_of_ne (not_lt.mp hlt) hpq.symm)
  have hp : p.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hq : q.Prime := Nat.prime_of_mem_primeFactors (by rw [hset]; simp)
  have hR : ∏ x ∈ n.primeFactors, x = p * q := by rw [hset, Finset.prod_pair hpq]
  have hpred : ∏ x ∈ n.primeFactors, (x - 1) = (p - 1) * (q - 1) := by
    rw [hset, Finset.prod_pair hpq]
  set b := n / (p * q)
  have hb_pos : 0 < b :=
    Nat.div_pos (Nat.le_of_dvd (by omega) (hR ▸ Nat.prod_primeFactors_dvd n))
      (mul_pos hp.pos hq.pos)
  have hn_eq : n = b * (p * q) := by
    dsimp [b]
    rw [← hR, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)]
  have hphi : n.totient = b * ((p - 1) * (q - 1)) := by
    rw [Nat.totient_eq_div_primeFactors_mul, hR, hpred]
  have hp2 : 2 ≤ p := hp.two_le
  have hq3 : 3 ≤ q := by omega
  rw [hc, hR]
  norm_num only
  by_cases hphi12 : 12 ≤ n.totient
  · have hle : p * q ≤ 3 * ((p - 1) * (q - 1)) := by
      have h1 : p ≤ 2 * (p - 1) := by omega
      have h2 : 2 * q ≤ 3 * (q - 1) := by omega
      nlinarith
    calc
      3 * (p * q) ≤ 3 * (3 * ((p - 1) * (q - 1))) := Nat.mul_le_mul_left 3 hle
      _ ≤ 9 * (b * ((p - 1) * (q - 1))) := by nlinarith
      _ = 9 * n.totient := by rw [hphi]
      _ < fib n.totient := mul_lt_fib_mono (by decide : 2 ≤ 12) (by norm_num) hphi12
  · push Not at hphi12
    have hprod_le : (p - 1) * (q - 1) ≤ 11 := by
      have : (p - 1) * (q - 1) ≤ b * ((p - 1) * (q - 1)) := Nat.le_mul_of_pos_left _ hb_pos
      omega
    have hp_le : p ≤ 3 := by
      by_contra hp4
      have hp5 : 5 ≤ p := by
        have : p ≠ 4 := fun h ↦ by subst h; norm_num at hp
        omega
      have hq7 : 7 ≤ q := by
        have : q ≠ 6 := fun h ↦ by subst h; norm_num at hq
        omega
      have hp1 : 4 ≤ p - 1 := by omega
      have hq1 : 6 ≤ q - 1 := by omega
      nlinarith
    interval_cases p
    · have hq_le : q ≤ 12 := by omega
      interval_cases q
      · have hb_le : b ≤ 5 := by omega
        interval_cases b <;> first | (simp [hn_eq] at hnot; done) | (rw [hphi]; norm_num)
      · norm_num at hq
      · have hb_le : b ≤ 2 := by omega
        interval_cases b <;> simp [hn_eq] at hnot
      · norm_num at hq
      · have hb1 : b = 1 := by omega
        rw [hb1] at hn_eq; simp [hn_eq] at hnot
      · norm_num at hq
      · norm_num at hq
      · norm_num at hq
      · have hb1 : b = 1 := by omega
        rw [hb1] at hn_eq; simp [hn_eq] at hnot
      · norm_num at hq
    · have hq_le : q ≤ 6 := by omega
      interval_cases q
      · norm_num at hq
      · have hb1 : b = 1 := by omega
        rw [hb1] at hn_eq; simp [hn_eq] at hnot
      · norm_num at hq

private lemma totient_bound_of_card_three {n : ℕ} (hn : 3 ≤ n) (hc : n.primeFactors.card = 3)
    (hnot : n ∉ ({3, 4, 5, 6, 10, 12, 14, 15, 18, 20, 22, 30, 42} : Finset ℕ)) :
    3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (∏ p ∈ n.primeFactors, p) < fib n.totient := by
  let l := n.primeFactors.sort (· ≤ ·)
  have hlen : l.length = 3 := by simpa [l] using hc
  have hsorted : l.Pairwise (· < ·) := by
    have hle := n.primeFactors.pairwise_sort (· ≤ ·)
    have hnd := n.primeFactors.sort_nodup (· ≤ ·)
    exact (hle.and hnd).imp fun ⟨h1, h2⟩ ↦ lt_of_le_of_ne h1 h2
  have hl_prime : ∀ p ∈ l, p.Prime := fun p hp ↦
    Nat.prime_of_mem_primeFactors ((n.primeFactors.mem_sort (· ≤ ·)).mp hp)
  have hl_set : l.toFinset = n.primeFactors := by
    ext x
    simp [l]
  match hl : l with
  | [p, q, r] =>
    have hp : p.Prime := hl_prime p (by simp)
    have hq : q.Prime := hl_prime q (by simp)
    have hr : r.Prime := hl_prime r (by simp)
    simp only [List.pairwise_cons, List.mem_cons, List.not_mem_nil, or_false, forall_eq_or_imp,
      forall_eq] at hsorted
    obtain ⟨⟨hpq, hpr⟩, hqr, _⟩ := hsorted
    have hset : n.primeFactors = {p, q, r} := by
      rw [← hl_set]
      simp
    have hR : ∏ x ∈ n.primeFactors, x = p * q * r := by
      rw [hset, Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega), mul_assoc]
    have hpred : ∏ x ∈ n.primeFactors, (x - 1) = (p - 1) * (q - 1) * (r - 1) := by
      rw [hset, Finset.prod_insert (by simp; omega), Finset.prod_pair (by omega), mul_assoc]
    set b := n / (p * q * r)
    have hb_pos : 0 < b :=
      Nat.div_pos (Nat.le_of_dvd (by omega) (hR ▸ Nat.prod_primeFactors_dvd n))
        (mul_pos (mul_pos hp.pos hq.pos) hr.pos)
    have hn_eq : n = b * (p * q * r) := by
      dsimp [b]
      rw [← hR, Nat.div_mul_cancel (Nat.prod_primeFactors_dvd n)]
    have hphi : n.totient = b * ((p - 1) * (q - 1) * (r - 1)) := by
      rw [Nat.totient_eq_div_primeFactors_mul, hR, hpred]
    have hp2 : 2 ≤ p := hp.two_le
    have hq3 : 3 ≤ q := by omega
    have hr5 : 5 ≤ r := by
      have : r ≠ 4 := fun h ↦ by subst h; norm_num at hr
      omega
    rw [hc, hR]
    norm_num only
    by_cases hphi18 : 18 ≤ n.totient
    · have hle : p * q * r ≤ 4 * ((p - 1) * (q - 1) * (r - 1)) := by
        have h1 : p ≤ 2 * (p - 1) := by omega
        have h2 : 2 * q ≤ 3 * (q - 1) := by omega
        have h3 : 4 * r ≤ 5 * (r - 1) := by omega
        have h123 : 8 * (p * q * r) ≤ 30 * ((p - 1) * (q - 1) * (r - 1)) := by
          calc
            8 * (p * q * r) = (p * (2 * q)) * (4 * r) := by ring
            _ ≤ (2 * (p - 1) * (3 * (q - 1))) * (5 * (r - 1)) :=
              Nat.mul_le_mul (Nat.mul_le_mul h1 h2) h3
            _ = 30 * ((p - 1) * (q - 1) * (r - 1)) := by ring
        omega
      calc
        27 * (p * q * r) ≤ 27 * (4 * ((p - 1) * (q - 1) * (r - 1))) := Nat.mul_le_mul_left 27 hle
        _ ≤ 108 * (b * ((p - 1) * (q - 1) * (r - 1))) := by nlinarith
        _ = 108 * n.totient := by rw [hphi]
        _ < fib n.totient := mul_lt_fib_mono (by decide : 2 ≤ 18) (by norm_num) hphi18
    · push Not at hphi18
      have hprod_le : (p - 1) * (q - 1) * (r - 1) ≤ 17 := by
        have : (p - 1) * (q - 1) * (r - 1) ≤ b * ((p - 1) * (q - 1) * (r - 1)) :=
          Nat.le_mul_of_pos_left _ hb_pos
        omega
      have hp_eq : p = 2 := by
        by_contra hp3
        have hq5 : 5 ≤ q := by
          have : q ≠ 4 := fun h ↦ by subst h; norm_num at hq
          omega
        have hr7 : 7 ≤ r := by
          have : r ≠ 6 := fun h ↦ by subst h; norm_num at hr
          omega
        have h48 : 2 * 4 * 6 ≤ (p - 1) * (q - 1) * (r - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        omega
      subst hp_eq
      have hq_eq : q = 3 := by
        by_contra hq4
        have hq5 : 5 ≤ q := by
          have : q ≠ 4 := fun h ↦ by subst h; norm_num at hq
          omega
        have hr7 : 7 ≤ r := by
          have : r ≠ 6 := fun h ↦ by subst h; norm_num at hr
          omega
        have h24 : 1 * 4 * 6 ≤ (2 - 1) * (q - 1) * (r - 1) :=
          Nat.mul_le_mul (Nat.mul_le_mul (by omega) (by omega)) (by omega)
        omega
      subst hq_eq
      have hr_le : r ≤ 9 := by omega
      interval_cases r
      · have hb_le : b ≤ 2 := by omega
        interval_cases b <;> first | (simp [hn_eq] at hnot; done) | (rw [hphi]; norm_num)
      · norm_num at hr
      · have hb1 : b = 1 := by omega
        rw [hb1] at hn_eq; simp [hn_eq] at hnot
      · norm_num at hr
      · norm_num at hr
  | [] | [_] | [_, _] | _ :: _ :: _ :: _ :: _ => simp at hlen

private lemma totient_bound_of_not_small {n : ℕ} (hn : 3 ≤ n)
    (hnot : n ∉ ({3, 4, 5, 6, 10, 12, 14, 15, 18, 20, 22, 30, 42} : Finset ℕ)) :
    3 ^ (2 ^ (n.primeFactors.card - 1) - 1) * (∏ p ∈ n.primeFactors, p) < fib n.totient := by
  have hk_pos : 1 ≤ n.primeFactors.card := by
    obtain ⟨p, hp, hpn⟩ := Nat.exists_prime_and_dvd (by omega : n ≠ 1)
    exact Finset.card_pos.mpr ⟨p, Nat.mem_primeFactors.mpr ⟨hp, hpn, by omega⟩⟩
  by_cases hk4 : 4 ≤ n.primeFactors.card
  · exact totient_bound_of_ge_four_primeFactors (by omega) hk4
  · have hcases : n.primeFactors.card = 1 ∨ n.primeFactors.card = 2 ∨ n.primeFactors.card = 3 := by
      omega
    rcases hcases with hc | hc | hc
    · exact totient_bound_of_card_one hn hc hnot
    · exact totient_bound_of_card_two hn hc hnot
    · exact totient_bound_of_card_three hn hc hnot

private lemma exists_primitive_of_witness {n q : ℕ} (hq : q.Prime) (hdvd : q ∣ fib n)
    (hproper : ∀ d ∈ n.properDivisors, ¬ q ∣ fib d) :
    ∃ p, p.Prime ∧ p ∣ fib n ∧ ∀ m, 0 < m → m < n → ¬ p ∣ fib m := by
  refine ⟨q, hq, hdvd, fun m hm hmn hqm ↦ ?_⟩
  have hg_dvd : q ∣ fib (n.gcd m) := by
    rw [fib_gcd]
    exact Nat.dvd_gcd hdvd hqm
  have hg_mem : n.gcd m ∈ n.properDivisors :=
    Nat.mem_properDivisors.mpr ⟨Nat.gcd_dvd_left n m, (Nat.gcd_le_right n hm).trans_lt hmn⟩
  exact hproper _ hg_mem hg_dvd

/-! ### Carmichael's theorem -/

/-- **Carmichael's theorem** for Fibonacci numbers: every Fibonacci number `Nat.fib n` with
`n ≥ 3` and `n ≠ 6, 12` has a primitive prime divisor, i.e., a prime `p ∣ Nat.fib n` that divides
no earlier positive-index Fibonacci number `Nat.fib m` (`0 < m < n`). -/
theorem exists_primitive_prime_dvd_fib {n : ℕ} (hn : 3 ≤ n) (hn6 : n ≠ 6) (hn12 : n ≠ 12) :
    ∃ p, p.Prime ∧ p ∣ fib n ∧ ∀ m, 0 < m → m < n → ¬ p ∣ fib m := by
  by_cases hsmall : n ∈ ({3, 4, 5, 6, 10, 12, 14, 15, 18, 20, 22, 30, 42} : Finset ℕ)
  · simp only [Finset.mem_insert, Finset.mem_singleton] at hsmall
    rcases hsmall with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact exists_primitive_of_witness (q := 2) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 3) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 5) (by norm_num) (by norm_num) (by decide)
    · exact (hn6 rfl).elim
    · exact exists_primitive_of_witness (q := 11) (by norm_num) (by norm_num) (by decide)
    · exact (hn12 rfl).elim
    · exact exists_primitive_of_witness (q := 29) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 61) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 19) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 41) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 199) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 31) (by norm_num) (by norm_num) (by decide)
    · exact exists_primitive_of_witness (q := 211) (by norm_num) (by norm_num) (by decide)
  · exact exists_primitive_prime_of_totient_bound (by omega) hn6
      (totient_bound_of_not_small hn hsmall)

/-- **Carmichael's theorem** for Fibonacci numbers: for a positive index `n`, `Nat.fib n` has a
primitive prime divisor if and only if `n ∉ {1, 2, 6, 12}`. -/
theorem exists_primitive_prime_dvd_fib_iff {n : ℕ} (hn : 0 < n) :
    (∃ p, p.Prime ∧ p ∣ fib n ∧ ∀ m, 0 < m → m < n → ¬ p ∣ fib m) ↔
      n ≠ 1 ∧ n ≠ 2 ∧ n ≠ 6 ∧ n ≠ 12 := by
  constructor
  · rintro ⟨p, hp, hdiv, hprim⟩
    refine ⟨?_, ?_, ?_, ?_⟩
    · rintro rfl; exact hp.not_dvd_one (by simpa using hdiv)
    · rintro rfl; exact hp.not_dvd_one (by simpa using hdiv)
    · rintro rfl
      have h2 : p ∣ 2 ^ 3 := by simpa [show fib 6 = 2 ^ 3 by norm_num] using hdiv
      have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h2)
      subst hp2
      exact hprim 3 (by decide) (by decide) (by norm_num)
    · rintro rfl
      have h12 : p ∣ 2 ^ 4 * 3 ^ 2 := by
        simpa [show fib 12 = 2 ^ 4 * 3 ^ 2 by norm_num] using hdiv
      rcases hp.dvd_mul.mp h12 with h2 | h3
      · have hp2 : p = 2 := (Nat.prime_dvd_prime_iff_eq hp prime_two).mp (hp.dvd_of_dvd_pow h2)
        subst hp2
        exact hprim 3 (by decide) (by decide) (by norm_num)
      · have hp3 : p = 3 := (Nat.prime_dvd_prime_iff_eq hp prime_three).mp (hp.dvd_of_dvd_pow h3)
        subst hp3
        exact hprim 4 (by decide) (by decide) (by norm_num)
  · rintro ⟨h1, h2, h6, h12⟩
    exact exists_primitive_prime_dvd_fib (by omega) h6 h12

end Nat
