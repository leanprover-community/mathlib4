/-
Copyright (c) 2024 Colin Jones. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Colin Jones
-/
module

public import Mathlib.NumberTheory.Divisors
public import Mathlib.Tactic.NormNum

import Mathlib.Algebra.Order.Field.Basic
import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Tactic.NormNum.Prime

/-!
# Factorisation properties of natural numbers

This file defines abundant, pseudoperfect, deficient, and weird numbers and formalizes their
relations with prime and perfect numbers.

## Main Definitions

* `Nat.Abundant`: a natural number `n` is _abundant_ if the sum of its proper divisors is greater
  than `n`
* `Nat.Pseudoperfect`: a natural number `n` is _pseudoperfect_ if the sum of a subset of its proper
  divisors equals `n`
* `Nat.Deficient`: a natural number `n` is _deficient_ if the sum of its proper divisors is less
  than `n`
* `Nat.Weird`: a natural number is _weird_ if it is abundant but not pseudoperfect

## Main Results

* `Nat.deficient_or_perfect_or_abundant`: A positive natural number is either deficient,
  perfect, or abundant.
* `Nat.Prime.deficient`: All prime natural numbers are deficient.
* `Nat.infinite_deficient`: There are infinitely many deficient numbers.
* `Nat.Prime.deficient_pow`: Any natural number power of a prime is deficient.
* `Nat.Pseudoperfect.of_dvd`: Any nonzero multiple of a pseudoperfect number is pseudoperfect.

## Implementation notes

* Zero is not included in any of the definitions and these definitions only apply to natural
  numbers greater than zero.

## References

* [R. W. Prielipp, *PERFECT NUMBERS, ABUNDANT NUMBERS, AND DEFICIENT NUMBERS*][Prielipp1970]

## Tags

abundant, deficient, weird, pseudoperfect
-/

@[expose] public section

open Finset

namespace Nat

variable {n m p : ℕ}

/-- `n : ℕ` is _abundant_ if the sum of the proper divisors of `n` is greater than `n`. -/
@[oeis A005101]
def Abundant (n : ℕ) : Prop := n < ∑ i ∈ properDivisors n, i
deriving Decidable

/-- `n : ℕ` is _deficient_ if the sum of the proper divisors of `n` is less than `n`. -/
@[oeis A005100]
def Deficient (n : ℕ) : Prop := ∑ i ∈ properDivisors n, i < n
deriving Decidable

/-- A positive natural number `n` is _pseudoperfect_ if there exists a subset of the proper
  divisors of `n` such that the sum of that subset is equal to `n`. -/
@[oeis A005835]
def Pseudoperfect (n : ℕ) : Prop :=
  0 < n ∧ ∃ s ⊆ properDivisors n, ∑ i ∈ s, i = n
deriving Decidable

/-- `n : ℕ` is a _weird_ number if and only if it is abundant but not pseudoperfect. -/
@[oeis A006037]
def Weird (n : ℕ) : Prop := Abundant n ∧ ¬ Pseudoperfect n
deriving Decidable

/-- `abundancyIndex n` is the sum of the divisors of `n` divided by `n`. -/
def abundancyIndex (n : ℕ) : ℚ := (∑ i ∈ n.divisors, i) / (n : ℚ)

theorem not_pseudoperfect_iff_forall :
    ¬ Pseudoperfect n ↔ n = 0 ∨ ∀ s ⊆ properDivisors n, ∑ i ∈ s, i ≠ n := by
  grind [Pseudoperfect]

theorem not_deficient_zero : ¬ Deficient 0 := by
  decide

theorem deficient_one : Deficient 1 := by
  decide

theorem deficient_two : Deficient 2 := by
  decide

theorem deficient_three : Deficient 3 := by
  decide

theorem not_abundant_zero : ¬ Abundant 0 := by
  decide

theorem abundant_twelve : Abundant 12 := by
  decide

theorem not_weird_zero : ¬ Weird 0 := by
  decide

theorem weird_seventy : Weird 70 := by
  decide +kernel

lemma Deficient.pos (h : Deficient n) : 0 < n := by
  grind only [not_deficient_zero]

lemma Abundant.pos (h : Abundant n) : 0 < n := by
  grind only [not_abundant_zero]

lemma Weird.pos (h : Weird n) : 0 < n := by
  grind only [not_weird_zero]

lemma deficient_iff_not_abundant_and_not_perfect (hn : n ≠ 0) :
    Deficient n ↔ ¬ Abundant n ∧ ¬ Perfect n := by
  grind [Perfect, Abundant, Deficient]

lemma perfect_iff_not_abundant_and_not_deficient (hn : 0 ≠ n) :
    Perfect n ↔ ¬ Abundant n ∧ ¬ Deficient n := by
  grind [Perfect, Abundant, Deficient]

lemma abundant_iff_not_perfect_and_not_deficient (hn : 0 ≠ n) :
    Abundant n ↔ ¬ Perfect n ∧ ¬ Deficient n := by
  grind [Perfect, Abundant, Deficient]

/-- A positive natural number is either deficient, perfect, or abundant -/
theorem deficient_or_perfect_or_abundant (hn : 0 ≠ n) :
    Deficient n ∨ Abundant n ∨ Perfect n := by
  grind [Perfect, Abundant, Deficient]

theorem Perfect.pseudoperfect (h : Perfect n) : Pseudoperfect n :=
  ⟨h.2, ⟨properDivisors n, ⟨fun _ a ↦ a, h.1⟩⟩⟩

theorem Prime.not_abundant (h : Prime n) : ¬ Abundant n :=
  fun h1 ↦ (h.one_lt.trans h1).ne' (sum_properDivisors_eq_one_iff_prime.mpr h)

theorem Prime.not_weird (h : Prime n) : ¬ Weird n := by
  grind [Weird, h.not_abundant]

theorem Prime.not_pseudoperfect (h : Prime p) : ¬ Pseudoperfect p := by
  rw [not_pseudoperfect_iff_forall]
  refine Or.inr fun s hs ↦ ne_of_lt (lt_of_le_of_lt ?_ h.one_lt)
  rw [Prime.properDivisors h] at hs
  simpa using Finset.sum_le_sum_of_subset hs

theorem Prime.not_perfect (h : Prime p) : ¬ Perfect p :=
  fun hp ↦ h.not_pseudoperfect hp.pseudoperfect

/-- Any natural number power of a prime is deficient -/
theorem Prime.deficient_pow (h : Prime n) : Deficient (n ^ m) := by
  rcases Nat.eq_zero_or_pos m with (rfl | _)
  · simpa using deficient_one
  · rw [Deficient, properDivisors_prime_pow h]
    calc
      ∑ x ∈ Finset.map ⟨(n ^ ·), Nat.pow_right_injective h.two_le⟩ (range m), x
        = ∑ i ∈ range m, n ^ i := by simp
      _ = (n ^ m - 1) / (n - 1) := (Nat.geomSum_eq (Prime.two_le h) _)
      _ ≤ (n ^ m - 1) := Nat.div_le_self (n ^ m - 1) (n - 1)
      _ < n ^ m := sub_lt (pow_pos (Prime.pos h) m) (Nat.one_pos)

theorem _root_.IsPrimePow.deficient (h : IsPrimePow n) : Deficient n := by
  obtain ⟨p, k, hp, -, rfl⟩ := h
  exact hp.nat_prime.deficient_pow

theorem Prime.deficient (h : Prime n) : Deficient n :=
  (pow_one n) ▸ h.deficient_pow

/-- There exists infinitely many deficient numbers -/
theorem infinite_deficient : {n : ℕ | n.Deficient}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  obtain ⟨b, h1, h2⟩ := exists_infinite_primes a.succ
  exact ⟨b, h2.deficient, h1⟩

theorem infinite_even_deficient : {n : ℕ | Even n ∧ n.Deficient}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  use 2 ^ (n + 1)
  constructor
  · exact ⟨⟨2 ^ n, by rw [pow_succ, mul_two]⟩, prime_two.deficient_pow⟩
  · calc
      n ≤ 2 ^ n := Nat.le_of_lt n.lt_two_pow_self
      _ < 2 ^ (n + 1) := (Nat.pow_lt_pow_iff_right (Nat.one_lt_two)).mpr (lt_add_one n)

theorem infinite_odd_deficient : {n : ℕ | Odd n ∧ n.Deficient}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro n
  obtain ⟨p, ⟨_, h2⟩⟩ := exists_infinite_primes (max (n + 1) 3)
  exact ⟨p, Set.mem_ofPred.mpr ⟨Prime.odd_of_ne_two h2 (Ne.symm (ne_of_lt (by grind))),
    Prime.deficient h2⟩, by grind⟩

theorem abundant_iff_sum_divisors : Abundant n ↔ 2 * n < ∑ i ∈ n.divisors, i := by
  grind [Abundant, sum_divisors_eq_sum_properDivisors_add_self]

theorem abundant_iff_two_lt_abundancyIndex : Abundant n ↔ 2 < n.abundancyIndex := by
  by_cases h : n = 0
  · simp [h, Abundant, abundancyIndex]
  · rw [abundant_iff_sum_divisors, abundancyIndex, lt_div_iff₀ (by positivity)]
    norm_cast

theorem abundancyIndex_le_of_dvd (hn : n ≠ 0) (hd : m ∣ n) :
    m.abundancyIndex ≤ n.abundancyIndex := by
  obtain ⟨k, hk⟩ := hd
  have hk0 : k ≠ 0 := by grind
  rw [abundancyIndex, abundancyIndex, hk, cast_mul, div_mul_eq_div_div_swap]
  refine div_le_div_of_nonneg_right ?_ m.cast_nonneg
  rw [le_div_iff₀ (by grind [cast_pos]), ← cast_mul, cast_le, sum_mul]
  exact (sum_image (f := fun i ↦ i) (mul_left_injective₀ hk0).injOn).symm.trans_le
    (sum_le_sum_of_subset (by grind [mul_dvd_mul_iff_right hk0]))

theorem Abundant.of_dvd (h : Abundant m) (hd : m ∣ n) (hn : n ≠ 0) : Abundant n := by
  have := abundancyIndex_le_of_dvd hn hd
  grind [abundant_iff_two_lt_abundancyIndex]

theorem Abundant.mul_left (h : Abundant n) (hm : m ≠ 0) : Abundant (m * n) := by
  have hn : n ≠ 0 := by grind [not_abundant_zero]
  have hmn : m * n ≠ 0 := mul_ne_zero hm hn
  exact Abundant.of_dvd h (Nat.dvd_mul_left n m) hmn

/-- Any nonzero multiple of a pseudoperfect number is pseudoperfect: if the proper divisors in `s`
sum to `m`, then the proper divisors `d * k`, `d ∈ s`, sum to `m * k`. -/
theorem Pseudoperfect.of_dvd (h : Pseudoperfect m) (hd : m ∣ n) (hn : n ≠ 0) :
    Pseudoperfect n := by
  obtain ⟨-, s, hs, hsum⟩ := h
  obtain ⟨k, rfl⟩ := hd
  have hk : k ≠ 0 := right_ne_zero_of_mul hn
  refine ⟨Nat.pos_of_ne_zero hn, s.image (· * k), ?_, ?_⟩
  · intro x hx
    obtain ⟨i, hi, rfl⟩ := mem_image.mp hx
    obtain ⟨hdvd, hlt⟩ := mem_properDivisors.mp (hs hi)
    exact mem_properDivisors.mpr
      ⟨mul_dvd_mul_right hdvd k, mul_lt_mul_of_pos_right hlt (Nat.pos_of_ne_zero hk)⟩
  · calc ∑ i ∈ s.image (· * k), i = ∑ i ∈ s, i * k :=
          sum_image (f := fun i ↦ i) (mul_left_injective₀ hk).injOn
      _ = m * k := by rw [← sum_mul, hsum]

theorem Pseudoperfect.mul_left (h : Pseudoperfect n) (hm : m ≠ 0) : Pseudoperfect (m * n) :=
  h.of_dvd (Nat.dvd_mul_left n m) (mul_ne_zero hm h.1.ne')

theorem Pseudoperfect.mul_right (h : Pseudoperfect n) (hm : m ≠ 0) : Pseudoperfect (n * m) :=
  h.of_dvd (Nat.dvd_mul_right n m) (mul_ne_zero h.1.ne' hm)

/-- No divisor of a weird number is pseudoperfect. -/
theorem Weird.not_pseudoperfect_of_dvd (h : Weird n) (hd : m ∣ n) : ¬ Pseudoperfect m :=
  fun hm ↦ h.2 (hm.of_dvd hd h.pos.ne')

theorem infinite_even_abundant : {n : ℕ | Even n ∧ n.Abundant}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  have ha : Abundant 12 := by decide
  use (2 * (a + 1)) * 12
  grind [Abundant.mul_left ha (show 2 * (a + 1) ≠ 0 by grind)]

theorem infinite_odd_abundant : {n : ℕ | Odd n ∧ n.Abundant}.Infinite := by
  rw [Set.infinite_iff_exists_gt]
  intro a
  have ha : Abundant 945 := by decide +kernel
  use (2 * a + 1) * 945
  grind [Abundant.mul_left ha (show 2 * a + 1 ≠ 0 by grind)]

end Nat
