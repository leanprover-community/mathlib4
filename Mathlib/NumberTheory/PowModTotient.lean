/-
Copyright (c) 2025 Bolton Bailey. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bolton Bailey
-/
module

public import Mathlib.FieldTheory.Finite.Basic
public import Mathlib.Data.Nat.Squarefree

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Modular exponentiation with the totient function

This file contains lemmas about modular exponentiation.
In particular, it contains lemmas showing that an exponent can be reduced modulo the totient
function when the base is coprime to the modulus.

## Main Results

* `pow_totient_mod`: If `x` is coprime to `n`, then the modular exponentiation
  `x ^ k % n` can be reduced to `x ^ (k % φ n) % n`.

## TODO

* Extend to results in cases where the base is not coprime to the modulus.
* Write a tactic or simproc that can automatically reduce exponents
  or towers of exponents using these results.
-/

public section

namespace Nat

lemma pow_totient_mod_eq_one {x n : ℕ} (hn : 1 < n) (h : x.Coprime n) :
    (x ^ φ n) % n = 1 :=
  mod_eq_of_modEq (ModEq.pow_totient h) hn

lemma pow_add_totient_mod_eq {x k n : ℕ} (hn : 1 < n) (h : x.Coprime n) :
    (x ^ (k + φ n)) % n = (x ^ k) % n := by
  rw [pow_add, mul_mod, pow_totient_mod_eq_one hn h]
  simp only [mul_one, dvd_refl, mod_mod_of_dvd]

lemma pow_add_mul_totient_mod_eq {x k l n : ℕ} (hn : 1 < n) (h : x.Coprime n) :
    (x ^ (k + l * φ n)) % n = (x ^ k) % n := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [add_mul, one_mul, ← add_assoc, pow_add_totient_mod_eq hn h, ih]

lemma pow_totient_mod {x k n : ℕ} (hn : 1 < n) (h : x.Coprime n) :
    x ^ k % n = x ^ (k % φ n) % n := by
  rw [← div_add_mod' k (φ n), add_comm, pow_add_mul_totient_mod_eq hn h, add_mul_mod_self_right,
    mod_mod k (φ n)]

/-! ### Euler's theorem without coprimality for squarefree moduli -/

/-- Euler's product formula on a squarefree integer: `φ n` is the product of `p - 1` over the
prime factors of `n`. (This is `Nat.totient_eq_prod_primeFactors_of_squarefree`, restated here so
that the theorem below does not depend on an unmerged PR.) -/
private lemma totient_eq_prod_primeFactors_of_squarefree' {n : ℕ} (hn : Squarefree n) :
    φ n = ∏ p ∈ n.primeFactors, (p - 1) := by
  have hn0 : n ≠ 0 := by
    rintro rfl
    exact Nat.squarefree_iff_prime_squarefree.mp hn 2 Nat.prime_two (dvd_zero 4)
  have h := Nat.totient_mul_prod_primeFactors n
  rw [Nat.prod_primeFactors_of_squarefree hn, mul_comm n] at h
  exact Nat.eq_of_mul_eq_mul_right (Nat.pos_of_ne_zero hn0) h

/-- Every prime factor `p` of a squarefree `n` satisfies `p - 1 ∣ φ n`. -/
private lemma sub_one_dvd_totient_of_squarefree {n p : ℕ} (hn : Squarefree n)
    (hp : p ∈ n.primeFactors) : p - 1 ∣ φ n := by
  rw [totient_eq_prod_primeFactors_of_squarefree' hn]
  exact Finset.dvd_prod_of_mem (f := fun q => q - 1) hp

private lemma prod_dvd_of_pairwise_coprime' {s : Finset ℕ} {N : ℕ}
    (hco : ∀ a ∈ s, ∀ b ∈ s, a ≠ b → a.Coprime b) (hd : ∀ a ∈ s, a ∣ N) :
    s.prod id ∣ N := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have hco' : ∀ x ∈ s, ∀ y ∈ s, x ≠ y → x.Coprime y := fun x hx y hy =>
      hco x (Finset.mem_insert_of_mem hx) y (Finset.mem_insert_of_mem hy)
    have hd' : ∀ x ∈ s, x ∣ N := fun x hx => hd x (Finset.mem_insert_of_mem hx)
    have hprod : s.prod id ∣ N := ih hco' hd'
    have hcop : a.Coprime (s.prod id) :=
      Nat.Coprime.prod_right fun b hb =>
        hco a (Finset.mem_insert_self a s) b (Finset.mem_insert_of_mem hb)
          (by rintro rfl; exact ha hb)
    exact hcop.mul_dvd_of_dvd_of_dvd (hd a (Finset.mem_insert_self a s)) hprod

/-- **Euler's theorem without coprimality**, for a squarefree modulus: `m ^ (φ n + 1) ≡ m`
modulo `n` for every `m`. The usual form requires `m` and `n` to be coprime; this one only
needs `n` to be squarefree, which is exactly the case needed for RSA. -/
theorem ModEq.pow_totient_add_one {n m : ℕ} (hn : Squarefree n) :
    m ^ (φ n + 1) ≡ m [MOD n] := by
  have hφ : φ n = ∏ p ∈ n.primeFactors, (p - 1) :=
    totient_eq_prod_primeFactors_of_squarefree' hn
  have key : ∀ p ∈ n.primeFactors, p ∣ m ^ (φ n + 1) - m := by
    intro p hp
    have hpp : p.Prime := Nat.prime_of_mem_primeFactors hp
    obtain ⟨t, ht⟩ := sub_one_dvd_totient_of_squarefree hn hp
    have hcong : m ^ (φ n + 1) ≡ m [MOD p] := by
      by_cases hpm : p ∣ m
      · have hm0 : m ≡ 0 [MOD p] := Nat.modEq_zero_iff_dvd.mpr hpm
        have hpow0 : m ^ (φ n + 1) ≡ 0 [MOD p] := by
          rw [Nat.modEq_zero_iff_dvd]
          exact dvd_pow hpm (by omega)
        exact hpow0.trans hm0.symm
      · have hcop : m.Coprime p := ((hpp.coprime_iff_not_dvd).mpr hpm).symm
        have hφp : Nat.totient p = p - 1 := Nat.totient_prime hpp
        have key2 := Nat.pow_add_mul_totient_mod_eq (x := m) (k := 1) (l := t) hpp.one_lt hcop
        rw [hφp] at key2
        have heq : φ n + 1 = 1 + t * (p - 1) := by rw [ht]; ring
        rw [heq]
        simpa [Nat.ModEq] using key2
    exact hcong.symm.dvd'
  have hprod : (∏ p ∈ n.primeFactors, p) ∣ m ^ (φ n + 1) - m := by
    refine prod_dvd_of_pairwise_coprime' ?_ key
    intro a ha b hb hab
    exact (Nat.coprime_primes (Nat.prime_of_mem_primeFactors ha)
      (Nat.prime_of_mem_primeFactors hb)).mpr hab
  rw [Nat.prod_primeFactors_of_squarefree hn] at hprod
  have hle : m ≤ m ^ (φ n + 1) := by
    rcases Nat.eq_zero_or_pos m with h | h
    · simp [h]
    · calc m = m ^ 1 := (pow_one m).symm
        _ ≤ m ^ (φ n + 1) := Nat.pow_le_pow_right h (by omega)
  exact ((Nat.modEq_iff_dvd' hle).mpr hprod).symm

end Nat
