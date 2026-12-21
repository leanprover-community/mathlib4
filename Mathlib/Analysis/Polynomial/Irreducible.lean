/-
Copyright (c) 2026 Alain Chavarri Villarello. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alain Chavarri Villarello
-/
module

public import Mathlib.Analysis.Complex.Polynomial.Basic
public import Mathlib.Topology.Algebra.Polynomial

import Mathlib.Data.Nat.Prime.Int

/-!
# Irreducibility from a large prime factor

In this file, we prove that if the value of a nonconstant polynomial `f` at some `m` far enough
from all of its roots has a sufficiently large prime factor, then `f` is irreducible.
This criterion is due to Abbott, who states it over `ℤ[X]`. We prove it in greater generality.

## References

* [J. Abbott, *Certifying irreducibility in $\mathbb{Z}[x]$*][abbott2020]
-/

public section

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [LinearOrder S]
  [IsStrictOrderedRing S]

private lemma not_dvd_or_of_abv_mul_eq (abv : AbsoluteValue R S) {x y p : R} {s : S}
    (h : ∀ z : R, z ≠ 0 → 1 ≤ abv z) (hp : p ≠ 0) (hxy : abv (x * y) = s * abv p)
    (h1 : s < abv x) (h2 : s < abv y) : ¬ (p ∣ x ∨ p ∣ y) := by
  have hs : 0 ≤ s := le_of_mul_le_mul_right (by grind) (abv.pos hp)
  intro hdvd
  wlog hx : p ∣ x generalizing x y
  · grind
  · nlinarith [abv.le_of_dvd h (mul_ne_zero (by grind) (by grind)) (mul_dvd_mul_right hx y),
      abv.map_mul p y, hxy, h p hp]

namespace Polynomial

open Multiset

/-- Let `f` be a nonconstant polynomial over `R` and `i : R →+* A` a map into a
domain `A` with an absolute value `abv` that is at least `1` on nonzero elements
of `R`. Suppose that `f` splits over `A`, that `ρ` is a root bound for `f`, and
that `d` is a known degree lower bound for the nonunit factors of `f`.
If `f.eval m = s * p` with `p` a prime and `abv (i s) < (abv (i m) - ρ) ^ d` for
some `m` in `R` with `1 + ρ ≤ abv (i m)`, then `f` is irreducible.

See `Polynomial.irreducible_of_abs_eval_eq_mul_prime` for the specialization to `ℤ[X]`. -/
lemma irreducible_of_eval_eq_mul_prime {A : Type*} [CommRing A] [IsDomain A]
    (i : R →+* A) (abv : AbsoluteValue A S) {f : R[X]} {m s p : R} {ρ : S}
    {d : ℕ} (hlb : ∀ x : R, x ≠ 0 → 1 ≤ abv (i x)) (hp : Prime p)
    (hf : f ≠ 0) (hsplit : (f.map i).Splits) (hroots : ∀ x ∈ (f.map i).roots, abv x ≤ ρ)
    (hd : ∀ q : R[X], ¬ IsUnit q → q ∣ f → d ≤ q.natDegree) (hrho : ρ + 1 ≤ abv (i m))
    (hs : abv (i s) < (abv (i m) - ρ) ^ d) (heval : f.eval m = s * p) : Irreducible f := by
  have hi : Function.Injective i := by grind [injective_iff_map_eq_zero, AbsoluteValue.map_zero]
  have hfm : map i f ≠ 0 := by grind [Polynomial.map_ne_zero_iff hi]
  have dvdaux : ∀ a : R[X], ¬ IsUnit a → a ∣ f → (abv (i m) - ρ) ^ d ≤ abv (i (a.eval m)) := by
    intro a ha hadvd
    rw [← eval_map_apply]
    refine pow_le_abv_eval_of_roots_le abv (i m) (hsplit.of_dvd hfm (map_dvd _ hadvd))
      (fun x hx => hroots x (mem_of_le (roots.le_of_dvd hfm (map_dvd _ hadvd)) hx)) hrho ?_ ?_
    · rw [leadingCoeff_map_of_injective hi]
      exact hlb _ (leadingCoeff_ne_zero.2 (by grind [zero_dvd_iff]))
    · simpa [natDegree_map_eq_of_injective hi] using hd a ha hadvd
  rw [irreducible_iff]
  constructor
  · intro hu
    refine hp.not_isUnit <| isUnit_of_mul_isUnit_right (x := s) ?_
    simpa [heval] using hu.map (evalRingHom m)
  · intro a b hab
    by_contra! hc
    rw [hab, eval_mul] at heval
    refine not_dvd_or_of_abv_mul_eq (abv.comp hi) hlb hp.ne_zero ?_
      (hs.trans_le (dvdaux a hc.1 (Dvd.intro b hab.symm)))
      (hs.trans_le (dvdaux b hc.2 (Dvd.intro_left a hab.symm))) ?_
    · simp [heval]
    · simp [← hp.dvd_mul, heval]

/-- Let `f` be a nonconstant polynomial over `ℤ`, let `ρ` be a root bound for the
complex roots of `f`, and `d` a known degree lower bound for the nonunit factors of
`f`, if `|f.eval m| = s * p` with `p` prime and `s < (|m| - ρ) ^ d` for some
integer `m` with `ρ + 1 ≤ |m|`, then `f` is irreducible.

This is Proposition 1 of [abbott2020] and a special case of
`Polynomial.irreducible_of_eval_eq_mul_prime` above. -/
theorem irreducible_of_abs_eval_eq_mul_prime {f : ℤ[X]} {m : ℤ} {s p d : ℕ} {ρ : ℝ}
    (hp : Nat.Prime p) (hdeg : f ≠ 0) (hroots : ∀ x ∈ f.aroots ℂ, ‖x‖ ≤ ρ)
    (hd : ∀ q : ℤ[X], ¬ IsUnit q → q ∣ f → d ≤ q.natDegree) (hrho : ρ + 1 ≤ |m|)
    (hs : s < (|m| - ρ) ^ d) (heval : |f.eval m| = s * p) : Irreducible f := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℤ, |t| < (|m| - ρ) ^ d ∧ f.eval m = t * p := by
    rcases (abs_eq (by grind)).mp heval with h1 | h2
    exacts [⟨s, by grind⟩, ⟨-s, by grind⟩]
  refine irreducible_of_eval_eq_mul_prime (algebraMap ℤ ℂ)
    (IsAbsoluteValue.toAbsoluteValue norm) ?_ (Nat.prime_iff_prime_int.1 hp) hdeg
    (IsAlgClosed.splits _) hroots hd ?_ ?_ ht2
  · intro x hx
    simpa using (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs hx)
  · simpa using hrho
  · simpa using ht1

end Polynomial
