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

* {cite "abbott2020"}[J. Abbott, _Certifying irreducibility in `ℤ[x]`_]
-/

public section

variable {R S : Type*} [CommRing R] [IsDomain R] [CommRing S] [LinearOrder S]
  [IsStrictOrderedRing S]

namespace Polynomial

open Multiset

/-- Let `f` be a nonconstant polynomial over `R` and `i : R →+* A` a map into a
domain `A` with an absolute value `abv` that is at least `1` on nonzero elements
of `R`. Suppose that `f` splits over `A`, that `ρ` is a root bound for `f`, and
that `d` is a known degree lower bound for the nonunit factors of `f`.
If `f.eval m = s * p` with `p` a prime and `abv (i s) < (abv (i m) - ρ) ^ d` for
some `m` in `R` with `ρ < abv (i m)`, then `f` is irreducible.

See `Polynomial.irreducible_of_natAbs_eval_eq_mul_prime` for the specialization to `ℤ[X]`. -/
lemma irreducible_of_eval_eq_mul_prime {A : Type*} [CommRing A] [IsDomain A]
    (i : R →+* A) (abv : AbsoluteValue A S) {f : R[X]} {m s p : R} {ρ : S}
    {d : ℕ} (hlb : ∀ x : R, x ≠ 0 → 1 ≤ abv (i x)) (hp : Prime p)
    (hf : f ≠ 0) (hsplit : (f.map i).Splits) (hroots : ∀ x ∈ (f.map i).roots, abv x ≤ ρ)
    (hd : ∀ q : R[X], ¬ IsUnit q → q ∣ f → d ≤ q.natDegree) (hrho : ρ < abv (i m))
    (hs : abv (i s) < (abv (i m) - ρ) ^ d) (heval : f.eval m = s * p) : Irreducible f := by
  have hi : Function.Injective i := by grind [injective_iff_map_eq_zero, AbsoluteValue.map_zero]
  have hfm : map i f ≠ 0 := by grind [Polynomial.map_ne_zero_iff hi]
  have hs0 : s ≠ 0 := by grind [mem_roots, IsRoot.def, eval_map_apply]
  have rhoaux : ρ + 1 ≤ abv (i m) := by grind [pow_le_one₀]
  have dvdaux : ∀ a : R[X], ¬ IsUnit a → a ∣ f → abv.comp hi s < abv.comp hi (a.eval m) := by
    intro a ha hadvd
    refine hs.trans_le ?_
    rw [AbsoluteValue.comp_apply, ← eval_map_apply]
    refine pow_le_abv_eval_of_roots_le abv (i m) (hsplit.of_dvd hfm (map_dvd _ hadvd))
      (fun x hx => hroots x (mem_of_le (roots.le_of_dvd hfm (map_dvd _ hadvd)) hx)) rhoaux ?_ ?_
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
    wlog hx : p ∣ eval m a generalizing a b
    · grind [hp.dvd_mul, mul_comm, dvd_mul_left]
    · refine (dvdaux b hc.2 (Dvd.intro_left a hab.symm)).not_ge
        ((abv.comp hi).le_of_dvd hlb hs0 ((mul_dvd_mul_iff_right hp.ne_zero).1 ?_))
      obtain ⟨c, hc⟩ := hx
      exact ⟨c, by grind⟩

/-- Let `f` be a nonconstant polynomial over `ℤ`, let `ρ` be a root bound for the
complex roots of `f`, and `d` a known degree lower bound for the nonunit factors of
`f`. If `(f.eval m).natAbs = s * p` with `p` a prime number and `s < (|m| - ρ) ^ d` for some
integer `m` with `ρ < |m|`, then `f` is irreducible.

This is Proposition 1 of {cite "abbott2020"}[Abbott 2020] and a special case of
`Polynomial.irreducible_of_eval_eq_mul_prime` above. -/
theorem irreducible_of_natAbs_eval_eq_mul_prime {f : ℤ[X]} {m : ℤ} {s p d : ℕ} {ρ : ℝ}
    (hp : Nat.Prime p) (hf : f ≠ 0) (hroots : ∀ x ∈ f.aroots ℂ, ‖x‖ ≤ ρ)
    (hd : ∀ q : ℤ[X], ¬ IsUnit q → q ∣ f → d ≤ q.natDegree) (hrho : ρ < |m|)
    (hs : s < (|m| - ρ) ^ d) (heval : (f.eval m).natAbs = s * p) : Irreducible f := by
  obtain ⟨t, ht1, ht2⟩ : ∃ t : ℤ, |t| < (|m| - ρ) ^ d ∧ f.eval m = t * p := by
    rcases heval ▸ (Int.natAbs_eq (f.eval m)) with h1 | h2
    exacts [⟨s, by grind⟩, ⟨-s, by grind⟩]
  refine irreducible_of_eval_eq_mul_prime (algebraMap ℤ ℂ)
    (IsAbsoluteValue.toAbsoluteValue norm) ?_ (Nat.prime_iff_prime_int.1 hp) hf
    (IsAlgClosed.splits _) hroots hd ?_ ?_ ht2
  · intro x hx
    simpa using (Int.cast_le (R := ℝ)).mpr (Int.one_le_abs hx)
  · simpa using hrho
  · simpa using ht1

end Polynomial
