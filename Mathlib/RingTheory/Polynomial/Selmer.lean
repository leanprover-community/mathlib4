/-
Copyright (c) 2022 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.Analysis.Complex.Polynomial.UnitTrinomial

import Mathlib.RingTheory.Polynomial.Morse

/-!
# Irreducibility and Galois Groups of Selmer Polynomials

This file shows that the Selmer polynomial `X ^ n - X - 1` is irreducible with Galois group `S_n`.

## Main results

- `X_pow_sub_X_sub_one_irreducible`: The Selmer polynomials `X ^ n - X - 1` are irreducible.
- `bijective_galActionHom_X_pow_sub_X_sub_one`:
  The Selmer polynomial `X ^ n - X - 1` has Galois group `S_n`.
-/

public section

namespace Polynomial

variable {n : ℕ}

theorem X_pow_sub_X_sub_one_irreducible_aux (z : ℂ) : ¬(z ^ n = z + 1 ∧ z ^ n + z ^ 2 = 0) := by
  rintro ⟨h1, h2⟩
  replace h3 : z ^ 3 = 1 := by
    linear_combination (1 - z - z ^ 2 - z ^ n) * h1 + (z ^ n - 2) * h2
  have key : z ^ n = 1 ∨ z ^ n = z ∨ z ^ n = z ^ 2 := by
    rw [← Nat.mod_add_div n 3, pow_add, pow_mul, h3, one_pow, mul_one]
    have : n % 3 < 3 := Nat.mod_lt n zero_lt_three
    interval_cases n % 3 <;>
    simp only [pow_zero, pow_one, or_true, true_or]
  have z_ne_zero : z ≠ 0 := fun h =>
    zero_ne_one ((zero_pow three_ne_zero).symm.trans (show (0 : ℂ) ^ 3 = 1 from h ▸ h3))
  rcases key with (key | key | key)
  · exact z_ne_zero (by rwa [key, right_eq_add] at h1)
  · exact one_ne_zero (by rwa [key, left_eq_add] at h1)
  · exact z_ne_zero (eq_zero_of_pow_eq_zero (by rwa [key, add_self_eq_zero] at h2))

/-- The Selmer polynomials `X ^ n - X - 1` are irreducible. -/
theorem X_pow_sub_X_sub_one_irreducible (hn1 : n ≠ 1) : Irreducible (X ^ n - X - 1 : ℤ[X]) := by
  by_cases hn0 : n = 0
  · rw [hn0, pow_zero, sub_sub, add_comm, ← sub_sub, sub_self, zero_sub]
    exact Associated.irreducible ⟨-1, mul_neg_one X⟩ irreducible_X
  have hn : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn0, hn1⟩
  have hp : (X ^ n - X - 1 : ℤ[X]) = trinomial 0 1 n (-1) (-1) 1 := by
    simp only [trinomial, C_neg, C_1]; ring
  rw [hp]
  apply IsUnitTrinomial.irreducible_of_coprime' ⟨0, 1, n, zero_lt_one, hn, -1, -1, 1, rfl⟩
  rintro z ⟨h1, h2⟩
  apply X_pow_sub_X_sub_one_irreducible_aux (n := n) z
  rw [trinomial_mirror zero_lt_one hn (-1 : ℤˣ).ne_zero (1 : ℤˣ).ne_zero] at h2
  simp_rw [trinomial, aeval_add, aeval_mul, aeval_X_pow, aeval_C,
    Units.val_neg, Units.val_one, map_neg, map_one] at h1 h2
  replace h1 : z ^ n = z + 1 := by linear_combination h1
  replace h2 := mul_eq_zero_of_left h2 z
  rw [add_mul, add_mul, add_zero, mul_assoc (-1 : ℂ), ← pow_succ, Nat.sub_add_cancel hn.le] at h2
  rw [h1] at h2 ⊢
  exact ⟨rfl, by linear_combination -h2⟩

theorem X_pow_sub_X_sub_one_irreducible_rat (hn1 : n ≠ 1) : Irreducible (X ^ n - X - 1 : ℚ[X]) := by
  by_cases hn0 : n = 0
  · rw [hn0, pow_zero, sub_sub, add_comm, ← sub_sub, sub_self, zero_sub]
    exact Associated.irreducible ⟨-1, mul_neg_one X⟩ irreducible_X
  have hp : (X ^ n - X - 1 : ℤ[X]) = trinomial 0 1 n (-1) (-1) 1 := by
    simp only [trinomial, C_neg, C_1]; ring
  have hn : 1 < n := Nat.one_lt_iff_ne_zero_and_ne_one.mpr ⟨hn0, hn1⟩
  have h := (IsPrimitive.Int.irreducible_iff_irreducible_map_cast ?_).mp
    (X_pow_sub_X_sub_one_irreducible hn1)
  · rwa [Polynomial.map_sub, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_one,
      Polynomial.map_X] at h
  · exact hp.symm ▸ (trinomial_monic zero_lt_one hn).isPrimitive

/-- The Selmer polynomial `X ^ n - X - 1` has Galois group `S_n`. -/
theorem bijective_galActionHom_X_pow_sub_X_sub_one :
    Function.Bijective (Gal.galActionHom (X ^ n - X - 1 : ℚ[X]) ℂ) := by
  rcases le_or_gt n 1 with hn | hn
  · have h : (X ^ n - X - 1 : ℚ[X]).natDegree ≤ 1 := by compute_degree!
    have : Subsingleton ((X ^ n - X - 1 : ℚ[X]).rootSet ℂ) := by
      grw [Set.subsingleton_coe, ← Set.ncard_le_one_iff_subsingleton, ncard_rootSet_le, h]
    have := Gal.uniqueGalOfSplits (X ^ n - X - 1) (.of_natDegree_le_one h)
    exact Unique.bijective
  have hp : (X ^ n - X - 1 : ℤ[X]).Monic := by rw [sub_sub]; apply monic_X_pow_sub; compute_degree!
  classical
  have h := Gal.galActionHom_bijective_of_natDegree_le_ncard_rootSet_of_splits (X ^ n - X - 1)
    (X_pow_sub_X_sub_one_irreducible hn.ne') hp ?_ ℂ
  · rwa [show (X ^ n - X - 1 : ℤ[X]).map (algebraMap ℤ ℚ) = X ^ n - X - 1 by simp] at h
  intro F _ _ hF
  rw [← hp.natDegree_map (algebraMap ℤ F), hF.natDegree_eq_card_roots,
    rootSet_def, aroots_def, Set.ncard_coe_finset, Multiset.card_le_card_toFinset_add_one_iff]
  simp only [count_roots]
  have h x (hx : 1 < rootMultiplicity x (map (algebraMap ℤ F) (X ^ n - X - 1))) :
      x = n / (1 - n) ∧ x ≠ 0 := by
    rw [one_lt_rootMultiplicity_iff_isRoot_iterate_derivative (hp.map _).ne_zero] at hx
    have : x ^ n = 1 + x := by simpa [derivative_X_pow, sub_eq_iff_eq_add] using hx 0 (by grind)
    have : n * x ^ (n - 1) = 1 := by simpa [derivative_X_pow, sub_eq_iff_eq_add] using hx 1 le_rfl
    grind [pow_sub_of_lt]
  refine fun x y hx hy ↦ ⟨by grind, le_antisymm ?_ hx⟩
  by_contra! h
  apply isRoot_iterate_derivative_of_lt_rootMultiplicity at h
  simp [derivative_X_pow, hn.le] at h
  grind

end Polynomial
