/-
Copyright (c) 2026 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
import Mathlib.Tactic.ComputablePolynomial.DvdCert

/-! # Tests for `poly_dvd_cert` -/

open Polynomial

-- Monic divisors over `ℚ`
example : (X - 1 : ℚ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert
example : (X ^ 2 + X + 1 : ℚ[X]) ∣ X ^ 3 - 1 := by poly_dvd_cert
example : (X - 1 : ℚ[X]) ∣ X ^ 6 - 1 := by poly_dvd_cert

-- The zero polynomial is divisible by anything nonzero
example : (X + 1 : ℚ[X]) ∣ X - X := by poly_dvd_cert

-- A non-monic divisor whose quotient `X / 2 + 1 / 2` has non-integer coefficients
example : (2 * X - 2 : ℚ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert

-- Monic divisors over a commutative ring that is not a field
example : (X - 1 : ℤ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert
example {R : Type*} [CommRing R] (a : R) : (X - C a : R[X]) ∣ X ^ 2 - C (a ^ 2) := by
  poly_dvd_cert

-- Coefficients are compared as `ring` (and `norm_num`) would, so `2 / 2 = 1` in `ℤ`
example : (X - C (2 / 2) : ℤ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert

-- Fractions as coefficients
example : (X - C (1 / 2) : ℚ[X]) ∣ X ^ 2 - C (1 / 4) := by poly_dvd_cert
example : (C (1 / 2) * X - 1 : ℚ[X]) ∣ X ^ 2 - 4 := by poly_dvd_cert
example : (C (1 / 2) * X - C (1 / 3) : ℚ[X]) ∣ C (1 / 4) * X ^ 2 - C (1 / 9) := by poly_dvd_cert
example {K : Type*} [Field K] (a b : K) : (X - C (a / b) : K[X]) ∣ X ^ 2 - C (a ^ 2 / b ^ 2) := by
  poly_dvd_cert

-- Symbolic coefficients
example {K : Type*} [Field K] (a b : K) : (X - C a : K[X]) ∣ (X - C a) * (X - C b) := by
  poly_dvd_cert
example {K : Type*} [Field K] (a : K) : (X ^ 2 - C (a ^ 2) : K[X]) ∣ X ^ 4 - C (a ^ 4) := by
  poly_dvd_cert
example {R : Type*} [CommRing R] (a b : R) :
    (X ^ 2 - C (a + b) * X + C (a * b) : R[X]) ∣ X ^ 3 - C (a + b) * X ^ 2 + C (a * b) * X := by
  poly_dvd_cert

-- The remainder `b ^ 3 * a ^ 3 - (a * b) ^ 3` is zero only up to commutativity
example {R : Type*} [CommRing R] (a b : R) : (X + C (a * b) : R[X]) ∣ X ^ 3 + C (b ^ 3 * a ^ 3) := by
  poly_dvd_cert

-- `monomial` and `algebraMap`
example : (monomial 1 (1 : ℚ) - 1) ∣ X ^ 2 - 1 := by poly_dvd_cert
example : (X - algebraMap ℚ ℚ[X] 1) ∣ X ^ 2 - 1 := by poly_dvd_cert

-- A non-monic divisor; `u ≠ 0` is found in the context
example {K : Type*} [Field K] (u : K) (hu : u ≠ 0) : (C u * X - C u : K[X]) ∣ X ^ 2 - 1 := by
  poly_dvd_cert

-- The hypothesis does not have to match the leading coefficient exactly
example (u : ℚ) (hu : 0 < u) : (C u * X - C u : ℚ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert
example (a : ℚ) (ha : 2 * a ≠ 0) : (C (2 * a) * X - C (2 * a) : ℚ[X]) ∣ X ^ 2 - 1 := by
  poly_dvd_cert
example {K : Type*} [Field K] (a b : K) (ha : a ≠ 0) (hb : b ≠ 0) :
    (C (a * b) * X - C (a * b) : K[X]) ∣ X ^ 2 - 1 := by
  poly_dvd_cert

-- Otherwise the side goal is left to the user
/--
error: unsolved goals
case refine_1
u : ℚ
⊢ u ≠ 0
-/
#guard_msgs in
example (u : ℚ) : (C u * X - C u : ℚ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert

-- A non-monic divisor over `ℤ` whose leading coefficient is `-1`
example : (1 - X : ℤ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert

-- A non-monic divisor over a commutative ring, with a unit leading coefficient
example {R : Type*} [CommRing R] (u : R) (hu : IsUnit u) :
    (C u * X - C u : R[X]) ∣ X ^ 2 - 1 := by
  poly_dvd_cert

/--
error: poly_dvd_cert failed: dividing X ^ 2 + 1 by X - 1 leaves the remainder
  C 2
-/
#guard_msgs in
example : (X - 1 : ℚ[X]) ∣ X ^ 2 + 1 := by poly_dvd_cert

/--
error: poly_dvd_cert failed: dividing X ^ 2 by X - C (1 / 2) leaves the remainder
  C (1 / 4)
-/
#guard_msgs in
example : (X - C (1 / 2) : ℚ[X]) ∣ X ^ 2 := by poly_dvd_cert

/--
error: poly_dvd_cert failed: dividing X + 1 by X ^ 2 leaves the remainder
  C 1 + C 1 * X
-/
#guard_msgs in
example : (X ^ 2 : ℚ[X]) ∣ X + 1 := by poly_dvd_cert

/-- error: poly_dvd_cert: the divisor 0 is zero -/
#guard_msgs in
example : (0 : ℚ[X]) ∣ 0 := by poly_dvd_cert
