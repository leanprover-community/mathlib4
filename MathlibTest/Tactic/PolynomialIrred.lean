module

import Mathlib.Tactic.PolynomialIrred

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-! # Tests for the `polynomial_irred` tactic -/

open Polynomial

/-! ## Rabin certificates

Proves `Irreducible f` by Rabin's test modulo a prime `p` that does not divide the leading
coefficient of `f`.
-/

example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

example : Irreducible (X ^ 5 - X - C 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 3)

example : Irreducible (X ^ 3 - 3 * X + -1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

example : Irreducible (2 * X ^ 2 + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 5)

example : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
  polynomial_irred

example : Irreducible (X ^ 5 - 4 * X + 2 : ℤ[X]) := by
  polynomial_irred

-- Minimum polynomial of `2cos(2π / 7)` (regular heptagon is not constructible)
example : Irreducible (X ^ 3 + X ^ 2 - 2 * X - 1 : ℤ[X]) := by
  polynomial_irred

-- 17th cyclotomic polynomial
example : Irreducible (X ^ 16 + X ^ 15 + X ^ 14 + X ^ 13 + X ^ 12 + X ^ 11 + X ^ 10 + X ^ 9 +
    X ^ 8 + X ^ 7 + X ^ 6 + X ^ 5 + X ^ 4 + X ^ 3 + X ^ 2 + X + 1 : ℤ[X]) := by
  polynomial_irred

example : Irreducible (X ^ 20 - X - 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 229)

example : Irreducible ((X + 1) ^ 3 - 2 : ℤ[X]) := by
  polynomial_irred

/-! ## Degree at most `1` -/

example : Irreducible (X + 3 : ℤ[X]) := by
  polynomial_irred

example : Irreducible (-7 : ℤ[X]) := by
  polynomial_irred

/-- warning: the certificate is unused, since polynomials of degree at most 1 need none -/
#guard_msgs in
example : Irreducible (X + 3 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

/-- warning: the certificate is unused, since polynomials of degree at most 1 need none -/
#guard_msgs in
example : Irreducible (5 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 4)

/-! ## Errors -/

/--
error: cannot read
  a
as a rational number (the polynomial must carry explicit integer coefficients)
-/
#guard_msgs in
example (a : ℤ) : Irreducible (X + C a : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

/-- error: the polynomial is not irreducible modulo 3 -/
#guard_msgs in
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 3)

/-- error: 4 is not prime (Rabin's test is done modulo a prime) -/
#guard_msgs in
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 4)

/--
error: Rabin's test needs a prime that does not divide the leading coefficient, but 2 divides it
-/
#guard_msgs in
example : Irreducible (2 * X ^ 2 + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

/-- error: the polynomial is not primitive, so it is reducible in `ℤ[X]` -/
#guard_msgs in
example : Irreducible (2 * X + 2 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 3)

/-- error: 1 is not prime (a constant is irreducible exactly when its absolute value is prime) -/
#guard_msgs in
example : Irreducible (1 : ℤ[X]) := by
  polynomial_irred

/--
error: the polynomial is not irreducible modulo any prime below 200 that does not divide its
leading coefficient. If you know a large prime `p` which works you can supply it manually using
`(cert := .rabin p)`.
-/
#guard_msgs in
example : Irreducible (X ^ 4 + 1 : ℤ[X]) := by
  polynomial_irred

/-- error: `polynomial_irred` does not currently support polynomials outside `ℤ[X]` -/
#guard_msgs in
example : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  polynomial_irred (cert := .rabin 3)

-- Lehmer's polynomial (Rabin alone cannot prove this is irreducible)
/-- error: the polynomial is not irreducible modulo any prime below 200 that does not divide its
leading coefficient. If you know a large prime `p` which works you can supply it manually using
`(cert := .rabin p)`. -/
#guard_msgs in
example : Irreducible (X ^ 10 + X ^ 9 - X ^ 7 - X ^ 6 - X ^ 5 - X ^ 4 - X ^ 3 + X + 1 : ℤ[X]) := by
  polynomial_irred
