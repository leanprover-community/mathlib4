module

import Mathlib.Tactic.PolynomialIrred

/-! # Tests for the `polynomial_irred` tactic -/

open Polynomial

/-! ## Rabin certificates -/

-- `m = 1` and `m = 2` divide the degree `4`, and `m = 3` does not.
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

-- Subtraction and `C` in the input.
example : Irreducible (X ^ 5 - X - C 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 3)

-- Multiplication and negation in the input.
example : Irreducible (X ^ 3 - 3 * X + -1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

-- Degree `1`, where the last power is a constant equal to `X` modulo `f` and there is no proper
-- divisor.
example : Irreducible (X + 3 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

/--
error: unsupported term
  a
in an explicit polynomial
-/
#guard_msgs in
example (a : ℤ) : Irreducible (X + C a : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

/-- error: the goal is not of the form `Irreducible f` -/
#guard_msgs in
example : Nat.Prime 7 := by
  polynomial_irred (cert := .rabin 2)

/-- error: the polynomial is not irreducible modulo 3 -/
#guard_msgs in
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 3)

/-- error: 4 is not prime -/
#guard_msgs in
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 4)

-- A leading coefficient other than `1`.
example : Irreducible (2 * X ^ 2 + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 5)

-- The prime divides the leading coefficient.
/-- error: 2 divides the leading coefficient of the polynomial -/
#guard_msgs in
example : Irreducible (2 * X ^ 2 + 1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

/-- error: the polynomial is not primitive -/
#guard_msgs in
example : Irreducible (2 * X + 2 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 3)

/-- error: the polynomial is constant -/
#guard_msgs in
example : Irreducible (1 : ℤ[X]) := by
  polynomial_irred (cert := .rabin 2)

-- Without a certificate, the search rejects `2` and succeeds at `3`.
example : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
  polynomial_irred

/--
error: the polynomial is not irreducible modulo any prime below 200 that does not divide its
leading coefficient
-/
#guard_msgs in
example : Irreducible (X ^ 4 + 1 : ℤ[X]) := by
  polynomial_irred

/-- error: the polynomial is not in `ℤ[X]` -/
#guard_msgs in
example : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  polynomial_irred (cert := .rabin 3)
