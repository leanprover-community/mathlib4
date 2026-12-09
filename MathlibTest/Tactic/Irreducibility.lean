module

import Mathlib.Tactic.Irreducibility

/-! # Tests for the `irreducibility` tactic -/

open Polynomial

/-! ## Rabin certificates -/

-- `m = 1` and `m = 2` divide the degree `4`, and `m = 3` does not.
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  irreducibility (cert := .rabin 2)

-- Subtraction and `C` in the input.
example : Irreducible (X ^ 5 - X - C 1 : ℤ[X]) := by
  irreducibility (cert := .rabin 3)

-- Multiplication and negation in the input.
example : Irreducible (X ^ 3 - 3 * X + -1 : ℤ[X]) := by
  irreducibility (cert := .rabin 2)

-- Degree `1`, where the last power is a constant equal to `X` modulo `f` and there is no proper
-- divisor.
example : Irreducible (X + 3 : ℤ[X]) := by
  irreducibility (cert := .rabin 2)

/--
error: unsupported term
  a
in an explicit polynomial
-/
#guard_msgs in
example (a : ℤ) : Irreducible (X + C a : ℤ[X]) := by
  irreducibility (cert := .rabin 2)

/-- error: the goal is not of the form `Irreducible f` -/
#guard_msgs in
example : Nat.Prime 7 := by
  irreducibility (cert := .rabin 2)

/-- error: the polynomial is not irreducible modulo 3 -/
#guard_msgs in
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  irreducibility (cert := .rabin 3)

/-- error: 4 is not prime -/
#guard_msgs in
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  irreducibility (cert := .rabin 4)

/-- error: the polynomial is not monic -/
#guard_msgs in
example : Irreducible (2 * X ^ 2 + 1 : ℤ[X]) := by
  irreducibility (cert := .rabin 3)

/-- error: the polynomial is constant -/
#guard_msgs in
example : Irreducible (1 : ℤ[X]) := by
  irreducibility (cert := .rabin 2)

/--
error: provide a certificate, such as `irreducibility (cert := .rabin p)` for a prime `p` modulo
which the polynomial is irreducible
-/
#guard_msgs in
example : Irreducible (X ^ 2 + 1 : ℤ[X]) := by
  irreducibility

/-- error: the polynomial is not in `ℤ[X]` -/
#guard_msgs in
example : Irreducible (X ^ 2 + 1 : ℚ[X]) := by
  irreducibility (cert := .rabin 3)
