/-
Copyright (c) 2026 Joshua Elfers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Elfers
-/
module

public import Mathlib.Algebra.Polynomial.Degree.Defs
public import Mathlib.Basic.Complex.Basic
public import Mathlib.Tactic.FieldSimp
public import Mathlib.Tactic.LinearCombination
public import Mathlib.Tactic.Ring

/-!
# Terminal polynomial reduction and cyclic root invariants

The algebraic core of the synchronized Collatz transformation of alternating
Dirichlet expressions: a quadratic polynomial whose coefficients sum to zero
factors as `(1 - X)(A - CX)`, in each of the three cyclic phases, and the
three resulting second-factor roots `A / C`, `B / A`, `C / B` have product `1`.

AI assistance disclosure: the Lean formalization in this file was produced
with substantial AI assistance (Muse, by Meta) from the author's manuscript,
and was reviewed and verified by the author before submission.
-/

@[expose] public section

open Polynomial

namespace SynchronizedCollatz

/-- The terminal polynomial reduction, as a polynomial identity over `ℂ`:
if `a + b + c = 0` then `a + bX + cX² = (1 - X)(a - cX)`. -/
theorem terminal_polynomial_factor {a b c : ℂ} (h : a + b + c = 0) :
    C a + C b * X + C c * X ^ 2 = (1 - X) * (C a - C c * X) := by
  have hb : b = -a - c := by linear_combination h
  rw [hb]
  simp only [map_neg, map_sub]
  ring

/-- The terminal polynomial reduction in each of the three cyclic phases. -/
theorem terminal_polynomial_factor_cycle {a b c : ℂ} (h : a + b + c = 0) :
    (C a + C b * X + C c * X ^ 2 = (1 - X) * (C a - C c * X))
    ∧ (C b + C c * X + C a * X ^ 2 = (1 - X) * (C b - C a * X))
    ∧ (C c + C a * X + C b * X ^ 2 = (1 - X) * (C c - C b * X)) := by
  refine ⟨terminal_polynomial_factor h, terminal_polynomial_factor (by linear_combination h),
    terminal_polynomial_factor (by linear_combination h)⟩

/-- The same factorization evaluated at a complex number `z`. -/
theorem terminal_factor_eval {a b c : ℂ} (h : a + b + c = 0) (z : ℂ) :
    a + b * z + c * z ^ 2 = (1 - z) * (a - c * z) := by
  have hb : b = -a - c := by linear_combination h
  rw [hb]; ring

/-- The product of the three second-factor roots `a / c`, `b / a`, `c / b`
is `1`. -/
theorem roots_product {a b c : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) (hc : c ≠ 0) :
    (a / c) * (b / a) * (c / b) = 1 := by
  field_simp

end SynchronizedCollatz
