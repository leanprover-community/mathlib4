/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.RingTheory.Int.Basic

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Rat.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Squarefree rationals

This file gathers results about squarefreeness and rational numbers.

## Main results

* `Rat.sq_mul_squarefree_unique`: for a nonzero rational `q`, the squarefree integer `d` such that
  `q = r ^ 2 * d` for some rational `r` is unique.
* `Squarefree.not_isSquare_intCast`: a squarefree integer other than `1` is not a square in `ℚ`.
-/

public section

/-- For a nonzero rational `q`, the squarefree integer `d` such that `q = r ^ 2 * d` for some
rational `r` is unique. -/
theorem Rat.sq_mul_squarefree_unique {d₁ d₂ : ℤ} (h₁ : Squarefree d₁) (h₂ : Squarefree d₂)
    (r₁ r₂ : ℚ) (hr₁ : r₁ ≠ 0) (h : r₁ ^ 2 * d₁ = r₂ ^ 2 * d₂) :
    d₁ = d₂ := by
  rw [mul_comm, ← div_eq_iff_mul_eq (pow_ne_zero 2 hr₁), mul_div_right_comm, ← div_pow] at h
  refine Int.eq_of_squarefree_of_isSquare_mul h₁ h₂ ?_
  rw [← Rat.isSquare_intCast_iff, Int.cast_mul, ← h, mul_assoc, ← sq, ← mul_pow]
  exact IsSquare.sq _

/-- A squarefree integer `d` other than `1` is not a square in `ℚ`. This result is intended to
provide the `Fact (¬ IsSquare (d : ℚ))` assumption that makes `ℚ(√d) = QuadraticAlgebra ℚ d 0` a
field; see the implementation notes of `Mathlib.NumberTheory.NumberField.QuadraticField.Basic`. -/
theorem Squarefree.not_isSquare_intCast {d : ℤ} (hd : Squarefree d) (hd₁ : d ≠ 1) :
    ¬ IsSquare (d : ℚ) := by
  rw [Rat.isSquare_intCast_iff]
  rintro ⟨r, rfl⟩
  obtain h | h := Int.isUnit_iff.mp (hd r dvd_rfl) <;> simp [h] at hd₁
