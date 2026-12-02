/-
Copyright (c) 2026 ArkLib Contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Coratger
-/
module

import Mathlib.Data.ZMod.Basic
import Mathlib.RingTheory.Henselian

/-!
# Tests for `Mathlib.RingTheory.Henselian`

Shows that the Jacobson radical hypothesis cannot be dropped from
`Polynomial.eq_of_isRoot_of_sub_mem`: over `ZMod 6` with `I = (3)`, the polynomial `2X` has
distinct roots `0` and `3` agreeing modulo `I`, while its derivative `2` is a unit modulo `I`.
-/

open Polynomial

example {R : Type*} [CommRing R] {I : Ideal R} (hI : I ≤ Ring.jacobson R)
    {f : R[X]} {a₀ a b : R} (h₂ : IsUnit (Ideal.Quotient.mk I (f.derivative.eval a₀)))
    (ha : f.IsRoot a) (ha₀ : a - a₀ ∈ I) (hb : f.IsRoot b) (hb₀ : b - a₀ ∈ I) : a = b :=
  Polynomial.eq_of_isRoot_of_sub_mem hI h₂ ha ha₀ hb hb₀

example :
    let I : Ideal (ZMod 6) := Ideal.span {3}
    let f : Polynomial (ZMod 6) := Polynomial.C 2 * Polynomial.X
    IsUnit (Ideal.Quotient.mk I (f.derivative.eval 0)) ∧ f.IsRoot 0 ∧ (0 - 0 : ZMod 6) ∈ I ∧
      f.IsRoot 3 ∧ (3 - 0 : ZMod 6) ∈ I ∧ (0 : ZMod 6) ≠ 3 := by
  intro I f
  have h3 : (3 : ZMod 6) ∈ I := Ideal.mem_span_singleton_self 3
  refine ⟨?_, by simp [f], by simp, ?_, by simpa using h3, by decide⟩
  · refine IsUnit.of_mul_eq_one (Ideal.Quotient.mk I 2) ?_
    rw [← map_mul, ← map_one (Ideal.Quotient.mk I), Ideal.Quotient.eq]
    have h : (f.derivative.eval 0 * 2 - 1 : ZMod 6) = 3 := by
      simp only [f, Polynomial.derivative_mul, Polynomial.derivative_C, Polynomial.derivative_X,
        Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_X,
        Polynomial.eval_one, Polynomial.eval_zero]
      decide
    rw [h]
    exact h3
  · simp only [f, Polynomial.IsRoot.def, Polynomial.eval_mul, Polynomial.eval_C,
      Polynomial.eval_X]
    decide
