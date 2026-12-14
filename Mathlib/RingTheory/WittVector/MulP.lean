/-
Copyright (c) 2020 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.RingTheory.WittVector.IsPoly

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Multiplication by `n` in the ring of Witt vectors

In this file we show that multiplication by `n` in the ring of Witt vectors
is a polynomial function. We then use this fact to show that the composition of Frobenius
and Verschiebung is equal to multiplication by `p`.

## Main declarations

* `mulN_isPoly`: multiplication by `n` is a polynomial function

## References

* {cite "Haze09"}[Hazewinkel, _Witt Vectors_]
* {cite "CL21"}[Commelin and Lewis, _Formalizing the Ring of Witt Vectors_]
-/

@[expose] public section

namespace WittVector

variable {p : ℕ} {R : Type*} [hp : Fact p.Prime] [CommRing R]

local notation "𝕎" => WittVector p -- type as `\bbW`

open MvPolynomial

noncomputable section

variable (p) in
/-- `wittMulN p n` is the family of polynomials that computes
the coefficients of `x * n` in terms of the coefficients of the Witt vector `x`. -/
noncomputable def wittMulN : ℕ → ℕ → MvPolynomial ℕ ℤ
  | 0 => 0
  | n + 1 => fun k => aeval (Function.uncurry <| ![wittMulN n, X]) (wittAdd p k)

theorem mulN_coeff (n : ℕ) (x : 𝕎 R) (k : ℕ) :
    (x * n).coeff k = aeval x.coeff (wittMulN p n k) := by
  induction n generalizing k with
  | zero => simp only [Nat.cast_zero, mul_zero, zero_coeff, wittMulN, Pi.zero_apply, map_zero]
  | succ n ih =>
    rw [wittMulN, Nat.cast_add, Nat.cast_one, mul_add, mul_one, comp_aeval_apply, add_coeff]
    apply eval₂Hom_congr (RingHom.ext_int _ _) _ rfl
    ext1 ⟨b, i⟩
    fin_cases b
    · simp [Function.uncurry, Matrix.cons_val_zero, ih]
    · simp [Function.uncurry, Matrix.cons_val_one, aeval_X]

variable (p)

/-- Multiplication by `n` is a polynomial function. -/
@[is_poly]
theorem mulN_isPoly (n : ℕ) : IsPoly p fun _ _Rcr x => x * n :=
  ⟨⟨wittMulN p n, fun R _Rcr x => by funext k; exact mulN_coeff n x k⟩⟩

@[simp]
theorem aeval_wittMulN_wittPolynomial (n k : ℕ) :
    aeval (wittMulN p n) (wittPolynomial p ℤ k) = n * wittPolynomial p ℤ k := by
  induction n with
  | zero => simp [wittMulN, zero_mul]
  | succ n ih =>
    rw [wittMulN, ← comp_aeval_apply, wittAdd, aeval_wittStructureInt_wittPolynomial]
    simp only [map_add, Nat.cast_succ, aeval_X]
    rw [add_mul, one_mul, aeval_rename, aeval_rename]
    simp only [ih, Function.uncurry, Function.comp_def, aeval_X_left, AlgHom.id_apply,
      Matrix.cons_val_zero, Matrix.cons_val_one]

@[deprecated aeval_wittMulN_wittPolynomial +typeChanged (since := "2026-09-09")]
theorem bind₁_wittMulN_wittPolynomial (n k : ℕ) :
    bind₁ (wittMulN p n) (wittPolynomial p ℤ k) = n * wittPolynomial p ℤ k :=
  aeval_wittMulN_wittPolynomial p n k

end

end WittVector
