/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman
-/
module

public import Batteries.Data.Fin.Lemmas
public import Mathlib.LinearAlgebra.Matrix.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Array representation of matrices

This file relates `Fin`-indexed matrices to arrays of their entries in row-major ordering. This
means that, for an `m` by `n` matrix, the entry at row `i` and column `j` can be found at
index `n * i + j` in the array.

## Main definitions

* `Matrix.ofArray A h`: The matrix with `m` rows and `n` columns whose entries are obtained from the
  array `A` of size `m * n` in row-major ordering.
* `Matrix.toArray A`: The array of entries of a matrix stored in row-major ordering.

## Implementation notes

The index in the array is computed using `Fin.mkDivMod` so that `Fin.divNat` and `Fin.modNat` can be
used to recover the matrix row and column from the array index.
-/

public section

/-- Evaluate `Nat.mkDivMod` on numerals. This is needed when the indices of a matrix literal only
become numerals after `Fin.coe_mkDivMod` has already fired, e.g., after `Fin.forall_fin_two`. -/
@[simp]
theorem Nat.mkDivMod_ofNat {n : ℕ} [NeZero n] (i j : ℕ) :
    Nat.mkDivMod (no_index (OfNat.ofNat i)) (no_index (OfNat.ofNat j : Fin n)) = n * i + j % n :=
  rfl

/-- In a matrix with a single column, the array index of an entry is its row index. This lets `simp`
compute the entries of column vectors such as `!![a; b; c] 1 j`. -/
@[simp]
theorem Nat.mkDivMod_fin_one (i : ℕ) (j : Fin 1) : Nat.mkDivMod i j = i := by
  rw [Nat.mkDivMod_def]
  have := j.isLt
  omega

/-- In the first row of a matrix, the array index of an entry is its column index. -/
@[simp]
theorem Nat.zero_mkDivMod {n : ℕ} (j : Fin n) : Nat.mkDivMod 0 j = j := by
  rw [Nat.mkDivMod_def]
  omega

namespace Fin

/-- Evaluate `Fin.mkDivMod` on numerals. This lets `simp` compute the entries of matrix literals
such as `!![a, b; c, d] 1 0`. -/
@[simp]
theorem mkDivMod_ofNat {m n : ℕ} [NeZero m] [NeZero n] (i j : ℕ) :
    mkDivMod (no_index (OfNat.ofNat i : Fin m)) (no_index (OfNat.ofNat j : Fin n)) =
      ⟨n * (i % m) + j % n, (mkDivMod (OfNat.ofNat i : Fin m) (OfNat.ofNat j : Fin n)).isLt⟩ :=
  rfl

/-- Evaluate `Fin.divNat` on numerals. This lets `simp` compute the transpose and submatrices of
matrix literals. -/
@[simp]
theorem divNat_ofNat {m n : ℕ} [NeZero (m * n)] (k : ℕ) :
    divNat (no_index (OfNat.ofNat k : Fin (m * n))) =
      ⟨k % (m * n) / n, (divNat (OfNat.ofNat k : Fin (m * n))).isLt⟩ :=
  rfl

/-- Evaluate `Fin.modNat` on numerals. This lets `simp` compute the transpose and submatrices of
matrix literals. -/
@[simp]
theorem modNat_ofNat {m n : ℕ} [NeZero (m * n)] (k : ℕ) :
    modNat (no_index (OfNat.ofNat k : Fin (m * n))) =
      ⟨k % (m * n) % n, (modNat (OfNat.ofNat k : Fin (m * n))).isLt⟩ :=
  rfl

end Fin

namespace Matrix

variable {R : Type*}

/-- Construct a matrix from an array in row-major ordering.

This is exposed so that `rfl` and `decide` can compute the entries of `!![...]` literals, which
are built using it. -/
@[expose] def ofArray {m n : ℕ} (A : Array R) (hA : A.size = m * n) : Matrix (Fin m) (Fin n) R :=
  fun i j => A[Fin.mkDivMod i j]

@[simp]
theorem ofArray_apply {m n : ℕ} (A : Array R) (hA : A.size = m * n) (i : Fin m) (j : Fin n) :
    ofArray A hA i j = A[Fin.mkDivMod i j] := by
  simp [ofArray]

/-- A congruence lemma for `ofArray`, allowing `simp` to rewrite the entries of a matrix literal.
Without it, `simp` cannot rewrite the array since the size proof depends on it. -/
@[congr]
theorem ofArray_congr {m n : ℕ} {A B : Array R} (h : A = B) (hA : A.size = m * n) :
    ofArray A hA = ofArray B (h ▸ hA) := by
  subst h
  rfl

/-- The matrix constructed from the row-major array of `A`'s entries is `A`. -/
@[simp]
theorem ofArray_ofFn {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ofArray (.ofFn fun k : Fin (m * n) ↦ A k.divNat k.modNat) Array.size_ofFn = A := by
  ext i j
  rw [ofArray_apply, Fin.getElem_fin, Array.getElem_ofFn, Fin.divNat_mkDivMod,
    Fin.modNat_mkDivMod]

/-- The array of the entries of a matrix in row-major ordering. -/
def toArray {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : Array R :=
  .ofFn fun k : Fin (m * n) ↦ A k.divNat k.modNat

@[simp]
theorem size_toArray {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) : A.toArray.size = m * n :=
  Array.size_ofFn

@[simp]
theorem ofArray_toArray {m n : ℕ} (A : Matrix (Fin m) (Fin n) R) :
    ofArray A.toArray A.size_toArray = A :=
  ofArray_ofFn A

/-- The row-major array of the matrix constructed from an array is that array. -/
@[simp]
theorem toArray_ofArray {m n : ℕ} (A : Array R) (hA : A.size = m * n) :
    (ofArray A hA).toArray = A := by
  refine Array.ext (by simp [hA]) fun k hk hk' ↦ ?_
  simp [toArray, ofArray]

lemma ofArray_eq_of_getD [Zero R] {m n : ℕ} (A : Array R) (hA : A.size = m * n) :
    ofArray A hA = .of fun i j ↦ A.getD (n * i.val + j.val) 0 := by
  ext i j
  simp [ofArray, hA, ← Nat.mkDivMod_def, Nat.mkDivMod_lt_mul_of_lt i.isLt j]

end Matrix

end
