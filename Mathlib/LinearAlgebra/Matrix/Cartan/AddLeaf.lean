/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

/-!
# Attaching a leaf to a matrix

This file defines `Matrix.addLeaf X u a b`, the matrix indexed by `Fin (n + 1)` obtained from a
matrix `X` indexed by `Fin n` by adding a new index `Fin.last n` joined only to `u`. It is used to
classify the Cartan matrices of finite type by induction on their size.

## Main definitions

* `Matrix.addLeaf`: add an index to a matrix indexed by `Fin n`, joined to a single index.

## Main results

* `Matrix.addLeaf_transpose`, `Matrix.addLeaf_submatrix`: compatibility with transposition and
  relabelling.
* `Matrix.isFiniteCartan_addLeaf_iff_of_submatrix_eq`: if a permutation `σ` fixes `X`, then
  attaching a leaf at `u` or at `σ u` gives a finite Cartan matrix in the same cases.
-/

@[expose] public section

namespace Matrix

/-- The matrix obtained from `X` by adding a new index `Fin.last n` joined only to `u`, with entries
`a` at `(u, Fin.last n)` and `b` at `(Fin.last n, u)`. -/
def addLeaf {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (u : Fin n) (a b : ℤ) :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  of fun i j ↦
    if hi : (i : ℕ) < n then
      if hj : (j : ℕ) < n then X ⟨i, hi⟩ ⟨j, hj⟩ else if (i : ℕ) = u then a else 0
    else if (j : ℕ) < n then (if (j : ℕ) = u then b else 0) else 2

section addLeaf

variable {n : ℕ} (X : Matrix (Fin n) (Fin n) ℤ) (u : Fin n) (a b : ℤ)

@[simp] lemma addLeaf_castSucc_castSucc (i j : Fin n) :
    addLeaf X u a b i.castSucc j.castSucc = X i j := by
  simp [addLeaf]

@[simp] lemma addLeaf_castSucc_last (i : Fin n) :
    addLeaf X u a b i.castSucc (Fin.last n) = if i = u then a else 0 := by
  simp [addLeaf, Fin.ext_iff]

@[simp] lemma addLeaf_last_castSucc (j : Fin n) :
    addLeaf X u a b (Fin.last n) j.castSucc = if j = u then b else 0 := by
  simp [addLeaf, Fin.ext_iff]

@[simp] lemma addLeaf_last_last : addLeaf X u a b (Fin.last n) (Fin.last n) = 2 := by
  simp [addLeaf]

lemma addLeaf_transpose : (addLeaf X u a b)ᵀ = addLeaf Xᵀ u b a := by
  ext i j
  simp only [addLeaf, transpose_apply, of_apply]
  split_ifs <;> rfl

lemma addLeaf_submatrix (σ : Equiv.Perm (Fin n)) :
    addLeaf (X.submatrix σ σ) u a b =
      (addLeaf X (σ u) a b).submatrix (finSuccEquivLast.symm.permCongr σ.optionCongr)
        (finSuccEquivLast.symm.permCongr σ.optionCongr) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [Equiv.permCongr_apply, finSuccEquivLast_castSucc, σ.injective.eq_iff]

/-- If a permutation `σ` fixes `X`, then attaching a leaf at `u` and at `σ u` give the same matrix
up to relabelling. -/
lemma isFiniteCartan_addLeaf_iff_of_submatrix_eq {σ : Equiv.Perm (Fin n)}
    (hσ : X.submatrix σ σ = X) :
    (addLeaf X (σ u) a b).IsFiniteCartan ↔ (addLeaf X u a b).IsFiniteCartan := by
  conv_rhs => rw [← hσ, addLeaf_submatrix]
  simp

end addLeaf

end Matrix
