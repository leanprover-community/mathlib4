/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Attaching a leaf to a Cartan matrix

This file defines `CartanMatrix.addLeaf`, which adds to a matrix indexed by `Fin n` a new index
joined only to a given index. In terms of Dynkin diagrams, it attaches a new leaf node. This is the
basic step in the classification of finite Cartan matrices, which removes one leaf at a time.

## Main definitions

* `CartanMatrix.addLeaf'`: attach a new index to a matrix with an arbitrary index type, as a block
  matrix.
* `CartanMatrix.addLeaf`: the same for a matrix indexed by `Fin n`, with the new index last.

## Main results

* `Matrix.IsFiniteCartan.addLeaf_submatrix_of_injective`: restricting the old indices preserves
  being a finite Cartan matrix.
* `Matrix.IsFiniteCartan.le_one_of_addLeaf_of_mulVec_le`: a constraint on test vectors for a
  finite Cartan matrix obtained by attaching a leaf.
* `Matrix.IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le`: a test vector showing that
  `addLeaf M k a b` is a finite Cartan matrix only if `a = 0` and `b = 0`.
-/

open Function Matrix

public section

namespace CartanMatrix

open Matrix

/-- Given an `n × n` matrix `M`, this builds an `(n + 1) × (n + 1)` block matrix with `M` in the
top-left block, `!![2]` in the `1 x 1` bottom-right block, and singleton vectors in the
`1 × n` and `n × 1` blocks, with prescibed non-zero values.

See also `CartanMatrix.reindex_addLeaf'_eq_addLeaf`. -/
@[expose] def addLeaf' {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℤ) (k : ι) (a b : ℤ) :
    Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℤ :=
  fromBlocks M (single k 0 a) (single 0 k b) !![2]

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (a b : ℤ)

open Fin in
/-- A variant of `CartanMatrix.addLeaf'` which is specialised to `Fin`-indexed matrices.

See also `CartanMatrix.reindex_addLeaf'_eq_addLeaf`. -/
@[expose] def addLeaf :
    Matrix (Fin (n + 1)) (Fin (n + 1)) ℤ :=
  .of <| snoc (fun i ↦ snoc (M i) ((Pi.single k a : Fin n → ℤ) i)) (snoc (Pi.single k b) 2)

@[simp] lemma addLeaf_castSucc_castSucc (i j : Fin n) :
    addLeaf M k a b i.castSucc j.castSucc = M i j := by
  simp [addLeaf]

@[simp] lemma addLeaf_castSucc_last (i : Fin n) :
    addLeaf M k a b i.castSucc (Fin.last n) = if i = k then a else 0 := by
  simp [addLeaf, Pi.single_apply]

@[simp] lemma addLeaf_last_castSucc (j : Fin n) :
    addLeaf M k a b (Fin.last n) j.castSucc = if j = k then b else 0 := by
  simp [addLeaf, Pi.single_apply]

@[simp] lemma addLeaf_last_last : addLeaf M k a b (Fin.last n) (Fin.last n) = 2 := by
  simp [addLeaf]

lemma addLeaf_apply_apply (i j : Fin (n + 1)) :
    addLeaf M k a b i j =
      if hi : (i : ℕ) < n then
        if hj : (j : ℕ) < n then M ⟨i, hi⟩ ⟨j, hj⟩ else if (i : ℕ) = k then a else 0
      else if (j : ℕ) < n then (if (j : ℕ) = k then b else 0) else 2 := by
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [Fin.ext_iff]

lemma reindex_addLeaf'_eq_addLeaf :
    letI e : Fin n ⊕ Fin 1 ≃ Fin (n + 1) := finSumFinEquiv
    (addLeaf' M k a b).reindex e e = addLeaf M k a b := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [single_apply, eq_comm, addLeaf']

@[simp]
lemma addLeaf_transpose : (addLeaf M k a b)ᵀ = addLeaf Mᵀ k b a := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp

lemma addLeaf_submatrix (σ : Equiv.Perm (Fin n)) :
    letI e : Equiv.Perm (Fin <| n + 1) := σ.viaFintypeEmbedding Fin.castSuccEmb
    addLeaf (M.submatrix σ σ) k a b = (addLeaf M (σ k) a b).submatrix e e := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [σ.injective.eq_iff]

variable {M k a b}

lemma _root_.Matrix.IsGeneralizedCartan.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul
    (h : (addLeaf M k a b).IsGeneralizedCartan) (ha : a ≠ 0) :
    a = -1 ∧ b = -1 ∨ 2 ≤ a * b := by
  replace ha : addLeaf M k a b k.castSucc (Fin.last n) ≠ 0 := by simpa using ha
  simpa using h.eq_neg_one_and_eq_neg_one_or_two_le_mul ha

lemma _root_.Matrix.IsFiniteCartan.addLeaf_submatrix_of_injective {m : ℕ} {f : Fin m → Fin n}
    (hf : Injective f) {k : Fin m} (h : (addLeaf M (f k) a b).IsFiniteCartan) :
    (addLeaf (M.submatrix f f) k a b).IsFiniteCartan := by
  let g : Fin (m + 1) → Fin (n + 1) := Fin.snoc (Fin.castSucc ∘ f) (Fin.last n)
  have hg : Injective g :=
    Fin.snoc_injective_of_injective ((Fin.castSucc_injective n).comp hf) (by simp)
  have : addLeaf (M.submatrix f f) k a b = (addLeaf M (f k) a b).submatrix g g := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;> simp [g, hf.eq_iff]
  rw [this]
  exact h.submatrix hg

lemma _root_.Matrix.IsFiniteCartan.le_one_of_addLeaf_of_mulVec_le (ha : a ≠ 0) (x : Fin n → ℤ)
    (hM : (addLeaf M k a b).IsFiniteCartan)
    (hMx : M *ᵥ x ≤ Pi.single k 1 := by decide) :
    x k ≤ 1 := by
  by_contra! hxk
  have hab : a < 0 ∧ b < 0 := by
    have := hM.pair_apply_apply_mem_set (Fin.castSucc_ne_last k)
    aesop
  suffices 0 ≤ -(Fin.snoc x 1 : Fin (n + 1) → ℤ) by simpa using this (Fin.last n)
  refine hM.nonneg_of_mulVec_nonneg fun i ↦ ?_
  rw [mulVec_neg, Pi.neg_apply, Pi.zero_apply, neg_nonneg]
  induction i using Fin.lastCases with
  | last => simp [mulVec, dotProduct, Fin.sum_univ_castSucc]; nlinarith
  | cast i =>
    have hMx : (M *ᵥ x) i ≤ if i = k then 1 else 0 := by simpa [Pi.single_apply] using hMx i
    have : (addLeaf M k a b *ᵥ Fin.snoc x 1) i.castSucc = (M *ᵥ x) i + if i = k then a else 0 := by
      simp [mulVec, dotProduct, Fin.sum_univ_castSucc]
    rw [this]
    split_ifs at hMx ⊢ <;> lia

lemma _root_.Matrix.IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le
    (hM : (addLeaf M k a b).IsFiniteCartan) (x : Fin n → ℤ)
    (hxk : 2 ≤ x k := by decide)
    (hMx : M *ᵥ x ≤ Pi.single k 1 := by decide) :
    a = 0 ∧ b = 0 := by
  suffices a = 0 from ⟨this, by simpa [this] using hM.zero_comm k.castSucc (Fin.last n)⟩
  by_contra ha
  have := hM.le_one_of_addLeaf_of_mulVec_le ha x hMx
  lia

end CartanMatrix

end
