/-
Copyright (c) 2022 Alexander Bentkamp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Bentkamp
-/
module

public import Mathlib.LinearAlgebra.Matrix.Hadamard
public import Mathlib.LinearAlgebra.Matrix.ZPow

import Mathlib.Algebra.Star.Pi

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Hermitian matrices

This file defines Hermitian matrices and some basic results about them.

See also `IsSelfAdjoint`, which generalizes this definition to other star rings.

Skew-Hermitian matrices have no separate predicate: a matrix `A` is skew-Hermitian when
`A ∈ skewAdjoint (Matrix n n α)`, and this file gives some basic results about them.

## Main definition

* `Matrix.IsHermitian` : a matrix `A : Matrix n n α` is Hermitian if `Aᴴ = A`.

## Tags

self-adjoint matrix, hermitian matrix, skew-adjoint matrix, skew-hermitian matrix
-/

@[expose] public section

-- TODO:
-- assert_not_exists MonoidAlgebra
assert_not_exists NormedGroup

namespace Matrix

variable {α β m n : Type*} {A : Matrix n n α}

section Star

variable [Star α] [Star β]

/-- A matrix is Hermitian if it is equal to its conjugate transpose. On the reals, this definition
captures symmetric matrices. -/
def IsHermitian (A : Matrix n n α) : Prop := Aᴴ = A

instance (A : Matrix n n α) [Decidable (Aᴴ = A)] : Decidable (IsHermitian A) :=
  inferInstanceAs <| Decidable (_ = _)

theorem IsHermitian.eq {A : Matrix n n α} (h : A.IsHermitian) : Aᴴ = A := h

theorem isHermitian_iff_isSelfAdjoint {A : Matrix n n α} :
    A.IsHermitian ↔ IsSelfAdjoint A := Iff.rfl

protected alias ⟨IsHermitian.isSelfAdjoint, _root_.IsSelfAdjoint.isHermitian⟩ :=
  isHermitian_iff_isSelfAdjoint

theorem IsHermitian.star_eq (hA : A.IsHermitian) : star A = A := hA.isSelfAdjoint.star_eq

theorem IsHermitian.ext {A : Matrix n n α} : (∀ i j, star (A j i) = A i j) → A.IsHermitian := by
  intro h; ext i j; exact h i j

theorem IsHermitian.apply {A : Matrix n n α} (h : A.IsHermitian) (i j : n) : star (A j i) = A i j :=
  congr($h _ _)

theorem IsHermitian.ext_iff {A : Matrix n n α} : A.IsHermitian ↔ ∀ i j, star (A j i) = A i j :=
  ⟨IsHermitian.apply, IsHermitian.ext⟩

@[simp] lemma isHermitian_iff_isSymm [TrivialStar α] {A : Matrix n n α} :
    A.IsHermitian ↔ A.IsSymm := by
  simp [IsHermitian.ext_iff, IsSymm.ext_iff]

lemma IsHermitian.isSymm [TrivialStar α] {A : Matrix n n α} (hA : A.IsHermitian) : A.IsSymm :=
  isHermitian_iff_isSymm.mp hA

@[simp]
theorem IsHermitian.map {A : Matrix n n α} (h : A.IsHermitian) (f : α → β)
    (hf : Function.Semiconj f star star) : (A.map f).IsHermitian := by
  rw [IsHermitian, ← conjTranspose_map f hf, h.eq]

@[simp]
theorem isHermitian_map_iff {A : Matrix n n α} {f : α → β} (hf : Function.Semiconj f star star)
    (hinj : f.Injective) : (A.map f).IsHermitian ↔ A.IsHermitian := by
  rw [IsHermitian, IsHermitian, ← conjTranspose_map f hf, map_injective hinj |>.eq_iff]

@[simp, nontriviality]
theorem IsHermitian.of_subsingleton {A : Matrix n n α} [Subsingleton α] : A.IsHermitian :=
  .ext fun _ _ ↦ Subsingleton.elim ..

theorem IsHermitian.transpose {A : Matrix n n α} (h : A.IsHermitian) : Aᵀ.IsHermitian := by
  rw [IsHermitian, conjTranspose, transpose_map]
  congrm $(h).transpose

@[simp]
theorem isHermitian_transpose_iff {A : Matrix n n α} : Aᵀ.IsHermitian ↔ A.IsHermitian :=
  ⟨by intro h; rw [← transpose_transpose A]; exact IsHermitian.transpose h, IsHermitian.transpose⟩

theorem IsHermitian.conjTranspose {A : Matrix n n α} (h : A.IsHermitian) : Aᴴ.IsHermitian :=
  h.transpose.map _ fun _ => rfl

@[simp]
theorem IsHermitian.submatrix {A : Matrix n n α} (h : A.IsHermitian) (f : m → n) :
    (A.submatrix f f).IsHermitian := (conjTranspose_submatrix _ _ _).trans (h.symm ▸ rfl)

/-- A matrix `M : Matrix n n R` is Hermitian iff every finite principal submatrix is
Hermitian. -/
theorem isHermitian_iff_submatrix_finset {M : Matrix n n α} :
    M.IsHermitian ↔ ∀ s : Finset n, (M.submatrix (↑) (↑) : Matrix s s α).IsHermitian := by
  classical
  refine ⟨fun hM s ↦ hM.submatrix _, fun h ↦ Matrix.ext fun i j ↦ ?_⟩
  exact (h {i, j}).apply ⟨i, by simp⟩ ⟨j, by simp⟩

@[simp]
theorem isHermitian_submatrix_equiv {A : Matrix n n α} (e : m ≃ n) :
    (A.submatrix e e).IsHermitian ↔ A.IsHermitian :=
  ⟨fun h => by simpa using h.submatrix e.symm, fun h => h.submatrix _⟩

theorem IsHermitian.reindex {A : Matrix n n α} (h : A.IsHermitian) (f : n ≃ m) :
    (A.reindex f f).IsHermitian := by
  rw [reindex_apply]
  apply submatrix h

theorem isHermitian_reindex_iff {A : Matrix n n α} (f : n ≃ m) :
    (A.reindex f f).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, (·.reindex f)⟩
  simpa using h.reindex f.symm

theorem conjTranspose_comp {I J K L : Type*} (M : Matrix I J (Matrix K L α)) :
    (comp I J K L α M)ᴴ = comp J I L K α (Mᵀ.map (·ᴴ)) :=
  rfl

/-- When the inner matrices are square we can use the induced star operation -/
theorem conjTranspose_comp' {I J K : Type*} (M : Matrix I J (Matrix K K α)) :
    (comp I J K K α M)ᴴ = comp J I K K α Mᴴ :=
  rfl

theorem isHermitian_comp_iff {A : Matrix m m (Matrix n n α)} :
    (A.comp m m n n α).IsHermitian ↔ A.IsHermitian := by
  rw [IsHermitian, IsHermitian, conjTranspose_comp', comp .. |>.injective.eq_iff]

theorem isHermitian_comp_iff_forall {A : Matrix m m (Matrix n n α)} :
    (A.comp m m n n α).IsHermitian ↔ ∀ i j i' j', star (A j i j' i') = A i j i' j' := by
  simp [IsHermitian.ext_iff]
  grind

end Star

section InvolutiveStar

variable [InvolutiveStar α]

@[simp]
theorem isHermitian_conjTranspose_iff {A : Matrix n n α} : Aᴴ.IsHermitian ↔ A.IsHermitian :=
  IsSelfAdjoint.star_iff

/-- A block matrix `A.from_blocks B C D` is Hermitian,
if `A` and `D` are Hermitian and `Bᴴ = C`. -/
theorem IsHermitian.fromBlocks {A : Matrix m m α} {B : Matrix m n α} {C : Matrix n m α}
    {D : Matrix n n α} (hA : A.IsHermitian) (hBC : Bᴴ = C) (hD : D.IsHermitian) :
    (A.fromBlocks B C D).IsHermitian := by
  have hCB : Cᴴ = B := by rw [← hBC, conjTranspose_conjTranspose]
  unfold Matrix.IsHermitian
  rw [fromBlocks_conjTranspose, hBC, hCB, hA, hD]

/-- This is the `iff` version of `Matrix.IsHermitian.fromBlocks`. -/
theorem isHermitian_fromBlocks_iff {A : Matrix m m α} {B : Matrix m n α} {C : Matrix n m α}
    {D : Matrix n n α} :
    (A.fromBlocks B C D).IsHermitian ↔ A.IsHermitian ∧ Bᴴ = C ∧ Cᴴ = B ∧ D.IsHermitian :=
  ⟨fun h =>
    ⟨congr(toBlocks₁₁ $h), congr(toBlocks₂₁ $h), congr(toBlocks₁₂ $h), congr(toBlocks₂₂ $h)⟩,
    fun ⟨hA, hBC, _hCB, hD⟩ => IsHermitian.fromBlocks hA hBC hD⟩

end InvolutiveStar

/-- The Hadamard product of Hermitian matrices is Hermitian. -/
theorem IsHermitian.hadamard [CommMonoid α] [StarMul α] {A B : Matrix n n α}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : (A ⊙ B).IsHermitian := by
  rw [IsHermitian, conjTranspose_hadamard, hB.eq, hA.eq, hadamard_comm]

section AddMonoid

variable [AddMonoid α] [StarAddMonoid α]

/-- A diagonal matrix is Hermitian if the entries are self-adjoint (as a vector) -/
theorem isHermitian_diagonal_of_self_adjoint [DecidableEq n] (v : n → α) (h : IsSelfAdjoint v) :
    (diagonal v).IsHermitian :=
  (-- TODO: add a `pi.has_trivial_star` instance and remove the `funext`
        diagonal_conjTranspose v).trans <| congr_arg _ h

/-- A diagonal matrix is Hermitian if each diagonal entry is self-adjoint -/
lemma isHermitian_diagonal_iff [DecidableEq n] {d : n → α} :
    IsHermitian (diagonal d) ↔ (∀ i : n, IsSelfAdjoint (d i)) := by
  simp [isSelfAdjoint_iff, IsHermitian, conjTranspose, diagonal_transpose, diagonal_map]

/-- A block diagonal matrix is Hermitian if and only if each block is Hermitian. -/
theorem isHermitian_blockDiagonal'_iff [DecidableEq n] {p : n → Type*}
    {M : ∀ i, Matrix (p i) (p i) α} : (blockDiagonal' M).IsHermitian ↔ ∀ i, (M i).IsHermitian := by
  grind [IsHermitian, blockDiagonal'_conjTranspose, blockDiagonal'_inj]

/-- A block diagonal matrix whose components are all equal is Hermitian if
and only if each block is Hermitian. -/
theorem isHermitian_blockDiagonal_iff [DecidableEq n] {M : n → Matrix m m α} :
    (blockDiagonal M).IsHermitian ↔ ∀ i, (M i).IsHermitian := by
  simpa [IsHermitian] using isHermitian_blockDiagonal'_iff

/-- A diagonal matrix is Hermitian if the entries have the trivial `star` operation
(such as on the reals). -/
theorem isHermitian_diagonal [TrivialStar α] [DecidableEq n] (v : n → α) :
    (diagonal v).IsHermitian :=
  isHermitian_diagonal_of_self_adjoint _ (IsSelfAdjoint.all _)

@[simp]
theorem isHermitian_zero : (0 : Matrix n n α).IsHermitian :=
  IsSelfAdjoint.zero _

@[simp]
theorem IsHermitian.add {A B : Matrix n n α} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A + B).IsHermitian :=
  IsSelfAdjoint.add hA hB

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid α] [StarAddMonoid α]

theorem isHermitian_add_transpose_self (A : Matrix n n α) : (A + Aᴴ).IsHermitian :=
  IsSelfAdjoint.add_star_self A

theorem isHermitian_transpose_add_self (A : Matrix n n α) : (Aᴴ + A).IsHermitian :=
  IsSelfAdjoint.star_add_self A

end AddCommMonoid

section AddGroup

variable [AddGroup α] [StarAddMonoid α]

@[simp]
theorem IsHermitian.neg {A : Matrix n n α} (h : A.IsHermitian) : (-A).IsHermitian :=
  IsSelfAdjoint.neg h

@[simp]
theorem isHermitian_neg_iff {A : Matrix n n α} : (-A).IsHermitian ↔ A.IsHermitian := by
  refine ⟨fun h ↦ ?_, (·.neg)⟩
  rw [← neg_neg A]
  exact h.neg

@[simp]
theorem IsHermitian.sub {A B : Matrix n n α} (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (A - B).IsHermitian :=
  IsSelfAdjoint.sub hA hB

end AddGroup

/-! ### Skew-Hermitian matrices

A matrix `A` is skew-Hermitian when `A ∈ skewAdjoint (Matrix n n α)`, that is, when `Aᴴ = -A`.
Closure under addition, negation and subtraction comes from the `AddSubgroup` structure of
`skewAdjoint` (`add_mem`, `neg_mem`, `sub_mem`). -/

section AddCommGroup

variable [AddCommGroup α] [StarAddMonoid α]

theorem mem_skewAdjoint_iff : A ∈ skewAdjoint (Matrix n n α) ↔ Aᴴ = -A :=
  skewAdjoint.mem_iff

theorem mem_skewAdjoint_iff_forall :
    A ∈ skewAdjoint (Matrix n n α) ↔ ∀ i j, star (A j i) = -A i j :=
  mem_skewAdjoint_iff.trans ext_iff.symm

theorem transpose_mem_skewAdjoint (h : A ∈ skewAdjoint (Matrix n n α)) :
    Aᵀ ∈ skewAdjoint (Matrix n n α) := by
  rw [mem_skewAdjoint_iff, conjTranspose_transpose_eq_transpose_conjTranspose,
    mem_skewAdjoint_iff.mp h, transpose_neg]

@[simp]
theorem transpose_mem_skewAdjoint_iff :
    Aᵀ ∈ skewAdjoint (Matrix n n α) ↔ A ∈ skewAdjoint (Matrix n n α) :=
  ⟨transpose_mem_skewAdjoint, transpose_mem_skewAdjoint⟩

theorem conjTranspose_mem_skewAdjoint (h : A ∈ skewAdjoint (Matrix n n α)) :
    Aᴴ ∈ skewAdjoint (Matrix n n α) := by
  rw [mem_skewAdjoint_iff, conjTranspose_conjTranspose, mem_skewAdjoint_iff.mp h, neg_neg]

@[simp]
theorem conjTranspose_mem_skewAdjoint_iff :
    Aᴴ ∈ skewAdjoint (Matrix n n α) ↔ A ∈ skewAdjoint (Matrix n n α) :=
  ⟨fun h => by simpa using conjTranspose_mem_skewAdjoint h, conjTranspose_mem_skewAdjoint⟩

/-- A diagonal matrix is skew-Hermitian if and only if each diagonal entry is skew-adjoint. -/
@[simp]
theorem diagonal_mem_skewAdjoint_iff [DecidableEq n] {d : n → α} :
    diagonal d ∈ skewAdjoint (Matrix n n α) ↔ ∀ i, d i ∈ skewAdjoint α := by
  rw [mem_skewAdjoint_iff]
  simp [skewAdjoint.mem_iff]

/-- Each diagonal entry of a skew-Hermitian matrix is skew-adjoint. -/
theorem diag_apply_mem_skewAdjoint (h : A ∈ skewAdjoint (Matrix n n α)) (i : n) :
    diag A i ∈ skewAdjoint α :=
  skewAdjoint.mem_iff.mpr <| mem_skewAdjoint_iff_forall.mp h i i

end AddCommGroup

section StarModule

variable {R : Type*} [Star R] [Star α] [SMul R α] [StarModule R α]

theorem IsHermitian.smul {A : Matrix n n α} (h : A.IsHermitian) {k : R} (hk : IsSelfAdjoint k) :
    (k • A).IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hk.star_eq, h.eq]

end StarModule

section MulAction_StarModule

variable {R : Type*} [Monoid R] [Star R] [Star α] [MulAction R α] [StarModule R α]

theorem IsHermitian.of_smul {A : Matrix n n α} {k : R} [Invertible k] (h : (k • A).IsHermitian)
    (hk : IsSelfAdjoint k) : A.IsHermitian := by
  rw [IsHermitian, conjTranspose_smul, hk.star_eq] at h
  simpa using! congr(⅟k • $h)

/-- Assumes `IsSelfAdjoint ⅟k` instead of `IsSelfAdjoint k`.
These are equivalent given `StarMul R` -/
theorem IsHermitian.of_smul' {A : Matrix n n α} {k : R} [Invertible k] (h : (k • A).IsHermitian)
    (hk : IsSelfAdjoint ⅟k) : A.IsHermitian := by
  rw [← invOf_smul_smul k A]
  exact h.smul hk

@[simp]
theorem isHermitian_smul_iff {A : Matrix n n α} {k : R} [Invertible k] (hk : IsSelfAdjoint k) :
    (k • A).IsHermitian ↔ A.IsHermitian :=
  ⟨(·.of_smul hk), (·.smul hk)⟩

end MulAction_StarModule

section NonUnitalSemiring

variable [NonUnitalSemiring α] [StarRing α]

/-- Note this is more general than `IsSelfAdjoint.mul_star_self` as `B` can be rectangular. -/
theorem isHermitian_mul_conjTranspose_self [Fintype n] (A : Matrix m n α) :
    (A * Aᴴ).IsHermitian := by rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Note this is more general than `IsSelfAdjoint.star_mul_self` as `B` can be rectangular. -/
theorem isHermitian_conjTranspose_mul_self [Fintype m] (A : Matrix m n α) :
    (Aᴴ * A).IsHermitian := by
  rw [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose]

/-- Note this is more general than `IsSelfAdjoint.conjugate'` as `B` can be rectangular. -/
theorem isHermitian_conjTranspose_mul_mul [Fintype m] {A : Matrix m m α} (B : Matrix m n α)
    (hA : A.IsHermitian) : (Bᴴ * A * B).IsHermitian := by
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

/-- Note this is more general than `IsSelfAdjoint.conjugate` as `B` can be rectangular. -/
theorem isHermitian_mul_mul_conjTranspose [Fintype m] {A : Matrix m m α} (B : Matrix n m α)
    (hA : A.IsHermitian) : (B * A * Bᴴ).IsHermitian := by
  simp only [IsHermitian, conjTranspose_mul, conjTranspose_conjTranspose, hA.eq, Matrix.mul_assoc]

lemma IsHermitian.commute_iff [Fintype n] {A B : Matrix n n α}
    (hA : A.IsHermitian) (hB : B.IsHermitian) : Commute A B ↔ (A * B).IsHermitian :=
  hA.isSelfAdjoint.commute_iff hB.isSelfAdjoint

lemma IsHermitian.star_dotProduct_mulVec_comm [Fintype n] {A : Matrix n n α}
    (hA : A.IsHermitian) (x y : n → α) :
    star (star x ⬝ᵥ A *ᵥ y) = star y ⬝ᵥ A *ᵥ x := by
  rw [star_dotProduct, star_star, star_mulVec, hA.eq, ← dotProduct_mulVec]

end NonUnitalSemiring

section NonAssocSemiring

variable [NonAssocSemiring α] [StarRing α]

/-- Note this is more general for matrices than `isSelfAdjoint_one` as it does not
require `Fintype n`, which is necessary for `Monoid (Matrix n n R)`. -/
@[simp]
theorem isHermitian_one [DecidableEq n] : (1 : Matrix n n α).IsHermitian :=
  conjTranspose_one

end NonAssocSemiring

section Semiring

variable [Semiring α] [StarRing α]

@[simp]
theorem isHermitian_natCast [DecidableEq n] (d : ℕ) : (d : Matrix n n α).IsHermitian :=
  conjTranspose_natCast _

theorem IsHermitian.pow [Fintype n] [DecidableEq n] {A : Matrix n n α} (h : A.IsHermitian) (k : ℕ) :
    (A ^ k).IsHermitian := IsSelfAdjoint.pow h _

end Semiring

section Ring
variable [Ring α] [StarRing α]

@[simp]
theorem isHermitian_intCast [DecidableEq n] (d : ℤ) : (d : Matrix n n α).IsHermitian :=
  conjTranspose_intCast _

end Ring

section CommRing

variable [CommRing α] [StarRing α]

theorem IsHermitian.inv [Fintype m] [DecidableEq m] {A : Matrix m m α} (hA : A.IsHermitian) :
    A⁻¹.IsHermitian := by simp [IsHermitian, conjTranspose_nonsing_inv, hA.eq]

@[simp]
theorem isHermitian_inv [Fintype m] [DecidableEq m] (A : Matrix m m α) [Invertible A] :
    A⁻¹.IsHermitian ↔ A.IsHermitian :=
  ⟨fun h => by rw [← inv_inv_of_invertible A]; exact IsHermitian.inv h, IsHermitian.inv⟩

theorem IsHermitian.adjugate [Fintype m] [DecidableEq m] {A : Matrix m m α} (hA : A.IsHermitian) :
    A.adjugate.IsHermitian := by simp [IsHermitian, adjugate_conjTranspose, hA.eq]

/-- Note that `IsSelfAdjoint.zpow` does not apply to matrices as they are not a division ring. -/
theorem IsHermitian.zpow [Fintype m] [DecidableEq m] {A : Matrix m m α} (h : A.IsHermitian)
    (k : ℤ) :
    (A ^ k).IsHermitian := by
  rw [IsHermitian, conjTranspose_zpow, h]

section SchurComplement

/-- Notation for `Sum.elim`, scoped within the `Matrix` namespace. -/
scoped infixl:65 " ⊕ᵥ " => Sum.elim

theorem schur_complement_eq₁₁ [Fintype m] [DecidableEq m] [Fintype n] {A : Matrix m m α}
    (B : Matrix m n α) (D : Matrix n n α) (x : m → α) (y : n → α) [Invertible A]
    (hA : A.IsHermitian) :
    (star (x ⊕ᵥ y)) ᵥ* (Matrix.fromBlocks A B Bᴴ D) ⬝ᵥ (x ⊕ᵥ y) =
      (star (x + (A⁻¹ * B) *ᵥ y)) ᵥ* A ⬝ᵥ (x + (A⁻¹ * B) *ᵥ y) +
        (star y) ᵥ* (D - Bᴴ * A⁻¹ * B) ⬝ᵥ y := by
  simp [Function.star_sumElim, vecMul_fromBlocks, add_vecMul,
    dotProduct_mulVec, vecMul_sub, Matrix.mul_assoc, hA.eq,
    conjTranspose_nonsing_inv, star_mulVec]
  abel

theorem schur_complement_eq₂₂ [Fintype m] [Fintype n] [DecidableEq n] (A : Matrix m m α)
    (B : Matrix m n α) {D : Matrix n n α} (x : m → α) (y : n → α) [Invertible D]
    (hD : D.IsHermitian) :
    (star (x ⊕ᵥ y)) ᵥ* (Matrix.fromBlocks A B Bᴴ D) ⬝ᵥ (x ⊕ᵥ y) =
      (star ((D⁻¹ * Bᴴ) *ᵥ x + y)) ᵥ* D ⬝ᵥ ((D⁻¹ * Bᴴ) *ᵥ x + y) +
        (star x) ᵥ* (A - B * D⁻¹ * Bᴴ) ⬝ᵥ x := by
  simp [Function.star_sumElim, vecMul_fromBlocks, add_vecMul,
    dotProduct_mulVec, vecMul_sub, Matrix.mul_assoc, hD.eq,
    conjTranspose_nonsing_inv, star_mulVec]
  abel

namespace IsHermitian

theorem fromBlocks₁₁ [Fintype m] [DecidableEq m] {A : Matrix m m α} (B : Matrix m n α)
    (D : Matrix n n α) (hA : A.IsHermitian) :
    (Matrix.fromBlocks A B Bᴴ D).IsHermitian ↔ (D - Bᴴ * A⁻¹ * B).IsHermitian := by
  have hBAB : (Bᴴ * A⁻¹ * B).IsHermitian := isHermitian_conjTranspose_mul_mul _ hA.inv
  rw [isHermitian_fromBlocks_iff]
  exact ⟨fun h ↦ h.2.2.2.sub hBAB, fun h ↦ ⟨hA, rfl, conjTranspose_conjTranspose B,
    sub_add_cancel D _ ▸ h.add hBAB⟩⟩

theorem fromBlocks₂₂ [Fintype n] [DecidableEq n] (A : Matrix m m α) (B : Matrix m n α)
    {D : Matrix n n α} (hD : D.IsHermitian) :
    (Matrix.fromBlocks A B Bᴴ D).IsHermitian ↔ (A - B * D⁻¹ * Bᴴ).IsHermitian := by
  rw [← isHermitian_submatrix_equiv (Equiv.sumComm n m), Equiv.sumComm_apply,
    fromBlocks_submatrix_sum_swap_sum_swap]
  convert IsHermitian.fromBlocks₁₁ _ _ hD <;> simp

end IsHermitian

end SchurComplement

end CommRing
end Matrix
