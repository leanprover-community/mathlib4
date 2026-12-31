/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.Analysis.Matrix.Normed
public import Mathlib.Analysis.Normed.Algebra.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Golfand radius of matrices

This file proves some results on the Gelfand radius of matrices with respect to the operator norm.
It also bounds the operator norm of row-stochastic matrices, and the spectral radius and Gelfand
radius of row- and column-stochastic matrices.
-/

public section

open scoped Matrix.Norms.Operator

variable {R m n : Type*} [SeminormedCommRing R] [Fintype m] [Fintype n]
  [DecidableEq m] [DecidableEq n]

namespace Matrix

private theorem gelfandRadius_mul_comm_le (A : Matrix m n R) (B : Matrix n m R) :
    gelfandRadius (A * B) ≤ gelfandRadius (B * A) := by
  refine le_of_forall_gt_imp_ge_of_dense fun s hAB ↦ ?_
  have hs : 0 < s := (gelfandRadius_nonneg _).trans_lt hAB
  have ⟨D, hD, h⟩ := norm_pow_le_mul_pow_of_gelfandRadius_lt (B * A) hAB
  apply gelfandRadius_le_of_bound (C := max ‖(1 : Matrix m m R)‖ (‖A‖ * ‖B‖ * D * s⁻¹)) hs.le
  intro n; induction n with
  | zero => simp
  | succ k hk =>
    grw [pow_succ, ← Matrix.mul_assoc, Matrix.mul_pow_mul, linfty_opNorm_mul, linfty_opNorm_mul,
      h k, ← le_max_right]
    grind [le_of_eq]

theorem gelfandRadius_mul_comm (A : Matrix m n R) (B : Matrix n m R) :
    gelfandRadius (A * B) = gelfandRadius (B * A) :=
  le_antisymm (gelfandRadius_mul_comm_le A B) (gelfandRadius_mul_comm_le B A)

@[simp]
theorem gelfandRadius_transpose (A : Matrix m m R) : gelfandRadius Aᵀ = gelfandRadius A := by
  have h (B : Matrix m m R) : gelfandRadius Bᵀ ≤ gelfandRadius B :=
    gelfandRadius_le_of_norm_pow_le (Fintype.card m) fun k ↦ by
      simpa [transpose_pow] using linfty_opNorm_transpose_le (B ^ k)
  exact (h A).antisymm (h Aᵀ)

theorem gelfandRadius_blockDiagonal (M : n → Matrix m m R) :
    gelfandRadius (Matrix.blockDiagonal M) = ⨆ i, gelfandRadius (M i) := by
  have h : Isometry (Matrix.blockDiagonalRingHom m n R) := linfty_opNorm_isometry_blockDiagonal
  exact (h.gelfandRadius_map M).trans (Pi.gelfandRadius_eq M)

section Stochastic

open scoped ComplexOrder

variable {𝕜 : Type*} [RCLike 𝕜] {A : Matrix n n 𝕜}

theorem linfty_opNorm_eq_one_of_mem_rowStochastic [Nonempty n] (hA : A ∈ rowStochastic 𝕜 n) :
    ‖A‖ = 1 := by
  have hrow (i : n) : ∑ j, ‖A i j‖₊ = 1 := NNReal.eq <| RCLike.ofReal_injective (K := 𝕜) <| by
    push_cast [RCLike.norm_of_nonneg' (nonneg_of_mem_rowStochastic hA)]
    exact sum_row_of_mem_rowStochastic hA i
  simp [linfty_opNorm_def, hrow, Finset.sup_const Finset.univ_nonempty]

theorem linfty_opNorm_le_one_of_mem_rowStochastic (hA : A ∈ rowStochastic 𝕜 n) : ‖A‖ ≤ 1 := by
  cases isEmpty_or_nonempty n
  · simp [Subsingleton.elim A 0]
  · exact (linfty_opNorm_eq_one_of_mem_rowStochastic hA).le

theorem norm_mulVec_le_of_mem_rowStochastic (hA : A ∈ rowStochastic 𝕜 n) (v : n → 𝕜) :
    ‖A *ᵥ v‖ ≤ ‖v‖ := by
  grw [linfty_opNorm_mulVec, linfty_opNorm_le_one_of_mem_rowStochastic hA, one_mul]

theorem norm_vecMul_le_of_mem_colStochastic (hA : A ∈ colStochastic 𝕜 n) (v : n → 𝕜) :
    ‖v ᵥ* A‖ ≤ ‖v‖ := by
  simpa [mulVec_transpose] using norm_mulVec_le_of_mem_rowStochastic
    (transpose_mem_rowStochastic_iff_mem_colStochastic.2 hA) v

theorem spectralRadius_le_one_of_mem_rowStochastic (hA : A ∈ rowStochastic 𝕜 n) :
    spectralRadius 𝕜 A ≤ 1 :=
  (spectralRadius_le_eNorm 𝕜 A).trans <| by
    rw [eNorm_eq_nnNorm]
    exact_mod_cast linfty_opNorm_le_one_of_mem_rowStochastic hA

theorem spectralRadius_le_one_of_mem_colStochastic (hA : A ∈ colStochastic 𝕜 n) :
    spectralRadius 𝕜 A ≤ 1 := by
  simpa [spectralRadius_eq_of_unital, spectrum_transpose] using
    spectralRadius_le_one_of_mem_rowStochastic
      (transpose_mem_rowStochastic_iff_mem_colStochastic.2 hA)

theorem spectralRadius_eq_one_of_mem_rowStochastic [Nonempty n] (hA : A ∈ rowStochastic 𝕜 n) :
    spectralRadius 𝕜 A = 1 := by
  have h : (1 : 𝕜) ∈ spectrum 𝕜 A := by
    rw [spectrum.mem_iff, isUnit_iff_isUnit_det, isUnit_iff_ne_zero, not_not,
      ← exists_mulVec_eq_zero_iff]
    exact ⟨1, one_ne_zero, by simp [sub_mulVec, one_vecMul_of_mem_rowStochastic hA]⟩
  refine (spectralRadius_le_one_of_mem_rowStochastic hA).antisymm ?_
  rw [spectralRadius_eq_of_unital]
  simpa using le_iSup₂ (f := fun k (_ : k ∈ spectrum 𝕜 A) ↦ ‖k‖ₑ) 1 h

theorem spectralRadius_eq_one_of_mem_colStochastic [Nonempty n] (hA : A ∈ colStochastic 𝕜 n) :
    spectralRadius 𝕜 A = 1 := by
  simpa [spectralRadius_eq_of_unital, spectrum_transpose] using
    spectralRadius_eq_one_of_mem_rowStochastic
      (transpose_mem_rowStochastic_iff_mem_colStochastic.2 hA)

theorem gelfandRadius_le_one_of_mem_rowStochastic (hA : A ∈ rowStochastic 𝕜 n) :
    gelfandRadius A ≤ 1 :=
  (gelfandRadius_le_norm A).trans (linfty_opNorm_le_one_of_mem_rowStochastic hA)

theorem gelfandRadius_le_one_of_mem_colStochastic (hA : A ∈ colStochastic 𝕜 n) :
    gelfandRadius A ≤ 1 := by
  simpa using gelfandRadius_le_one_of_mem_rowStochastic
    (transpose_mem_rowStochastic_iff_mem_colStochastic.2 hA)

theorem gelfandRadius_eq_one_of_mem_rowStochastic [Nonempty n] (hA : A ∈ rowStochastic 𝕜 n) :
    gelfandRadius A = 1 :=
  (gelfandRadius_eq_of_norm_pow_eq (b := (1 : Matrix n n 𝕜)) fun k ↦ by
    simp [linfty_opNorm_eq_one_of_mem_rowStochastic (pow_mem hA k)]).trans gelfandRadius_one

theorem gelfandRadius_eq_one_of_mem_colStochastic [Nonempty n] (hA : A ∈ colStochastic 𝕜 n) :
    gelfandRadius A = 1 := by
  simpa using gelfandRadius_eq_one_of_mem_rowStochastic
    (transpose_mem_rowStochastic_iff_mem_colStochastic.2 hA)

end Stochastic

end Matrix

theorem LinearMap.gelfandRadius_toMatrix_eq {M : Type*} [AddCommMonoid M] [Module R M]
    (f : M →ₗ[R] M) (b : Module.Basis m R M) (c : Module.Basis n R M) :
    gelfandRadius (f.toMatrix b b) = gelfandRadius (f.toMatrix c c) := by
  rw [← basis_toMatrix_mul_linearMap_toMatrix b b c,
    Matrix.gelfandRadius_mul_comm, linearMap_toMatrix_mul_basis_toMatrix]
