/-
Copyright (c) 2025 Matteo Cipollina, Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.Analysis.Matrix.GelfandRadius
public import Mathlib.Analysis.Normed.Algebra.Spectrum
public import Mathlib.LinearAlgebra.Matrix.Stochastic

import Mathlib.LinearAlgebra.Matrix.Charpoly.Eigs

/-!
# Analysis of stochastic matrices

This file contains analytic consequences of `Matrix.rowStochastic` and `Matrix.colStochastic`:
operator-norm, spectral-radius and Gelfand-radius bounds. Norms are the `L∞` operator norm, from
`Matrix.Norms.Operator`.

## Main statements

* `Matrix.linfty_opNorm_eq_one_of_mem_rowStochastic`: a row-stochastic matrix with nonempty
  index has `L∞` operator norm `1`.
* `Matrix.spectralRadius_le_one_of_mem_rowStochastic`: a row-stochastic matrix has spectral radius
  at most `1`.
* `Matrix.gelfandRadius_eq_one_of_mem_rowStochastic`: a row-stochastic matrix with nonempty
  index has Gelfand radius `1`. For a real matrix, this bounds the moduli of all its complex
  eigenvalues, whereas `spectralRadius ℝ` only sees the real ones.
-/

public section

namespace Matrix

open scoped ComplexOrder Matrix.Norms.Operator

variable {𝕜 n : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n] {A : Matrix n n 𝕜}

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

end Matrix
