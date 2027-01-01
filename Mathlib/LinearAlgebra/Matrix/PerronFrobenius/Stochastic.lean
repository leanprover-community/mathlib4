/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.LinearAlgebra.Matrix.PerronFrobenius.Dominance

/-!
# Column-stochastic matrices

Perron–Frobenius consequences for irreducible column-stochastic matrices.

## Main results

* `exists_positive_eigenvector_of_irreducible_stochastic`: an irreducible column-stochastic
  matrix has a unique stationary distribution in the standard simplex.

## References

* {cite "seneta2006"}[E. Seneta, _Non-negative Matrices and Markov Chains_]

## Tags

stochastic matrix, stationary distribution, Perron–Frobenius theorem
-/

@[expose] public section

namespace Matrix

open CollatzWielandt Convexity

variable {n : Type*} [Fintype n] [Nonempty n]

/-- An irreducible column-stochastic matrix has a unique stationary vector in the simplex. -/
theorem exists_positive_eigenvector_of_irreducible_stochastic
    {A : Matrix n n ℝ} (hA_irred : A.IsIrreducible) (h_col_stoch : ∀ j, ∑ i, A i j = 1) :
    ∃! v : StdSimplex ℝ n, A *ᵥ v.weights = v.weights := by
  have h_eig_T : Aᵀ *ᵥ (fun _ ↦ 1) = (1 : ℝ) • (fun _ ↦ 1) := by
    ext i; simp [mulVec_apply_eq_sum, h_col_stoch]
  have h_root : perronRoot A = 1 := by
    rw [perronRoot_transpose_eq A hA_irred]
    exact (eigenvalue_is_perron_root_of_positive_eigenvector hA_irred.transpose
      (fun i j ↦ hA_irred.nonneg j i) zero_lt_one (fun _ ↦ zero_lt_one) h_eig_T).symm
  obtain ⟨v, ⟨r, hr_pos, h_eig⟩, hv_unique⟩ := pft_irreducible hA_irred
  obtain ⟨hv_nonneg, hv_ne_zero⟩ := weights_mem_nonnegNeZero v
  have hv_pos := eigenvector_is_positive_of_irreducible hA_irred h_eig hv_nonneg hv_ne_zero
  have hr : r = 1 := h_root ▸ eigenvalue_is_perron_root_of_positive_eigenvector hA_irred
    hA_irred.nonneg hr_pos hv_pos h_eig
  exact ⟨v, by simpa [hr] using h_eig, fun w hw ↦ hv_unique w ⟨1, one_pos, by simpa using hw⟩⟩

end Matrix
