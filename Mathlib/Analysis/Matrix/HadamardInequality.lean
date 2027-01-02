/-
Copyright (c) 2026 Dennj Osele. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dennj Osele
-/
module

public import Mathlib.Analysis.InnerProductSpace.GramSchmidtOrtho
public import Mathlib.LinearAlgebra.Matrix.HadamardMatrix

/-!
# Hadamard's inequality on determinants

This file proves Hadamard's inequality: the norm of the determinant of a real or complex matrix is
at most the product of the Euclidean norms of its rows. It follows that the determinant of an
`n × n` matrix whose entries have norm at most one has norm at most `√(n ^ n)`, and we show that
equality holds exactly for Hadamard matrices.

## Main results

* `Matrix.norm_det_le_prod_norm_toLp_two`: `‖A.det‖ ≤ ∏ i, ‖toLp 2 (A i)‖`.
* `Matrix.norm_det_le_sqrt_card_nsmul_norm_sq_pow_card`: the bound on `‖A.det‖` in terms of the
  largest norm of an entry of `A`.
* `Matrix.norm_det_eq_sqrt_card_pow_card_iff_isHadamard`: if the entries of `A` have norm at most
  one, then `‖A.det‖ = √(n ^ n)` if and only if `A.IsHadamard`.
-/

public section

open InnerProductSpace WithLp

namespace Matrix

variable {n 𝕜 : Type*} [RCLike 𝕜] [Fintype n] [DecidableEq n]

/-- The norm of the determinant of a matrix is the product of the norms of the inner products of
its rows with the orthonormal basis obtained from them by the Gram-Schmidt process. -/
lemma norm_det_eq_prod_norm_inner_gramSchmidt_rows [LinearOrder n] [LocallyFiniteOrderBot n]
    (A : Matrix n n 𝕜) :
    letI v : n → EuclideanSpace 𝕜 n := fun i ↦ toLp 2 (A i)
    ‖A.det‖ = ∏ i, ‖⟪gramSchmidtOrthonormalBasis finrank_euclideanSpace v i, v i⟫_𝕜‖ := by
  set v : n → EuclideanSpace 𝕜 n := fun i ↦ toLp 2 (A i)
  set b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) :=
    gramSchmidtOrthonormalBasis finrank_euclideanSpace v
  calc
    ‖A.det‖ = ‖b.toBasis.det (EuclideanSpace.basisFun n 𝕜) * A.det‖ := by
      simp [b.det_to_matrix_orthonormalBasis (EuclideanSpace.basisFun n 𝕜)]
    _ = ‖b.toBasis.det v‖ := by
      nth_rewrite 2 [(b.toBasis.det).eq_smul_basis_det (EuclideanSpace.basisFun n 𝕜).toBasis]
      simp [v, EuclideanSpace.basisFun_toBasis_det_toLp]
    _ = ∏ i, ‖⟪b i, v i⟫_𝕜‖ := by rw [gramSchmidtOrthonormalBasis_det, norm_prod]

/-- *Hadamard's inequality*: the norm of the determinant of a matrix is at most the product of the
Euclidean norms of its rows. -/
theorem norm_det_le_prod_norm_toLp_two (A : Matrix n n 𝕜) :
    ‖A.det‖ ≤ ∏ i, ‖toLp 2 (A i)‖ := by
  -- The Gram-Schmidt process needs an order on `n`, so we transfer the one on `Fin`.
  let e := Fintype.equivFin n
  let _ := e.linearOrder
  let _ : LocallyFiniteOrderBot n := OrderIso.locallyFiniteOrderBot ⟨e, .rfl⟩
  rw [norm_det_eq_prod_norm_inner_gramSchmidt_rows]
  gcongr with i
  grw [norm_inner_le_norm, OrthonormalBasis.norm_eq_one, one_mul]

omit [DecidableEq n] in
private lemma norm_toLp_two_sq_le (x : n → 𝕜) :
    ‖toLp 2 x‖ ^ 2 ≤ Fintype.card n • ‖x‖ ^ 2 := by
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_le_card_nsmul _ _ _ fun i _ ↦ ?_
  grw [norm_le_pi_norm x i]

/-- *Hadamard's maximal determinant inequality*, squared form. Here `‖(A · ·)‖` is the largest norm
of an entry of `A`. -/
theorem norm_det_sq_le_card_nsmul_norm_sq_pow_card (A : Matrix n n 𝕜) :
    ‖A.det‖ ^ 2 ≤ (Fintype.card n • ‖(A · ·)‖ ^ 2) ^ Fintype.card n := by
  grw [norm_det_le_prod_norm_toLp_two, ← Finset.prod_pow, ← Finset.card_univ, ← Finset.prod_const]
  gcongr with i
  grw [norm_toLp_two_sq_le, ← norm_le_pi_norm (A · ·) i, Finset.card_univ]

/-- *Hadamard's maximal determinant inequality*. Here `‖(A · ·)‖` is the largest norm of an entry
of `A`. -/
theorem norm_det_le_sqrt_card_nsmul_norm_sq_pow_card (A : Matrix n n 𝕜) :
    ‖A.det‖ ≤ √((Fintype.card n • ‖(A · ·)‖ ^ 2) ^ Fintype.card n) :=
  Real.le_sqrt_of_sq_le (norm_det_sq_le_card_nsmul_norm_sq_pow_card A)

/-- The determinant of a Hadamard matrix attains Hadamard's bound. -/
theorem IsHadamard.norm_det_eq_sqrt_card_pow_card {A : Matrix n n 𝕜} (hA : A.IsHadamard) :
    ‖A.det‖ = √((Fintype.card n : ℝ) ^ Fintype.card n) := by
  have := congr(‖$hA.det_mul_star_det‖)
  rw [norm_mul, norm_star, norm_pow, RCLike.norm_natCast] at this
  rw [← this, Real.sqrt_mul_self (norm_nonneg _)]

/-- If the entries of a matrix have norm at most one and its determinant attains Hadamard's bound,
then it is a Hadamard matrix. -/
theorem isHadamard_of_norm_det_eq_sqrt_card_pow_card {A : Matrix n n 𝕜}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) (hdet : ‖A.det‖ = √((Fintype.card n : ℝ) ^ Fintype.card n)) :
    A.IsHadamard := by
  obtain h | h := isEmpty_or_nonempty n
  · simpa [isHadamard_iff] using Subsingleton.elim ..
  have h_card : 0 < Fintype.card n := Fintype.card_pos
  let e := Fintype.equivFin n
  let _ := e.linearOrder
  let _ : LocallyFiniteOrderBot n := OrderIso.locallyFiniteOrderBot ⟨e, .rfl⟩
  let v : n → EuclideanSpace 𝕜 n := fun i ↦ toLp 2 (A i)
  let b : OrthonormalBasis n 𝕜 (EuclideanSpace 𝕜 n) :=
    gramSchmidtOrthonormalBasis finrank_euclideanSpace v
  have h_inner_le (i : n) : ‖⟪b i, v i⟫_𝕜‖ ≤ ‖v i‖ := by simpa using norm_inner_le_norm (b i) (v i)
  have h_norm_le (i : n) : ‖v i‖ ^ 2 ≤ Fintype.card n := by
    grw [norm_toLp_two_sq_le, (pi_norm_le_iff_of_nonneg zero_le_one).2 (hA i)]
    simp
  /- By `norm_det_eq_prod_norm_inner_gramSchmidt_rows` and the assumption on the determinant,
  `n ^ n = ‖A.det‖ ^ 2 = ∏ i, ‖⟪b i, v i⟫‖ ^ 2 ≤ ∏ i, ‖v i‖ ^ 2 ≤ ∏ i, n = n ^ n`.
  Every factor is therefore equal to its bound: `‖⟪b i, v i⟫‖ ^ 2 = ‖v i‖ ^ 2 = n` for all `i`. -/
  have h_inner_sq (i : n) : ‖⟪b i, v i⟫_𝕜‖ ^ 2 = Fintype.card n := by
    suffices ∏ i, ‖⟪b i, v i⟫_𝕜‖ ^ 2 = ∏ _i : n, (Fintype.card n : ℝ) from
      (Finset.prod_eq_prod_iff_of_le_of_nonneg (fun i _ ↦ by positivity)
        (fun i _ ↦ by grw [h_inner_le, h_norm_le]) (by positivity)).1 this i (Finset.mem_univ i)
    rw [Finset.prod_pow, ← norm_det_eq_prod_norm_inner_gramSchmidt_rows, hdet]
    simp
  have h_norm_sq (i : n) : ‖v i‖ ^ 2 = Fintype.card n :=
    (h_norm_le i).antisymm <| by grw [← h_inner_sq i, h_inner_le i]
  refine .of_unitary_of_pairwise_rows_of_isRegular (fun i j ↦ ?_) (fun i k hik ↦ ?_)
    (.of_ne_zero (mod_cast h_card.ne'))
  · /- The `n` terms of `∑ j, ‖A i j‖ ^ 2 = ‖v i‖ ^ 2 = n` are at most one, so they are all equal
    to one. -/
    have h_entry : ‖A i j‖ ^ 2 = 1 :=
      (Finset.sum_eq_sum_iff_of_le fun j _ ↦ pow_le_one₀ (norm_nonneg _) (hA i j)).1
        (by simpa [v, EuclideanSpace.norm_sq_eq] using h_norm_sq i) j (Finset.mem_univ j)
    rw [Unitary.mem_iff_self_mul_star, RCLike.star_def, RCLike.mul_conj]
    exact_mod_cast h_entry
  · /- We have equality in the Cauchy-Schwarz inequality `‖⟪b i, v i⟫‖ ≤ ‖b i‖ * ‖v i‖`, so `v i` is
    a scalar multiple of `b i`. Hence the rows of `A` are pairwise orthogonal. -/
    have h_span (i : n) : v i ∈ 𝕜 ∙ b i := by
      have h_iff := (norm_inner_eq_norm_tfae 𝕜 (b i) (v i)).out 1 4
      refine (h_iff.1 ?_).resolve_left (b.ne_zero i)
      rw [b.norm_eq_one, one_mul, ← sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _), h_inner_sq,
        h_norm_sq]
    exact gramSchmidtOrthonormalBasis_pairwise_inner_eq_zero_of_mem_span finrank_euclideanSpace v
      h_span hik.symm

/-- Among matrices whose entries have norm at most one, the Hadamard matrices are exactly those
whose determinant attains Hadamard's bound. -/
theorem norm_det_eq_sqrt_card_pow_card_iff_isHadamard {A : Matrix n n 𝕜}
    (hA : ∀ i j, ‖A i j‖ ≤ 1) :
    ‖A.det‖ = √((Fintype.card n : ℝ) ^ Fintype.card n) ↔ A.IsHadamard :=
  ⟨isHadamard_of_norm_det_eq_sqrt_card_pow_card hA, (·.norm_det_eq_sqrt_card_pow_card)⟩

end Matrix
