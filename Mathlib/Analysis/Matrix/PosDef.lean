/-
Copyright (c) 2022 Alexander Bentkamp. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Alexander Bentkamp, Mohanad Ahmed
-/
module

public import Mathlib.Analysis.Matrix.Spectrum
public import Mathlib.LinearAlgebra.Matrix.SchurComplement

/-!
# Spectrum of positive (semi)definite matrices

This file proves that eigenvalues of positive (semi)definite matrices are (nonnegative) positive.

## Main definitions

* `Matrix.toInnerProductSpace`: the pre-inner product space on `n → 𝕜` induced by a
  positive semi-definite matrix `M`, and is given by `⟪x, y⟫ = xᴴMy`.
-/

@[expose] public section

open Matrix Unitary
open scoped ComplexOrder

namespace Matrix
variable {m n 𝕜 : Type*} [Fintype m] [Fintype n] [RCLike 𝕜] {A : Matrix n n 𝕜}

/-! ### Positive semidefinite matrices -/

/-- A Hermitian matrix is positive semi-definite if and only if its eigenvalues are non-negative. -/
lemma IsHermitian.posSemidef_iff_eigenvalues_nonneg [DecidableEq n] (hA : IsHermitian A) :
    PosSemidef A ↔ 0 ≤ hA.eigenvalues := by
  conv_lhs => rw [hA.spectral_theorem]
  simp [isUnit_coe.posSemidef_star_right_conjugate_iff, posSemidef_diagonal_iff, Pi.le_def]

namespace PosSemidef

/-- The eigenvalues of a positive semi-definite matrix are non-negative -/
lemma eigenvalues_nonneg [DecidableEq n] (hA : A.PosSemidef) (i : n) : 0 ≤ hA.1.eigenvalues i :=
  hA.isHermitian.posSemidef_iff_eigenvalues_nonneg.mp hA _

lemma re_dotProduct_nonneg (hA : A.PosSemidef) (x : n → 𝕜) : 0 ≤ RCLike.re (star x ⬝ᵥ (A *ᵥ x)) :=
  RCLike.nonneg_iff.mp (hA.dotProduct_mulVec_nonneg _) |>.1

-- TODO generalise this lemma. Similarly to `Matrix.PosDef.det_pos`, it requires just the following
-- assumptions on the scalars `R`:
-- `[CommRing R] [PartialOrder R] [StarRing R] [Nontrivial R] [IsOrderedRing R] [PosMulReflectLE R]`
lemma det_nonneg [DecidableEq n] (hA : A.PosSemidef) : 0 ≤ A.det := by
  rw [hA.isHermitian.det_eq_prod_eigenvalues]
  exact Finset.prod_nonneg fun i _ ↦ by simpa using hA.eigenvalues_nonneg i

lemma trace_eq_zero_iff (hA : A.PosSemidef) : A.trace = 0 ↔ A = 0 := by
  classical
  conv_lhs => rw [hA.1.spectral_theorem, conjStarAlgAut_apply, trace_mul_cycle, coe_star_mul_self,
    one_mul, trace_diagonal, Finset.sum_eq_zero_iff_of_nonneg (by simp [hA.eigenvalues_nonneg])]
  simp [← hA.isHermitian.eigenvalues_eq_zero_iff, funext_iff]

end PosSemidef

lemma eigenvalues_conjTranspose_mul_self_nonneg (A : Matrix m n 𝕜) [DecidableEq n] (i : n) :
    0 ≤ (isHermitian_conjTranspose_mul_self A).eigenvalues i :=
  (posSemidef_conjTranspose_mul_self _).eigenvalues_nonneg _

lemma eigenvalues_self_mul_conjTranspose_nonneg (A : Matrix m n 𝕜) [DecidableEq m] (i : m) :
    0 ≤ (isHermitian_mul_conjTranspose_self A).eigenvalues i :=
  (posSemidef_self_mul_conjTranspose _).eigenvalues_nonneg _

/-! ### Positive definite matrices -/

/-- A Hermitian matrix is positive-definite if and only if its eigenvalues are positive. -/
lemma IsHermitian.posDef_iff_eigenvalues_pos [DecidableEq n] (hA : A.IsHermitian) :
    A.PosDef ↔ ∀ i, 0 < hA.eigenvalues i := by
  conv_lhs => rw [hA.spectral_theorem]
  simp [isUnit_coe.posDef_star_right_conjugate_iff]

namespace PosDef

lemma re_dotProduct_pos (hA : A.PosDef) {x : n → 𝕜} (hx : x ≠ 0) :
    0 < RCLike.re (star x ⬝ᵥ (A *ᵥ x)) := RCLike.pos_iff.mp (hA.dotProduct_mulVec_pos hx) |>.1

/-- The eigenvalues of a positive definite matrix are positive. -/
lemma eigenvalues_pos [DecidableEq n] (hA : A.PosDef) (i : n) : 0 < hA.1.eigenvalues i :=
  hA.isHermitian.posDef_iff_eigenvalues_pos.mp hA i

omit [Fintype m] in
/-- **Loewner determinant monotonicity**: if `A` and `B` are positive definite over `ℝ` or `ℂ`
and `B - A` is positive semidefinite, then `A.det ≤ B.det`. -/
lemma det_le_of_sub_posSemidef [DecidableEq n] {B : Matrix n n 𝕜}
    (hA : A.PosDef) (hB : B.PosDef) (hBA : (B - A).PosSemidef) :
    A.det ≤ B.det := by
  let U : Matrix n n 𝕜 := (hB.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
  let d : n → ℝ := fun i ↦ (Real.sqrt (hB.isHermitian.eigenvalues i))⁻¹
  let D : Matrix n n 𝕜 := diagonal (fun i ↦ (d i : 𝕜))
  let S : Matrix n n 𝕜 := U * D
  have hd_pos (i : n) : 0 < d i := inv_pos.mpr (Real.sqrt_pos.mpr (hB.eigenvalues_pos i))
  have hD_unit : IsUnit D := by
    rw [isUnit_iff_isUnit_det, det_diagonal, isUnit_iff_ne_zero, Finset.prod_ne_zero_iff]
    intro i _
    exact_mod_cast (hd_pos i).ne'
  have hS_unit : IsUnit S :=
    (Unitary.isUnit_coe (U := hB.isHermitian.eigenvectorUnitary)).mul hD_unit
  have hD_herm : D.IsHermitian := by
    ext i j
    by_cases h : i = j
    · subst h; simp [D]
    · simp [D, h, Ne.symm h]
  have hSB : Sᴴ * B * S = 1 := by
    have hspec : B = U * diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * Uᴴ := by
      simpa [U, conjStarAlgAut_apply, star_eq_conjTranspose] using hB.isHermitian.spectral_theorem
    have hU : Uᴴ * U = 1 := by
      simpa [U, star_eq_conjTranspose] using
        (Unitary.coe_star_mul_self hB.isHermitian.eigenvectorUnitary)
    calc Sᴴ * B * S
        = Dᴴ * (Uᴴ * U * diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) *
            (Uᴴ * U)) * D := by
          conv_lhs => rw [hspec]
          simp only [S, conjTranspose_mul, Matrix.mul_assoc]
      _ = D * diagonal (RCLike.ofReal ∘ hB.isHermitian.eigenvalues) * D := by
          rw [hD_herm.eq, hU, Matrix.one_mul, Matrix.mul_one]
      _ = 1 := by
          ext i j
          by_cases h : i = j
          · subst h
            have hev := (hB.eigenvalues_pos i).le
            simp only [D, diagonal_mul_diagonal, Function.comp_apply, diagonal_apply_eq,
              one_apply_eq]
            rw [← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
            have hreal : d i * hB.isHermitian.eigenvalues i * d i = 1 := by
              dsimp only [d]
              have hsq : Real.sqrt (hB.isHermitian.eigenvalues i) ^ 2 =
                  hB.isHermitian.eigenvalues i := Real.sq_sqrt hev
              have hne : Real.sqrt (hB.isHermitian.eigenvalues i) ≠ 0 :=
                (Real.sqrt_pos.mpr (hB.eigenvalues_pos i)).ne'
              field_simp [hne]
              linarith
            rw [hreal, RCLike.ofReal_one]
          · simp [D, diagonal_mul_diagonal, h]
  let C : Matrix n n 𝕜 := Sᴴ * A * S
  have hC : C.PosDef := (hS_unit.posDef_star_left_conjugate_iff).mpr hA
  have h1C : (1 - C).PosSemidef := by
    have hsub : 1 - C = Sᴴ * (B - A) * S := by
      dsimp only [C]
      rw [← hSB, Matrix.mul_sub, Matrix.sub_mul]
    rw [hsub]
    exact hBA.conjTranspose_mul_mul_same S
  have heig_le (i : n) : hC.isHermitian.eigenvalues i ≤ 1 := by
    let Uc : Matrix n n 𝕜 := (hC.isHermitian.eigenvectorUnitary : Matrix n n 𝕜)
    have hUc_unit : IsUnit Uc := Unitary.isUnit_coe
    have hdiag : (diagonal (fun j ↦ ((1 - hC.isHermitian.eigenvalues j : ℝ) : 𝕜))).PosSemidef :=
      by
      have hU1 : Uc * Ucᴴ = 1 := by
        simpa [Uc, star_eq_conjTranspose] using
          (Unitary.coe_mul_star_self hC.isHermitian.eigenvectorUnitary)
      have hspecC : C = Uc * diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues) * Ucᴴ := by
        simpa [Uc, conjStarAlgAut_apply, star_eq_conjTranspose] using
          hC.isHermitian.spectral_theorem
      have hdiag_sub : diagonal (fun j ↦ ((1 - hC.isHermitian.eigenvalues j : ℝ) : 𝕜)) =
          1 - diagonal (RCLike.ofReal ∘ hC.isHermitian.eigenvalues) := by
        ext j k
        by_cases hjk : j = k <;> simp [hjk]
      have hconj : Uc * diagonal (fun j ↦ ((1 - hC.isHermitian.eigenvalues j : ℝ) : 𝕜)) * Ucᴴ =
          1 - C := by
        rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_one, hU1, ← hspecC]
      rw [← hUc_unit.posSemidef_star_right_conjugate_iff, star_eq_conjTranspose, hconj]
      exact h1C
    have hnn := (posSemidef_diagonal_iff.mp hdiag) i
    have hnn' : (0 : 𝕜) ≤ ((1 - hC.isHermitian.eigenvalues i : ℝ) : 𝕜) := hnn
    have hreal : (0 : ℝ) ≤ 1 - hC.isHermitian.eigenvalues i := by
      rw [← map_zero (algebraMap ℝ 𝕜)] at hnn'
      exact RCLike.ofReal_le_ofReal.mp hnn'
    linarith
  have hdetC_le : C.det ≤ 1 := by
    rw [hC.isHermitian.det_eq_prod_eigenvalues]
    have hprod_le : (∏ i : n, hC.isHermitian.eigenvalues i) ≤ 1 := by
      have hsub : ∀ s : Finset n, (∏ i ∈ s, hC.isHermitian.eigenvalues i) ≤ 1 := fun s ↦ by
        induction s using Finset.cons_induction with
        | empty => simp
        | cons a s ha ih =>
          rw [Finset.prod_cons]
          have hpos_s : 0 ≤ ∏ i ∈ s, hC.isHermitian.eigenvalues i :=
            Finset.prod_nonneg fun i _ ↦ (hC.eigenvalues_pos i).le
          nlinarith [heig_le a, (hC.eigenvalues_pos a).le]
      exact hsub Finset.univ
    have hcast : (∏ i : n, (hC.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hC.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, ← map_one (algebraMap ℝ 𝕜)]
    exact RCLike.ofReal_le_ofReal.mpr hprod_le
  have hdetB_pos : 0 < RCLike.re B.det := by
    rw [hB.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : n, (hB.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hB.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
    exact Finset.prod_pos fun i _ ↦ hB.eigenvalues_pos i
  have hdetS : Sᴴ.det * S.det * B.det = 1 := by
    have := congrArg Matrix.det hSB
    simp only [det_mul, det_one] at this
    ring_nf at this ⊢
    exact this
  have hdetC_eq : C.det * B.det = A.det := by
    calc C.det * B.det
        = (Sᴴ.det * A.det * S.det) * B.det := by simp [C, det_mul]
      _ = A.det * (Sᴴ.det * S.det * B.det) := by ring
      _ = A.det := by rw [hdetS, mul_one]
  have hreA : A.det = (RCLike.re A.det : 𝕜) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : n, (hA.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hA.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
  have hreB : B.det = (RCLike.re B.det : 𝕜) := by
    rw [hB.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : n, (hB.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hB.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
  have hreC : C.det = (RCLike.re C.det : 𝕜) := by
    rw [hC.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : n, (hC.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hC.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
  have hreC_le : RCLike.re C.det ≤ 1 := by
    have := hdetC_le
    rw [hreC, ← map_one (algebraMap ℝ 𝕜)] at this
    exact RCLike.ofReal_le_ofReal.mp this
  have hre_mul : RCLike.re C.det * RCLike.re B.det = RCLike.re A.det := by
    have h := congrArg RCLike.re hdetC_eq
    rw [hreC, hreB, ← RCLike.ofReal_mul, RCLike.ofReal_re] at h
    exact h
  rw [hreA, hreB]
  apply RCLike.ofReal_le_ofReal.mpr
  nlinarith

/-- **Fischer's determinant inequality (1908)**: for any positive definite block matrix
`fromBlocks A B Bᴴ D` over `ℝ` or `ℂ`, `(fromBlocks A B Bᴴ D).det ≤ A.det * D.det`. -/
lemma det_fromBlocks_le [DecidableEq m] [DecidableEq n]
    {A : Matrix m m 𝕜} {B : Matrix m n 𝕜} {D : Matrix n n 𝕜}
    (h : (fromBlocks A B Bᴴ D).PosDef) :
    (fromBlocks A B Bᴴ D).det ≤ A.det * D.det := by
  have hA : A.PosDef := by
    convert h.submatrix Sum.inl_injective using 1
    ext i j; rfl
  have hD : D.PosDef := by
    convert h.submatrix Sum.inr_injective using 1
    ext i j; rfl
  cases hA.isUnit.nonempty_invertible
  have hS_psd : (D - Bᴴ * A⁻¹ * B).PosSemidef := (PosDef.fromBlocks₁₁ B D hA).mp h.posSemidef
  have hdet_eq : (fromBlocks A B Bᴴ D).det = A.det * (D - Bᴴ * A⁻¹ * B).det := by
    simpa [invOf_eq_nonsing_inv] using det_fromBlocks₁₁ A B Bᴴ D
  have hM_det_ne : (fromBlocks A B Bᴴ D).det ≠ 0 := by
    have hpos : 0 < RCLike.re (fromBlocks A B Bᴴ D).det := by
      rw [h.isHermitian.det_eq_prod_eigenvalues]
      have hcast : (∏ i : m ⊕ n, (h.isHermitian.eigenvalues i : 𝕜)) =
          ((∏ i : m ⊕ n, h.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
      rw [hcast, RCLike.ofReal_re]
      exact Finset.prod_pos fun i _ ↦ h.eigenvalues_pos i
    intro h0
    rw [h0, map_zero] at hpos
    exact lt_irrefl 0 hpos
  have hS_det_ne : (D - Bᴴ * A⁻¹ * B).det ≠ 0 := by
    intro h0
    rw [h0, mul_zero] at hdet_eq
    exact hM_det_ne hdet_eq
  have hS_pd : (D - Bᴴ * A⁻¹ * B).PosDef := hS_psd.posDef_iff_det_ne_zero.mpr hS_det_ne
  have hAinv_pd : A⁻¹.PosDef := by
    have hA_det_unit : IsUnit A.det := (isUnit_iff_isUnit_det A).mp hA.isUnit
    have hU : IsUnit A⁻¹ := by
      rw [isUnit_iff_isUnit_det, det_nonsing_inv]
      exact hA_det_unit.ringInverse
    have heq : A⁻¹ = A⁻¹ᴴ * A * A⁻¹ := by
      have hAh : A⁻¹ᴴ = A⁻¹ := by rw [conjTranspose_nonsing_inv, hA.isHermitian.eq]
      rw [hAh, Matrix.mul_assoc, Matrix.mul_nonsing_inv A hA_det_unit, Matrix.mul_one]
    rw [heq]
    exact (hU.posDef_star_left_conjugate_iff).mpr hA
  have hdiff_psd : (D - (D - Bᴴ * A⁻¹ * B)).PosSemidef := by
    rw [sub_sub_cancel]
    exact hAinv_pd.posSemidef.conjTranspose_mul_mul_same B
  have hS_le_D : (D - Bᴴ * A⁻¹ * B).det ≤ D.det :=
    det_le_of_sub_posSemidef hS_pd hD hdiff_psd
  have hreA : A.det = (RCLike.re A.det : 𝕜) := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : m, (hA.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : m, hA.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
  have hreA_pos : 0 ≤ RCLike.re A.det := by
    rw [hA.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : m, (hA.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : m, hA.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
    exact Finset.prod_nonneg fun i _ ↦ (hA.eigenvalues_pos i).le
  have hreS : (D - Bᴴ * A⁻¹ * B).det = (RCLike.re (D - Bᴴ * A⁻¹ * B).det : 𝕜) := by
    rw [hS_pd.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : n, (hS_pd.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hS_pd.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
  have hreD : D.det = (RCLike.re D.det : 𝕜) := by
    rw [hD.isHermitian.det_eq_prod_eigenvalues]
    have hcast : (∏ i : n, (hD.isHermitian.eigenvalues i : 𝕜)) =
        ((∏ i : n, hD.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
    rw [hcast, RCLike.ofReal_re]
  rw [hdet_eq, hreA, hreS, hreD, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
  apply RCLike.ofReal_le_ofReal.mpr
  have hle : RCLike.re (D - Bᴴ * A⁻¹ * B).det ≤ RCLike.re D.det := by
    rw [hreS, hreD] at hS_le_D
    exact RCLike.ofReal_le_ofReal.mp hS_le_D
  exact mul_le_mul_of_nonneg_left hle hreA_pos

omit [Fintype m] in
/-- **Hadamard's determinant inequality (1893)**: for any positive definite matrix `A` over `ℝ`
or `ℂ`, `A.det ≤ ∏ i, A i i`. -/
lemma det_le_prod_diag [DecidableEq n] (hA : A.PosDef) :
    A.det ≤ ∏ i : n, A i i := by
  classical
  suffices ∀ (k : ℕ) {α : Type _} [Fintype α] [DecidableEq α] (hk : Fintype.card α = k)
      {M : Matrix α α 𝕜}, M.PosDef → M.det ≤ ∏ i : α, M i i from
    this (Fintype.card n) rfl hA
  intro k
  induction k with
  | zero =>
    intro α _ _ hk M _
    have : IsEmpty α := Fintype.card_eq_zero_iff.mp hk
    simp
  | succ k ih =>
    intro α _ _ hk M hM
    have hne : Nonempty α := Fintype.card_pos_iff.mp (by omega)
    obtain ⟨i₀⟩ := hne
    let e : Unit ⊕ {j : α // j ≠ i₀} ≃ α :=
      { toFun := Sum.elim (fun _ ↦ i₀) Subtype.val
        invFun := fun j ↦ if h : j = i₀ then Sum.inl () else Sum.inr ⟨j, h⟩
        left_inv := fun x ↦ by
          rcases x with ⟨⟩ | ⟨j, hj⟩
          · simp
          · simp [hj]
        right_inv := fun j ↦ by
          by_cases h : j = i₀ <;> simp [h] }
    let A₁ : Matrix Unit Unit 𝕜 := M.submatrix (fun _ ↦ i₀) (fun _ ↦ i₀)
    let B₁ : Matrix Unit {j : α // j ≠ i₀} 𝕜 := M.submatrix (fun _ ↦ i₀) Subtype.val
    let D₁ : Matrix {j : α // j ≠ i₀} {j : α // j ≠ i₀} 𝕜 :=
      M.submatrix Subtype.val Subtype.val
    have hblk : M.submatrix e e = fromBlocks A₁ B₁ B₁ᴴ D₁ := by
      ext (⟨⟩ | ⟨i, hi⟩) (⟨⟩ | ⟨j, hj⟩)
      · rfl
      · rfl
      · simp [e, B₁, conjTranspose_apply, ← hM.isHermitian.apply i i₀]
      · rfl
    have hblk_pd : (fromBlocks A₁ B₁ B₁ᴴ D₁).PosDef := by
      rw [← hblk]
      exact hM.submatrix e.injective
    have hfischer := det_fromBlocks_le hblk_pd
    have hdet_eq : M.det = (fromBlocks A₁ B₁ B₁ᴴ D₁).det := by
      rw [← hblk, det_submatrix_equiv_self]
    have hD_pd : D₁.PosDef := hM.submatrix Subtype.val_injective
    have hcard : Fintype.card {j : α // j ≠ i₀} = k := by
      have := Fintype.card_congr e
      simp only [Fintype.card_sum, Fintype.card_unique, hk] at this
      omega
    have hih := ih hcard hD_pd
    have hA1_det : A₁.det = M i₀ i₀ := by simp [A₁]
    have hdiag_pos : 0 ≤ RCLike.re (M i₀ i₀) := by
      have h0 : 0 < M i₀ i₀ := hM.diag_pos
      exact (RCLike.pos_iff.mp h0).left.le
    have hreM0 : M i₀ i₀ = (RCLike.re (M i₀ i₀) : 𝕜) := by
      have h0 : 0 < M i₀ i₀ := hM.diag_pos
      have him : RCLike.im (M i₀ i₀) = 0 := (RCLike.pos_iff.mp h0).right
      exact (RCLike.conj_eq_iff_re.mp ((RCLike.conj_eq_iff_im).mpr him)).symm
    have hreDdet : D₁.det = (RCLike.re D₁.det : 𝕜) := by
      rw [hD_pd.isHermitian.det_eq_prod_eigenvalues]
      have hcast : (∏ i, (hD_pd.isHermitian.eigenvalues i : 𝕜)) =
          ((∏ i, hD_pd.isHermitian.eigenvalues i : ℝ) : 𝕜) := by simp
      rw [hcast, RCLike.ofReal_re]
    have hreDprod : (∏ j : {j : α // j ≠ i₀}, D₁ j j) =
        (RCLike.re (∏ j : {j : α // j ≠ i₀}, D₁ j j) : 𝕜) := by
      have hall (j : {j : α // j ≠ i₀}) : D₁ j j = (RCLike.re (D₁ j j) : 𝕜) := by
        have h0 : 0 < D₁ j j := hD_pd.diag_pos
        have him : RCLike.im (D₁ j j) = 0 := (RCLike.pos_iff.mp h0).right
        exact (RCLike.conj_eq_iff_re.mp ((RCLike.conj_eq_iff_im).mpr him)).symm
      calc ∏ j, D₁ j j
          = ∏ j, (RCLike.re (D₁ j j) : 𝕜) := Finset.prod_congr rfl fun j _ ↦ hall j
        _ = ((∏ j, RCLike.re (D₁ j j) : ℝ) : 𝕜) := by simp
        _ = (RCLike.re (∏ j, D₁ j j) : 𝕜) := by
            congr 1
            have h1 : (∏ j, D₁ j j) = ((∏ j, RCLike.re (D₁ j j) : ℝ) : 𝕜) := by
              rw [Finset.prod_congr rfl fun j _ ↦ hall j]; simp
            rw [h1, RCLike.ofReal_re]
    have hprod_split : ∏ i : α, M i i = M i₀ i₀ * ∏ j : {j : α // j ≠ i₀}, D₁ j j := by
      rw [← Fintype.prod_equiv e (fun x ↦ M (e x) (e x)) (fun i ↦ M i i) (fun _ ↦ rfl),
        Fintype.prod_sum_type, Fintype.prod_unique]
      rfl
    rw [hdet_eq, hprod_split]
    refine hfischer.trans ?_
    rw [hA1_det, hreM0, hreDdet, hreDprod, ← RCLike.ofReal_mul, ← RCLike.ofReal_mul]
    apply RCLike.ofReal_le_ofReal.mpr
    have hih_re : RCLike.re D₁.det ≤ RCLike.re (∏ j : {j : α // j ≠ i₀}, D₁ j j) := by
      rw [hreDdet, hreDprod] at hih
      exact RCLike.ofReal_le_ofReal.mp hih
    exact mul_le_mul_of_nonneg_left hih_re hdiag_pos

end PosDef

set_option backward.privateInPublic true in
/-- The pre-inner product space structure implementation. Only an auxiliary for
`Matrix.toSeminormedAddCommGroup`, `Matrix.toNormedAddCommGroup`,
and `Matrix.toInnerProductSpace`. -/
@[instance_reducible]
private def PosSemidef.preInnerProductSpace {M : Matrix n n 𝕜} (hM : M.PosSemidef) :
    PreInnerProductSpace.Core 𝕜 (n → 𝕜) where
  inner x y := (M *ᵥ y) ⬝ᵥ star x
  conj_inner_symm x y := by
    rw [dotProduct_comm, star_dotProduct, starRingEnd_apply, star_star,
      star_mulVec, dotProduct_comm (M *ᵥ y), dotProduct_mulVec, hM.isHermitian.eq]
  re_inner_nonneg x := dotProduct_comm _ (star x) ▸ hM.re_dotProduct_nonneg x
  add_left := by simp only [star_add, dotProduct_add, forall_const]
  smul_left _ _ _ := by rw [← smul_eq_mul, ← dotProduct_smul, starRingEnd_apply, ← star_smul]

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A positive semi-definite matrix `M` induces a norm `‖x‖ = sqrt (re xᴴMx)`. -/
noncomputable abbrev toSeminormedAddCommGroup (M : Matrix n n 𝕜) (hM : M.PosSemidef) :
    SeminormedAddCommGroup (n → 𝕜) :=
  @InnerProductSpace.Core.toSeminormedAddCommGroup _ _ _ _ _ hM.preInnerProductSpace

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/-- A positive definite matrix `M` induces a norm `‖x‖ = sqrt (re xᴴMx)`. -/
noncomputable abbrev toNormedAddCommGroup (M : Matrix n n 𝕜) (hM : M.PosDef) :
    NormedAddCommGroup (n → 𝕜) :=
  @InnerProductSpace.Core.toNormedAddCommGroup _ _ _ _ _
  { __ := hM.posSemidef.preInnerProductSpace
    definite x (hx : _ ⬝ᵥ _ = 0) := by
      by_contra! h
      simpa [hx, lt_irrefl, dotProduct_comm] using hM.re_dotProduct_pos h }

/-- A positive semi-definite matrix `M` induces an inner product `⟪x, y⟫ = xᴴMy`. -/
@[instance_reducible]
def toInnerProductSpace (M : Matrix n n 𝕜) (hM : M.PosSemidef) :
    @InnerProductSpace 𝕜 (n → 𝕜) _ (M.toSeminormedAddCommGroup hM) :=
  InnerProductSpace.ofCore _

section Complex

omit [Fintype n] in
lemma posSemidef_iff_of_complex {A : Matrix n n ℂ} :
    A.PosSemidef ↔ ∀ x : n →₀ ℂ, 0 ≤ x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj := by
  refine ⟨fun h ↦ h.2, fun h ↦ ⟨?_, h⟩⟩
  exact isHermitian_iff_of_complex.mpr fun _ ↦ Complex.nonneg_iff.mp (h _) |>.2.symm

lemma posSemidef_iff_dotProduct_mulVec_of_complex {A : Matrix n n ℂ} :
    A.PosSemidef ↔ ∀ x : n → ℂ, 0 ≤ star x ⬝ᵥ A *ᵥ x := by
  rw [posSemidef_iff_dotProduct_mulVec, isHermitian_iff_im_dotProduct_mulVec_eq_zero_of_complex]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨fun _ ↦ Complex.nonneg_iff.mp (h _) |>.2.symm, h⟩⟩

omit [Fintype n] in
lemma posDef_iff_of_complex {A : Matrix n n ℂ} :
    A.PosDef ↔ ∀ x : n →₀ ℂ, x ≠ 0 →
      0 < x.sum fun i xi ↦ x.sum fun j xj ↦ star xi * A i j * xj := by
  simp only [PosDef, isHermitian_iff_of_complex, RCLike.star_def, ne_eq, lt_iff_le_and_ne',
    Complex.nonneg_iff, eq_comm (a := (0 : ℝ)), and_iff_right_iff_imp]
  intro h x
  if hx : x = 0 then simp [hx] else simp [h hx]

lemma posDef_iff_dotProduct_mulVec_of_complex {A : Matrix n n ℂ} :
    A.PosDef ↔ ∀ x : n → ℂ, x ≠ 0 → 0 < star x ⬝ᵥ A *ᵥ x := by
  simp [posDef_iff_of_complex, ← Finsupp.equivFunOnFinite.forall_congr_right, funext_iff,
    Finsupp.sum_fintype, dotProduct, mulVec, Finset.mul_sum, mul_assoc, Finsupp.ext_iff]

end Complex

end Matrix
