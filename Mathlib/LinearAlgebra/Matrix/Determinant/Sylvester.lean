/-
Copyright (c) 2026 Slava Naprienko. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Slava Naprienko
-/
module

public import Mathlib.LinearAlgebra.Matrix.Adjugate

import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff

/-!
# Sylvester's determinant identity

Fix a minor of a matrix `M` over a commutative ring, with rows `r : m → l` and columns `c : m → o`.
Given further rows `r' : n → l` and columns `c' : n → o`, the _bordered minor_ at `(i, j) : n × n`
is obtained by adjoining the row `r' i` and the column `c' j` to the fixed minor. **Sylvester's
determinant identity** states that the determinant of the `n × n` matrix of bordered minors is the
`(card n - 1)`-th power of the fixed minor times the minor obtained by adjoining all the rows `r'`
and columns `c'`.

For `n = Fin 2` this is the **Desnanot-Jacobi identity**, also known as the Lewis Carroll identity,
which underlies Dodgson condensation.

## Main results

* `Matrix.det_smul_sub_mul_adjugate_mul`: a division-free form of the Schur complement formula.
* `Matrix.det_of_det_submatrix_sumElim`: Sylvester's determinant identity.
* `Matrix.det_submatrix_mul_det_submatrix_sumElim`: the Desnanot-Jacobi identity for arbitrary rows
  and columns.
* `Matrix.desnanot_jacobi`: the Desnanot-Jacobi identity for the corners of a matrix indexed by
  `Fin (n + 2)`.

## Implementation notes

Multiplying `fromBlocks A B C D` by a block triangular matrix built from `A.adjugate` proves
`Matrix.det_smul_sub_mul_adjugate_mul` up to a factor of `A.det`. To cancel this factor over an
arbitrary commutative ring, we replace `A` by `X + A` over `R[X]`, whose determinant is monic, and
then evaluate at `X = 0`.

## References

* {cite "bareiss1968"}[E. H. Bareiss, _Sylvester's identity and multistep integer-preserving
  Gaussian elimination_]
-/

public section

namespace Matrix

open Polynomial

variable {l m n o R : Type*}

private lemma submatrix_sumElim_sumElim (M : Matrix l o R) (r : m → l) (r' : n → l)
    (c : m → o) (c' : n → o) :
    M.submatrix (Sum.elim r r') (Sum.elim c c') =
      fromBlocks (M.submatrix r c) (M.submatrix r c') (M.submatrix r' c) (M.submatrix r' c') := by
  ext (i | i) (j | j) <;> rfl

variable [CommRing R] [Fintype m] [DecidableEq m]

/-- `Matrix.det_smul_sub_mul_adjugate_mul` multiplied by `A.det`. -/
private lemma det_fromBlocks_mul_det_pow [Fintype n] [DecidableEq n] (A : Matrix m m R)
    (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    (fromBlocks A B C D).det * A.det ^ Fintype.card n =
      A.det * (A.det • D - C * A.adjugate * B).det := by
  have h : fromBlocks A B C D * fromBlocks 1 (-(A.adjugate * B)) 0 (A.det • 1) =
      fromBlocks A 0 C (A.det • D - C * A.adjugate * B) := by
    simp [fromBlocks_multiply, ← Matrix.mul_assoc, mul_adjugate, sub_eq_neg_add]
  simpa using congr(det $h)

/-- A division-free form of the Schur complement formula `Matrix.det_fromBlocks₁₁`. -/
theorem det_smul_sub_mul_adjugate_mul [Fintype n] [DecidableEq n] [Nonempty n] (A : Matrix m m R)
    (B : Matrix m n R) (C : Matrix n m R) (D : Matrix n n R) :
    (A.det • D - C * A.adjugate * B).det =
      A.det ^ (Fintype.card n - 1) * (fromBlocks A B C D).det := by
  -- Lift `A` to a matrix `A'` over `R[X]` whose determinant is monic, hence regular.
  let f : R[X] →+* R := evalRingHom 0
  let A' : Matrix m m R[X] := charmatrix (-A)
  have hf : f ∘ Polynomial.C = id := by ext; simp [f]
  have hA : A'.map f = A := by
    ext i j
    obtain rfl | hij := eq_or_ne i j <;> simp [A', f, *]
  have hdet : f A'.det = A.det := by rw [f.map_det, f.mapMatrix_apply, hA]
  have hadj : A'.adjugate.map f = A.adjugate := by
    rw [← f.mapMatrix_apply, f.map_adjugate, f.mapMatrix_apply, hA]
  have h : (A'.det • D.map Polynomial.C -
      C.map Polynomial.C * A'.adjugate * B.map Polynomial.C).det =
      A'.det ^ (Fintype.card n - 1) *
        (fromBlocks A' (B.map Polynomial.C) (C.map Polynomial.C) (D.map Polynomial.C)).det := by
    refine (charpoly_monic (-A)).isRegular.left.eq_iff.mp ?_
    rw [charpoly, ← det_fromBlocks_mul_det_pow, ← mul_assoc, mul_pow_sub_one Fintype.card_ne_zero,
      mul_comm]
  simpa [f.map_det, fromBlocks_map, Matrix.map_sub, Matrix.map_mul, Matrix.map_smul', hA, hf, hadj,
    hdet] using congr(f $h)

/-- The determinant of a square matrix `A` bordered by a single row and a single column. -/
theorem det_fromBlocks_of_unique [Unique n] (A : Matrix m m R) (B : Matrix m n R)
    (C : Matrix n m R) (D : Matrix n n R) :
    (fromBlocks A B C D).det = (A.det • D - C * A.adjugate * B) default default := by
  simpa using (det_smul_sub_mul_adjugate_mul A B C D).symm

/-- **Sylvester's determinant identity**: the matrix of minors obtained by adjoining a row `r' i`
and a column `c' j` to the minor of `M` with rows `r` and columns `c` has determinant equal to a
power of that minor times the minor obtained by adjoining all the rows `r'` and columns `c'`. -/
theorem det_of_det_submatrix_sumElim [Fintype n] [DecidableEq n] [Nonempty n] (M : Matrix l o R)
    (r : m → l) (r' : n → l) (c : m → o) (c' : n → o) :
    (of fun i j ↦ (M.submatrix (Sum.elim r fun _ : Unit ↦ r' i)
      (Sum.elim c fun _ : Unit ↦ c' j)).det).det =
      (M.submatrix r c).det ^ (Fintype.card n - 1) *
        (M.submatrix (Sum.elim r r') (Sum.elim c c')).det := by
  simp only [submatrix_sumElim_sumElim, ← det_smul_sub_mul_adjugate_mul, det_fromBlocks_of_unique]
  rfl

/-- The **Desnanot-Jacobi identity** for arbitrary rows and columns. This is the case `n = Fin 2`
of Sylvester's determinant identity `Matrix.det_of_det_submatrix_sumElim`. -/
theorem det_submatrix_mul_det_submatrix_sumElim (M : Matrix l o R) (r : m → l) (c : m → o)
    (i₁ i₂ : l) (j₁ j₂ : o) :
    (M.submatrix r c).det * (M.submatrix (Sum.elim r ![i₁, i₂]) (Sum.elim c ![j₁, j₂])).det =
      (M.submatrix (Sum.elim r fun _ : Unit ↦ i₁) (Sum.elim c fun _ : Unit ↦ j₁)).det *
          (M.submatrix (Sum.elim r fun _ : Unit ↦ i₂) (Sum.elim c fun _ : Unit ↦ j₂)).det -
        (M.submatrix (Sum.elim r fun _ : Unit ↦ i₁) (Sum.elim c fun _ : Unit ↦ j₂)).det *
          (M.submatrix (Sum.elim r fun _ : Unit ↦ i₂) (Sum.elim c fun _ : Unit ↦ j₁)).det := by
  simpa [det_fin_two] using (det_of_det_submatrix_sumElim M r ![i₁, i₂] c ![j₁, j₂]).symm

/-- The **Desnanot-Jacobi identity** (Lewis Carroll identity, Dodgson condensation):
for any `(n + 2) × (n + 2)` matrix `M` over a commutative ring,
`det M · det M_interior = det M_NW · det M_SE - det M_NE · det M_SW`. -/
theorem desnanot_jacobi {n : ℕ} (M : Matrix (Fin (n + 2)) (Fin (n + 2)) R) :
    M.det * (M.submatrix (Fin.succAbove 0 ∘ (Fin.last n).succAbove)
        (Fin.succAbove 0 ∘ (Fin.last n).succAbove)).det =
    (M.submatrix (Fin.succAbove 0) (Fin.succAbove 0)).det *
        (M.submatrix (Fin.last (n + 1)).succAbove (Fin.last (n + 1)).succAbove).det -
      (M.submatrix (Fin.succAbove 0) (Fin.last (n + 1)).succAbove).det *
        (M.submatrix (Fin.last (n + 1)).succAbove (Fin.succAbove 0)).det := by
  let r : Fin n → Fin (n + 2) := Fin.succAbove 0 ∘ (Fin.last n).succAbove
  let e₀ : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    ((finSuccEquiv n).trans (Equiv.optionEquivSumPUnit _)).symm
  let e₁ : Fin n ⊕ Unit ≃ Fin (n + 1) :=
    (finSuccEquivLast.trans (Equiv.optionEquivSumPUnit _)).symm
  have h₀ : Sum.elim r (fun _ ↦ 0) = (Fin.last (n + 1)).succAbove ∘ e₀ := by
    ext (i | i) <;> simp [r, e₀]
  have h₁ : Sum.elim r (fun _ ↦ Fin.last (n + 1)) = Fin.succAbove 0 ∘ e₁ := by
    ext (i | i) <;> simp [r, e₁]
  have hr : Function.Bijective (Sum.elim r ![0, Fin.last (n + 1)]) := by
    refine (Fintype.bijective_iff_injective_and_card _).2 ⟨.sumElim ?_ ?_ ?_, by simp⟩
    · exact Fin.succAbove_right_injective.comp Fin.succAbove_right_injective
    · intro i j
      fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff]
    · intro i j
      fin_cases j <;> simp [r, Fin.ext_iff, i.isLt.ne]
  have hM : (M.submatrix (Sum.elim r ![0, Fin.last (n + 1)])
      (Sum.elim r ![0, Fin.last (n + 1)])).det = M.det :=
    det_submatrix_equiv_self (.ofBijective _ hr) M
  -- The signs coming from the two off-diagonal minors cancel.
  have hN (N N' : Matrix (Fin (n + 1)) (Fin (n + 1)) R) :
      (N.submatrix e₀ e₁).det * (N'.submatrix e₁ e₀).det = N.det * N'.det := by
    rw [← det_mul, submatrix_mul_equiv, det_submatrix_equiv_self, det_mul]
  have h := det_submatrix_mul_det_submatrix_sumElim M r r 0 (Fin.last (n + 1)) 0 (Fin.last (n + 1))
  simp only [h₀, h₁, hM, ← submatrix_submatrix, hN, det_submatrix_equiv_self] at h
  linear_combination h

end Matrix
