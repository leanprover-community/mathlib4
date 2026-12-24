/-
Copyright (c) 2026 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash, Jonathan Reich, Rida Hamadani
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.Simproc.IsIndecomposable

/-!
# Classical and exceptional Cartan matrices

This file defines Cartan matrices for simple Lie algebras, both the exceptional types
(E₆, E₇, E₈, F₄, G₂) and the classical infinite families (A, B, C, D), as well as the generalized Eₙ
family obtained by continuing the E-type Dynkin diagram.

## Main definitions

### Exceptional types and the E family

* `CartanMatrix.E` : The Cartan matrix of type Eₙ
* `CartanMatrix.F₄` : The Cartan matrix of type F₄
* `CartanMatrix.G₂` : The Cartan matrix of type G₂

### Classical types

* `CartanMatrix.A` : The Cartan matrix of type Aₙ₋₁ (corresponding to sl(n))
* `CartanMatrix.B` : The Cartan matrix of type Bₙ (corresponding to so(2n+1))
* `CartanMatrix.C` : The Cartan matrix of type Cₙ (corresponding to sp(2n))
* `CartanMatrix.D` : The Cartan matrix of type Dₙ (corresponding to so(2n))

## References

* {cite "bourbaki1968"}[N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_] plates I -- IX
* {cite "humphreys1972"}[J. Humphreys, _Introduction to Lie Algebras and Representation Theory_]
  Chapter 11

## Tags

cartan matrix, lie algebra, dynkin diagram
-/

open Function Matrix Set

@[expose] public section

namespace CartanMatrix

/-! ### Exceptional Cartan matrices -/

/-- The generalized Cartan matrix of type Eₙ, extending E₆, E₇, E₈ by the same Dynkin-diagram
pattern. -/
def E (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j =>
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
      (i.val = 1 ∧ j.val = 3) ∨ (j.val = 1 ∧ i.val = 3) ∨
      (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val)
    then -1 else 0

/-- `E 6` is the Cartan matrix of type E₆. See {cite "bourbaki1968"}[Bourbaki 2002], plate V,
page 277. -/
lemma E_six_eq :
    E 6 = !![ 2,  0, -1,  0,  0,  0;
              0,  2,  0, -1,  0,  0;
             -1,  0,  2, -1,  0,  0;
              0, -1, -1,  2, -1,  0;
              0,  0,  0, -1,  2, -1;
              0,  0,  0,  0, -1,  2] := by decide

/-- Deprecated alias for `E 6`. -/
@[deprecated "Use `E 6` instead" (since := "2026-07-29")]
abbrev E₆ : Matrix (Fin 6) (Fin 6) ℤ := E 6

/-- `E 7` is the Cartan matrix of type E₇. See {cite "bourbaki1968"}[Bourbaki 2002], plate VI,
page 281. -/
lemma E_seven_eq :
    E 7 = !![ 2,  0, -1,  0,  0,  0,  0;
              0,  2,  0, -1,  0,  0,  0;
             -1,  0,  2, -1,  0,  0,  0;
              0, -1, -1,  2, -1,  0,  0;
              0,  0,  0, -1,  2, -1,  0;
              0,  0,  0,  0, -1,  2, -1;
              0,  0,  0,  0,  0, -1,  2] := by decide

/-- Deprecated alias for `E 7`. -/
@[deprecated "Use `E 7` instead" (since := "2026-07-29")]
abbrev E₇ : Matrix (Fin 7) (Fin 7) ℤ := E 7

/-- `E 8` is the Cartan matrix of type E₈. See {cite "bourbaki1968"}[Bourbaki 2002], plate VII,
page 285. -/
lemma E_eight_eq :
    E 8 = !![ 2,  0, -1,  0,  0,  0,  0,  0;
              0,  2,  0, -1,  0,  0,  0,  0;
             -1,  0,  2, -1,  0,  0,  0,  0;
              0, -1, -1,  2, -1,  0,  0,  0;
              0,  0,  0, -1,  2, -1,  0,  0;
              0,  0,  0,  0, -1,  2, -1,  0;
              0,  0,  0,  0,  0, -1,  2, -1;
              0,  0,  0,  0,  0,  0, -1,  2] := by decide

/-- Deprecated alias for `E 8`. -/
@[deprecated "Use `E 8` instead" (since := "2026-07-29")]
abbrev E₈ : Matrix (Fin 8) (Fin 8) ℤ := E 8

lemma E_nine_eq :
    E 9 = !![ 2,  0, -1,  0,  0,  0,  0,  0,  0;
              0,  2,  0, -1,  0,  0,  0,  0,  0;
             -1,  0,  2, -1,  0,  0,  0,  0,  0;
              0, -1, -1,  2, -1,  0,  0,  0,  0;
              0,  0,  0, -1,  2, -1,  0,  0,  0;
              0,  0,  0,  0, -1,  2, -1,  0,  0;
              0,  0,  0,  0,  0, -1,  2, -1,  0;
              0,  0,  0,  0,  0,  0, -1,  2, -1;
              0,  0,  0,  0,  0,  0,  0, -1,  2] := by decide

/-- The Cartan matrix of type F₄. See {cite "bourbaki1968"}[Bourbaki 2002], plate VIII, page 288. -/
def F₄ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -2,  0;
      0, -1,  2, -1;
      0,  0, -1,  2]

/-- The Cartan matrix of type G₂. See {cite "bourbaki1968"}[Bourbaki 2002], plate IX, page 290. We
use the transpose of Bourbaki's matrix for consistency with F₄. -/
def G₂ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ 2, -3;
     -1,  2]

/-! ### Classical Cartan matrices -/

/-- The Cartan matrix of type Aₙ₋₁ (rank n-1, corresponding to sl(n)). -/
def A (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if i.val + 1 = j.val ∨ j.val + 1 = i.val then -1
    else 0

/-- The Cartan matrix of type Bₙ (rank n, corresponding to so(2n+1)). -/
def B (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if i.val + 1 = j.val then
      if j.val = n - 1 then -2 else -1
    else if j.val + 1 = i.val then -1
    else 0

/-- The Cartan matrix of type Cₙ (rank n, corresponding to sp(2n)). -/
def C (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if i.val + 1 = j.val then -1
    else if j.val + 1 = i.val then
      if i.val = n - 1 then -2 else -1
    else 0

/-- The Cartan matrix of type Dₙ (rank n, corresponding to so(2n)).

Note that rows and columns have the opposite ordering to Bourbaki. Thus the first three nodes in the
corresponding Dynkin diagram are the non-linear part of the diagram. See `CartanMatrix.D_three` and
`CartanMatrix.D_four`. -/
def D (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if n ≤ 2 then 0
    else if i.val = 2 ∧ j.val < 2 then -1
    else if j.val = 2 ∧ i.val < 2 then -1
    else if i.val + 1 = j.val ∧ i.val ≥ 2 then -1
    else if j.val + 1 = i.val ∧ j.val ≥ 2 then -1
    else 0

/-! ### Properties -/

section Properties

variable (n : ℕ)

@[simp] theorem A_diag : (A n).diag = 2 := by ext; simp [A]
@[simp] theorem B_diag (i : Fin n) : B n i i = 2 := by simp [B, Matrix.of_apply]
@[simp] theorem C_diag (i : Fin n) : C n i i = 2 := by simp [C, Matrix.of_apply]
@[simp] theorem D_diag (i : Fin n) : D n i i = 2 := by simp [D, Matrix.of_apply]

theorem A_apply_le_zero_of_ne (i j : Fin n) (h : i ≠ j) : A n i j ≤ 0 := by
  simp only [A, Matrix.of_apply]; split_ifs <;> lia

theorem B_off_diag_nonpos (i j : Fin n) (h : i ≠ j) : B n i j ≤ 0 := by
  simp only [B, Matrix.of_apply]; split_ifs <;> lia

theorem C_off_diag_nonpos (i j : Fin n) (h : i ≠ j) : C n i j ≤ 0 := by
  simp only [C, Matrix.of_apply]; split_ifs <;> lia

theorem D_off_diag_nonpos (i j : Fin n) (h : i ≠ j) : D n i j ≤ 0 := by
  simp only [D, Matrix.of_apply]; split_ifs <;> lia

/-! ### Transpose properties -/

@[simp] theorem A_transpose : (A n).transpose = A n := by
  ext; simp only [A, transpose_apply, of_apply]; grind

theorem A_isSymm : (A n).IsSymm := A_transpose n

@[simp] theorem B_transpose : (B n).transpose = C n := by
  ext; simp only [B, C, transpose_apply, of_apply]; grind

@[simp] theorem C_transpose : (C n).transpose = B n := by
  rw [← (B n).transpose_transpose, B_transpose]

@[simp] theorem D_transpose : (D n).transpose = D n := by
  ext; simp only [D, transpose_apply, of_apply]; grind

theorem D_isSymm : (D n).IsSymm := D_transpose n

/-! ### Symmetries -/

/-- Reversing the order of the indices is a symmetry of the path `Aₙ`. -/
theorem A_submatrix_revPerm :
    (A n).submatrix Fin.revPerm Fin.revPerm = A n := by
  ext i j
  simp [A, Fin.ext_iff]
  lia

theorem D_submatrix_swap [n.AtLeastTwo] (e : Equiv.Perm (Fin n)) (he₀ : e 0 = 1) (he₁ : e 1 = 0)
    (he : ∀ i, 2 ≤ i.val → e i = i) :
    (D n).submatrix e e = D n := by
  have h1 : 1 % n = 1 := Nat.mod_eq_of_lt Nat.AtLeastTwo.one_lt
  ext i j
  simp only [D, submatrix_apply, of_apply, Fin.ext_iff]
  grind

theorem D_submatrix_swap_zero_one [n.AtLeastTwo] :
    (D n).submatrix (Equiv.swap 0 1) (Equiv.swap 0 1) = D n :=
  D_submatrix_swap n _ (by simp) (by simp) fun i hi ↦ by
    apply Equiv.swap_apply_of_ne_of_ne
    · lia
    · rintro rfl
      simp [Nat.mod_eq_of_lt Nat.AtLeastTwo.one_lt] at hi

@[simp] lemma C_submatrix_castSucc :
    (C (n + 1)).submatrix Fin.castSucc Fin.castSucc = A n := by
  ext
  simp only [A, C, submatrix_apply, of_apply, Fin.ext_iff, Fin.val_castSucc]
  grind

@[simp] lemma D_submatrix_castLE {m n : ℕ} (h : m ≤ n) :
    (D n).submatrix (Fin.castLE h) (Fin.castLE h) = D m := by
  ext
  simp only [D, submatrix_apply, of_apply, Fin.ext_iff, Fin.val_castLE]
  grind

@[simp] lemma E_submatrix_castLE {m n : ℕ} (h : m ≤ n) :
    (E n).submatrix (Fin.castLE h) (Fin.castLE h) = E m := by
  ext; simp [E]

/-! ### Small cases -/

theorem A_one : A 1 = !![2] := by decide

theorem A_two : A 2 = !![ 2, -1;
                         -1,  2] := by decide

theorem A_three : A 3 = !![ 2, -1,  0;
                           -1,  2, -1;
                            0, -1,  2] := by decide

theorem B_one : B 1 = A 1 := by decide

theorem C_one : C 1 = A 1 := by decide

theorem D_one : D 1 = A 1 := by decide

theorem D_two : D 2 = !![2, 0;
                         0, 2] := by decide

theorem B_two : B 2 = !![ 2, -2;
                         -1,  2] := by decide

theorem C_two : C 2 = !![ 2, -1;
                         -2,  2] := by decide

theorem D_three : D 3 = !![ 2,  0, -1;
                            0,  2, -1;
                           -1, -1,  2] := by decide

theorem D_three' : (D 3).reindex c[1, 2] c[1, 2] = A 3 := by decide

theorem D_four : D 4 = !![ 2,  0, -1,  0;
                           0,  2, -1,  0;
                          -1, -1,  2, -1;
                           0,  0, -1,  2] := by decide

/-! ### Exceptional matrix diagonal entries -/

@[simp] theorem E_diag (n : ℕ) (i : Fin n) : E n i i = 2 := by
  simp [E]

@[deprecated "Use `E_diag` instead" (since := "2026-08-11")]
theorem E₆_diag (i : Fin 6) : E 6 i i = 2 := E_diag 6 i

@[deprecated "Use `E_diag` instead" (since := "2026-08-11")]
theorem E₇_diag (i : Fin 7) : E 7 i i = 2 := E_diag 7 i

@[deprecated "Use `E_diag` instead" (since := "2026-08-11")]
theorem E₈_diag (i : Fin 8) : E 8 i i = 2 := E_diag 8 i

@[simp] theorem F₄_diag (i : Fin 4) : F₄ i i = 2 := by fin_cases i <;> decide

@[simp] theorem G₂_diag (i : Fin 2) : G₂ i i = 2 := by fin_cases i <;> decide

/-! ### Exceptional matrix off-diagonal entries -/

theorem E_off_diag_nonpos (n : ℕ) (i j : Fin n) (h : i ≠ j) : E n i j ≤ 0 := by
  simp only [E, of_apply]
  split_ifs <;> lia

@[deprecated "Use `E_off_diag_nonpos` instead" (since := "2026-08-11")]
theorem E₆_off_diag_nonpos (i j : Fin 6) (h : i ≠ j) : E 6 i j ≤ 0 :=
  E_off_diag_nonpos 6 i j h

@[deprecated "Use `E_off_diag_nonpos` instead" (since := "2026-08-11")]
theorem E₇_off_diag_nonpos (i j : Fin 7) (h : i ≠ j) : E 7 i j ≤ 0 :=
  E_off_diag_nonpos 7 i j h

@[deprecated "Use `E_off_diag_nonpos` instead" (since := "2026-08-11")]
theorem E₈_off_diag_nonpos (i j : Fin 8) (h : i ≠ j) : E 8 i j ≤ 0 :=
  E_off_diag_nonpos 8 i j h

theorem F₄_off_diag_nonpos (i j : Fin 4) (h : i ≠ j) : F₄ i j ≤ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [F₄]

theorem G₂_off_diag_nonpos (i j : Fin 2) (h : i ≠ j) : G₂ i j ≤ 0 := by
  fin_cases i <;> fin_cases j <;> simp_all [G₂]

/-! ### Exceptional matrix transpose properties -/

@[simp] theorem E_transpose (n : ℕ) : (E n).transpose = E n := by
  ext i j
  simp only [E, transpose_apply, of_apply]
  grind

theorem E_isSymm (n : ℕ) : (E n).IsSymm := E_transpose n

@[deprecated "Use `E_transpose` instead" (since := "2026-08-11")]
theorem E₆_transpose : (E 6).transpose = E 6 := E_transpose 6

@[deprecated "Use `E_transpose` instead" (since := "2026-08-11")]
theorem E₇_transpose : (E 7).transpose = E 7 := E_transpose 7

@[deprecated "Use `E_transpose` instead" (since := "2026-08-11")]
theorem E₈_transpose : (E 8).transpose = E 8 := E_transpose 8

@[deprecated "Use `E_isSymm` instead" (since := "2026-08-11")]
theorem E₆_isSymm : (E 6).IsSymm := E_isSymm 6

@[deprecated "Use `E_isSymm` instead" (since := "2026-08-11")]
theorem E₇_isSymm : (E 7).IsSymm := E_isSymm 7

@[deprecated "Use `E_isSymm` instead" (since := "2026-08-11")]
theorem E₈_isSymm : (E 8).IsSymm := E_isSymm 8

/-! ### Exceptional matrix determinants -/

theorem G₂_det : G₂.det = 1 := by decide

theorem F₄_det : F₄.det = 1 := by decide

/-- Append a new node to the end of a path-like Dynkin diagram: `M` occupies the top-left block
and the new node (index `Fin.last`) is joined to the previous final node by a `-1` edge. -/
private def extendPath {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    Matrix (Fin n.succ) (Fin n.succ) ℤ :=
  letI tailLink := fun i : Fin n ↦ if i.val + 1 = n then -1 else 0
  fun i j ↦
    Fin.lastCases (Fin.lastCases 2 tailLink j)
      (fun i ↦ Fin.lastCases (tailLink i) (fun j ↦ M i j) j) i

private theorem extendPath_tail {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) :
    (extendPath M).submatrix Fin.castSucc Fin.castSucc = M := by
  ext i j
  simp [extendPath]

private theorem extendPath_minor {n : ℕ} (M : Matrix (Fin n.succ) (Fin n.succ) ℤ) :
    ((extendPath M).submatrix Fin.castSucc (Fin.succAbove (Fin.castSucc (Fin.last n)))).det =
      -(M.submatrix Fin.castSucc Fin.castSucc).det := by
  let B := (extendPath M).submatrix Fin.castSucc (Fin.succAbove (Fin.castSucc (Fin.last n)))
  have hlast : B (Fin.last n) (Fin.last n) = -1 := by simp [B, extendPath]
  have hzero (i : Fin n) : B i.castSucc (Fin.last n) = 0 := by simp [B, extendPath]; grind
  have hminor : B.submatrix Fin.castSucc Fin.castSucc = M.submatrix Fin.castSucc Fin.castSucc := by
    ext; simp [B, extendPath]
  change B.det = _
  simp [Matrix.det_succ_column B (Fin.last n), Fin.sum_univ_castSucc, hlast, hzero, hminor]

private theorem extendPath_det {n : ℕ} (M : Matrix (Fin n.succ) (Fin n.succ) ℤ) :
    (extendPath M).det = 2 * M.det - (M.submatrix Fin.castSucc Fin.castSucc).det := by
  rw [Matrix.det_succ_row (extendPath M) (Fin.last _), Fin.sum_univ_castSucc]
  simp only [extendPath, extendPath_tail, Fin.lastCases_last, Fin.lastCases_castSucc,
    Fin.val_last, Fin.val_castSucc, Fin.succAbove_last]
  rw [Finset.sum_eq_single_of_mem (Fin.last n) (Finset.mem_univ _)]
  · rw [ite_eq_left (by rfl), extendPath_minor, Fin.val_last, Odd.neg_one_pow ⟨n, by ring⟩,
      Even.neg_one_pow ⟨n + 1, rfl⟩]
    ring
  · intro b _ hb
    rw [ite_eq_right (fun h => hb (Fin.ext (by rw [Fin.val_last]; lia)))]
    ring

private theorem E_succ (n : ℕ) (hn : 4 ≤ n) :
    E (n + 1) = extendPath (E n) := by
  ext i j
  refine Fin.lastCases ?_ (fun i ↦ Fin.lastCases ?_ (fun j ↦ ?_) j) i
  · refine Fin.lastCases ?_ (fun j ↦ ?_) j
    · simp [E, extendPath]
    · simp only [E, of_apply, extendPath, Fin.lastCases_last, Fin.lastCases_castSucc,
        Fin.val_last, Fin.val_castSucc]
      grind
  · simp only [E, of_apply, extendPath, Fin.lastCases_last, Fin.lastCases_castSucc,
      Fin.val_last, Fin.val_castSucc]
    grind
  · simp only [E, of_apply, extendPath, Fin.lastCases_castSucc, Fin.val_castSucc,
      Fin.castSucc_inj]

theorem det_E_add_two (n : ℕ) (hn : 4 ≤ n) :
    (E (n + 2)).det = 2 * (E (n + 1)).det - (E n).det := by
  have htail : (E (n + 1)).submatrix Fin.castSucc Fin.castSucc = E n := by
    rw [E_succ n hn, extendPath_tail]
  rw [E_succ (n + 1) (by lia), extendPath_det, htail]

/-- The determinant of `E n` is `9 - n` for `n ≥ 3`. -/
theorem E_det {n : ℕ} (hn : 3 ≤ n) : (E n).det = 9 - n := by
  rcases eq_or_ne n 3 with rfl | hn; · decide
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' (show 4 ≤ n by lia)
  induction n using Nat.twoStepInduction with
  | zero => decide
  | one =>
    have : E 5 =
      !![ 2,  0, -1,  0,  0;
          0,  2,  0, -1,  0;
         -1,  0,  2, -1,  0;
          0, -1, -1,  2, -1;
          0,  0,  0, -1,  2] := by decide
    simp [this, norm_det]
  | more n hn hn1 => rw [det_E_add_two (n + 4) (by lia)]; grind

/-! The determinants of E₆, E₇, E₈ are 3, 2, 1 respectively. -/

theorem E₆_det : (E 6).det = 3 := by
  simp only [E_six_eq, norm_det]

theorem E₇_det : (E 7).det = 2 := by
  simp only [E_seven_eq, norm_det]

theorem E₈_det : (E 8).det = 1 := by
  simp only [E_eight_eq, norm_det]

theorem isSimplyLaced_A (n : ℕ) : IsSimplyLaced (A n) := by
  intro i j h
  simp only [A, of_apply]
  grind

theorem isSimplyLaced_D (n : ℕ) : IsSimplyLaced (D n) := by
  intro i j h
  simp only [D, of_apply]
  grind

theorem isSimplyLaced_E (n : ℕ) : IsSimplyLaced (E n) := by
  intro i j h
  simp only [E, of_apply]
  split_ifs <;> simp_all

@[deprecated "Use `isSimplyLaced_E` instead" (since := "2026-08-11")]
theorem isSimplyLaced_E₆ : IsSimplyLaced (E 6) := isSimplyLaced_E 6

@[deprecated "Use `isSimplyLaced_E` instead" (since := "2026-08-11")]
theorem isSimplyLaced_E₇ : IsSimplyLaced (E 7) := isSimplyLaced_E 7

@[deprecated "Use `isSimplyLaced_E` instead" (since := "2026-08-11")]
theorem isSimplyLaced_E₈ : IsSimplyLaced (E 8) := isSimplyLaced_E 8

/-! The Cartan matrices F₄ and G₂ are not simply laced because they contain
off-diagonal entries that are neither 0 nor -1. -/

theorem not_isSimplyLaced_F₄ : ¬ IsSimplyLaced F₄ := by decide

theorem not_isSimplyLaced_G₂ : ¬ IsSimplyLaced G₂ := by decide

theorem isIndecomposable_A : (A n).IsIndecomposable :=
  isIndecomposable_of_injective _ Fin.val_injective fun i j hij ↦
    ⟨⟨i - 1, by lia⟩, by simp only [A, of_apply]; lia⟩

theorem isIndecomposable_B : (B n).IsIndecomposable :=
  isIndecomposable_of_injective _ Fin.val_injective fun i j hij ↦
    ⟨⟨i - 1, by lia⟩, by simp only [B, of_apply]; lia⟩

theorem isIndecomposable_C : (C n).IsIndecomposable :=
  isIndecomposable_of_injective _ Fin.val_injective fun i j hij ↦
    ⟨⟨i - 1, by lia⟩, by simp only [C, of_apply]; lia⟩

theorem isIndecomposable_D (h : n ≠ 2) : (D n).IsIndecomposable :=
  isIndecomposable_of_injective (fun i ↦ if i.val = 2 then 0 else i.val + 1)
    (fun i j ↦ by lia) fun i j hij ↦
    ⟨⟨if i.val < 2 then 2 else i - 1, by lia⟩, by simp only [D, of_apply]; lia⟩

theorem isIndecomposable_E_six : (E 6).IsIndecomposable := by
  simp only [E_six_eq, reduceIsIndecomposable]

theorem isIndecomposable_E_seven : (E 7).IsIndecomposable := by
  simp only [E_seven_eq, reduceIsIndecomposable]

theorem isIndecomposable_E_eight : (E 8).IsIndecomposable := by
  simp only [E_eight_eq, reduceIsIndecomposable]

theorem isIndecomposable_F₄ : F₄.IsIndecomposable := by
  simp only [F₄, reduceIsIndecomposable]

theorem isIndecomposable_G₂ : G₂.IsIndecomposable := by
  simp only [G₂, reduceIsIndecomposable]

section PosDef

lemma posSemidef_E_nine : (E 9).PosSemidef := by
  refine posSemidef_iff_dotProduct_mulVec.2 ⟨by simp [E_isSymm], fun x ↦ ?_⟩
  simp [E_nine_eq, dotProduct, mulVec, Fin.sum_univ_succ]
  linarith [sq_nonneg (2 * x 0 - x 2), sq_nonneg (2 * x 1 - x 3), sq_nonneg (3 * x 2 - 2 * x 3),
    sq_nonneg (5 * x 3 - 6 * x 4), sq_nonneg (4 * x 4 - 5 * x 5), sq_nonneg (3 * x 5 - 4 * x 6),
    sq_nonneg (2 * x 6 - 3 * x 7), sq_nonneg (x 7 - 2 * x 8)]

/-- `E n` is positive semidefinite if and only if `n ≤ 9`. -/
@[simp] lemma posSemidef_E_iff {n : ℕ} : (E n).PosSemidef ↔ n ≤ 9 := by
  refine ⟨fun h ↦ ?_, fun hn ↦ by simpa using posSemidef_E_nine.submatrix (Fin.castLE hn)⟩
  by_contra! hn
  apply h.submatrix (Fin.castLE hn) |>.dotProduct_mulVec_nonneg
    ![5, 6, 9, 13, 11, 9, 7, 5, 3, 2] |>.not_gt
  rw [E_submatrix_castLE]
  decide

alias ⟨_, posSemidef_E_of_le⟩ := posSemidef_E_iff

lemma posDef_E_eight : (E 8).PosDef := by
  have h := posSemidef_E_iff.mpr (by simp : 8 ≤ 9)
  rw [posDef_iff_dotProduct_mulVec]
  refine ⟨h.isHermitian, fun x hx ↦ (h.dotProduct_mulVec_nonneg x).lt_of_ne' fun h0 ↦ hx ?_⟩
  have := h.dotProduct_mulVec_zero_iff.mp h0
  simp [E_eight_eq, funext_iff, Fin.forall_fin_succ, dotProduct, Fin.sum_univ_succ] at this ⊢
  grind

/-- `E n` is positive definite if and only if `n ≤ 8`. -/
@[simp] lemma posDef_E_iff {n : ℕ} : (E n).PosDef ↔ n ≤ 8 := by
  refine ⟨fun h ↦ by grind [h.det_pos, E_det], fun hn ↦ ?_⟩
  rw [← E_submatrix_castLE hn]
  exact posDef_E_eight.submatrix (Fin.castLE_injective hn)

alias ⟨_, posDef_E_of_le⟩ := posDef_E_iff

lemma posDef_E_six : (E 6).PosDef := by simp
lemma posDef_E_seven : (E 7).PosDef := by simp

end PosDef

end Properties

variable (n : ℕ)

@[simp] theorem isFiniteCartan_C : (C n).IsFiniteCartan := by
  let u (j : ℕ) : ℤ := (j + 1) * (2 * n - 1 - j)
  refine IsFiniteCartan.mk_of_mulVec_pos (C_diag n) (C_off_diag_nonpos n)
    (fun i ↦ if i.val + 1 = n then 1 else 2) (by grind) (by simp only [C, of_apply]; grind)
    (fun j ↦ u j) (fun j ↦ mul_pos (by positivity) (by lia)) fun ⟨i, hi⟩ ↦ ?_
  let s : ℕ → Finset ℕ
    | 0 => {0, 1}
    | i + 1 => {i, i + 1, i + 2}
  rw [mulVec, dotProduct, Finset.sum_fin_eq_sum_range, Finset.sum_congr_of_eq_on_inter (s₂ := s i)
    (by dsimp [C]; grind) (by grind) fun _ _ _ ↦ rfl]
  rcases i with _ | i <;> simp [C, s, u] <;> grind

@[simp] theorem isFiniteCartan_B : (B n).IsFiniteCartan := by
  simpa using (isFiniteCartan_C n).transpose

@[simp] theorem isFiniteCartan_A : (A n).IsFiniteCartan := by
  simpa using (isFiniteCartan_C (n + 1)).submatrix (Fin.castSucc_injective n)

@[simp] theorem isFiniteCartan_D : (D n).IsFiniteCartan := by
  suffices (D (n + 4)).IsFiniteCartan by
    simpa using this.submatrix (Fin.castLE_injective (Nat.le_add_right n 4))
  let u (j : ℕ) : ℤ := (if j < 2 then 1 else 2) * ((n + 4 - j) * (n + 3 + j))
  refine IsFiniteCartan.mk_of_mulVec_pos (D_diag _) (D_off_diag_nonpos _)
    1 (by simp) (by simp [(D_isSymm _).apply]) (fun j ↦ u j)
    (fun j ↦ mul_pos (by positivity) (mul_pos (by lia) (by lia))) fun ⟨i, hi⟩ ↦ ?_
  let s : ℕ → Finset ℕ
    | 0 => {0, 2}
    | 1 => {1, 2}
    | 2 => {0, 1, 2, 3}
    | i + 3 => {i + 2, i + 3, i + 4}
  rw [mulVec, dotProduct, Finset.sum_fin_eq_sum_range, Finset.sum_congr_of_eq_on_inter (s₂ := s i)
    (by simp only [D, of_apply]; grind) (by grind) fun _ _ _ ↦ rfl]
  rcases i with _ | _ | _ | i <;> simp [D, s, u] <;> grind

@[simp] theorem isFiniteCartan_E_iff {n : ℕ} : (E n).IsFiniteCartan ↔ n ≤ 8 :=
  ⟨fun h ↦ by grind [h.det_pos, E_det], fun hn ↦ .mk_of_exists_posDef (E_diag n)
    (E_off_diag_nonpos n) ⟨1, fun _ ↦ one_pos, by simpa using posDef_E_of_le hn⟩⟩

alias ⟨_, isFiniteCartan_E_of_le⟩ := isFiniteCartan_E_iff

theorem isFiniteCartan_E_six : (E 6).IsFiniteCartan := by simp

theorem isFiniteCartan_E_seven : (E 7).IsFiniteCartan := by simp

theorem isFiniteCartan_E_eight : (E 8).IsFiniteCartan := by simp

theorem isFiniteCartan_F₄ : F₄.IsFiniteCartan :=
  IsFiniteCartan.mk_of_mulVec_pos F₄_diag F₄_off_diag_nonpos
    ![1, 1, 2, 2] (by decide) (by decide) ![11, 21, 15, 8] (by decide) (by decide)

theorem isFiniteCartan_G₂ : G₂.IsFiniteCartan :=
  IsFiniteCartan.mk_of_mulVec_pos G₂_diag G₂_off_diag_nonpos
    ![1, 3] (by decide) (by decide) ![5, 3] (by decide) (by decide)

end CartanMatrix

end
