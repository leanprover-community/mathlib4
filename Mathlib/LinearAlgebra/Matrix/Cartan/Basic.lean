/-
Copyright (c) 2021 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash, Jonathan Reich
-/
module

public import Mathlib.GroupTheory.Perm.Cycle.Concrete
public import Mathlib.LinearAlgebra.Matrix.Block
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.LinearAlgebra.Matrix.Symmetrizable

import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.Simproc.IsIndecomposable

/-!
# Cartan matrices

This file defines Cartan matrices for simple Lie algebras, both the exceptional types
(E₆, E₇, E₈, F₄, G₂) and the classical infinite families (A, B, C, D), as well as the
generalized Eₙ family obtained by continuing the E-type Dynkin diagram.

It also defines the predicate that a matrix is a finite-type Cartan matrix `Matrix.IsFiniteCartan`,
and shows that two distinct indices of such a matrix are joined by at most a triple bond
(`Matrix.IsFiniteCartan.pair_apply_apply_mem_set`).

Finally, it defines `CartanMatrix.addLeaf`, which adds to a matrix indexed by `Fin n` a new index
joined only to a given index.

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

### Attaching a leaf
* `CartanMatrix.addLeaf` : Add a new index joined only to a given index

## References

* [N. Bourbaki, *Lie Groups and Lie Algebras, Chapters 4--6*][bourbaki1968] plates I -- IX
* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  Chapter 11

## Tags

cartan matrix, lie algebra, dynkin diagram
-/

@[expose] public section

open Function Matrix Set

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

/-- `E 6` is the Cartan matrix of type E₆. See [bourbaki1968] plate V, page 277. -/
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

/-- `E 7` is the Cartan matrix of type E₇. See [bourbaki1968] plate VI, page 281. -/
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

/-- `E 8` is the Cartan matrix of type E₈. See [bourbaki1968] plate VII, page 285. -/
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

/-- The Cartan matrix of type F₄. See [bourbaki1968] plate VIII, page 288. -/
def F₄ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -2,  0;
      0, -1,  2, -1;
      0,  0, -1,  2]

/-- The Cartan matrix of type G₂. See [bourbaki1968] plate IX, page 290.
We use the transpose of Bourbaki's matrix for consistency with F₄. -/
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

Note that rows are columns have the opposite ordering to Bourbaki. Thus the first three nodes in the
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

/-- A Cartan matrix is simply laced if its off-diagonal entries are all `0` or `-1`. -/
def _root_.Matrix.IsSimplyLaced {ι : Type*} (A : Matrix ι ι ℤ) : Prop :=
  Pairwise fun i j ↦ A i j = 0 ∨ A i j = -1

set_option backward.isDefEq.respectTransparency.types false in
instance {ι : Type*} [Fintype ι] [DecidableEq ι] : DecidablePred (Matrix.IsSimplyLaced (ι := ι)) :=
  inferInstanceAs <|
    DecidablePred fun A : Matrix ι ι ℤ ↦ ∀ ⦃i j : ι⦄, i ≠ j → (fun i j ↦ A i j = 0 ∨ A i j = -1) i j

lemma _root_.Matrix.isSimplyLaced_iff_of_linearOrder
    {ι : Type*} [LinearOrder ι] (A : Matrix ι ι ℤ) (hA : A.IsSymm) :
    A.IsSimplyLaced ↔ ∀ ⦃i j : ι⦄, j < i → (A i j = 0 ∨ A i j = -1) := by
  constructor
  · intro h i j hij
    exact h hij.ne'
  · intro h i j hij
    obtain hij | hij := hij.lt_or_gt
    · simpa only [hA.apply i j] using h hij
    · exact h hij

@[simp] theorem _root_.Matrix.isSimplyLaced_transpose {ι : Type*} (A : Matrix ι ι ℤ) :
    A.transpose.IsSimplyLaced ↔ A.IsSimplyLaced := by
  rw [IsSimplyLaced, IsSimplyLaced, Pairwise, Pairwise, forall_comm]
  aesop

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

end Properties

end CartanMatrix

/-- The proposition that a matrix is a generalized Cartan matrix. -/
structure Matrix.IsGeneralizedCartan {ι : Type*}
    (M : Matrix ι ι ℤ) : Prop where
  diag (i : ι) : M i i = 2
  offDiag_nonpos (i j : ι) : i ≠ j → M i j ≤ 0
  zero_comm (i j : ι) : M i j = 0 ↔ M j i = 0

/-- The proposition that a matrix is a finite-type Cartan matrix. -/
structure Matrix.IsFiniteCartan {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℤ)
    extends IsGeneralizedCartan M where
  exists_posDef' : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ ∀ x ≠ 0, 0 < x ⬝ᵥ ((diagonal d * M) *ᵥ x)

variable {ι : Type*} {M : Matrix ι ι ℤ}

namespace Matrix.IsGeneralizedCartan

variable (hM : M.IsGeneralizedCartan)
include hM

protected lemma transpose : Mᵀ.IsGeneralizedCartan where
  diag i := hM.diag i
  offDiag_nonpos i j hij := hM.offDiag_nonpos j i hij.symm
  zero_comm i j := hM.zero_comm j i

omit hM in
@[simp] protected lemma transpose_iff :
    Mᵀ.IsGeneralizedCartan ↔ M.IsGeneralizedCartan :=
  ⟨fun h ↦ by simpa using h.transpose, IsGeneralizedCartan.transpose⟩

lemma lt_zero_comm {i j : ι} : M i j < 0 ↔ M j i < 0 := by
  rcases eq_or_ne i j with rfl | hij; · rfl
  grind [hM.zero_comm i j, hM.offDiag_nonpos i j hij, hM.offDiag_nonpos j i hij.symm]

lemma mul_nonneg_of_ne (i j : ι) : 0 ≤ M i j * M j i := by
  rcases eq_or_ne i j with rfl | h
  · simp [hM.diag]
  · exact mul_nonneg_of_nonpos_of_nonpos (hM.offDiag_nonpos i j h) (hM.offDiag_nonpos j i h.symm)

lemma mul_eq_one_iff {i j : ι} :
    M i j * M j i = 1 ↔ M i j = -1 ∧ M j i = -1 := by
  refine ⟨fun h ↦ ?_, fun ⟨h₁, h₂⟩ ↦ by simp [h₁, h₂]⟩
  have hij : i ≠ j := by rintro rfl; simp [hM.diag] at h
  have := hM.offDiag_nonpos i j hij
  rcases Int.eq_one_or_neg_one_of_mul_eq_one' h with h' | h' <;> lia

section Submatrix

variable {κ : Type*}

protected lemma submatrix {f : κ → ι} (hf : Injective f) :
    (M.submatrix f f).IsGeneralizedCartan where
  diag i := hM.diag (f i)
  offDiag_nonpos i j h := hM.offDiag_nonpos (f i) (f j) (hf.ne h)
  zero_comm i j := hM.zero_comm (f i) (f j)

omit hM in
@[simp] lemma submatrix_equiv_iff {σ : κ ≃ ι} :
    (M.submatrix σ σ).IsGeneralizedCartan ↔ M.IsGeneralizedCartan := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix σ.injective⟩
  simpa using h.submatrix σ.symm.injective

end Submatrix

end Matrix.IsGeneralizedCartan

variable [Fintype ι] [DecidableEq ι]

namespace Matrix.IsFiniteCartan

lemma mk_of_exists_posDef (diag : ∀ i, M i i = 2) (offDiag_nonpos : ∀ i j, i ≠ j → M i j ≤ 0)
   (exists_posDef : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (diagonal d * M).PosDef) :
    M.IsFiniteCartan where
  diag := diag
  offDiag_nonpos := offDiag_nonpos
  zero_comm i j := by
    obtain ⟨_, _, h⟩ := exists_posDef
    grind [h.isHermitian.apply i j, diagonal_mul, star_trivial, mul_eq_zero]
  exists_posDef' := by
    obtain ⟨d, hd, hd'⟩ := exists_posDef
    exact ⟨d, hd, fun x hx ↦ by simpa using hd'.dotProduct_mulVec_pos hx⟩

variable (hM : M.IsFiniteCartan)
include hM

lemma eq_zero_iff_forall {x : ι → ℤ} :
    x = 0 ↔ ∀ i, x i * (M *ᵥ x) i ≤ 0 := by
  refine ⟨by rintro rfl; simp, fun h ↦ ?_⟩
  obtain ⟨d, hd, hd'⟩ := hM.exists_posDef'
  by_contra hx
  refine (hd' x hx).not_ge ?_
  simp_rw [dotProduct_diagonal_mul_mulVec]
  exact Finset.sum_nonpos fun i _ ↦ mul_nonpos_of_nonneg_of_nonpos (hd i).le (h i)

lemma eq_zero_iff_forall' {x : ι → ℤ} :
    x = 0 ↔ ∀ i, x i * (M *ᵥ x) i = 0 :=
  ⟨by rintro rfl; simp, fun h ↦ hM.eq_zero_iff_forall.mpr fun i ↦ (h i).le⟩

lemma exists_mul_mulVec_pos {x : ι → ℤ} (hx : x ≠ 0) :
    ∃ i, 0 < x i * (M *ᵥ x) i := by
  by_contra! hc
  exact hx <| hM.eq_zero_iff_forall.mpr hc

lemma det_ne_zero : M.det ≠ 0 := by
  by_contra h
  obtain ⟨v, hv, hMv⟩ := exists_mulVec_eq_zero_iff.mpr h
  simpa [hMv] using hM.exists_mul_mulVec_pos hv

section Submatrix

variable {κ : Type*} [Fintype κ] [DecidableEq κ]

protected theorem submatrix {f : κ → ι} (hf : Injective f) :
    (M.submatrix f f).IsFiniteCartan where
  toIsGeneralizedCartan := hM.toIsGeneralizedCartan.submatrix hf
  exists_posDef' := by
    obtain ⟨d, hd, h⟩ := hM.exists_posDef'
    refine ⟨d ∘ f, fun i ↦ hd (f i), fun x hx ↦ ?_⟩
    let y := extend f x 0
    have hy : y ∘ f = x := extend_comp hf x 0
    have hy₀ (i) (hi : i ∉ range f) : y i = 0 := extend_apply' _ _ _ hi
    have hmul : M.submatrix f f *ᵥ x = (M *ᵥ y) ∘ f :=
      funext fun k ↦ Fintype.sum_of_injective f hf _ _ (by aesop) (by aesop)
    convert h y (fun h0 ↦ hx <| by simp [← hy, h0]) using 1
    simp only [dotProduct_diagonal_mul_mulVec, hmul]
    exact Fintype.sum_of_injective f hf _ _ (by aesop) (by aesop)

/-- A relabelling of a finite Cartan matrix is a finite Cartan matrix. -/
protected lemma reindex (e : ι ≃ κ) : (M.reindex e e).IsFiniteCartan :=
  hM.submatrix e.symm.injective

omit hM in
@[simp] lemma submatrix_equiv_iff {σ : κ ≃ ι} :
    (M.submatrix σ σ).IsFiniteCartan ↔ M.IsFiniteCartan := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.submatrix σ.injective⟩
  simpa using h.submatrix σ.symm.injective

end Submatrix

lemma exists_apply_ne_zero_and [Nonempty ι] :
    ∃ i j, M i j ≠ 0 ∧ ∀ k ≠ i, M i k ≠ 0 → k = j := by
  by_contra! h
  obtain ⟨i, hi⟩ := hM.exists_mul_mulVec_pos zero_ne_one.symm
  obtain ⟨j, hji, hij, -⟩ := h i i (by simp [hM.diag])
  obtain ⟨k, hki, _, hkj⟩ := h i j hij
  have hsum := Finset.sum_le_sum_of_subset_of_nonpos (s := {i, j, k}) (t := Finset.univ) (by simp)
    <| fun l _ _ ↦ hM.offDiag_nonpos i l (by grind)
  rw [Finset.sum_insert (by simp [hji.symm, hki.symm]), Finset.sum_pair hkj.symm] at hsum
  have : 0 < ∑ l ∈ Finset.univ, M i l := by simpa [mulVec, dotProduct] using hi
  grind [hM.offDiag_nonpos i j hji.symm, hM.offDiag_nonpos i k hki.symm, hM.diag i]

lemma exists_ne_and_apply_ne_zero_and [Nontrivial ι] (hM' : M.IsIndecomposable) :
    ∃ i j, i ≠ j ∧ M i j ≠ 0 ∧ ∀ k ≠ i, M i k ≠ 0 → k = j := by
  obtain ⟨i, j, hij, h⟩ := hM.exists_apply_ne_zero_and
  obtain ⟨k, hk⟩ := exists_ne i
  obtain ⟨l, hl, hil⟩ : ∃ l ≠ i, M i l ≠ 0 := by
    induction (isIndecomposable_iff_reflTransGen M).mp hM' i k with
    | refl => contradiction
    | @tail b c _ hbc ih => by_cases hb : b = i <;> grind
  exact ⟨i, j, by aesop, hij, h⟩

protected theorem isPosSymmetrizable : M.IsPosSymmetrizable := by
  induction hcard : Fintype.card ι using Nat.strong_induction_on generalizing ι with | ind n ih =>
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact .of_isEmpty
  obtain ⟨v, w, hvw, hv⟩ := hM.exists_apply_ne_zero_and
  obtain ⟨e, he, hsub⟩ := isPosSymmetrizable_iff.mp <| ih _
    ((Fintype.card_subtype_lt (p := (· ≠ v)) (x := v) (by simp)).trans_eq hcard)
    (hM.submatrix Subtype.val_injective) rfl
  let e' (i : ι) : ℤ := if hi : i = v then 1 else e ⟨i, hi⟩
  have he' i : 0 < e' i := by by_cases hi : i = v <;> simp [e', hi, he]
  have aux (j) (hj : j ≠ v) : |M w v| * e' w * M v j = |M v w| * e' j * M j v := by
    grind [hM.zero_comm, hM.offDiag_nonpos v j hj.symm, hM.offDiag_nonpos j v hj]
  have aux' (i : ι) (hi : i ≠ v) (j) (hj : j ≠ v) : e' i * M i j = e' j * M j i := by
    simpa [e', hi, hj, diagonal_mul] using hsub.apply ⟨j, hj⟩ ⟨i, hi⟩
  exact .mk_of_forall_ne (k := v) e' he' aux' ⟨|M v w|, abs_pos.mpr hvw, |M w v| * e' w,
    mul_pos (abs_pos.mpr <| (hM.zero_comm v w).not.mp hvw) (he' w), aux⟩

lemma exists_pos_and_mulVec_pos : ∃ u : ι → ℤ, (∀ i, 0 < u i) ∧ (∀ i, 0 < (M *ᵥ u) i) := by
  obtain ⟨u, hMu⟩ : ∃ u, ∀ i, 0 < (M *ᵥ u) i :=
    ⟨M.adjugate *ᵥ M.det, by simp [mul_adjugate, mul_self_pos.mpr hM.det_ne_zero]⟩
  have hu : 0 ≤ u := by
    suffices u ⊓ 0 = 0 from inf_eq_right.mp this
    have h₁ : u ⊓ 0 ≤ u := inf_le_left
    have h₂ : u ⊓ 0 ≤ 0 := inf_le_right
    refine hM.eq_zero_iff_forall.mpr fun i ↦
      (mul_nonpos_of_nonpos_of_nonneg (h₂ i) (hMu i).le).trans' ?_
    simp_rw [mulVec, dotProduct, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · rcases le_total (u i) 0 with h | h <;> simp [h]
    · exact mul_le_mul_of_nonpos_left
        (mul_le_mul_of_nonpos_left (h₁ j) (hM.offDiag_nonpos i j hij)) (h₂ i)
  refine ⟨u, fun i ↦ ?_, hMu⟩
  suffices 0 < ∑ j ∈ {i}, M i j * u j by simpa [hM.diag] using this
  exact (hMu i).trans_le <| Finset.sum_le_sum_of_subset_of_nonpos (Finset.subset_univ _)
    fun j _ hj ↦ mul_nonpos_of_nonpos_of_nonneg (hM.offDiag_nonpos i j <| by aesop) (hu j)

open Finset in
theorem exists_posDef : ∃ d : ι → ℤ, (∀ i, 0 < d i) ∧ (diagonal d * M).PosDef := by
  obtain ⟨u, hu, hMu⟩ := hM.exists_pos_and_mulVec_pos
  obtain ⟨d, hd, hsymm⟩ := isPosSymmetrizable_iff.mp <| hM.isPosSymmetrizable
  have hd' i j : d i * M i j = d j * M j i := by simpa [diagonal_mul] using hsymm.apply j i
  suffices ∀ x, x ≠ 0 → 0 < x ⬝ᵥ (diagonal d * M) *ᵥ x by
    refine ⟨d, hd, posDef_iff_dotProduct_mulVec.mpr ⟨by ext; simp [diagonal_mul, hd'], ?_⟩⟩
    exact fun x hx ↦ (this (star x) hx)
  intro x hx
  let y i := (∏ k ∈ univ.erase i, u k) * x i
  have hy : u * y = (∏ k, u k) • x := funext fun _ ↦ by simp [y, ← mul_assoc, mul_prod_erase]
  suffices 0 < (u * y) ⬝ᵥ (diagonal d * M) *ᵥ (u * y) by simpa only [hy, smul_dotProduct,
    dotProduct_smul, mulVec_smul, smul_eq_mul, mul_pos_iff_of_pos_left (prod_pos fun k _ ↦ hu k)]
  let C i j := d i * M i j * u i * u j
  have h₁ : ∑ i, ∑ j, C i j * y j ^ 2 = ∑ i, ∑ j, C i j * y i ^ 2 := by
    rw [sum_comm]
    exact sum_congr rfl fun i _ ↦ sum_congr rfl fun j _ ↦ by grind [hsymm.apply i j, diagonal_mul]
  have h₂ : 2 * (u * y) ⬝ᵥ (diagonal d * M) *ᵥ (u * y) = ∑ i, ∑ j, C i j * y i ^ 2 +
      ∑ i, ∑ j, C i j * y j ^ 2 - ∑ i, ∑ j, C i j * (y i - y j) ^ 2 := by
    simp only [C, mulVec, dotProduct, diagonal_mul, mul_sum, Pi.mul_apply, ← sum_add_distrib,
      ← sum_sub_distrib]
    exact sum_congr rfl fun _ _ ↦ sum_congr rfl fun _ _ ↦ by ring
  have h₃ : ∑ i, ∑ j, C i j * (y i - y j) ^ 2 ≤ 0 := by
    refine sum_nonpos fun i _ ↦ sum_nonpos fun j _ ↦ ?_
    rcases eq_or_ne i j with rfl | hij
    · simp
    · linarith [mul_nonpos_of_nonpos_of_nonneg (hM.offDiag_nonpos i j hij) <|
        mul_nonneg (mul_pos (hd i) (mul_pos (hu i) (hu j))).le (sq_nonneg (y i - y j))]
  have h₄ : 0 < ∑ i, ∑ j, C i j * y i ^ 2 := by
    have hr j : ∑ k, C j k * y j ^ 2 = d j * u j * (M *ᵥ u) j * y j ^ 2 := by
      simp only [C, mulVec, dotProduct, mul_sum, sum_mul]
      exact sum_congr rfl fun _ _ ↦ by ring
    have hr' j : 0 < d j * u j * (M *ᵥ u) j := mul_pos (mul_pos (hd j) (hu j)) (hMu j)
    obtain ⟨i, hi⟩ := Function.ne_iff.mp hx
    have : y i ≠ 0 := mul_ne_zero (prod_pos fun k _ ↦ hu k).ne' hi
    simpa only [hr] using sum_pos' (fun j _ ↦ mul_nonneg (hr' j).le (sq_nonneg _))
      ⟨i, mem_univ i, mul_pos (hr' i) <| by positivity⟩
  linarith

lemma det_pos :
    0 < M.det := by
  obtain ⟨d, hd, hd'⟩ := hM.exists_posDef
  replace hd : 0 < (diagonal d).det := by simpa using Finset.prod_pos fun i a ↦ hd i
  replace hd' : 0 < (diagonal d).det * M.det := by simpa only [← det_mul] using hd'.det_pos
  nlinarith

protected lemma isUnit_map (k : Type*) [Field k] [CharZero k] :
    IsUnit <| M.map (Int.cast : ℤ → k) := by
  suffices IsUnit <| (Int.castRingHom k).mapMatrix M by simpa
  rw [Matrix.isUnit_iff_isUnit_det, ← RingHom.map_det]
  simpa using hM.det_pos.ne'

protected lemma transpose :
    Mᵀ.IsFiniteCartan := by
  obtain ⟨d, hd_pos, hdM⟩ := hM.exists_posDef
  set d' : ι → ℤ := fun i ↦ ∏ j ∈ Finset.univ.erase i, d j with hd'
  have hd'_pos (i : ι) : 0 < d' i := Finset.prod_pos fun j _ ↦ hd_pos j
  suffices ∀ x ≠ 0, 0 < x ⬝ᵥ ((diagonal d' * Mᵀ) *ᵥ x) from
    ⟨hM.toIsGeneralizedCartan.transpose, d', hd'_pos, this⟩
  set C : ℤ := ∏ j, d j with hC
  have hCd (i : ι) : d i * d' i = C := Finset.mul_prod_erase _ _ (Finset.mem_univ i)
  have hsymm (i j : ι) : d' i * M j i = d' j * M i j := by
    apply mul_left_cancel₀ (a := d i * d j) (by simp [(hd_pos _).ne'])
    have aux : d i * M i j = d j * M j i := by simpa using hdM.isHermitian.apply j i
    linear_combination (d j * M j i) * hCd i - (d i * M i j) * hCd j - C * aux
  intro v hv
  have key : (d' * v) ⬝ᵥ (diagonal d * M) *ᵥ (d' * v) = C * (v ⬝ᵥ (diagonal d' * Mᵀ) *ᵥ v) := by
    simp only [dotProduct, mulVec, diagonal_mul, transpose_apply, Finset.mul_sum, Pi.mul_apply]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    linear_combination (M i j * d' j * v i * v j) * hCd i - (C * v i * v j) * hsymm i j
  have hpos := hdM.dotProduct_mulVec_pos (x := d' * v) <|
    fun h ↦ hv (funext fun i ↦ by simpa [(hd'_pos i).ne'] using congr_fun h i)
  rw [star_trivial, key] at hpos
  have hCpos : 0 < C := Finset.prod_pos fun j _ ↦ hd_pos j
  rwa [← mul_pos_iff_of_pos_left hCpos]

omit hM in
@[simp] protected lemma transpose_iff :
    Mᵀ.IsFiniteCartan ↔ M.IsFiniteCartan :=
  ⟨fun h ↦ by simpa using h.transpose, IsFiniteCartan.transpose⟩

/-- Two distinct indices are joined by at most three bonds: the `2 × 2` principal minor
`4 - Mᵢⱼ Mⱼᵢ` is positive. -/
lemma mul_lt_four {i j : ι} (hij : i ≠ j) : M i j * M j i < 4 := by
  have h := (hM.submatrix (injective_pair_iff_ne.mpr hij)).det_pos
  rw [det_fin_two] at h
  simp [hM.diag] at h
  linarith

lemma pair_apply_apply_mem_set {i j : ι} (hij : i ≠ j) :
    (M i j, M j i) ∈ ({(0, 0), (-1, -1), (-1, -2), (-2, -1), (-1, -3), (-3, -1)} : Set _) := by
  have h₁ := hM.offDiag_nonpos i j hij
  have h₂ := hM.offDiag_nonpos j i hij.symm
  have h₃ := hM.mul_lt_four hij
  obtain h | h := eq_or_ne (M i j) 0
  · simp [h, (hM.zero_comm i j).mp h]
  have h' : M j i ≠ 0 := by simpa [hM.zero_comm] using h
  have : -3 ≤ M i j := by nlinarith [show M j i ≤ -1 by lia]
  have : -3 ≤ M j i := by nlinarith [show M i j ≤ -1 by lia]
  interval_cases M i j <;> interval_cases M j i <;> first | decide | lia

end Matrix.IsFiniteCartan

namespace CartanMatrix

theorem isFiniteCartan_a (n : ℕ) : (A n).IsFiniteCartan where
  diag := by simp [← diag_apply, A_diag]
  offDiag_nonpos := A_apply_le_zero_of_ne n
  zero_comm i j := by dsimp [A]; grind
  exists_posDef := by
    use 1
    simp only [Pi.one_apply, zero_lt_one, implies_true, diagonal_one', one_mul, true_and]
    let M : Matrix (Fin (n + 1)) (Fin n) ℤ := fun i j ↦
        (if i = j.castSucc then 1 else 0) + if i = j.succ then -1 else 0
    have hsum (a b : Fin (n + 1)) (hab : a ≠ b) (f : Fin (n + 1) → ℤ) :
        (∑ x, if x = a then f x else if x = b then -f x else 0) = f a - f b := calc
      _ = ∑ x, ((if x = a then f x else 0) + (if x = b then -f x else 0)) := by grind
      _ = _ := by simp [Finset.sum_add_distrib, Int.add_neg_eq_sub]
    have h : A n = Mᴴ * M := by
      ext i j
      rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply]
      dsimp [A]
      grind [transpose_apply, hsum j.castSucc j.succ (by grind) (fun x ↦ if x = i.castSucc then 1
        else if x = i.succ then -1 else 0)]
    rw [h]
    apply PosDef.conjTranspose_mul_self
    intro x y hxy
    funext ⟨k, hk⟩
    induction k with
    | zero =>
      have hp (z : Fin n → ℤ) : (∑ j, (if 0 = j.castSucc then 1 else 0) * z j) = z ⟨0, hk⟩ := calc
        _ = ∑ j, (if j = ⟨0, hk⟩ then 1 else 0) * z j := by grind
        _ = z ⟨0, hk⟩ := by simp
      have hn (z : Fin n → ℤ) : (∑ j, (if 0 = j.succ then -1 else 0) * z j) = 0 := by
        grind [Finset.sum_eq_zero]
      have h (z : Fin n → ℤ) : (M.mulVec z) 0 = z ⟨0, hk⟩ := by
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp z, hn z, add_zero]
      have heq := congrFun hxy 0
      rwa [h x, h y] at heq
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hp (z : Fin n → ℤ) : (∑ j, (if Fin.succ ⟨k, hk'⟩ = j.castSucc then 1 else 0) * z j)
          = z ⟨k + 1, hk⟩ := calc
        _ = ∑ j : Fin n, (if j = ⟨k + 1, hk⟩ then 1 else 0) * z j := by grind
        _ = _ := by simp
      have hn (z : Fin n → ℤ) : (∑ j, (if Fin.succ ⟨k, hk'⟩ = j.succ then -1 else 0) * z j)
          = -z ⟨k, hk'⟩ := calc
        _ = ∑ j, (if j = ⟨k, hk'⟩ then -1 else 0) * z j := by grind
        _ = _ := by simp
      have h (z : Fin n → ℤ) : (M.mulVec z) (Fin.succ ⟨k, hk'⟩) = z ⟨k + 1, hk⟩ - z ⟨k, hk'⟩ := by
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp z, hn z,
          Int.add_neg_eq_sub]
      grind [congrFun hxy (Fin.succ ⟨k, hk'⟩)]

theorem isFiniteCartan_b (n : ℕ) : (B n).IsFiniteCartan where
  diag := B_diag n
  offDiag_nonpos := B_off_diag_nonpos n
  zero_comm i j := by
    dsimp [B]
    split_ifs <;> grind
  exists_posDef := by
    let d : Fin n → ℤ := fun i ↦ if i.val + 1 = n then 2 else 1
    use d
    refine ⟨fun i ↦ by grind, ?_⟩
    let M : Matrix (Fin (n + 1)) (Fin n) ℤ := fun i j ↦ (if i = j.castSucc then d j else 0) +
      (if i = j.succ then if j.val + 1 = n then 0 else -1 else 0)
    have h (a b : Fin (n + 1)) (hab : a ≠ b) (c₁ c₂ : ℤ) (f : Fin (n + 1) → ℤ) : (∑ x, if x = a
        then c₁ * f x else if x = b then c₂ * f x else 0) = c₁ * f a + c₂ * f b := calc
      _ = ∑ x, ((if x = a then c₁ * f x else 0) + if x = b then c₂ * f x else 0) := by grind
      _ = _ := by simp [Finset.sum_add_distrib]
    have h : diagonal d * B n = Mᴴ * M := by
      ext i j
      have : (∑ x, M x i * M x j)
          = d j * M (j.castSucc) i + (if j.val + 1 = n then 0 else -1) * M (j.succ) i := calc
        _ = _ := by grind
        _ = _ := h j.castSucc j.succ (by grind) (d j) (if j + 1 = n then 0 else -1) (fun x ↦ M x i)
      calc
        _ = d i * B n i j := by simp [diagonal, Matrix.mul_apply]
        _ = ∑ x : Fin (n + 1), M x i * M x j := by dsimp [B, d, M]; grind
        _ = _ := by simp_rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply,
          transpose_apply]
    rw [h]
    apply PosDef.conjTranspose_mul_self
    intro _ _ hxy
    funext ⟨k, hk⟩
    induction k with
    | zero =>
      have hp (z : Fin n → ℤ) : ∑ j, (if 0 = j.castSucc then d j else 0) * z j = d ⟨0, hk⟩
          * z ⟨0, hk⟩ := calc
        _ = ∑ j : Fin n, (if j = (⟨0, hk⟩ : Fin n) then d j else 0) * z j := by grind
        _ = _ := by simp
      have hn (z : Fin n → ℤ) : (∑ j, (if 0 = j.succ then (if j.val + 1 = n then 0 else -1) else 0)
          * z j) = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [show 0 ≠ j.succ by grind]
      have (z : Fin n → ℤ) : (M.mulVec z) 0 = d ⟨0, hk⟩ * z ⟨0, hk⟩ := by
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp z, hn z, add_zero]
      grind [congrFun hxy 0]
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hp (z : Fin n → ℤ) : ∑ j, (if Fin.succ ⟨k, hk'⟩ = j.castSucc then d j else 0) * z j
          = d ⟨k + 1, hk⟩ * z ⟨k + 1, hk⟩ := calc
        _ = ∑ j, (if j = ⟨k + 1, hk⟩ then d j else 0) * z j := by grind
        _ = _ := by simp
      have hn (z : Fin n → ℤ) : ∑ j, (if Fin.succ ⟨k, hk'⟩ = j.succ then (if j.val + 1
          = n then 0 else -1) else 0) * z j = -z ⟨k, hk'⟩ := calc
        _ = ∑ j, (if j = ⟨k, hk'⟩ then -1 else 0) * z j := by grind
        _ = _ := by simp
      have h (z : Fin n → ℤ) : (M.mulVec z) (Fin.succ ⟨k, hk'⟩) = d ⟨k + 1, hk⟩ * z ⟨k + 1, hk⟩
          - z ⟨k, hk'⟩ := by
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp z, hn z,
          Int.add_neg_eq_sub]
      grind [congrFun hxy (Fin.succ ⟨k, hk'⟩)]

theorem isFiniteCartan_c (n : ℕ) : (C n).IsFiniteCartan where
  diag := C_diag n
  offDiag_nonpos := C_off_diag_nonpos n
  zero_comm i j := by
    dsimp [C]
    split_ifs <;> grind
  exists_posDef := by
    let d : Fin n → ℤ := fun i ↦ if i.val + 1 = n then 2 else 4
    use d
    refine ⟨fun i ↦ by grind, ?_⟩
    let M : Matrix (Fin (n + 1)) (Fin n) ℤ := fun i j ↦ (if i = j.castSucc then 2 else 0)
      + (if i = j.succ then if j.val + 1 = n then 0 else -2 else 0)
    have h (a b : Fin (n + 1)) (hab : a ≠ b) (c₁ c₂ : ℤ) (f : Fin (n + 1) → ℤ) : (∑ x, if x = a
        then c₁ * f x else if x = b then c₂ * f x else 0) = c₁ * f a + c₂ * f b := calc
      _ = ∑ x, ((if x = a then c₁ * f x else 0) + if x = b then c₂ * f x else 0) := by grind
      _ = _ := by simp [Finset.sum_add_distrib]
    have h : diagonal d * C n = Mᴴ * M := by
      ext i j
      have : (∑ x, M x i * M x j)
          = 2 * M (j.castSucc) i + (if j.val + 1 = n then 0 else -2) * M (j.succ) i := calc
        _ = _ := by grind
        _ = _ := h j.castSucc j.succ (by grind) 2 (if j.val + 1 = n then 0 else -2) (fun x ↦ M x i)
      calc
        _ = d i * C n i j := by simp [Matrix.mul_apply, diagonal]
        _ = ∑ x, M x i * M x j := by dsimp [C, d, M]; grind
        _ = _ := by
          simp_rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, transpose_apply]
    rw [h]
    apply PosDef.conjTranspose_mul_self
    intro _ _ hxy
    funext ⟨k, hk⟩
    induction k with
    | zero =>
      have hp (z : Fin n → ℤ) : ∑ j, (if 0 = j.castSucc then 2 else 0) * z j = 2 * z ⟨0, hk⟩ := calc
        _ = ∑ j : Fin n, (if j = ⟨0, hk⟩ then 2 else 0) * z j := by grind
        _ = _ := by simp
      have hn (z : Fin n → ℤ) : ∑ j, (if 0 = j.succ then (if j.val + 1 = n then 0 else -2) else 0)
          * z j = 0 := by
        apply Finset.sum_eq_zero
        intro j _
        simp [show 0 ≠ j.succ by grind]
      have (z : Fin n → ℤ) : (M.mulVec z) 0 = 2 * z ⟨0, hk⟩ := by
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp z, hn z, add_zero]
      grind [congrFun hxy 0]
    | succ k =>
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have hp (z : Fin n → ℤ) : (∑ j, (if Fin.succ ⟨k, hk'⟩ = j.castSucc then 2 else 0) * z j) =
          2 * z ⟨k + 1, hk⟩ := calc
        _ = ∑ j, (if j = (⟨k + 1, hk⟩ : Fin n) then 2 else 0) * z j := by grind
        _ = _ := by simp
      have hn (z : Fin n → ℤ) : ∑ j, (if Fin.succ ⟨k, hk'⟩ = j.succ then (if j.val + 1 = n then 0
          else -2) else 0) * z j = -2 * z ⟨k, hk'⟩ := calc
        _ = ∑ j, (if j = (⟨k, hk'⟩ : Fin n) then -2 else 0) * z j := by grind
        _ = _ := by simp
      have (z : Fin n → ℤ) : (M.mulVec z) (Fin.succ ⟨k, hk'⟩) = 2 * z ⟨k + 1, hk⟩
          - 2 * z ⟨k, hk'⟩ := by
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp z, hn z]
        ring
      grind [congrFun hxy (Fin.succ ⟨k, hk'⟩)]

theorem isFiniteCartan_d (n : ℕ) : (D n).IsFiniteCartan where
  diag := D_diag n
  offDiag_nonpos := D_off_diag_nonpos n
  zero_comm i j := by
    dsimp [D]
    split_ifs <;> grind
  exists_posDef := by
    use 1
    by_cases hn : n ≤ 2
    · interval_cases n <;> simp only [Pi.one_apply, zero_lt_one, implies_true, diagonal_one',
        one_mul, true_and] <;> exact PosDef.ofNat 2
    let M : Matrix (Fin (n + 1)) (Fin n) ℤ := fun i j ↦ (if i = j.castSucc then 1 else 0)
      + (if i = j.succ then if j.val + 1 = n then 0 else -1 else 0)
      + (if j.val + 1 = n ∧ i.val + 2 = n then 1 else 0)
    have h (a b : Fin (n + 1)) (hab : a ≠ b) (c₁ c₂ : ℤ) (f : Fin (n + 1) → ℤ) : (∑ x, if x = a
        then c₁ * f x else if x = b then c₂ * f x else 0) = c₁ * f a + c₂ * f b := calc
      _ = ∑ x, ((if x = a then c₁ * f x else 0) + if x = b then c₂ * f x else 0) := by grind
      _ = _ := by simp [Finset.sum_add_distrib]
    have h (j : Fin n) (f : Fin (n + 1) → ℤ) : (∑ x, M x j * f x) = if j.val + 1 = n then
        f ⟨n - 2, by omega⟩ + f ⟨n - 1, by omega⟩ else f j.castSucc - f j.succ := by
      by_cases hj : j.val + 1 = n
      · let a : Fin (n + 1) := ⟨n - 2, by simp⟩
        let b : Fin (n + 1) := ⟨n - 1, by simp⟩
        calc
          _ = ∑ x, (if x = a then 1 * f x else if x = b then 1 * f x else 0) := by grind
          _ = f a + f b := by simpa using h a b (by grind) 1 1 f
          _ = _ := by simp [hj, a, b]
      · calc
        _ = ∑ x, (if x = j.castSucc then f x else if x = j.succ then -1 * f x else 0) := by grind
        _ = _ := by grind [h j.castSucc j.succ (by grind) 1 (-1) f]
    have h : D n = Mᴴ * M := by
      ext i j
      have h : (∑ x, M x i * M x j) =if j.val + 1 = n then M ⟨n - 2, by simp⟩ i
          + M ⟨n - 1, by simp⟩ i else M j.castSucc i - M j.succ i := calc
        _ = _ := by grind
        _ = _ := h j (fun x ↦ M x i)
      simp_rw [conjTranspose_eq_transpose_of_trivial, Matrix.mul_apply, transpose_apply, h]
      dsimp [D, M]
      simp only [Fin.ext_iff, hn, ↓reduceIte, Int.reduceNeg, Fin.val_castSucc, Fin.val_succ,
        Nat.pred_eq_succ_iff, Nat.add_right_cancel_iff]
      omega
    simp only [Pi.one_apply, zero_lt_one, implies_true, diagonal_one',
      conjTranspose_eq_transpose_of_trivial, one_mul, true_and, h]
    apply PosDef.conjTranspose_mul_self
    intro x y hxy
    funext ⟨k, hk⟩
    induction k with
    | zero =>
      have h (hk : 0 < n) (z : Fin n → ℤ) : (M.mulVec z) 0 = z ⟨0, hk⟩ := by
        have hp : (∑ j, (if 0 = j.castSucc then 1 else 0) * z j) = z ⟨0, hk⟩ := calc
          _ = ∑ j, (if j = ⟨0, hk⟩ then 1 else 0) * z j := by grind
          _ = _ := by simp
        have hn : (∑ j, (if 0 = j.succ then (if j.val + 1 = n then 0 else -1)
            else 0) * z j) = 0 := by
          apply Finset.sum_eq_zero
          intro j _
          simp [show 0 ≠ j.succ by grind]
        have hz : (∑ j, (if j.val + 1 = n ∧ (0 : Fin (n + 1)).val + 2 = n
            then 1 else 0) * z j) = 0 := by
          exact Finset.sum_eq_zero (by grind)
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp, hn, hz, add_zero]
      have heq := congrFun hxy (0 : Fin (n + 1))
      change (M.mulVec x) 0 = (M.mulVec y) 0 at heq
      rwa [h hk x, h hk y] at heq
    | succ k =>
      have hm : n - 1 < n := Nat.sub_one_lt_of_lt hk
      have hk' : k < n := Nat.lt_of_succ_lt hk
      have h (l : ℕ) (hl' : l < n) (hl : l + 1 < n) (z : Fin n → ℤ) : (M.mulVec z) (Fin.succ
          ⟨l, hl'⟩) = z ⟨l + 1, hl⟩ - z ⟨l, hl'⟩ + (if l + 3 = n then z ⟨n - 1, hm⟩ else 0) := by
        have hp : (∑ j, (if Fin.succ ⟨l, hl'⟩ = j.castSucc then 1 else 0) * z j)
            = z ⟨l + 1, hl⟩ := calc
          _ = ∑ j, (if j = ⟨l + 1, hl⟩ then 1 else 0) * z j := by grind
          _ = _ := by simp
        have hn : (∑ j, (if Fin.succ ⟨l, hl'⟩ = j.succ then (if j.val + 1
            = n then 0 else -1) else 0) * z j) = -z ⟨l, hl'⟩ := calc
          _ = ∑ j, (if j = ⟨l, hl'⟩ then -1 else 0) * z j := by grind
          _ = _ := by simp
        have hz : (∑ j, (if j.val + 1 = n ∧ (Fin.succ ⟨l, hl'⟩).val + 2 = n then 1 else 0) * z j)
            = (if l + 3 = n then z ⟨n - 1, hm⟩ else 0) := by
          by_cases hc : l + 3 = n
          · calc
              _ = ∑ j, (if j = ⟨n - 1, hm⟩ then 1 else 0) * z j := by grind
              _ = _ := by
                simp only [ite_mul, one_mul, zero_mul, Finset.sum_ite_eq', Finset.mem_univ,
                  ↓reduceIte, left_eq_ite_iff]
                intro _
                contradiction
          · simp [hc]
        simp_rw [mulVec_apply_eq_sum, M, add_mul, Finset.sum_add_distrib, hp, hn, hz,
          Int.add_neg_eq_sub]
      have h := congrFun hxy (Fin.succ ⟨k, hk'⟩)
      change (M.mulVec x) (Fin.succ ⟨k, hk'⟩) = (M.mulVec y) (Fin.succ ⟨k, hk'⟩) at h
      have h := congrFun hxy (Fin.succ ⟨k + 1, hk⟩)
      change (M.mulVec x) (Fin.succ ⟨k + 1, hk⟩) = (M.mulVec y) (Fin.succ ⟨k + 1, hk⟩) at h
      grind

theorem isFiniteCartan_e₆ : (E 6).IsFiniteCartan where
  diag := E_diag 6
  offDiag_nonpos := E_off_diag_nonpos 6
  zero_comm i j := by fin_cases i <;> fin_cases j <;> rfl
  exists_posDef := by
    use 1
    simp only [Pi.one_apply, zero_lt_one, implies_true, diagonal_one', E_six_eq, Int.reduceNeg,
      one_mul, true_and]
    apply PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    intro x hx
    simp only [star_trivial, Int.reduceNeg, cons_mulVec, cons_dotProduct, zero_mul,
      show vecHead x = x 0 by rfl, Fin.isValue, show vecHead (vecTail x) = x 1 by rfl,
      show vecHead (vecTail (vecTail x)) = x 2 by rfl, neg_mul, one_mul,
      show vecHead (vecTail (vecTail (vecTail x))) = x 3 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail x)))) = x 4 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail (vecTail x))))) = x 5 by rfl,
      dotProduct_of_isEmpty, add_zero, zero_add, empty_mulVec, dotProduct_cons]
    apply pos_of_mul_pos_right (a := 6) ?_ (by positivity)
    have : 6 * (x 0 * (2 * x 0 + -x 2) + (x 1 * (2 * x 1 + -x 3) + (x 2 * (-x 0 + (2 * x 2 + -x 3))
        + (x 3 * (-x 1 + (-x 2 + (2 * x 3 + -x 4))) + (x 4 * (-x 3 + (2 * x 4 + -x 5))
        + x 5 * (-x 4 + 2 * x 5)))))) = 3 * (2 * x 0 - x 2) ^ 2 + (3 * x 2 - 2 * x 3) ^ 2 +
        3 * (2 * x 1 - x 3) ^ 2 + (3 * x 4 - 2 * x 3) ^ 2 + 3 * (2 * x 5 - x 4) ^ 2 + x 3 ^ 2 := by
      ring
    rw [this]
    apply lt_of_le_of_ne
    · positivity
    · symm
      contrapose hx
      repeat rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hx
      obtain ⟨⟨_, _⟩, _⟩ := hx
      ext i
      rw [Pi.zero_apply]
      fin_cases i <;> simp_all

theorem isFiniteCartan_e₇ : (E 7).IsFiniteCartan where
  diag := E_diag 7
  offDiag_nonpos := E_off_diag_nonpos 7
  zero_comm i j := by fin_cases i <;> fin_cases j <;> rfl
  exists_posDef := by
    use 1
    simp only [Pi.one_apply, zero_lt_one, implies_true, diagonal_one', E_seven_eq, Int.reduceNeg,
      one_mul, true_and]
    apply PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    intro x hx
    simp only [star_trivial, Int.reduceNeg, cons_mulVec, cons_dotProduct, zero_mul,
      show vecHead x = x 0 by rfl, Fin.isValue, show vecHead (vecTail x) = x 1 by rfl,
      show vecHead (vecTail (vecTail x)) = x 2 by rfl, neg_mul, one_mul,
      show vecHead (vecTail (vecTail (vecTail x))) = x 3 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail x)))) = x 4 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail (vecTail x))))) = x 5 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail (vecTail (vecTail x)))))) = x 6 by rfl,
      dotProduct_of_isEmpty, add_zero, zero_add, empty_mulVec, dotProduct_cons]
    apply pos_of_mul_pos_right (a := 12) ?_ (by positivity)
    have : 12 * (x 0 * (2 * x 0 + -x 2) + (x 1 * (2 * x 1 + -x 3) + (x 2 * (-x 0 + (2 * x 2 + -x 3))
        + (x 3 * (-x 1 + (-x 2 + (2 * x 3 + -x 4))) + (x 4 * (-x 3 + (2 * x 4 + -x 5)) + (x 5 *
        (-x 4 + (2 * x 5 + -x 6)) + x 6 * (-x 5 + 2 * x 6))))))) = 6 * (2 * x 0 - x 2) ^ 2
        + 2 * (3 * x 2 - 2 * x 3) ^ 2 + 6 * (2 * x 1 - x 3) ^ 2 + (4 * x 4 - 3 * x 3) ^ 2
        + 2 * (3 * x 5 - 2 * x 4) ^ 2 + 6 * (2 * x 6 - x 5) ^ 2 + x 3 ^ 2 := by ring
    rw [this]
    apply lt_of_le_of_ne
    · positivity
    · symm
      contrapose hx
      repeat rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hx
      obtain ⟨⟨⟨_, _⟩, _⟩, _⟩ := hx
      ext i
      rw [Pi.zero_apply]
      fin_cases i <;> simp_all

theorem isFiniteCartan_e₈ : (E 8).IsFiniteCartan where
  diag := E_diag 8
  offDiag_nonpos := E_off_diag_nonpos 8
  zero_comm i j := by fin_cases i <;> fin_cases j <;> rfl
  exists_posDef := by
    use 1
    simp only [Pi.one_apply, zero_lt_one, implies_true, diagonal_one', E_eight_eq, Int.reduceNeg,
      one_mul, true_and]
    apply PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    intro x hx
    simp only [star_trivial, Int.reduceNeg, cons_mulVec, cons_dotProduct, zero_mul,
      show vecHead x = x 0 by rfl, Fin.isValue, show vecHead (vecTail x) = x 1 by rfl,
      show vecHead (vecTail (vecTail x)) = x 2 by rfl, neg_mul, one_mul,
      show vecHead (vecTail (vecTail (vecTail x))) = x 3 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail x)))) = x 4 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail (vecTail x))))) = x 5 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail (vecTail (vecTail x)))))) = x 6 by rfl,
      show vecHead (vecTail (vecTail (vecTail (vecTail (vecTail (vecTail (vecTail x))))))) = x 7 by
      rfl, dotProduct_of_isEmpty, add_zero, zero_add, empty_mulVec, dotProduct_cons]
    apply pos_of_mul_pos_right (a := 60) ?_ (by positivity)
    have : 60 * (x 0 * (2 * x 0 + -x 2) + (x 1 * (2 * x 1 + -x 3) + (x 2 * (-x 0 + (2 * x 2 + -x 3))
        + (x 3 * (-x 1 + (-x 2 + (2 * x 3 + -x 4))) + (x 4 * (-x 3 + (2 * x 4 + -x 5)) + (x 5 * (-x
        4 + (2 * x 5 + -x 6)) + (x 6 * (-x 5 + (2 * x 6 + -x 7)) + x 7 * (-x 6 + 2 * x 7)))))))) =
        30 * (2 * x 0 - x 2) ^ 2 + 10 * (3 * x 2 - 2 * x 3) ^ 2 + 30 * (2 * x 1 - x 3) ^ 2
        + 3 * (5 * x 4 - 4 * x 3) ^ 2 + 5 * (4 * x 5 - 3 * x 4) ^ 2 + 10 * (3 * x 6 - 2 * x 5) ^ 2
        + 30 * (2 * x 7 - x 6) ^ 2 + 2 * x 3 ^ 2 := by
      ring
    rw [this]
    apply lt_of_le_of_ne
    · positivity
    · symm
      contrapose hx
      repeat rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hx
      obtain ⟨⟨⟨⟨_, _⟩, _⟩, _⟩, _⟩ := hx
      ext i
      rw [Pi.zero_apply]
      fin_cases i <;> simp_all

theorem isFiniteCartan_f₄ : F₄.IsFiniteCartan where
  diag := F₄_diag
  offDiag_nonpos := F₄_off_diag_nonpos
  zero_comm i j := by fin_cases i <;> fin_cases j <;> simp [F₄]
  exists_posDef := by
    use ![1, 1, 2, 2]
    have h : diagonal ![1, 1, 2, 2] * F₄
        = !![2, -1, 0, 0; -1, 2, -2, 0; 0, -2, 4, -2; 0, 0, -2, 4] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    rw [h]
    refine ⟨fun i ↦ by fin_cases i <;> simp, PosDef.of_dotProduct_mulVec_pos ?_ ?_⟩
    · ext i j
      fin_cases i <;> fin_cases j <;> rfl
    · intro x hx
      have h : star x ⬝ᵥ !![2, -1, 0, 0; -1, 2, -2, 0; 0, -2, 4, -2; 0, 0, -2, 4] *ᵥ x
          = 2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 3 ^ 2
          - 2 * x 0 * x 1 - 4 * x 1 * x 2 - 4 * x 2 * x 3 := by
        simp [show vecHead x = x 0 by rfl, show vecHead (vecTail x) = x 1 by rfl,
          show vecHead (vecTail (vecTail x)) = x 2 by rfl,
          show vecHead (vecTail (vecTail (vecTail x))) = x 3 by rfl]
        ring
      rw [h]
      apply pos_of_mul_pos_right (a := 6) ?_ (by positivity)
      have h : 6 * (2 * x 0 ^ 2 + 2 * x 1 ^ 2 + 4 * x 2 ^ 2 + 4 * x 3 ^ 2
          - 2 * x 0 * x 1 - 4 * x 1 * x 2 - 4 * x 2 * x 3)
          = 3 * (2 * x 0 - x 1) ^ 2 + (3 * x 1 - 4 * x 2) ^ 2 + 2 * (2 * x 2 - 3 * x 3) ^ 2
          + 6 * x 3 ^ 2 := by ring
      rw [h]
      apply lt_of_le_of_ne
      · positivity
      · symm
        contrapose hx
        repeat rw [add_eq_zero_iff_of_nonneg (by positivity) (by positivity)] at hx
        obtain ⟨⟨_, _⟩, _⟩ := hx
        ext i
        rw [Pi.zero_apply]
        fin_cases i <;> simp_all

theorem isFiniteCartan_g₂ : G₂.IsFiniteCartan where
  diag := G₂_diag
  offDiag_nonpos := G₂_off_diag_nonpos
  zero_comm := by simp [G₂]
  exists_posDef := by
    use ![1, 3]
    have h : diagonal ![1, 3] * G₂ = !![2, -3; -3, 6] := by
      ext i j
      fin_cases i <;> fin_cases j <;> rfl
    simp only [h, Fin.forall_fin_two, cons_val_zero, zero_lt_one, true_and,
      cons_val_one, cons_val_fin_one, Nat.ofNat_pos, Int.reduceNeg]
    apply PosDef.of_dotProduct_mulVec_pos
    · ext i j
      fin_cases i <;> fin_cases j <;> simp
    · intro x hx
      have h : star x ⬝ᵥ !![2, -3; -3, 6].mulVec x =
        2 * x 0 ^ 2 - 6 * x 0 * x 1 + 6 * x 1 ^ 2 := by
        simp [show vecHead x = x 0 by rfl, show vecHead (vecTail x) = x 1 by rfl]
        ring
      rw [h]
      by_cases h : x 1 = 0
      · have h₀ : x 0 ≠ 0 := by
          contrapose hx
          ext i
          fin_cases i <;> simp_all
        simp [h, sq_pos_iff.mpr h₀]
      · nlinarith [sq_pos_iff.mpr h, sq_nonneg (2 * x 0 - 3 * x 1)]

end CartanMatrix

end

/-! ### Attaching a leaf -/

public section

namespace CartanMatrix

open Matrix

/-- Given an `n × n` matrix `M`, this builds a an `(n + 1) × (n + 1)` block matrix with `M` in the
top-left block, `!![2]` in the `1 x 1` bottom-right block, and singleton vectors in the
`1 × (n + 1)` and `(n + 1) × 1` blocks, with prescibed non-zero values.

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

end CartanMatrix

end
