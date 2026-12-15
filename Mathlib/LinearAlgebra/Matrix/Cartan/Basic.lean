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

import Mathlib.Algebra.Order.Star.Int
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.NormDet
import Mathlib.Tactic.Simproc.IsIndecomposable

set_option doc.verso true
set_option doc.verso.suggestions false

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

* ‍\[N. Bourbaki, _Lie Groups and Lie Algebras, Chapters 4--6_\]\[bourbaki1968\] plates I -- IX
* ‍\[J. Humphreys, _Introduction to Lie Algebras and Representation Theory_\]\[humphreys1972\]
  Chapter 11

## Tags

cartan matrix, lie algebra, dynkin diagram
-/

@[expose] public section

open Function Matrix Set

namespace CartanMatrix

/-! # Exceptional Cartan matrices -/

/-- The generalized Cartan matrix of type Eₙ, extending E₆, E₇, E₈ by the same Dynkin-diagram
pattern. -/
def E (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  .of fun i j =>
    if i = j then 2
    else if (i.val = 0 ∧ j.val = 2) ∨ (j.val = 0 ∧ i.val = 2) ∨
      (i.val = 1 ∧ j.val = 3) ∨ (j.val = 1 ∧ i.val = 3) ∨
      (2 ≤ i.val ∧ i.val + 1 = j.val) ∨ (2 ≤ j.val ∧ j.val + 1 = i.val)
    then -1 else 0

/-- `E 6` is the Cartan matrix of type E₆. See \[bourbaki1968\] plate V, page 277. -/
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

/-- `E 7` is the Cartan matrix of type E₇. See \[bourbaki1968\] plate VI, page 281. -/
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

/-- `E 8` is the Cartan matrix of type E₈. See \[bourbaki1968\] plate VII, page 285. -/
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

/-- The Cartan matrix of type F₄. See \[bourbaki1968\] plate VIII, page 288. -/
def F₄ : Matrix (Fin 4) (Fin 4) ℤ :=
  !![ 2, -1,  0,  0;
     -1,  2, -2,  0;
      0, -1,  2, -1;
      0,  0, -1,  2]

/--
The Cartan matrix of type G₂. See \[bourbaki1968\] plate IX, page 290.
We use the transpose of Bourbaki's matrix for consistency with F₄.
-/
def G₂ : Matrix (Fin 2) (Fin 2) ℤ :=
  !![ 2, -3;
     -1,  2]

/-! # Classical Cartan matrices -/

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

/--
The Cartan matrix of type Dₙ (rank n, corresponding to so(2n)).

Note that rows are columns have the opposite ordering to Bourbaki. Thus the first three nodes in the
corresponding Dynkin diagram are the non-linear part of the diagram. See `CartanMatrix.D_three` and
`CartanMatrix.D_four`.
-/
def D (n : ℕ) : Matrix (Fin n) (Fin n) ℤ :=
  Matrix.of fun i j =>
    if i = j then 2
    else if n ≤ 2 then 0
    else if i.val = 2 ∧ j.val < 2 then -1
    else if j.val = 2 ∧ i.val < 2 then -1
    else if i.val + 1 = j.val ∧ i.val ≥ 2 then -1
    else if j.val + 1 = i.val ∧ j.val ≥ 2 then -1
    else 0

/-! # Properties -/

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

/-! # Transpose properties -/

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

/-! # Symmetries -/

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

@[simp] lemma E_submatrix_castLE {m n : ℕ} (h : m ≤ n) :
    (E n).submatrix (Fin.castLE h) (Fin.castLE h) = E m := by
  ext; simp [E]

/-! # Small cases -/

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

/-! # Exceptional matrix diagonal entries -/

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

/-! # Exceptional matrix off-diagonal entries -/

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

/-! # Exceptional matrix transpose properties -/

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

/-! # Exceptional matrix determinants -/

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

lemma eq_neg_one_and_eq_neg_one_or_two_le_mul {i j : ι} (h : M i j ≠ 0) :
    M i j = -1 ∧ M j i = -1 ∨ 2 ≤ M i j * M j i := by
  rw [← hM.mul_eq_one_iff]
  have := mul_ne_zero h <| (hM.zero_comm i j).not.mp h
  have := hM.mul_nonneg_of_ne i j
  lia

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

lemma mulVec_eq_zero_iff {x : ι → ℤ} : M *ᵥ x = 0 ↔ x = 0 :=
  ⟨fun h ↦ hM.eq_zero_iff_forall'.mpr (by simp [h]), by rintro rfl; simp⟩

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

end

/-! # Attaching a leaf -/

public section

namespace CartanMatrix

open Matrix

/--
Given an `n × n` matrix `M`, this builds a an `(n + 1) × (n + 1)` block matrix with `M` in the
top-left block, `!![2]` in the `1 x 1` bottom-right block, and singleton vectors in the
`1 × (n + 1)` and `(n + 1) × 1` blocks, with prescibed non-zero values.

See also `CartanMatrix.reindex_addLeaf'_eq_addLeaf`.
-/
@[expose] def addLeaf' {ι : Type*} [DecidableEq ι] (M : Matrix ι ι ℤ) (k : ι) (a b : ℤ) :
    Matrix (ι ⊕ Fin 1) (ι ⊕ Fin 1) ℤ :=
  fromBlocks M (single k 0 a) (single 0 k b) !![2]

variable {n : ℕ} (M : Matrix (Fin n) (Fin n) ℤ) (k : Fin n) (a b : ℤ)

open Fin in
/--
A variant of `CartanMatrix.addLeaf'` which is specialised to `Fin`-indexed matrices.

See also `CartanMatrix.reindex_addLeaf'_eq_addLeaf`.
-/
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

end CartanMatrix

end
