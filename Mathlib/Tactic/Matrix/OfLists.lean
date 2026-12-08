/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public import Mathlib.LinearAlgebra.Matrix.Array
public import Mathlib.LinearAlgebra.Matrix.VecNotation
public import Mathlib.Tactic.Matrix.ListMatrix

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Matrices from lists of rows

`ofLists` reads a list of rows as a `Matrix`, and the results here transport the list
operations to the matrix ones.

## Main results

* `ofLists_transpose`
* `ofLists_mul`
* `toArray_ofLists`

## Implementation notes

The definitions recurse on the dimensions, so on literals they reduce in the kernel to the
`vecCons` form of the `!![…]` notation, and a literal in that notation is definitionally an
`ofLists` term.
-/

@[expose] public section

-- opened outside the namespace, where `Matrix` resolves to the type's namespace rather than to
-- `Mathlib.Tactic.Matrix`
open Matrix

namespace Mathlib.Tactic.Matrix

variable {α : Type*}

-- TODO: when `!![…]` elaborates to a list or array literal, define the matrix from that literal
-- directly (`Matrix.ofArray` or its list form) and drop `ofList` and `ofLists`.
/-- Construct a vector from the first `n` elements of a list, padded with `0`. -/
def ofList [Zero α] : (n : ℕ) → List α → Fin n → α
  | 0, _ => ![]
  | n + 1, [] => vecCons 0 (ofList n [])
  | n + 1, a :: l => vecCons a (ofList n l)

@[simp]
theorem ofList_apply [Zero α] (n : ℕ) (l : List α) (i : Fin n) : ofList n l i = l.getD i 0 := by
  induction n generalizing l with
  | zero => exact i.elim0
  | succ n ih => cases l <;> refine Fin.cases ?_ ?_ i <;> simp [ofList, ih]

/-- The first `n` elements of the first `m` lists as a function of two indices, padded with
`0`. -/
def ofListsFun [Zero α] : (m n : ℕ) → List (List α) → Fin m → Fin n → α
  | 0, _, _ => ![]
  | m + 1, n, [] => vecCons (ofList n []) (ofListsFun m n [])
  | m + 1, n, row :: rows => vecCons (ofList n row) (ofListsFun m n rows)

/-- Construct a matrix from the first `n` elements of the first `m` lists, padded with `0`. -/
def ofLists [Zero α] (m n : ℕ) (rows : List (List α)) : Matrix (Fin m) (Fin n) α :=
  of (ofListsFun m n rows)

@[simp]
theorem ofLists_apply [Zero α] (m n : ℕ) (rows : List (List α)) (i : Fin m) :
    ofLists m n rows i = ofList n (rows.getD i []) := by
  induction m generalizing rows with
  | zero => exact i.elim0
  | succ m ih => cases rows <;> exact Fin.cases rfl (ih _) i

@[simp]
theorem ListMatrix.dotProduct_eq [Mul α] [AddCommMonoid α] (n : ℕ) (l₁ l₂ : List α) :
    ListMatrix.dotProduct n l₁ l₂ = ofList n l₁ ⬝ᵥ ofList n l₂ := by
  induction n generalizing l₁ l₂ with
  | zero => simp [ListMatrix.dotProduct_zero]
  | succ n ih => cases l₁ <;> cases l₂ <;> simp [ofList, ListMatrix.dotProduct_add_one, ← ih]

@[simp]
theorem ofLists_transpose [Zero α] (m n : ℕ) (rows : List (List α)) :
    ofLists n m (ListMatrix.transpose n rows) = (ofLists m n rows)ᵀ := by
  ext j i
  simpa using ListMatrix.getD_transpose rows i j.isLt

theorem ofLists_mul [Mul α] [AddCommMonoid α] (l m n : ℕ) (A B : List (List α)) :
    ofLists l m A * ofLists m n B = ofLists l n (ListMatrix.mul l m n A B) := by
  ext i j
  rw [mul_apply', ← col_apply' (ofLists m n B) j]
  simp only [← row_transpose, ← ofLists_transpose, row_apply', ofLists_apply, ofList_apply,
    ← ListMatrix.dotProduct_eq, ListMatrix.getD_mul A B i.isLt j.isLt]

private theorem getD_flatten_of_forall_length_eq {n i j : ℕ} {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.length = n) (hj : j < n) (d : α) :
    rows.flatten.getD (n * i + j) d = (rows.getD i []).getD j d := by
  induction rows generalizing i with
  | nil => simp
  | cons row rows ih =>
    obtain ⟨hrow, hrows⟩ := List.forall_mem_cons.mp hrows
    cases i with
    | zero => grind
    | succ i => grind [ih (i := i) hrows]

/-- The row-major array of the entries of the matrix of `m` rows of `n` entries is the array of
their concatenation. -/
theorem toArray_ofLists [Zero α] {m n : ℕ} {rows : List (List α)}
    (hrows : ∀ row ∈ rows, row.length = n) (hl : rows.flatten.toArray.size = m * n) :
    (ofLists m n rows).toArray = rows.flatten.toArray := by
  rw [← Matrix.toArray_ofArray _ hl]
  congrm Matrix.toArray ?_
  ext i j
  rw [Matrix.ofArray_eq_of_getD, ofLists_apply, ofList_apply,
    ← getD_flatten_of_forall_length_eq hrows j.isLt]
  simp

end Mathlib.Tactic.Matrix
