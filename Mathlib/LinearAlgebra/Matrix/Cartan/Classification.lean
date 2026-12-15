/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.AddLeaf
public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType

import Mathlib.LinearAlgebra.Matrix.Cartan.Bonds

/-!
# Classification of finite Cartan matrices

The classification removes one index at a time: an indecomposable finite Cartan matrix is obtained
from a smaller one by attaching a leaf (`CartanMatrix.addLeaf`). This file determines, for each
Cartan matrix of finite type, which leaves can be attached.

## Main results

* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_A`: if `addLeaf (A n) u a b` is a finite Cartan
  matrix, it is one of `Aₙ₊₁, Bₙ₊₁, Cₙ₊₁, Dₙ₊₁, E₆, E₇, E₈, G₂` after relabelling.
* `Matrix.not_isFiniteCartan_addLeaf_F₄`, `Matrix.not_isFiniteCartan_addLeaf_G₂`: no leaf can be
  attached to `F₄` or `G₂`.

## Implementation notes

For a leaf attached at a general index `u` of `Aₙ`, we pass to the submatrix on a few indices
around `u`, which is a fixed small matrix, and conclude with `decide`.

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972]
  §11.4
-/

public section

open Function CartanMatrix

namespace Matrix

variable {n : ℕ}

/-! ### Restricting to consecutive indices -/

/-- The submatrix of `addLeaf (A n) u a b` on the indices `s, …, s + m - 1` and the leaf is
`addLeaf (A m) (u - s) a b`. -/
private lemma isFiniteCartan_addLeaf_A_window {u : Fin n} {a b : ℤ} {m : ℕ} (s : ℕ) (k : Fin m)
    (hs : s + m ≤ n) (hk : s + k.val = u.val) (h : (addLeaf (A n) u a b).IsFiniteCartan) :
    (addLeaf (A m) k a b).IsFiniteCartan := by
  obtain rfl : u = Fin.castLE hs (Fin.natAdd s k) := Fin.ext (by simp [hk])
  convert h.addLeaf_submatrix_of_injective
    ((Fin.castLE_injective hs).comp (Fin.natAdd_injective m s)) using 2
  ext i j
  simp [A, Fin.ext_iff]
  lia

/-! ### Attaching a leaf to an end -/

/-- Attaching a leaf to the end of `Aₙ` by a simple bond gives `Aₙ₊₁`. -/
private lemma addLeaf_A_end_eq_A (u : Fin n) (hu : u.val + 1 = n) :
    addLeaf (A n) u (-1) (-1) = A (n + 1) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [A, Fin.ext_iff] <;> lia

/-- Attaching a leaf to the end of `Aₙ` with `a = -2` and `b = -1` gives `Bₙ₊₁`. -/
private lemma addLeaf_A_end_eq_B (u : Fin n) (hu : u.val + 1 = n) :
    addLeaf (A n) u (-2) (-1) = B (n + 1) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [A, B, Fin.ext_iff] <;> lia

/-- If `n ≥ 2`, attaching a leaf to the end of `Aₙ` by a triple bond does not give a finite Cartan
matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_end_triple {u : Fin n} {a b : ℤ} (hu : u.val + 1 = n)
    (hn : 2 ≤ n) (hab : a * b = 3) : ¬ (addLeaf (A n) u a b).IsFiniteCartan := fun h ↦ by
  have := (isFiniteCartan_addLeaf_A_window (u.val - 1) (1 : Fin 2) (by lia) (by simp; lia)
    h).sum_mul_lt_four_of_notMem (i := 1) (s := {0, 2}) (by decide)
  simp [Finset.sum_insert, addLeaf_apply_apply, A] at this
  lia

/-- Attaching a leaf to the end of `Aₙ` gives `Aₙ₊₁`, `Bₙ₊₁` or `Cₙ₊₁` (the last by transposing), or
`G₂` when `n = 1`. -/
private lemma hasDynkinType_addLeaf_A_end {u : Fin n} {a b : ℤ} (hu : u.val + 1 = n)
    (ha : a ≠ 0) (h : (addLeaf (A n) u a b).IsFiniteCartan) :
    (addLeaf (A n) u a b).HasDynkinType := by
  -- by transposing we may assume `a ≤ b`
  wlog hab : a ≤ b generalizing a b with H
  · rw [← HasDynkinType.transpose_iff, addLeaf_transpose, A_transpose]
    rw [← IsFiniteCartan.transpose_iff, addLeaf_transpose, A_transpose] at h
    exact H (by simpa using (h.zero_comm u.castSucc (Fin.last n)).not.mpr (by simpa using ha))
      h (by lia)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      a = -1 ∧ b = -1 ∨ a = -2 ∧ b = -1 ∨ a = -3 ∧ b = -1 := by
    have := h.pair_apply_apply_mem_set (Fin.castSucc_ne_last u)
    simp [ha] at this
    lia
  -- `Aₙ₊₁`
  · exact ⟨.A _, .refl _, addLeaf_A_end_eq_A u hu⟩
  -- `Bₙ₊₁`
  · exact ⟨.B _, .refl _, addLeaf_A_end_eq_B u hu⟩
  -- `G₂` if `n = 1`, otherwise `u` has four bonds
  · obtain rfl | hn : n = 1 ∨ 2 ≤ n := by lia
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact ⟨.G₂, .refl _, by decide⟩
    · exact (not_isFiniteCartan_addLeaf_A_end_triple hu hn (by norm_num) h).elim

/-! ### Attaching a leaf to an interior index -/

/-- Attaching a leaf to an interior index of `Aₙ` by a multiple bond does not give a finite Cartan
matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_interior_multiple {u : Fin n} {a b : ℤ}
    (hu0 : 0 < u.val) (hu1 : u.val + 1 < n) (hab : 2 ≤ a * b) :
    ¬ (addLeaf (A n) u a b).IsFiniteCartan := fun h ↦ by
  have := (isFiniteCartan_addLeaf_A_window (u.val - 1) (1 : Fin 3) (by lia) (by simp; lia)
    h).sum_mul_lt_four_of_notMem (i := 1) (s := {0, 2, 3}) (by decide)
  simp [Finset.sum_insert, addLeaf_apply_apply, A] at this
  lia

/-- Attaching a leaf to the second last index of `Aₙ` gives `Dₙ₊₁`, with the order of the indices
reversed. -/
private lemma addLeaf_A_penultimate_eq_D (u : Fin n) (hu : u.val + 2 = n) :
    addLeaf (A n) u (-1) (-1) = (D (n + 1)).submatrix Fin.revPerm Fin.revPerm := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [A, D, Fin.ext_iff] <;> split_ifs <;> lia

/-- Attaching a leaf to the index `2` of `A₅` gives `E₆`. -/
private lemma addLeaf_A_five_eq : addLeaf (A 5) 2 (-1) (-1) =
    (E 6).submatrix (Equiv.ofBijective ![5, 4, 3, 2, 0, 1] (by decide))
      (Equiv.ofBijective ![5, 4, 3, 2, 0, 1] (by decide)) := by
  decide

/-- Attaching a leaf to the index `3` of `A₆` gives `E₇`. -/
private lemma addLeaf_A_six_eq : addLeaf (A 6) 3 (-1) (-1) =
    (E 7).submatrix (Equiv.ofBijective ![6, 5, 4, 3, 2, 0, 1] (by decide))
      (Equiv.ofBijective ![6, 5, 4, 3, 2, 0, 1] (by decide)) := by
  decide

/-- Attaching a leaf to the index `4` of `A₇` gives `E₈`. -/
private lemma addLeaf_A_seven_eq : addLeaf (A 7) 4 (-1) (-1) =
    (E 8).submatrix (Equiv.ofBijective ![7, 6, 5, 4, 3, 2, 0, 1] (by decide))
      (Equiv.ofBijective ![7, 6, 5, 4, 3, 2, 0, 1] (by decide)) := by
  decide

/-- If `u + 3 = n` and `2 ≤ u ≤ 4`, then `addLeaf (A n) u (-1) (-1)` is `E₆`, `E₇` or `E₈` after
relabelling. -/
private lemma hasDynkinType_addLeaf_A_E (u : Fin n) (hu : u.val + 3 = n) (h2 : 2 ≤ u.val)
    (h4 : u.val ≤ 4) : (addLeaf (A n) u (-1) (-1)).HasDynkinType := by
  obtain ⟨k, hk⟩ := u
  simp only at hu h2 h4
  subst hu
  interval_cases k
  · exact ⟨.E₆, _, addLeaf_A_five_eq⟩
  · exact ⟨.E₇, _, addLeaf_A_six_eq⟩
  · exact ⟨.E₈, _, addLeaf_A_seven_eq⟩

/-- If `5 ≤ u` and `u + 2 < n`, then `addLeaf (A n) u (-1) (-1)` contains `E₈⁽¹⁾`, so it is not a
finite Cartan matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_affine_E8 {u : Fin n} (hu0 : 5 ≤ u.val)
    (hu1 : u.val + 2 < n) : ¬ (addLeaf (A n) u (-1) (-1)).IsFiniteCartan := fun h ↦
  ((isFiniteCartan_addLeaf_A_window (u.val - 5) (5 : Fin 8) (by lia) (by simp; lia)
    h).mulVec_eq_zero_iff (x := ![1, 2, 3, 4, 5, 6, 4, 2, 3])).not.mpr (by decide) (by decide)

/-- If `3 ≤ u` and `u + 3 < n`, then `addLeaf (A n) u (-1) (-1)` contains `E₇⁽¹⁾`, so it is not a
finite Cartan matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_affine_E7 {u : Fin n} (hu0 : 3 ≤ u.val)
    (hu1 : u.val + 3 < n) : ¬ (addLeaf (A n) u (-1) (-1)).IsFiniteCartan := fun h ↦
  ((isFiniteCartan_addLeaf_A_window (u.val - 3) (3 : Fin 7) (by lia) (by simp; lia)
    h).mulVec_eq_zero_iff (x := ![1, 2, 3, 4, 3, 2, 1, 2])).not.mpr (by decide) (by decide)

/-! ### The induction step -/

/-- If `addLeaf (A n) u a b` is a finite Cartan matrix, it has Dynkin type. -/
theorem IsFiniteCartan.hasDynkinType_addLeaf_A {u : Fin n} {a b : ℤ}
    (h : (addLeaf (A n) u a b).IsFiniteCartan) (ha : a ≠ 0) :
    (addLeaf (A n) u a b).HasDynkinType := by
  -- by symmetry we may assume `n - 1 - u ≤ u`
  wlog hu : n ≤ 2 * u.val + 1 generalizing u with H
  · rw [← A_submatrix_revPerm n, addLeaf_submatrix] at h ⊢
    simp only [IsFiniteCartan.submatrix_equiv_iff, HasDynkinType.submatrix_iff] at h ⊢
    exact H (by simpa using h) (by simp; lia)
  -- `u` is the end of the path
  obtain hend | hint : u.val + 1 = n ∨ u.val + 1 < n := by lia
  · exact hasDynkinType_addLeaf_A_end hend ha h
  -- a multiple bond at an interior index is impossible
  obtain ⟨rfl, rfl⟩ : a = -1 ∧ b = -1 :=
    (h.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul ha).resolve_right fun hm ↦
      not_isFiniteCartan_addLeaf_A_interior_multiple (by lia) hint hm h
  -- `Dₙ₊₁`
  obtain h1 | h2 | h3 : u.val + 2 = n ∨ u.val + 3 = n ∨ u.val + 3 < n := by lia
  · exact ⟨.D _, _, addLeaf_A_penultimate_eq_D u h1⟩
  -- `E₆`, `E₇`, `E₈`, or containing `E₈⁽¹⁾`
  · obtain h4 | h5 : u.val < 5 ∨ 5 ≤ u.val := by lia
    · exact hasDynkinType_addLeaf_A_E u h2 (by lia) (by lia)
    · exact (not_isFiniteCartan_addLeaf_A_affine_E8 h5 (by lia) h).elim
  -- containing `E₇⁽¹⁾`
  · exact (not_isFiniteCartan_addLeaf_A_affine_E7 (by lia) h3 h).elim

/-! ### `F₄` and `G₂` -/

-- TODO Upgrade this to `(addLeaf F₄ k a b).IsFiniteCartan ↔ a = 0 ∧ b = 0`
theorem not_isFiniteCartan_addLeaf_F₄ (k : Fin 4) {a b : ℤ} (ha : a ≠ 0) :
    ¬ (addLeaf F₄ k a b).IsFiniteCartan := by
  fin_cases k
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 3, 2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![1, 2, 1, 0]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![0, 2, 2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 4, 3, 2]

-- TODO Upgrade this to `(addLeaf G₂ k a b).IsFiniteCartan ↔ a = 0 ∧ b = 0`
theorem not_isFiniteCartan_addLeaf_G₂ (k : Fin 2) {a b : ℤ} (ha : a ≠ 0) :
    ¬ (addLeaf G₂ k a b).IsFiniteCartan := by
  fin_cases k
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![3, 2]

end Matrix
