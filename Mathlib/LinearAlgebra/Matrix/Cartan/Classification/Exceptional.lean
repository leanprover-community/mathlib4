/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Basic

import Mathlib.LinearAlgebra.Matrix.Cartan.Bonds

/-!
# Attaching a leaf to `F₄` or `G₂`

## Main results

* `Matrix.not_isFiniteCartan_addLeaf_F₄`: `addLeaf F₄ u a b` is not a finite Cartan matrix.
* `Matrix.not_isFiniteCartan_addLeaf_G₂`: `addLeaf G₂ u a b` is not a finite Cartan matrix.
-/

public section

open Function CartanMatrix

namespace Matrix

/-- Attaching a leaf to `F₄` does not give a finite Cartan matrix. -/
theorem not_isFiniteCartan_addLeaf_F₄ (u : Fin 4) {a b : ℤ}
    (ha : a ≠ 0) :
    ¬ (addLeaf F₄ u a b).IsFiniteCartan := by
  intro h
  have hab : a = -1 ∧ b = -1 ∨ 2 ≤ a * b := by
    have := h.eq_neg_one_and_eq_neg_one_or_two_le_mul (i := u.castSucc) (j := Fin.last 4)
      (by rwa [addLeaf_castSucc_last, ite_eq_left rfl])
    rwa [addLeaf_castSucc_last, addLeaf_last_castSucc, ite_eq_left rfl, ite_eq_left rfl] at this
  fin_cases u
  · obtain ⟨rfl, rfl⟩ | hab := hab
    -- `F₄⁽¹⁾`
    · exact (h.mulVec_eq_zero_iff (x := ![2, 3, 2, 1, 1])).not.mpr (by decide) (by decide)
    -- the path `0, 1` has bonds to `4` and `2`
    · have := h.sum_mul_lt_four_of_path ![0, 1] (by decide) (by simp [addLeaf_apply_apply, F₄])
        (s := {4, 2}) (by decide)
      simp [Finset.sum_insert, Fin.sum_univ_two, addLeaf_apply_apply, F₄] at this
      lia
  -- `1` has bonds to `0`, `2` and `4`
  · have := h.sum_mul_lt_four_of_notMem (i := 1) (s := {0, 2, 4}) (by decide)
    simp [Finset.sum_insert, addLeaf_apply_apply, F₄] at this
    grind
  -- `2` has bonds to `1`, `3` and `4`
  · have := h.sum_mul_lt_four_of_notMem (i := 2) (s := {1, 3, 4}) (by decide)
    simp [Finset.sum_insert, addLeaf_apply_apply, F₄] at this
    grind
  · obtain ⟨rfl, rfl⟩ | hab := hab
    -- `F₄⁽¹⁾`
    · exact (h.mulVec_eq_zero_iff (x := ![2, 4, 3, 2, 1])).not.mpr (by decide) (by decide)
    -- the path `2, 3` has bonds to `1` and `4`
    · have := h.sum_mul_lt_four_of_path ![2, 3] (by decide) (by simp [addLeaf_apply_apply, F₄])
        (s := {1, 4}) (by decide)
      simp [Finset.sum_insert, Fin.sum_univ_two, addLeaf_apply_apply, F₄] at this
      lia

/-- Attaching a leaf to `G₂` does not give a finite Cartan matrix. -/
theorem not_isFiniteCartan_addLeaf_G₂ (u : Fin 2) {a b : ℤ}
    (ha : a ≠ 0) :
    ¬ (addLeaf G₂ u a b).IsFiniteCartan := by
  intro h
  have hab : a = -1 ∧ b = -1 ∨ 2 ≤ a * b := by
    have := h.eq_neg_one_and_eq_neg_one_or_two_le_mul (i := u.castSucc) (j := Fin.last 2)
      (by rwa [addLeaf_castSucc_last, ite_eq_left rfl])
    rwa [addLeaf_castSucc_last, addLeaf_last_castSucc, ite_eq_left rfl, ite_eq_left rfl] at this
  -- four bonds at `u`
  have := h.sum_mul_lt_four_of_notMem (i := u.castSucc) (s := {(1 - u).castSucc, Fin.last 2})
    (by fin_cases u <;> decide)
  fin_cases u <;> simp [Finset.sum_insert, addLeaf_apply_apply, G₂] at this <;> grind

end Matrix
