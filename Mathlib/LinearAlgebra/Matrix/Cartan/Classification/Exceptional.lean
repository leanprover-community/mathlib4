/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.Leaf

/-!
# The classification step for types `F₄` and `G₂`

We show that attaching a leaf to `F₄` or `G₂` never gives a finite Cartan matrix. Either an index
or a path of two indices has at least four bonds, or the result contains the affine diagram
`F₄⁽¹⁾`.

## Main results

* `Matrix.not_isFiniteCartan_addLeaf_F₄`: attaching a leaf to `F₄` gives no finite Cartan matrix.
* `Matrix.not_isFiniteCartan_addLeaf_G₂`: attaching a leaf to `G₂` gives no finite Cartan matrix.
-/

public section

open Function CartanMatrix

namespace Matrix

/-- Attaching a leaf to `F₄` does not give a finite Cartan matrix. -/
theorem not_isFiniteCartan_addLeaf_F₄ (u : Fin 4) {a b : ℤ}
    (hab : (a, b) ∈ bondPairs) :
    ¬ (addLeaf F₄ u a b).IsFiniteCartan := by
  intro h
  fin_cases u
  · obtain ⟨rfl, rfl⟩ | hab := eq_neg_one_or_two_le_mul_of_mem hab
    -- `F₄⁽¹⁾` on `4, 0, 1, 2, 3`
    · exact h.mulVec_ne_zero (f := ![4, 0, 1, 2, 3]) (by decide) (x := ![1, 2, 3, 2, 1])
        (by decide) (by decide)
    -- the path `0, 1` has bonds to `4` and `2`
    · have := h.path_bonds_lt_four ![0, 1] (by decide) (by simp [addLeaf, F₄]) [(0, 4), (1, 2)]
        (by decide) (by decide)
      simp [addLeaf, F₄] at this
      lia
  -- `1` has bonds to `0`, `2` and `4`
  · have := h.bonds_lt_four 1 [0, 2, 4] (by decide)
    simp [addLeaf, F₄] at this
    linarith [one_le_mul_of_mem hab]
  -- `2` has bonds to `1`, `3` and `4`
  · have := h.bonds_lt_four 2 [1, 3, 4] (by decide)
    simp [addLeaf, F₄] at this
    linarith [one_le_mul_of_mem hab]
  · obtain ⟨rfl, rfl⟩ | hab := eq_neg_one_or_two_le_mul_of_mem hab
    -- `F₄⁽¹⁾` on `0, 1, 2, 3, 4`
    · exact h.mulVec_ne_zero (f := ![0, 1, 2, 3, 4]) (by decide) (x := ![2, 4, 3, 2, 1])
        (by decide) (by decide)
    -- the path `2, 3` has bonds to `1` and `4`
    · have := h.path_bonds_lt_four ![2, 3] (by decide) (by simp [addLeaf, F₄]) [(0, 1), (1, 4)]
        (by decide) (by decide)
      simp [addLeaf, F₄] at this
      lia

/-- Attaching a leaf to `G₂` does not give a finite Cartan matrix. -/
theorem not_isFiniteCartan_addLeaf_G₂ (u : Fin 2) {a b : ℤ}
    (hab : (a, b) ∈ bondPairs) :
    ¬ (addLeaf G₂ u a b).IsFiniteCartan := by
  intro h
  -- `u` has a triple bond and the bond to the leaf
  have := h.bonds_lt_four u.castSucc [(1 - u).castSucc, Fin.last 2] (by fin_cases u <;> decide)
  fin_cases u <;> simp [addLeaf, G₂] at this <;> linarith [one_le_mul_of_mem hab]

end Matrix
