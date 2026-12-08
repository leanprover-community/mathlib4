/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.Leaf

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
    have := h.pair_apply_apply_mem_set (Fin.castSucc_ne_last u)
    rw [addLeaf_castSucc_last, addLeaf_last_castSucc] at this
    grind
  fin_cases u
  · obtain ⟨rfl, rfl⟩ | hab := hab
    -- `F₄⁽¹⁾` on `4, 0, 1, 2, 3`
    · exact h.mulVec_ne_zero (f := ![4, 0, 1, 2, 3]) (by decide) (x := ![1, 2, 3, 2, 1])
        (by decide) (by decide)
    -- the path `0, 1` has bonds to `4` and `2`
    · have := h.path_bonds_lt_four ![0, 1] (by decide) (by simp [addLeaf_apply, F₄])
        [(0, 4), (1, 2)] (by decide) (by decide)
      simp [addLeaf_apply, F₄] at this
      lia
  -- `1` has bonds to `0`, `2` and `4`
  · have := h.bonds_lt_four 1 [0, 2, 4] (by decide)
    simp [addLeaf_apply, F₄] at this
    grind
  -- `2` has bonds to `1`, `3` and `4`
  · have := h.bonds_lt_four 2 [1, 3, 4] (by decide)
    simp [addLeaf_apply, F₄] at this
    grind
  · obtain ⟨rfl, rfl⟩ | hab := hab
    -- `F₄⁽¹⁾` on `0, 1, 2, 3, 4`
    · exact h.mulVec_ne_zero (f := ![0, 1, 2, 3, 4]) (by decide) (x := ![2, 4, 3, 2, 1])
        (by decide) (by decide)
    -- the path `2, 3` has bonds to `1` and `4`
    · have := h.path_bonds_lt_four ![2, 3] (by decide) (by simp [addLeaf_apply, F₄])
        [(0, 1), (1, 4)] (by decide) (by decide)
      simp [addLeaf_apply, F₄] at this
      lia

/-- Attaching a leaf to `G₂` does not give a finite Cartan matrix. -/
theorem not_isFiniteCartan_addLeaf_G₂ (u : Fin 2) {a b : ℤ}
    (ha : a ≠ 0) :
    ¬ (addLeaf G₂ u a b).IsFiniteCartan := by
  intro h
  have hab : a = -1 ∧ b = -1 ∨ 2 ≤ a * b := by
    have := h.pair_apply_apply_mem_set (Fin.castSucc_ne_last u)
    rw [addLeaf_castSucc_last, addLeaf_last_castSucc] at this
    grind
  -- four bonds at `u`
  have := h.bonds_lt_four u.castSucc [(1 - u).castSucc, Fin.last 2] (by fin_cases u <;> decide)
  fin_cases u <;> simp [addLeaf_apply, G₂] at this <;> grind

end Matrix
