/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.AddLeaf
public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Classification of finite Cartan matrices

The file contains a partial proof of the classification of Cartan matrices of finite type.

## Main results

* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_A`: if `addLeaf (A n) u a b` is a finite Cartan
  matrix, it is one of `Aₙ₊₁, Bₙ₊₁, Cₙ₊₁, Dₙ₊₁, E₆, E₇, E₈, G₂` after relabelling.
* `Matrix.IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_F₄`,
  `Matrix.IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_G₂`: no leaf can be attached to `F₄` or
  `G₂`.

## TODO

Complete the classification.

## References

* {cite "humphreys1972"}[J. Humphreys, _Introduction to Lie Algebras and Representation Theory_]
  §11.4
-/

public section

open CartanMatrix

namespace Matrix

variable {m n : ℕ} {u : Fin n} {a b : ℤ}

private lemma IsFiniteCartan.eq_zero_of_addLeaf_A_mulVec_eq_zero
    (h : (addLeaf (A n) u a b).IsFiniteCartan) (k : Fin m) (x : Fin (m + 1) → ℤ)
    (hk : k.val ≤ u.val := by grind) (hm : u.val + (m - k.val) ≤ n := by grind)
    (hx : addLeaf (A m) k a b *ᵥ x = 0 := by decide) :
    x = 0 := by
  obtain ⟨l, hl, hlk⟩ : ∃ l, l + m ≤ n ∧ l + k.val = u.val := ⟨u.val - k.val, by lia, by lia⟩
  obtain rfl : u = Fin.castLE hl (Fin.natAdd l k) := Fin.ext <| by simp [hlk]
  refine (h.addLeaf_submatrix_of_injective
    ((Fin.castLE_injective hl).comp (Fin.natAdd_injective m l))).mulVec_eq_zero_iff.mp ?_
  convert hx using 3
  ext i j
  simp [A, Fin.ext_iff]
  lia

theorem IsFiniteCartan.hasDynkinType_addLeaf_A
    (h : (addLeaf (A n) u a b).IsFiniteCartan) (ha : a ≠ 0) :
    (addLeaf (A n) u a b).HasDynkinType := by
  -- by reversing the path we may assume `n - 1 - u ≤ u`
  wlog hu : n ≤ 2 * u.val + 1 generalizing u with H
  · rw [← A_submatrix_revPerm n, addLeaf_submatrix] at h ⊢
    simp only [IsFiniteCartan.submatrix_equiv_iff, HasDynkinType.submatrix_iff] at h ⊢
    exact H (by simpa using h) (by simp; lia)
  -- by transposing we may assume `a ≤ b`
  wlog hab : a ≤ b generalizing a b with H
  · rw [← HasDynkinType.transpose_iff, addLeaf_transpose, A_transpose]
    rw [← IsFiniteCartan.transpose_iff, addLeaf_transpose, A_transpose] at h
    exact H (by simpa using (h.zero_comm u.castSucc (Fin.last n)).not.mpr (by aesop)) h (by lia)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      a = -1 ∧ b = -1 ∨ a = -2 ∧ b = -1 ∨ a = -3 ∧ b = -1 := by
    have := h.pair_apply_apply_mem_set (Fin.castSucc_ne_last u)
    aesop
  -- a simple bond
  · obtain hu₁ | hu₂ | hu₃ | hu₄ :
        u.val + 1 = n ∨ u.val + 2 = n ∨ u.val + 3 = n ∨ u.val + 3 < n := by lia
    -- `Aₙ₊₁`
    · refine ⟨.A _, .refl _, (?_ : _ = A (n + 1))⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [A, Fin.ext_iff] <;> lia
    -- `Dₙ₊₁`
    · refine ⟨.D _, Fin.revPerm, (?_ : _ = (D (n + 1)).submatrix Fin.revPerm Fin.revPerm)⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [A, D, Fin.ext_iff] <;> lia
    -- `E₆`, `E₇`, `E₈`, or containing `E₈⁽¹⁾`
    · obtain hu₅ | hu₅ : u.val < 5 ∨ 5 ≤ u.val := by lia
      · obtain rfl | rfl | rfl : n = 5 ∨ n = 6 ∨ n = 7 := by lia
        · obtain rfl : u = 2 := Fin.ext (by grind)
          exact ⟨.E₆, c[4, 5].trans Fin.revPerm, by decide⟩
        · obtain rfl : u = 3 := Fin.ext (by grind)
          exact ⟨.E₇, c[5, 6].trans Fin.revPerm, by decide⟩
        · obtain rfl : u = 4 := Fin.ext (by grind)
          exact ⟨.E₈, c[6, 7].trans Fin.revPerm, by decide⟩
      · simpa using h.eq_zero_of_addLeaf_A_mulVec_eq_zero (5 : Fin 8) ![1, 2, 3, 4, 5, 6, 4, 2, 3]
    -- containing `E₇⁽¹⁾`
    · simpa using h.eq_zero_of_addLeaf_A_mulVec_eq_zero (3 : Fin 7) ![1, 2, 3, 4, 3, 2, 1, 2]
  -- a double bond: `Bₙ₊₁`, or containing `B₃⁽¹⁾`
  · obtain hu₁ | hu₁ : u.val + 1 = n ∨ u.val + 1 < n := by lia
    · refine ⟨.B _, .refl _, (?_ : _ = B (n + 1))⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [A, B, Fin.ext_iff] <;> lia
    · simpa using h.eq_zero_of_addLeaf_A_mulVec_eq_zero (1 : Fin 3) ![1, 2, 1, 1]
  -- a triple bond: `G₂`, or containing `G₂⁽¹⁾`
  · obtain rfl | hn : n = 1 ∨ 2 ≤ n := by lia
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact ⟨.G₂, .refl _, by decide⟩
    · simpa using h.eq_zero_of_addLeaf_A_mulVec_eq_zero (1 : Fin 2) ![1, 2, 1]

theorem IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_F₄ {k : Fin 4}
    (h : (addLeaf F₄ k a b).IsFiniteCartan) : a = 0 ∧ b = 0 := by
  fin_cases k
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![2, 3, 2, 1]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![1, 2, 1, 0]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![0, 2, 2, 1]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![2, 4, 3, 2]

theorem IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_G₂ {k : Fin 2}
    (h : (addLeaf G₂ k a b).IsFiniteCartan) : a = 0 ∧ b = 0 := by
  fin_cases k
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![2, 1]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![3, 2]

end Matrix
