/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.AddLeaf
public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType

/-!
# Classification of finite Cartan matrices

The file contains a partial proof of the classification of Cartan matrices of finite type.

## Main results

* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_A`: if `addLeaf (A n) u a b` is a finite Cartan
  matrix, it is one of `Aₙ₊₁, Bₙ₊₁, Cₙ₊₁, Dₙ₊₁, E₆, E₇, E₈, G₂` after relabelling.
* `Matrix.not_isFiniteCartan_addLeaf_F₄`, `Matrix.not_isFiniteCartan_addLeaf_G₂`: no leaf can be
  attached to `F₄` or `G₂`.

## TODO

Complete the classification

## References

* [J. Humphreys, *Introduction to Lie Algebras and Representation Theory*][humphreys1972] §11.4
-/

public section

open CartanMatrix

namespace Matrix

variable {l m n : ℕ} {u : Fin n} {a b : ℤ}

private lemma IsFiniteCartan.eq_zero_of_addLeaf_A_mulVec_eq_zero
    (h : (addLeaf (A n) u a b).IsFiniteCartan) (k : Fin m) (hl : l + m ≤ n)
    (hk : l + k.val = u.val) (x : Fin (m + 1) → ℤ)
    (hx : addLeaf (A m) k a b *ᵥ x = 0 := by decide) :
    x = 0 := by
  obtain rfl : u = Fin.castLE hl (Fin.natAdd l k) := Fin.ext (by simp [hk])
  let f := Fin.castLE hl ∘ Fin.natAdd l
  have hf : (A n).submatrix f f = A m := by
    ext i j
    simp [f, A, Fin.ext_iff]
    lia
  have := h.addLeaf_submatrix_of_injective (f := f)
    ((Fin.castLE_injective hl).comp (Fin.natAdd_injective m l))
  rw [hf] at this
  exact this.mulVec_eq_zero_iff.mp hx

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
    exact H (by simpa using (h.zero_comm u.castSucc (Fin.last n)).not.mpr (by simpa using ha)) h
      (by lia)
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      a = -1 ∧ b = -1 ∨ a = -2 ∧ b = -1 ∨ a = -3 ∧ b = -1 := by
    have := h.pair_apply_apply_mem_set (Fin.castSucc_ne_last u)
    simp [ha] at this
    lia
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
        · obtain rfl : u = 2 := Fin.ext (by simp; lia)
          exact ⟨.E₆, (Equiv.swap 4 5).trans Fin.revPerm, by decide⟩
        · obtain rfl : u = 3 := Fin.ext (by simp; lia)
          exact ⟨.E₇, (Equiv.swap 5 6).trans Fin.revPerm, by decide⟩
        · obtain rfl : u = 4 := Fin.ext (by simp; lia)
          exact ⟨.E₈, (Equiv.swap 6 7).trans Fin.revPerm, by decide⟩
      · exact absurd (h.eq_zero_of_addLeaf_A_mulVec_eq_zero (l := u.val - 5) (5 : Fin 8) (by lia)
          (by simp; lia) ![1, 2, 3, 4, 5, 6, 4, 2, 3]) (by decide)
    -- containing `E₇⁽¹⁾`
    · exact absurd (h.eq_zero_of_addLeaf_A_mulVec_eq_zero (l := u.val - 3) (3 : Fin 7) (by lia)
        (by simp; lia) ![1, 2, 3, 4, 3, 2, 1, 2]) (by decide)
  -- a double bond: `Bₙ₊₁`, or containing `B₃⁽¹⁾`
  · obtain hu₁ | hu₁ : u.val + 1 = n ∨ u.val + 1 < n := by lia
    · refine ⟨.B _, .refl _, (?_ : _ = B (n + 1))⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [A, B, Fin.ext_iff] <;> lia
    · exact absurd (h.eq_zero_of_addLeaf_A_mulVec_eq_zero (l := u.val - 1) (1 : Fin 3) (by lia)
        (by simp; lia) ![1, 2, 1, 1]) (by decide)
  -- a triple bond: `G₂`, or containing `G₂⁽¹⁾`
  · obtain rfl | hn : n = 1 ∨ 2 ≤ n := by lia
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact ⟨.G₂, .refl _, by decide⟩
    · exact absurd (h.eq_zero_of_addLeaf_A_mulVec_eq_zero (l := u.val - 1) (1 : Fin 2) (by lia)
        (by simp; lia) ![1, 2, 1]) (by decide)

-- TODO Upgrade this to `(addLeaf F₄ k a b).IsFiniteCartan ↔ a = 0 ∧ b = 0`
theorem not_isFiniteCartan_addLeaf_F₄ (k : Fin 4) (ha : a ≠ 0) :
    ¬ (addLeaf F₄ k a b).IsFiniteCartan := by
  fin_cases k
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 3, 2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![1, 2, 1, 0]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![0, 2, 2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 4, 3, 2]

-- TODO Upgrade this to `(addLeaf G₂ k a b).IsFiniteCartan ↔ a = 0 ∧ b = 0`
theorem not_isFiniteCartan_addLeaf_G₂ (k : Fin 2) (ha : a ≠ 0) :
    ¬ (addLeaf G₂ k a b).IsFiniteCartan := by
  fin_cases k
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![2, 1]
  · exact not_isFiniteCartan_addLeaf_of_mulVec_le ha ![3, 2]

end Matrix
