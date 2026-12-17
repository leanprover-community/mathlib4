/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.AddLeaf
public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType

import Mathlib.LinearAlgebra.Matrix.Cartan.Bonds
import Mathlib.Logic.Equiv.Fin.Rotate

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Classification of finite Cartan matrices

The file contains a partial proof of the classification of Cartan matrices of finite type.

## Main results

* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_A`: if `addLeaf (A n) u a b` is a finite Cartan
  matrix, it is one of `Aₙ₊₁, Bₙ₊₁, Cₙ₊₁, Dₙ₊₁, E₆, E₇, E₈, G₂` after relabelling.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_B`: if `addLeaf (B n) u a b` is a finite Cartan
  matrix, it is one of `Bₙ₊₁, C₃, F₄` after relabelling.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_C`: the same for `Cₙ`, by transposition.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_D`: if `addLeaf (D n) u a b` is a finite Cartan
  matrix, it is one of `Dₙ₊₁, E₆, E₇, E₈` after relabelling.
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

/-- If `addLeaf M u a b` is a finite Cartan matrix and `f` is a path of simple bonds in `M` starting
at `u`, then the leaf, the nodes `s₀` joined to the start of `f`, and the nodes `s₁` joined to its
end carry fewer than four bonds. -/
private lemma IsFiniteCartan.mul_add_sum_add_sum_lt_four {M : Matrix (Fin n) (Fin n) ℤ}
    (h : (addLeaf M u a b).IsFiniteCartan) (f : Fin (m + 1) → Fin n) (hf : f.Injective)
    (hu : f 0 = u) (hp : ∀ i : Fin m, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1)
    {s₀ s₁ : Finset (Fin n)} (hs : ∀ i, f i ∉ s₀ ∪ s₁) (hd : Disjoint s₀ s₁) :
    a * b + ∑ j ∈ s₀, M (f 0) j * M j (f 0) + ∑ j ∈ s₁, M (f (.last m)) j * M j (f (.last m)) <
      4 := by
  let g := Fin.castSuccEmb (n := n)
  have := h.sum_mul_lt_four_of_path (g ∘ f) ((Fin.castSucc_injective n).comp hf)
    (by simpa [g] using hp)
    (s := insert (.last n) (s₀.map g) ∪ s₁.map g) (by simpa [g] using hs)
  rw [Finset.sum_union (by simpa [g] using hd), Finset.sum_insert (by simp [g])] at this
  refine lt_of_le_of_lt ?_ this
  let N := addLeaf M u a b
  have hle (j : Fin (n + 1)) (i : Fin (m + 1)) :
      N (g (f i)) j * N j (g (f i)) ≤ ∑ i, N (g (f i)) j * N j (g (f i)) :=
    Finset.single_le_sum (f := fun i ↦ N (g (f i)) j * N j (g (f i)))
      (fun i _ ↦ h.mul_nonneg_of_ne _ _) (Finset.mem_univ _)
  gcongr
  · simpa [g, N, hu] using hle (.last n) 0
  · simpa [g, N] using Finset.sum_le_sum fun j _ ↦ hle (g j) 0
  · simpa [g, N] using Finset.sum_le_sum fun j _ ↦ hle (g j) (.last m)

/-- A sub-diagram of a finite Cartan matrix has no non-zero null vector. -/
private lemma IsFiniteCartan.eq_zero_of_addLeaf_submatrix_mulVec_eq_zero
    {M : Matrix (Fin n) (Fin n) ℤ} (h : (addLeaf M u a b).IsFiniteCartan)
    (N : Matrix (Fin m) (Fin m) ℤ) (f : Fin m → Fin n) (hf : f.Injective) (k : Fin m)
    (hk : f k = u) (hN : M.submatrix f f = N) (x : Fin (m + 1) → ℤ)
    (hx : addLeaf N k a b *ᵥ x = 0 := by decide) :
    x = 0 := by
  subst hk hN
  exact (h.addLeaf_submatrix_of_injective hf).mulVec_eq_zero_iff.mp hx

theorem IsFiniteCartan.hasDynkinType_addLeaf_B
    (h : (addLeaf (B n) u a b).IsFiniteCartan) (ha : a ≠ 0) (hn : 2 ≤ n) :
    (addLeaf (B n) u a b).HasDynkinType := by
  have hab := h.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul ha
  obtain hu | hu : u.val + 1 < n ∨ u.val + 1 = n := by lia
  -- the path `u, …, n - 2` is joined to the leaf, to `n - 1` by a double bond, and to `u - 1`
  · let f (i : Fin (n - 2 - u + 1)) : Fin n := ⟨u + i, by lia⟩
    have := h.mul_add_sum_add_sum_lt_four f (fun i j ↦ by simp [f, Fin.ext_iff]) (by simp [f])
      (fun i ↦ by simp [f, B, Fin.ext_iff]; split_ifs <;> lia)
      (s₀ := if u.val = 0 then ∅ else {⟨u - 1, by lia⟩}) (s₁ := {⟨n - 1, by lia⟩})
      (fun i ↦ by split_ifs <;> simp [f, Fin.ext_iff] <;> lia)
      (by split_ifs <;> simp [Fin.ext_iff]; lia)
    obtain hu₀ | hu₀ : u.val = 0 ∨ 0 < u.val := by lia
    -- `Bₙ₊₁`
    · obtain ⟨rfl, rfl⟩ : a = -1 ∧ b = -1 := by
        simp [hu₀, f, B] at this; grind
      have : addLeaf (B n) u (-1) (-1) = (B (n + 1)).submatrix (finRotate _) (finRotate _) := by
        ext i j
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp [B, Fin.ext_iff] <;> split_ifs <;> lia
      exact ⟨.B (n + 1), finRotate _, this⟩
    -- containing `B₍ₙ₊₁₎⁽¹⁾` or `C₍ₙ₊₁₎⁽¹⁾`
    · simp [hu₀.ne', f, B, Fin.ext_iff] at this
      split_ifs at this <;> grind
  · obtain ⟨rfl, rfl⟩ | hab := hab
    · obtain rfl | rfl | hn : n = 2 ∨ n = 3 ∨ 4 ≤ n := by lia
      -- `C₃`
      · obtain rfl : u = 1 := Fin.ext (by simpa using hu)
        exact ⟨.C 3, Fin.revPerm, by decide⟩
      -- `F₄`
      · obtain rfl : u = 2 := Fin.ext (by simpa using hu)
        exact ⟨.F₄, .refl _, by decide⟩
      -- containing `F₄⁽¹⁾`
      · simpa using h.eq_zero_of_addLeaf_submatrix_mulVec_eq_zero (B 4)
          (fun i : Fin 4 ↦ ⟨n - 4 + i, by lia⟩)
          (fun i j ↦ by simp [Fin.ext_iff]) 3 (Fin.ext (by simp; lia)) (by ext; simp [B]; lia)
          ![1, 2, 3, 2, 1]
    -- two multiple bonds at `n - 1`
    · have := h.mul_add_sum_add_sum_lt_four ![u] (by simp [Function.Injective]) rfl nofun
        (s₀ := {⟨n - 2, by lia⟩}) (s₁ := ∅) (by simp [Fin.ext_iff]; lia) (by simp)
      simp [B, Fin.ext_iff] at this
      split_ifs at this <;> lia

theorem IsFiniteCartan.hasDynkinType_addLeaf_C
    (h : (addLeaf (C n) u a b).IsFiniteCartan) (ha : a ≠ 0) (hn : 2 ≤ n) :
    (addLeaf (C n) u a b).HasDynkinType := by
  rw [← HasDynkinType.transpose_iff, addLeaf_transpose, C_transpose]
  rw [← IsFiniteCartan.transpose_iff, addLeaf_transpose, C_transpose] at h
  exact h.hasDynkinType_addLeaf_B
    (by simpa using (h.zero_comm u.castSucc (Fin.last n)).not.mpr (by simpa using ha)) hn

theorem IsFiniteCartan.hasDynkinType_addLeaf_D
    (h : (addLeaf (D n) u a b).IsFiniteCartan) (ha : a ≠ 0) (hn : 4 ≤ n) :
    (addLeaf (D n) u a b).HasDynkinType := by
  -- by swapping `0` and `1` we may assume `u ≠ 1`
  wlog hu₁ : u.val ≠ 1 generalizing u with H
  · have : n.AtLeastTwo := ⟨by lia⟩
    rw [← D_submatrix_swap_zero_one, addLeaf_submatrix] at h ⊢
    simp only [IsFiniteCartan.submatrix_equiv_iff, HasDynkinType.submatrix_iff] at h ⊢
    refine H h ?_
    obtain rfl : u = 1 := Fin.ext (by simp [Nat.mod_eq_of_lt (by lia : 1 < n)]; lia)
    simp
  have hab := h.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul ha
  have hn₂ : ¬ n ≤ 2 := by lia
  obtain hu₀ | hu : u.val = 0 ∨ 2 ≤ u.val := by lia
  · obtain ⟨rfl, rfl⟩ | hab := hab
    · obtain rfl | rfl | rfl | rfl | hn : n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 ∨ 8 ≤ n := by lia
      · obtain rfl : u = 0 := Fin.ext hu₀
        exact ⟨.D 5, Equiv.swap 0 3, by decide⟩
      · obtain rfl : u = 0 := Fin.ext hu₀
        exact ⟨.E₆, (Equiv.swap 0 4).trans (Equiv.swap 2 3), by decide⟩
      · obtain rfl : u = 0 := Fin.ext hu₀
        exact ⟨.E₇, c[0, 2, 3, 4, 5, 6], by decide⟩
      · obtain rfl : u = 0 := Fin.ext hu₀
        exact ⟨.E₈, c[0, 2, 3, 4, 5, 6, 7], by decide⟩
      -- containing `E₈⁽¹⁾`
      · simpa using h.eq_zero_of_addLeaf_submatrix_mulVec_eq_zero (D 8) (Fin.castLE hn)
          (Fin.castLE_injective hn) 0 (Fin.ext hu₀.symm) (by ext; simp [D, hn₂])
          ![4, 3, 6, 5, 4, 3, 2, 1, 2]
    -- the path `0, 2` is joined to the leaf by a multiple bond, and to `1` and `3`
    · have := h.mul_add_sum_add_sum_lt_four ![u, ⟨2, by lia⟩]
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> simp [Fin.ext_iff] <;> lia) rfl
        (by simp [Fin.forall_fin_one, D, Fin.ext_iff, hu₀, hn₂])
        (s₀ := ∅) (s₁ := {⟨1, by lia⟩, ⟨3, by lia⟩})
        (by simp [Fin.forall_fin_two, Fin.ext_iff]; lia) (by simp)
      simp [D, Fin.ext_iff, hn₂] at this
      lia
  -- the path `u, …, 2` is joined to the leaf, to `0` and `1`, and to `u + 1`
  · let f (i : Fin (u - 2 + 1)) : Fin n := ⟨u - i, by lia⟩
    have hf : f.Injective := fun i j ↦ by simp [f, Fin.ext_iff]; lia
    have hp (i : Fin (u - 2)) :
        D n (f i.castSucc) (f i.succ) * D n (f i.succ) (f i.castSucc) = 1 := by
      simp [f, D, Fin.ext_iff, hn₂]; split_ifs <;> lia
    obtain hu' | hu' : u.val + 1 = n ∨ u.val + 1 < n := by lia
    -- `Dₙ₊₁`
    · have := h.mul_add_sum_add_sum_lt_four f hf (by simp [f]) hp (s₀ := ∅)
        (s₁ := {⟨0, by lia⟩, ⟨1, by lia⟩}) (fun i ↦ by simp [f, Fin.ext_iff]; lia) (by simp)
      obtain ⟨rfl, rfl⟩ : a = -1 ∧ b = -1 := by
        simp [f, D, Fin.ext_iff, hn₂] at this
        grind
      refine ⟨.D (n + 1), .refl _, (?_ : _ = D (n + 1))⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [D, Fin.ext_iff] <;> split_ifs <;> lia
    -- containing `D₍ₙ₊₁₎⁽¹⁾`
    · have := h.mul_add_sum_add_sum_lt_four f hf (by simp [f]) hp (s₀ := {⟨u + 1, hu'⟩})
        (s₁ := {⟨0, by lia⟩, ⟨1, by lia⟩}) (fun i ↦ by simp [f, Fin.ext_iff]; lia)
        (by simp [Fin.ext_iff]; lia)
      simp [f, D, Fin.ext_iff, hn₂] at this
      grind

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
