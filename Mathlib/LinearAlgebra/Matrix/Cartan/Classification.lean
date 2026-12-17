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

/-- A path `f` of simple bonds, together with nodes `s₀` joined to its first node and `s₁` joined to
its last node, carries fewer than four bonds. -/
private lemma IsFiniteCartan.sum_add_sum_lt_four_of_path {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℤ} (hM : M.IsFiniteCartan) (f : Fin (m + 1) → ι) (hf : f.Injective)
    (h : ∀ i : Fin m, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1)
    {s₀ s₁ : Finset ι} (hs : ∀ i, f i ∉ s₀ ∪ s₁) (hd : Disjoint s₀ s₁) :
    ∑ j ∈ s₀, M (f 0) j * M j (f 0) + ∑ j ∈ s₁, M (f (.last m)) j * M j (f (.last m)) < 4 := by
  refine lt_of_le_of_lt ?_ (hM.sum_mul_lt_four_of_path f hf h hs)
  rw [Finset.sum_union hd]
  gcongr with j _ j _ <;>
    exact Finset.single_le_sum (f := fun i ↦ M (f i) j * M j (f i))
      (fun i _ ↦ hM.mul_nonneg_of_ne _ _) (Finset.mem_univ _)

private lemma B_mul_B {i j : Fin n} (h : i.val + 1 = j.val) :
    B n i j * B n j i = if j.val + 1 = n then 2 else 1 := by
  simp [B, Fin.ext_iff]; split_ifs <;> lia

private lemma D_mul_D {i j : Fin n}
    (h : 2 ≤ i.val ∧ i.val + 1 = j.val ∨ 2 ≤ j.val ∧ j.val + 1 = i.val ∨
      i.val < 2 ∧ j.val = 2 ∨ j.val < 2 ∧ i.val = 2) :
    D n i j * D n j i = 1 := by
  simp [D, Fin.ext_iff]; split_ifs <;> lia

theorem IsFiniteCartan.hasDynkinType_addLeaf_B
    (h : (addLeaf (B n) u a b).IsFiniteCartan) (ha : a ≠ 0) (hn : 2 ≤ n) :
    (addLeaf (B n) u a b).HasDynkinType := by
  have hab := h.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul ha
  obtain hu | hu : u.val + 1 < n ∨ u.val + 1 = n := by lia
  -- the path `u, …, n - 2` is joined to the leaf, to `n - 1` by a double bond, and to `u - 1`
  · let f (i : Fin (n - 2 - u + 1)) : Fin (n + 1) := (⟨u + i, by lia⟩ : Fin n).castSucc
    let e : Fin (n + 1) := (⟨n - 1, by lia⟩ : Fin n).castSucc
    have hf : f.Injective := fun i j hij ↦ by simpa [f, Fin.ext_iff] using hij
    have hp (i : Fin (n - 2 - u)) : addLeaf (B n) u a b (f i.castSucc) (f i.succ) *
        addLeaf (B n) u a b (f i.succ) (f i.castSucc) = 1 := by
      simp only [f, addLeaf_castSucc_castSucc]
      rw [B_mul_B (by simp; lia)]
      simp; lia
    have hleaf : addLeaf (B n) u a b (f 0) (.last n) * addLeaf (B n) u a b (.last n) (f 0) =
        a * b := by
      simp only [f, addLeaf_castSucc_last, addLeaf_last_castSucc]; simp
    have hend :
        addLeaf (B n) u a b (f (.last _)) e * addLeaf (B n) u a b e (f (.last _)) = 2 := by
      simp only [f, e, addLeaf_castSucc_castSucc]
      rw [B_mul_B (by simp; lia)]
      simp; lia
    obtain hu₀ | hu₀ : u.val = 0 ∨ 0 < u.val := by lia
    -- `Bₙ₊₁`
    · have := h.sum_add_sum_lt_four_of_path f hf hp (s₀ := {.last n}) (s₁ := {e})
        (by simp [f, e, Fin.ext_iff]; lia) (by simp [e, Fin.ext_iff]; lia)
      rw [Finset.sum_singleton, Finset.sum_singleton, hleaf, hend] at this
      obtain ⟨rfl, rfl⟩ : a = -1 ∧ b = -1 := by grind
      have : addLeaf (B n) u (-1) (-1) = (B (n + 1)).submatrix (finRotate _) (finRotate _) := by
        ext i j
        induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
          simp [B, Fin.ext_iff] <;> split_ifs <;> lia
      exact ⟨.B (n + 1), finRotate _, this⟩
    -- containing `B₍ₙ₊₁₎⁽¹⁾` or `C₍ₙ₊₁₎⁽¹⁾`
    · let p : Fin (n + 1) := (⟨u - 1, by lia⟩ : Fin n).castSucc
      have hprev : addLeaf (B n) u a b (f 0) p * addLeaf (B n) u a b p (f 0) = 1 := by
        simp only [f, p, addLeaf_castSucc_castSucc]
        rw [mul_comm, B_mul_B (by simp; lia)]
        simp; lia
      have := h.sum_add_sum_lt_four_of_path f hf hp (s₀ := {.last n, p}) (s₁ := {e})
        (by simp [f, p, e, Fin.ext_iff]; lia) (by simp [p, e, Fin.ext_iff]; lia)
      rw [Finset.sum_pair (Fin.castSucc_ne_last _).symm, Finset.sum_singleton, hleaf, hend,
        hprev] at this
      grind
  · obtain ⟨rfl, rfl⟩ | hab := hab
    · obtain rfl | rfl | hn : n = 2 ∨ n = 3 ∨ 4 ≤ n := by lia
      -- `C₃`
      · obtain rfl : u = 1 := Fin.ext (by simpa using hu)
        exact ⟨.C 3, Fin.revPerm, by decide⟩
      -- `F₄`
      · obtain rfl : u = 2 := Fin.ext (by simpa using hu)
        exact ⟨.F₄, .refl _, by decide⟩
      -- containing `F₄⁽¹⁾`
      · let f (i : Fin 4) : Fin n := ⟨n - 4 + i, by lia⟩
        obtain rfl : u = f 3 := Fin.ext (by simp [f]; lia)
        have hB : (B n).submatrix f f = B 4 := by ext; simp [f, B]; lia
        have := h.addLeaf_submatrix_of_injective (f := f)
          (fun i j hij ↦ by simpa [f, Fin.ext_iff] using hij)
        rw [hB] at this
        simpa using (this.mulVec_eq_zero_iff (x := ![1, 2, 3, 2, 1])).mp (by decide)
    -- two multiple bonds at `n - 1`
    · let p : Fin (n + 1) := (⟨n - 2, by lia⟩ : Fin n).castSucc
      have hprev : addLeaf (B n) u a b u.castSucc p * addLeaf (B n) u a b p u.castSucc = 2 := by
        simp only [p, addLeaf_castSucc_castSucc]
        rw [mul_comm, B_mul_B (by simp; lia)]
        simp; lia
      have := h.sum_mul_lt_four_of_notMem (i := u.castSucc) (s := {.last n, p})
        (by simp [p, Fin.ext_iff]; lia)
      rw [Finset.sum_pair (Fin.castSucc_ne_last _).symm, hprev] at this
      simp at this
      lia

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
  have hleaf (i : Fin n) (hi : i.val = u.val) :
      addLeaf (D n) u a b i.castSucc (.last n) * addLeaf (D n) u a b (.last n) i.castSucc =
        a * b := by
    simp [Fin.ext_iff, hi]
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
      · obtain rfl : u = Fin.castLE hn 0 := Fin.ext hu₀
        have hD : (D n).submatrix (Fin.castLE hn) (Fin.castLE hn) = D 8 := by
          ext; simp [D]; lia
        have := h.addLeaf_submatrix_of_injective (Fin.castLE_injective hn)
        rw [hD] at this
        simpa using (this.mulVec_eq_zero_iff (x := ![4, 3, 6, 5, 4, 3, 2, 1, 2])).mp (by decide)
    -- the path `0, 2` is joined to the leaf by a multiple bond, and to `1` and `3`
    · let f (i : Fin 2) : Fin (n + 1) := (⟨2 * i, by lia⟩ : Fin n).castSucc
      let p (k : ℕ) (hk : k < n := by lia) : Fin (n + 1) := (⟨k, hk⟩ : Fin n).castSucc
      have := h.sum_add_sum_lt_four_of_path f
        (fun i j hij ↦ by simpa [f, Fin.ext_iff] using hij)
        (fun i ↦ by
          simp only [f, addLeaf_castSucc_castSucc]
          exact D_mul_D (by simp))
        (s₀ := {.last n}) (s₁ := {p 1, p 3})
        (fun i ↦ by
          simp only [f, p, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_castSucc, Fin.val_last]
          grind)
        (by simp [p, Fin.ext_iff]; grind)
      rw [Finset.sum_singleton, Finset.sum_pair (by simp [p, Fin.ext_iff]),
        hleaf _ (by simp [hu₀])] at this
      simp only [f, p, addLeaf_castSucc_castSucc] at this
      simp (disch := simp <;> grind) only [D_mul_D] at this
      grind
  -- the path `2, …, u` is joined to `0`, `1`, the leaf, and to `u + 1`
  · let f (i : Fin (u - 2 + 1)) : Fin (n + 1) := (⟨2 + i, by lia⟩ : Fin n).castSucc
    let p (k : ℕ) (hk : k < n := by lia) : Fin (n + 1) := (⟨k, hk⟩ : Fin n).castSucc
    have hf : f.Injective := fun i j hij ↦ by simpa [f, Fin.ext_iff] using hij
    have hp (i : Fin (u - 2)) : addLeaf (D n) u a b (f i.castSucc) (f i.succ) *
        addLeaf (D n) u a b (f i.succ) (f i.castSucc) = 1 := by
      simp only [f, addLeaf_castSucc_castSucc]
      exact D_mul_D (by simp; lia)
    have h₀₁ :
        ∑ j ∈ {p 0, p 1}, addLeaf (D n) u a b (f 0) j * addLeaf (D n) u a b j (f 0) = 2 := by
      rw [Finset.sum_pair (by simp [p, Fin.ext_iff])]
      simp only [f, p, addLeaf_castSucc_castSucc]
      simp (disch := simp <;> grind) only [D_mul_D]
      rfl
    have := h.sum_add_sum_lt_four_of_path f hf hp (s₀ := {p 0, p 1}) (s₁ := {.last n})
      (fun i ↦ by
          simp only [f, p, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_castSucc, Fin.val_last]
          grind)
        (by simp [p, Fin.ext_iff]; grind)
    rw [h₀₁, Finset.sum_singleton, hleaf _ (by simp; lia)] at this
    obtain ⟨rfl, rfl⟩ : a = -1 ∧ b = -1 := by grind
    obtain hu' | hu' : u.val + 1 = n ∨ u.val + 1 < n := by lia
    -- `Dₙ₊₁`
    · refine ⟨.D (n + 1), .refl _, (?_ : _ = D (n + 1))⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [D, Fin.ext_iff] <;> split_ifs <;> lia
    -- containing `D₍ₙ₊₁₎⁽¹⁾`
    · have := h.sum_add_sum_lt_four_of_path f hf hp (s₀ := {p 0, p 1})
        (s₁ := {.last n, p (u + 1)})
        (fun i ↦ by
          simp only [f, p, Finset.mem_union, Finset.mem_insert, Finset.mem_singleton, Fin.ext_iff,
            Fin.val_castSucc, Fin.val_last]
          grind)
        (by simp [p, Fin.ext_iff]; grind)
      rw [h₀₁, Finset.sum_pair (Fin.castSucc_ne_last _).symm, hleaf _ (by simp; lia)] at this
      simp only [f, addLeaf_castSucc_castSucc] at this
      simp (disch := simp <;> grind) only [D_mul_D] at this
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
