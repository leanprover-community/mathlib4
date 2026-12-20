/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.LinearAlgebra.Matrix.Cartan.AddLeaf
public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType

import Mathlib.LinearAlgebra.Matrix.Cartan.Bonds
import Mathlib.Logic.Equiv.Fin.Rotate

/-!
# Classification of finite Cartan matrices

We prove that every nonempty indecomposable finite Cartan matrix is, after relabelling its indices,
one of `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`.

The proof is by induction on the number of indices. An indecomposable finite Cartan matrix `M`
with at least two indices has an index `v` joined to exactly one other index `u`, and removing `v`
leaves an indecomposable finite Cartan matrix. By induction this is a relabelling of the Cartan
matrix `K` of some Dynkin type, so `M` is a relabelling of `addLeaf K u a b` with `a ≠ 0`. It
remains to check, for each `K`, which leaves can be attached.

## Main results

* `Matrix.IsFiniteCartan.hasDynkinType`: the classification.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_A`: if `addLeaf (A n) u a b` is a finite Cartan
  matrix, it is one of `Aₙ₊₁, Bₙ₊₁, Cₙ₊₁, Dₙ₊₁, E₆, E₇, E₈, G₂` after relabelling.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_B`: if `addLeaf (B n) u a b` is a finite Cartan
  matrix, it is one of `Bₙ₊₁, C₃, F₄` after relabelling.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_C`: if `addLeaf (C n) u a b` is a finite Cartan
  matrix, it is one of `Cₙ₊₁, B₃, F₄` after relabelling.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_D`: if `addLeaf (D n) u a b` is a finite Cartan
  matrix, it is one of `Dₙ₊₁, E₆, E₇, E₈` after relabelling.
* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_E₆`,
  `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_E₇`: if `addLeaf (E 6) u a b` or
  `addLeaf (E 7) u a b` is a finite Cartan matrix, it is `E₇` or `E₈` after relabelling.
* `Matrix.IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_E₈`,
  `Matrix.IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_F₄`,
  `Matrix.IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_G₂`: no leaf can be attached to `E₈`, `F₄`
  or `G₂`.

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

private lemma IsFiniteCartan.mul_add_sum_add_sum_lt_four (f : Fin (m + 1) ↪ Fin n)
    {M : Matrix (Fin n) (Fin n) ℤ} (h : (addLeaf M (f 0) a b).IsFiniteCartan)
    (hp : ∀ i : Fin m, M (f i.castSucc) (f i.succ) * M (f i.succ) (f i.castSucc) = 1)
    {s t : Finset (Fin n)} (hs : ∀ i, f i ∉ s ∪ t) (hd : Disjoint s t) :
    a * b + ∑ j ∈ s, M (f 0) j * M j (f 0) + ∑ j ∈ t, M (f (.last m)) j * M j (f (.last m)) <
      4 := by
  let g := Fin.castSuccEmb (n := n)
  have := h.sum_mul_lt_four_of_path (g ∘ f) ((Fin.castSucc_injective n).comp f.injective)
    (by simpa [g] using hp)
    (s := insert (.last n) (s.map g) ∪ t.map g) (by simpa [g] using hs)
  rw [Finset.sum_union (by simpa [g] using hd), Finset.sum_insert (by simp [g])] at this
  grw [← this]
  let N := addLeaf M (f 0) a b
  have hle (j : Fin (n + 1)) (i : Fin (m + 1)) :
      N (g (f i)) j * N j (g (f i)) ≤ ∑ k, N (g (f k)) j * N j (g (f k)) :=
    Finset.single_le_sum (f := fun i ↦ N (g (f i)) j * N j (g (f i)))
      (fun i _ ↦ h.mul_nonneg_of_ne _ _) (Finset.mem_univ _)
  gcongr
  · simp [g]
  · simpa [g, N] using Finset.sum_le_sum fun j _ ↦ hle (g j) 0
  · simpa [g, N] using Finset.sum_le_sum fun j _ ↦ hle (g j) (.last m)

theorem IsFiniteCartan.hasDynkinType_addLeaf_B
    (h : (addLeaf (B n) u a b).IsFiniteCartan) (ha : a ≠ 0) (hn : 2 ≤ n) :
    (addLeaf (B n) u a b).HasDynkinType := by
  have hab := h.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul ha
  obtain hu | hu : u.val + 1 < n ∨ u.val + 1 = n := by lia
  -- the path `u, …, n - 2` is joined to the leaf, to `n - 1` by a double bond, and to `u - 1` if
  -- `0 < u`
  · let f (i : Fin (n - 2 - u + 1)) : Fin n := ⟨u + i, by lia⟩
    have hf : f.Injective := fun i j ↦ by simp [f, Fin.ext_iff]
    have := h.mul_add_sum_add_sum_lt_four ⟨f, hf⟩
      (fun i ↦ by simp [f, B, Fin.ext_iff]; lia)
      (s := if u.val = 0 then ∅ else {⟨u - 1, by lia⟩}) (t := {⟨n - 1, by lia⟩})
      (fun i ↦ by split_ifs <;> simp [f, Fin.ext_iff] <;> lia)
      (by split_ifs <;> simp [Fin.ext_iff]; lia)
    obtain hu₀ | hu₀ : u.val = 0 ∨ 0 < u.val := by lia
    -- `Bₙ₊₁`
    · obtain ⟨rfl, rfl⟩ : a = -1 ∧ b = -1 := by
        simp [hu₀, f, B] at this
        grind
      refine ⟨.B _, finRotate _, (?_ : _ = (B (n + 1)).submatrix (finRotate _) (finRotate _))⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [B, Fin.ext_iff] <;> lia
    -- a branch point at `u` and a double bond, or two multiple bonds
    · simp [hu₀.ne', f, B, Fin.ext_iff] at this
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
        have := h.addLeaf_submatrix_of_injective (f := f) fun i j ↦ by simp [f, Fin.ext_iff]
        rw [show (B n).submatrix f f = B 4 by ext; simp [f, B]; lia] at this
        simpa using (this.mulVec_eq_zero_iff (x := ![1, 2, 3, 2, 1])).mp (by decide)
    -- two multiple bonds at `n - 1`
    · have hf : Function.Injective ![u] := Function.injective_of_subsingleton _
      have := h.mul_add_sum_add_sum_lt_four ⟨_, hf⟩ nofun
        (s := {⟨n - 2, by lia⟩}) (t := ∅) (by simp [Fin.ext_iff]; lia) (by simp)
      simp [B, Fin.ext_iff] at this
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
      · let f := Fin.castLE hn
        obtain rfl : u = f 0 := Fin.ext hu₀
        have := h.addLeaf_submatrix_of_injective (f := f) (Fin.castLE_injective hn)
        rw [show (D n).submatrix f f = D 8 by ext; simp [f, D, hn₂]] at this
        simpa using (this.mulVec_eq_zero_iff (x := ![4, 3, 6, 5, 4, 3, 2, 1, 2])).mp (by decide)
    -- the path `0, 2` is joined to the leaf by a multiple bond, and to `1` and `3`
    · have hf : Function.Injective ![u, ⟨2, by lia⟩] := by simp [Fin.ext_iff, hu₀]
      have := h.mul_add_sum_add_sum_lt_four ⟨_, hf⟩
        (by simp [Fin.forall_fin_one, D, Fin.ext_iff, hu₀, hn₂])
        (s := ∅) (t := {⟨1, by lia⟩, ⟨3, by lia⟩})
        (by simp [Fin.forall_fin_two, Fin.ext_iff]; lia) (by simp)
      simp [D, Fin.ext_iff, hn₂] at this
      lia
  -- the path `u, …, 2` is joined to the leaf, to `0` and `1`, and to `u + 1`
  · let f (i : Fin (u - 2 + 1)) : Fin n := ⟨u - i, by lia⟩
    have hf : f.Injective := fun i j ↦ by simp [f, Fin.ext_iff]; lia
    have hp (i : Fin (u - 2)) :
        D n (f i.castSucc) (f i.succ) * D n (f i.succ) (f i.castSucc) = 1 := by
      simp [f, D, Fin.ext_iff, hn₂]; lia
    obtain hu' | hu' : u.val + 1 = n ∨ u.val + 1 < n := by lia
    -- `Dₙ₊₁`
    · have := h.mul_add_sum_add_sum_lt_four ⟨f, hf⟩ hp (s := ∅)
        (t := {⟨0, by lia⟩, ⟨1, by lia⟩}) (fun i ↦ by simp [f, Fin.ext_iff]; lia) (by simp)
      obtain ⟨rfl, rfl⟩ : a = -1 ∧ b = -1 := by
        simp [f, D, Fin.ext_iff, hn₂] at this
        grind
      refine ⟨.D (n + 1), .refl _, (?_ : _ = D (n + 1))⟩
      ext i j
      induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
        simp [D, Fin.ext_iff] <;> lia
    -- a second branch point at `u` (or four bonds at `2`), or a branch point and a multiple bond
    · have := h.mul_add_sum_add_sum_lt_four ⟨f, hf⟩ hp (s := {⟨u + 1, hu'⟩})
        (t := {⟨0, by lia⟩, ⟨1, by lia⟩}) (fun i ↦ by simp [f, Fin.ext_iff]; lia)
        (by simp [Fin.ext_iff]; lia)
      simp [f, D, Fin.ext_iff, hn₂] at this
      grind

theorem IsFiniteCartan.hasDynkinType_addLeaf_E₆ {u : Fin 6}
    (h : (addLeaf (E 6) u a b).IsFiniteCartan) (ha : a ≠ 0) :
    (addLeaf (E 6) u a b).HasDynkinType := by
  have hab := h.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul ha
  fin_cases u
  · obtain ⟨rfl, rfl⟩ | hab := hab
    -- `E₇`
    · exact ⟨.E₇, (Equiv.swap 0 5).trans (Equiv.swap 2 4), by decide⟩
    -- the path `0, 2, 3` is joined to the leaf by a multiple bond, and to `1` and `4`
    · have := h.mul_add_sum_add_sum_lt_four ⟨![0, 2, 3], by decide⟩ (by decide)
        (s := ∅) (t := {1, 4}) (by decide) (by decide)
      simp [E] at this
      lia
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![1, 2, 2, 3, 2, 1]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![1, 1, 2, 2, 1, 0]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![1, 1, 2, 3, 2, 1]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![0, 1, 1, 2, 2, 1]).1 ha
  · obtain ⟨rfl, rfl⟩ | hab := hab
    -- `E₇`
    · exact ⟨.E₇, .refl _, by decide⟩
    -- the path `5, 4, 3` is joined to the leaf by a multiple bond, and to `1` and `2`
    · have := h.mul_add_sum_add_sum_lt_four ⟨![5, 4, 3], by decide⟩ (by decide)
        (s := ∅) (t := {1, 2}) (by decide) (by decide)
      simp [E] at this
      lia

theorem IsFiniteCartan.hasDynkinType_addLeaf_E₇ {u : Fin 7}
    (h : (addLeaf (E 7) u a b).IsFiniteCartan) (ha : a ≠ 0) :
    (addLeaf (E 7) u a b).HasDynkinType := by
  fin_cases u
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![2, 2, 3, 4, 3, 2, 1]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![1, 2, 2, 3, 2, 1, 0]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![1, 2, 3, 4, 3, 2, 1]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![4, 6, 8, 12, 9, 6, 3]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![0, 1, 1, 2, 2, 1, 0]).1 ha
  · exact absurd (h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![2, 3, 4, 6, 5, 4, 2]).1 ha
  · obtain ⟨rfl, rfl⟩ | hab := h.addLeaf_eq_neg_one_and_eq_neg_one_or_two_le_mul ha
    -- `E₈`
    · exact ⟨.E₈, .refl _, by decide⟩
    -- the path `6, 5, 4, 3` is joined to the leaf by a multiple bond, and to `1` and `2`
    · have := h.mul_add_sum_add_sum_lt_four ⟨![6, 5, 4, 3], by decide⟩ (by decide)
        (s := ∅) (t := {1, 2}) (by decide) (by decide)
      simp [E] at this
      lia

theorem IsFiniteCartan.eq_zero_and_eq_zero_of_addLeaf_E₈ {k : Fin 8}
    (h : (addLeaf (E 8) k a b).IsFiniteCartan) : a = 0 ∧ b = 0 := by
  fin_cases k
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![4, 5, 7, 10, 8, 6, 4, 2]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![5, 8, 10, 15, 12, 9, 6, 3]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![3, 5, 7, 10, 8, 6, 4, 2]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![5, 7, 10, 15, 12, 9, 6, 3]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![8, 12, 16, 24, 20, 15, 10, 5]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![6, 9, 12, 18, 15, 12, 8, 4]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![2, 3, 4, 6, 5, 4, 3, 1]
  · exact h.eq_zero_and_eq_zero_of_addLeaf_of_mulVec_le ![2, 3, 4, 6, 5, 4, 3, 2]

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

/-! ### The Dynkin diagram -/

section DynkinGraph

variable {ι κ : Type*}

/-- The Dynkin diagram of `M`, without multiplicities: distinct indices `i` and `j` are adjacent if
`M i j ≠ 0` or `M j i ≠ 0`. -/
def dynkinGraph (M : Matrix ι ι ℤ) : SimpleGraph ι := .fromRel fun i j ↦ M i j ≠ 0

lemma dynkinGraph_submatrix {M : Matrix ι ι ℤ} {f : κ → ι} (hf : Function.Injective f) :
    (M.submatrix f f).dynkinGraph = M.dynkinGraph.comap f := by
  ext i j
  simp [dynkinGraph, hf.ne_iff]

variable {M : Matrix ι ι ℤ} (hM : M.IsGeneralizedCartan)
include hM

lemma IsGeneralizedCartan.dynkinGraph_adj {i j : ι} :
    M.dynkinGraph.Adj i j ↔ i ≠ j ∧ M i j ≠ 0 := by
  simp [dynkinGraph, hM.zero_comm j i]

/-- A generalized Cartan matrix is indecomposable if and only if its Dynkin diagram is
connected. -/
lemma IsGeneralizedCartan.isIndecomposable_iff_connected [Finite ι] [Nonempty ι] :
    M.IsIndecomposable ↔ M.dynkinGraph.Connected := by
  rw [isIndecomposable_iff_reflTransGen, SimpleGraph.connected_iff, and_iff_left ‹_›]
  refine ⟨fun h i j ↦ ?_, fun h i j ↦ ?_⟩
  · rw [SimpleGraph.reachable_iff_reflTransGen]
    induction h i j with
    | refl => rfl
    | @tail b c _ hbc ih =>
      by_cases hb : b = c
      · exact hb ▸ ih
      · exact ih.tail (hM.dynkinGraph_adj.mpr ⟨hb, hbc⟩)
  · exact Relation.ReflTransGen.mono (fun _ _ h ↦ (hM.dynkinGraph_adj.mp h).2) _ _
      ((SimpleGraph.reachable_iff_reflTransGen i j).mp (h i j))

end DynkinGraph

/-! ### The induction -/

section Induction

variable {ι : Type*} [Fintype ι] [DecidableEq ι] {M : Matrix ι ι ℤ}

/-- Suppose that `v` is joined only to `u`, that removing `v` from `M` gives a relabelling of `K`,
and that every finite Cartan matrix `addLeaf K u' a b` with `a ≠ 0` has Dynkin type. Then `M` has
Dynkin type. -/
lemma IsFiniteCartan.hasDynkinType_of_leaf (hM : M.IsFiniteCartan) {u v : ι} (huv : u ≠ v)
    (hu : M u v ≠ 0) (honly : ∀ w ≠ v, w ≠ u → M w v = 0) {k : ℕ}
    {K : Matrix (Fin k) (Fin k) ℤ} (e : ({v}ᶜ : Set ι) ≃ Fin k)
    (he : M.submatrix ((↑) : ({v}ᶜ : Set ι) → ι) (↑) = K.submatrix e e)
    (hK : ∀ u' a b, a ≠ 0 → (addLeaf K u' a b).IsFiniteCartan →
      (addLeaf K u' a b).HasDynkinType) :
    M.HasDynkinType := by
  have hne (j : Fin k) : (e.symm j : ι) ≠ v := (e.symm j).property
  let E : ι ≃ Fin (k + 1) :=
    { toFun i := if h : i = v then Fin.last k else (e ⟨i, h⟩).castSucc
      invFun := Fin.lastCases v fun j ↦ e.symm j
      left_inv i := by by_cases h : i = v <;> simp [h]
      right_inv j := by induction j using Fin.lastCases <;> simp [hne] }
  have hE (j : Fin k) : E.symm j.castSucc = e.symm j := by simp [E]
  have hEv : E.symm (Fin.last k) = v := by simp [E]
  have hKe (i j : Fin k) : K i j = M (e.symm i) (e.symm j) := by
    simpa using (congr_fun₂ he (e.symm i) (e.symm j)).symm
  have hiff (j : Fin k) : (e.symm j : ι) = u ↔ j = e ⟨u, huv⟩ := by
    rw [← e.symm_apply_eq, Subtype.ext_iff]
  have hME : M.reindex E E = addLeaf K (e ⟨u, huv⟩) (M u v) (M v u) := by
    ext i j
    induction i using Fin.lastCases <;> induction j using Fin.lastCases
    · simp [hEv, hM.diag]
    · rename_i j
      simp only [reindex_apply, submatrix_apply, hEv, hE, addLeaf_last_castSucc]
      split_ifs with h
      · rw [(hiff j).mpr h]
      · rw [hM.zero_comm, honly _ (hne j) (mt (hiff j).mp h)]
    · rename_i i
      simp only [reindex_apply, submatrix_apply, hEv, hE, addLeaf_castSucc_last]
      split_ifs with h
      · rw [(hiff i).mpr h]
      · rw [honly _ (hne i) (mt (hiff i).mp h)]
    · simp [hE, hKe]
  have := hK _ _ _ hu (hME ▸ hM.reindex E)
  rw [← hME] at this
  exact (HasDynkinType.submatrix_iff E.symm).mp this

/-- **Classification of finite Cartan matrices.** A nonempty indecomposable finite Cartan matrix
is, after relabelling, one of `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
theorem IsFiniteCartan.hasDynkinType [Nonempty ι] (hM : M.IsFiniteCartan)
    (hM' : M.IsIndecomposable) : M.HasDynkinType := by
  induction hcard : Fintype.card ι using Nat.strong_induction_on generalizing ι with | ind n ih
  -- a single index is `A₁`
  by_cases hι : Subsingleton ι
  · obtain ⟨x⟩ := ‹Nonempty ι›
    have : Unique ι := uniqueOfSubsingleton x
    refine ⟨.A 1, Equiv.ofUnique ι (Fin 1), funext₂ fun i j ↦ ?_⟩
    simp [DynkinType.cartanMatrix, DynkinType.rank, A, Subsingleton.elim i j, hM.diag]
  -- otherwise remove an index `v` joined only to `u`
  have : Nontrivial ι := not_subsingleton_iff_nontrivial.mp hι
  obtain ⟨v, u, hvu, hvu', hleaf⟩ := hM.exists_ne_and_apply_ne_zero_and hM'
  have hu : M u v ≠ 0 := by rwa [Ne, ← hM.zero_comm]
  have honly (w : ι) (hwv : w ≠ v) (hwu : w ≠ u) : M w v = 0 := by
    rw [← hM.zero_comm]
    exact not_not.mp fun h ↦ hwu (hleaf w hwv h)
  -- the rest is still indecomposable, so has Dynkin type by induction
  classical
  have hG := hM.isIndecomposable_iff_connected.mp hM'
  have hv := hG.induce_compl_singleton_of_degree_eq_one (v := v) <| by
    rw [SimpleGraph.degree_eq_one_iff_existsUnique_adj]
    refine ⟨u, hM.dynkinGraph_adj.mpr ⟨hvu, hvu'⟩, fun w hw ↦ ?_⟩
    exact hleaf w (hM.dynkinGraph_adj.mp hw).1.symm (hM.dynkinGraph_adj.mp hw).2
  have := hv.nonempty
  have hM'' := hM.submatrix (Subtype.val_injective (p := (· ∈ ({v}ᶜ : Set ι))))
  obtain ⟨t, e, he⟩ := ih _ (hcard ▸ Fintype.card_subtype_lt (p := (· ∈ ({v}ᶜ : Set ι)))
    (x := v) (by simp)) hM'' (hM''.isIndecomposable_iff_connected.mpr <| by
      rwa [dynkinGraph_submatrix Subtype.val_injective]) rfl
  -- so `M` is obtained by attaching `v` to the Cartan matrix of `t`
  refine hM.hasDynkinType_of_leaf hvu.symm hu honly e he fun _ _ _ ha h ↦ ?_
  cases t with
  | A => exact h.hasDynkinType_addLeaf_A ha
  | B _ hn => exact h.hasDynkinType_addLeaf_B ha hn
  | C _ hn => exact h.hasDynkinType_addLeaf_C ha (Nat.le_of_succ_le hn)
  | D _ hn => exact h.hasDynkinType_addLeaf_D ha hn
  | E₆ => exact h.hasDynkinType_addLeaf_E₆ ha
  | E₇ => exact h.hasDynkinType_addLeaf_E₇ ha
  | E₈ => exact absurd h.eq_zero_and_eq_zero_of_addLeaf_E₈.1 ha
  | F₄ => exact absurd h.eq_zero_and_eq_zero_of_addLeaf_F₄.1 ha
  | G₂ => exact absurd h.eq_zero_and_eq_zero_of_addLeaf_G₂.1 ha

end Induction

end Matrix
