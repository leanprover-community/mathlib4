/-
Copyright (c) 2026 Ambrose Tang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ambrose Tang
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.Classification.Leaf

/-!
# Attaching a leaf to `Aₙ`

If `addLeaf (A n) u a b` is a finite Cartan matrix, it is one of
`Aₙ₊₁, Bₙ₊₁, Cₙ₊₁, Dₙ₊₁, E₆, E₇, E₈, G₂`. For general `u`, we pass to the submatrix on a few
indices around `u` and use `decide`.

## Main results

* `Matrix.IsFiniteCartan.hasDynkinType_addLeaf_A`: if `addLeaf (A n) u a b` is a finite Cartan
  matrix, it has Dynkin type.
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
  let g : Fin (m + 1) → Fin (n + 1) :=
    Fin.lastCases (Fin.last n) fun i ↦ (⟨s + i, by lia⟩ : Fin n).castSucc
  have hg : Injective g := by
    intro i j hij
    induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
      simp_all [g, Fin.ext_iff] <;> lia
  convert h.submatrix hg using 1
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [g, -Fin.castSucc_mk, A, Fin.ext_iff] <;> lia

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

/-- Attaching a leaf to the end of `Aₙ` with `a = -1` and `b = -2` gives `Cₙ₊₁`. -/
private lemma addLeaf_A_end_eq_C (u : Fin n) (hu : u.val + 1 = n) :
    addLeaf (A n) u (-1) (-2) = C (n + 1) := by
  ext i j
  induction i using Fin.lastCases <;> induction j using Fin.lastCases <;>
    simp [A, C, Fin.ext_iff] <;> lia

/-- If `n ≥ 2`, attaching a leaf to the end of `Aₙ` by a triple bond does not give a finite Cartan
matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_end_triple {u : Fin n} {a b : ℤ} (hu : u.val + 1 = n)
    (hn : 2 ≤ n) (hab : a * b = 3) : ¬ (addLeaf (A n) u a b).IsFiniteCartan := fun h ↦ by
  have := (isFiniteCartan_addLeaf_A_window (u.val - 1) 1 (by lia) (by simp; lia)
    h).bonds_lt_four (1 : Fin 2).castSucc [(0 : Fin 2).castSucc, Fin.last 2] (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, addLeaf_castSucc_castSucc,
    addLeaf_castSucc_last, addLeaf_last_castSucc] at this
  simp [A] at this
  lia

/-- Attaching a leaf to the end of `Aₙ` gives `Aₙ₊₁`, `Bₙ₊₁`, `Cₙ₊₁`, `B₂` or `G₂`. -/
private lemma hasDynkinType_addLeaf_A_end {u : Fin n} {a b : ℤ} (hu : u.val + 1 = n)
    (ha : a ≠ 0) (h : (addLeaf (A n) u a b).IsFiniteCartan) :
    (addLeaf (A n) u a b).HasDynkinType := by
  obtain ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ :
      a = -1 ∧ b = -1 ∨ a = -1 ∧ b = -2 ∨ a = -2 ∧ b = -1 ∨ a = -1 ∧ b = -3 ∨ a = -3 ∧ b = -1 := by
    simpa [ha] using h.pair_apply_apply_mem_set (Fin.castSucc_ne_last u)
  -- `Aₙ₊₁`
  · exact addLeaf_A_end_eq_A u hu ▸ ⟨.A _, isOfType_cartanMatrix (.A _)⟩
  -- `Cₙ₊₁`, or `B₂` if `n = 1`
  · obtain rfl | hn : n = 1 ∨ 2 ≤ n := by lia
    · obtain rfl : u = 0 := Subsingleton.elim _ _
      exact ⟨.B 2, .of_eq_submatrix Fin.revPerm (by decide) (isOfType_cartanMatrix (.B 2 le_rfl))⟩
    · exact addLeaf_A_end_eq_C u hu ▸ ⟨.C _, isOfType_cartanMatrix (.C _)⟩
  -- `Bₙ₊₁`
  · exact addLeaf_A_end_eq_B u hu ▸ ⟨.B _, isOfType_cartanMatrix (.B _)⟩
  -- `G₂` if `n = 1`, otherwise `u` has four bonds
  · obtain hn | hn : n = 1 ∨ 2 ≤ n := by lia
    · subst hn
      obtain rfl : u = 0 := Subsingleton.elim _ _
      exact ⟨.G₂, .of_eq_submatrix (Equiv.swap 0 1) (by decide) (isOfType_cartanMatrix .G₂)⟩
    · exact (not_isFiniteCartan_addLeaf_A_end_triple hu hn (by norm_num) h).elim
  -- `G₂` if `n = 1`, otherwise `u` has four bonds
  · obtain hn | hn : n = 1 ∨ 2 ≤ n := by lia
    · subst hn
      obtain rfl : u = 0 := Subsingleton.elim _ _
      exact ⟨.G₂, .of_eq_submatrix (.refl _) (by decide) (isOfType_cartanMatrix .G₂)⟩
    · exact (not_isFiniteCartan_addLeaf_A_end_triple hu hn (by norm_num) h).elim

/-! ### Attaching a leaf to an interior index -/

/-- Attaching a leaf to an interior index of `Aₙ` by a multiple bond does not give a finite Cartan
matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_interior_multiple {u : Fin n} {a b : ℤ}
    (hu0 : 0 < u.val) (hu1 : u.val + 1 < n) (hab : 2 ≤ a * b) :
    ¬ (addLeaf (A n) u a b).IsFiniteCartan := fun h ↦ by
  have := (isFiniteCartan_addLeaf_A_window (u.val - 1) 1 (by lia) (by simp; lia)
    h).bonds_lt_four (1 : Fin 3).castSucc
      [(0 : Fin 3).castSucc, (2 : Fin 3).castSucc, Fin.last 3] (by decide)
  simp only [List.map_cons, List.map_nil, List.sum_cons, List.sum_nil, addLeaf_castSucc_castSucc,
    addLeaf_castSucc_last, addLeaf_last_castSucc] at this
  simp [A] at this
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
  · exact ⟨.E₆, .of_eq_submatrix _ addLeaf_A_five_eq (isOfType_cartanMatrix .E₆)⟩
  · exact ⟨.E₇, .of_eq_submatrix _ addLeaf_A_six_eq (isOfType_cartanMatrix .E₇)⟩
  · exact ⟨.E₈, .of_eq_submatrix _ addLeaf_A_seven_eq (isOfType_cartanMatrix .E₈)⟩

/-- If `5 ≤ u` and `u + 2 < n`, then `addLeaf (A n) u (-1) (-1)` contains `E₈⁽¹⁾`, so it is not a
finite Cartan matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_affine_E8 {u : Fin n} (hu0 : 5 ≤ u.val)
    (hu1 : u.val + 2 < n) : ¬ (addLeaf (A n) u (-1) (-1)).IsFiniteCartan := fun h ↦ by
  refine (isFiniteCartan_addLeaf_A_window (u.val - 5) (5 : Fin 8) (by lia) (by simp; lia)
    h).mulVec_ne_zero injective_id (x := ![1, 2, 3, 4, 5, 6, 4, 2, 3]) (by decide) ?_
  decide

/-- If `3 ≤ u` and `u + 3 < n`, then `addLeaf (A n) u (-1) (-1)` contains `E₇⁽¹⁾`, so it is not a
finite Cartan matrix. -/
private lemma not_isFiniteCartan_addLeaf_A_affine_E7 {u : Fin n} (hu0 : 3 ≤ u.val)
    (hu1 : u.val + 3 < n) : ¬ (addLeaf (A n) u (-1) (-1)).IsFiniteCartan := fun h ↦ by
  refine (isFiniteCartan_addLeaf_A_window (u.val - 3) (3 : Fin 7) (by lia) (by simp; lia)
    h).mulVec_ne_zero injective_id (x := ![1, 2, 3, 4, 3, 2, 1, 2]) (by decide) ?_
  decide

/-! ### The induction step -/

/-- If `addLeaf (A n) u a b` is a finite Cartan matrix, it has Dynkin type. -/
theorem IsFiniteCartan.hasDynkinType_addLeaf_A {u : Fin n} {a b : ℤ}
    (h : (addLeaf (A n) u a b).IsFiniteCartan) (ha : a ≠ 0) :
    (addLeaf (A n) u a b).HasDynkinType := by
  -- by symmetry we may assume `n - 1 - u ≤ u`
  wlog hu : n ≤ 2 * u.val + 1 generalizing u with H
  · have hrev := A_submatrix_revPerm n
    rw [← isFiniteCartan_addLeaf_iff_of_submatrix_eq _ u a b hrev] at h
    rw [← hasDynkinType_addLeaf_iff_of_submatrix_eq _ u a b hrev]
    exact H (by simpa using h) (by simp; lia)
  -- `u` is the end of the path
  obtain hend | hint : u.val + 1 = n ∨ u.val + 1 < n := by lia
  · exact hasDynkinType_addLeaf_A_end hend ha h
  obtain ⟨rfl, rfl⟩ | hm : a = -1 ∧ b = -1 ∨ 2 ≤ a * b := by
    grind [h.pair_apply_apply_mem_set (Fin.castSucc_ne_last u), addLeaf_castSucc_last,
      addLeaf_last_castSucc]
  swap
  -- multiple bond at an interior index
  · exact (not_isFiniteCartan_addLeaf_A_interior_multiple (by lia) hint hm h).elim
  -- `Dₙ₊₁`
  obtain h1 | h2 | h3 : u.val + 2 = n ∨ u.val + 3 = n ∨ u.val + 3 < n := by lia
  · exact ⟨.D _, .of_eq_submatrix _ (addLeaf_A_penultimate_eq_D u h1)
      (isOfType_cartanMatrix (.D _))⟩
  -- `E₆`, `E₇`, `E₈`, or containing `E₈⁽¹⁾`
  · obtain h4 | h5 : u.val < 5 ∨ 5 ≤ u.val := by lia
    · exact hasDynkinType_addLeaf_A_E u h2 (by lia) (by lia)
    · exact (not_isFiniteCartan_addLeaf_A_affine_E8 h5 (by lia) h).elim
  -- containing `E₇⁽¹⁾`
  · exact (not_isFiniteCartan_addLeaf_A_affine_E7 (by lia) h3 h).elim

end Matrix
