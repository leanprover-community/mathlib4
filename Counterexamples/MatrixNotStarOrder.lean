/-
Copyright (c) 2026 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Algebra.Order.Star.Unitization
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.LinearAlgebra.Matrix.Cartan.Standard

/-! # The Loewner order on matrices is not a star order on integers -/

public section

open Matrix Pi Finset

theorem CartanMatrix.E_six_ne_transpose_mul_self {m : Type*} [Fintype m]
    (V : Matrix m (Fin 6) ℤ) : E 6 ≠ Vᵀ * V := fun hV ↦ by
  classical
  have h_sum_eq i k := by simpa [Matrix.mul_apply] using congr($hV i k)
  have h_cases (i j) : V i j = -1 ∨ V i j = 0 ∨ V i j = 1 := by
    suffices -1 ≤ V i j ∧ V i j ≤ 1 by grind
    suffices V i j * V i j ≤ 2 by constructor <;> nlinarith
    simp_rw [← E_diag 6 j, h_sum_eq, ← sq]
    exact single_le_sum (f := fun i ↦ V i j ^ 2) (fun _ _ ↦ sq_nonneg _) (mem_univ i)
  set s : Fin 6 → Finset m := fun i ↦ { k | V k i ≠ 0 } with hs
  have h_E_sub_card (i j) : E 6 i j - #(s i ∩ s j) =
      ∑ k, (V k i * V k j - if V k i ≠ 0 ∧ V k j ≠ 0 then 1 else 0) := by
    rw [inter_filter, inter_univ, filter_filter]
    simp [h_sum_eq]
  have h_s_card i : #(s i) = 2 := by
    have := by simpa using h_E_sub_card i i
    grind [sum_eq_zero]
  have h i j : (#(s i ∩ s j) : ℤ) % 2 = E 6 i j % 2 := by
    have : (2 : ℤ) ∣ E 6 i j - #(s i ∩ s j) := by grind [dvd_sum]
    grind [filter_and]
  have hle i j : #(s i ∩ s j) ≤ 2 := by grw [card_le_card inter_subset_left, h_s_card]
  have hx n (hn : n ∈ ({1, 2, 4} : Finset (Fin 6))) : ∃ x, x ∈ s n ∩ s 3 := by
    suffices E 6 n 3 = -1 by grind [card_pos]
    fin_cases hn <;> decide
  have : Nonempty m := ⟨(hx 1 (by grind)).choose⟩
  choose! x hx using hx
  obtain ⟨i, hi, j, hj, hie, hje⟩ := exists_ne_map_eq_of_card_lt_of_maps_to
    (by rw [h_s_card]; grind) fun i hi ↦ (mem_inter.mp (hx i hi)).2
  have : 0 < #(s i ∩ s j) := card_pos.mpr ⟨x i, by grind⟩
  have ⟨hEnn', k, hk⟩ : E 6 i j = 0 ∧ ∃ k, (E 6 k i - E 6 k j) % 2 = 1 := by
    clear this hje; revert i j -- `clear` is needed here so that `decide` can work
    simp only [mem_insert, mem_singleton, forall_eq_or_imp, ↓forallImpEq, forall_const]
    decide
  have hsij : s i = s j := calc
    s i = s i ∩ s j := (eq_of_subset_of_card_le inter_subset_left (by grind [h_s_card i])).symm
    _ = s j := eq_of_subset_of_card_le inter_subset_right (by grind [h_s_card j])
  rw [Int.sub_emod, ← h k i, ← h k j, hsij, sub_self, Int.zero_emod] at hk
  exact zero_ne_one hk

/- Note: when we change the partial order instance on matrices, change the following to
something like:
`∃ A : Matrix (Fin 6) (Fin 6) ℤ, A.PosSemidef ∧ A ∉ AddSubmonoid.starOrder _` -/
open scoped MatrixOrder in
lemma Matrix.not_starOrderedRing_fin_six_int_of_loewnerOrder :
    ¬ StarOrderedRing (Matrix (Fin 6) (Fin 6) ℤ) := by
  intro
  apply StarOrderedRing.nonneg_iff (x := CartanMatrix.E 6).not.mpr
  · rw [← AddSubmonoid.mem_starOrder_iff, Matrix.mem_starOrder_iff]
    simp [CartanMatrix.E_six_ne_transpose_mul_self, conjTranspose_eq_transpose_of_trivial]
  · exact CartanMatrix.posDef_E_six.posSemidef.nonneg
