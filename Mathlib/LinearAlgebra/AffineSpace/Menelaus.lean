/-
Copyright (c) 2026 Changrui Yao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changrui Yao
-/
module

public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Tactic.Ring

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Menelaus's theorem.

This file proves affine versions of Menelaus's theorem (and its converse) for a triangle over an
arbitrary field, complementing `Mathlib.LinearAlgebra.AffineSpace.Ceva`.

## References

* {url}`https://en.wikipedia.org/wiki/Menelaus%27s_theorem`
-/

public section

open scoped Affine

variable {k V P : Type*}

namespace Affine.Triangle

section Field

variable [Field k] [AddCommGroup V] [Module k V] [AffineSpace V P]

/-- Auxiliary linear-independence extraction for a triangle along two edges from vertex `0`. -/
private lemma coeff_eq_zero_of_smul_vsub_add_eq_zero (t : Triangle k P) {c₁ c₂ : k}
    (h : c₁ • (t.points 1 -ᵥ t.points 0) + c₂ • (t.points 2 -ᵥ t.points 0) = (0 : V)) :
    c₁ = 0 ∧ c₂ = 0 := by
  have hind := (affineIndependent_iff_of_fintype k t.points).mp t.independent
  let w : Fin 3 → k := ![-(c₁ + c₂), c₁, c₂]
  have hw : ∑ i : Fin 3, w i = 0 := by
    rw [Fin.sum_univ_three]
    dsimp [w]
    ring
  have hv : Finset.univ.weightedVSub t.points w = (0 : V) := by
    rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (t.points 0),
      Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
    simpa [w] using h
  exact ⟨hind w hw hv 1, hind w hw hv 2⟩

/-- Express a zero-sum weighted vector combination of three side-line `AffineMap.lineMap` points
in terms of the two edge vectors from vertex `0`. -/
private lemma weightedVSub_lineMap_eq (t : Triangle k P) (r w : Fin 3 → k)
    (hw : ∑ i : Fin 3, w i = 0) :
    Finset.univ.weightedVSub
        (fun i : Fin 3 ↦ AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) w =
      (w 0 * (1 - r 0) + w 2 * r 2) • (t.points 1 -ᵥ t.points 0) +
        (w 0 * r 0 + w 1 * (1 - r 1)) • (t.points 2 -ᵥ t.points 0) := by
  set p : Fin 3 → P :=
    fun i ↦ AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)
  rw [Finset.weightedVSub_eq_weightedVSubOfPoint_of_sum_eq_zero _ _ _ hw (t.points 0),
    Finset.weightedVSubOfPoint_apply, Fin.sum_univ_three]
  have hp0 : p 0 -ᵥ t.points 0 =
      (1 - r 0) • (t.points 1 -ᵥ t.points 0) + r 0 • (t.points 2 -ᵥ t.points 0) := by
    dsimp [p]
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc,
      ← vsub_add_vsub_cancel (t.points 2) (t.points 1) (t.points 0)]
    module
  have hp1 : p 1 -ᵥ t.points 0 = (1 - r 1) • (t.points 2 -ᵥ t.points 0) := by
    dsimp [p]
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, ← neg_vsub_eq_vsub_rev (t.points 2)]
    module
  have hp2 : p 2 -ᵥ t.points 0 = r 2 • (t.points 1 -ᵥ t.points 0) := by
    dsimp [p]
    rw [AffineMap.lineMap_apply, vadd_vsub_assoc, vsub_self, add_zero]
  rw [hp0, hp1, hp2]
  module

/-- **Menelaus's theorem** (and its converse) for a triangle, expressed in terms of multiplying
weights. -/
lemma collinear_range_lineMap_iff {t : Triangle k P} {r : Fin 3 → k} :
    Collinear k (Set.range fun i : Fin 3 ↦
      AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) ↔
        ∏ i, r i = -∏ i, (1 - r i) := by
  rw [collinear_iff_not_affineIndependent, affineIndependent_iff_of_fintype]
  push Not
  simp_rw [Fin.prod_univ_three]
  constructor
  · rintro ⟨w, hw, hv, i₀, hwi₀⟩
    rw [weightedVSub_lineMap_eq t r w hw] at hv
    obtain ⟨hc₁, hc₂⟩ := coeff_eq_zero_of_smul_vsub_add_eq_zero t hv
    rw [Fin.sum_univ_three] at hw
    by_cases hw0 : w 0 = 0
    · have hw12 : w 1 + w 2 = 0 := by linear_combination hw - hw0
      have hw1_ne : w 1 ≠ 0 := by
        intro hw1
        have hw2 : w 2 = 0 := by linear_combination hw12 - hw1
        fin_cases i₀ <;> simp_all
      have hw2_ne : w 2 ≠ 0 := by
        intro hw2
        apply hw1_ne
        linear_combination hw12 - hw2
      have hr2 : r 2 = 0 := by
        have h2 : w 2 * r 2 = 0 := by simpa [hw0] using hc₁
        exact (mul_eq_zero.mp h2).resolve_left hw2_ne
      have hr1 : 1 - r 1 = 0 := by
        have h1 : w 1 * (1 - r 1) = 0 := by simpa [hw0] using hc₂
        exact (mul_eq_zero.mp h1).resolve_left hw1_ne
      rw [hr2, hr1]
      ring
    · have hdet : w 0 * (r 0 * r 1 * r 2 + (1 - r 0) * (1 - r 1) * (1 - r 2)) = 0 := by
        linear_combination -r 2 * (1 - r 1) * hw + (1 - r 1) * hc₁ + r 2 * hc₂
      have hsum0 : r 0 * r 1 * r 2 + (1 - r 0) * (1 - r 1) * (1 - r 2) = 0 :=
        (mul_eq_zero.mp hdet).resolve_left hw0
      linear_combination hsum0
  · intro hprod
    have hsum0 : r 0 * r 1 * r 2 + (1 - r 0) * (1 - r 1) * (1 - r 2) = 0 := by
      linear_combination hprod
    by_cases hr2 : r 2 = 0
    · have h12 : (1 - r 0) * (1 - r 1) = 0 := by simpa [hr2] using hsum0
      rcases mul_eq_zero.mp h12 with hr0 | hr1
      · refine ⟨![1 - r 1, -1, r 1], ?_, ?_, 1, by simp⟩
        · rw [Fin.sum_univ_three]; simp; ring
        · rw [weightedVSub_lineMap_eq t r _ (by rw [Fin.sum_univ_three]; simp; ring)]
          have hr0' : r 0 = 1 := by linear_combination -hr0
          simp [hr0', hr2]
      · refine ⟨![0, 1, -1], ?_, ?_, 1, one_ne_zero⟩
        · rw [Fin.sum_univ_three]; simp
        · rw [weightedVSub_lineMap_eq t r _ (by rw [Fin.sum_univ_three]; simp)]
          simp [hr1, hr2]
    · by_cases hr1 : 1 - r 1 = 0
      · have hr1' : r 1 = 1 := by linear_combination -hr1
        have h02 : r 0 * r 2 = 0 := by simpa [hr1, hr1'] using hsum0
        have hr0 : r 0 = 0 := (mul_eq_zero.mp h02).resolve_right hr2
        refine ⟨![-r 2, -(1 - r 2), 1], ?_, ?_, 2, one_ne_zero⟩
        · rw [Fin.sum_univ_three]; simp; ring
        · rw [weightedVSub_lineMap_eq t r _ (by rw [Fin.sum_univ_three]; simp; ring)]
          simp [hr0, hr1]
      · have hw : ∑ i : Fin 3,
            (![r 2 * (1 - r 1), -(r 0 * r 2), -((1 - r 0) * (1 - r 1))] : Fin 3 → k) i = 0 := by
          rw [Fin.sum_univ_three]
          simp
          linear_combination -hsum0
        refine ⟨![r 2 * (1 - r 1), -(r 0 * r 2), -((1 - r 0) * (1 - r 1))], hw, ?_,
            0, mul_ne_zero hr2 hr1⟩
        rw [weightedVSub_lineMap_eq t r _ hw]
        dsimp
        module

/-- **Menelaus's theorem** (and its converse) for a triangle, expressed using division. -/
lemma collinear_range_lineMap_iff_prod_div_one_sub_eq_neg_one {t : Triangle k P} {r : Fin 3 → k}
    (hr1 : ∀ i, r i ≠ 1) :
    Collinear k (Set.range fun i : Fin 3 ↦
      AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) ↔
        ∏ i, r i / (1 - r i) = -1 := by
  have hden : ∏ i : Fin 3, (1 - r i) ≠ 0 :=
    Finset.prod_ne_zero_iff.2 fun i _ ↦ sub_ne_zero.2 (hr1 i).symm
  rw [collinear_range_lineMap_iff, Finset.prod_div_distrib, div_eq_iff hden]
  ring_nf

end Field

end Affine.Triangle
