/-
Copyright (c) 2026 Chu Zheng. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chu Zheng
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.Analysis.Convex.Between
public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.Menelaus

/-!
# Menelaus' theorem.

This file proves Menelaus' theorem in a `NormedAddTorsor`.

## References

* https://en.wikipedia.org/wiki/Menelaus%27_theorem

-/

public section

open scoped Affine BigOperators Finset

variable {𝕜 V P : Type*} [SeminormedAddCommGroup V] [NormedField 𝕜] [NormedSpace 𝕜 V]

namespace Affine.Triangle

variable [PseudoMetricSpace P] [NormedAddTorsor V P] in
/-- **Menelaus' theorem** for a triangle, expressed in terms of multiplying distances. -/
theorem prod_dist_eq_prod_dist_of_mem_line_of_collinear {t : Triangle 𝕜 P} {p : Fin 3 → P}
    (hp : ∀ i : Fin 3, p i ∈ line[𝕜, t.points (i + 1), t.points (i + 2)])
    (hcol : Collinear 𝕜 {p 0, p 1, p 2}) :
    ∏ i, dist (t.points (i + 1)) (p i) = ∏ i, dist (p i) (t.points (i + 2)) := by
  simp_rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  choose r hr using hp
  have h := (t.prod_eq_neg_prod_one_sub_iff_collinear_of_lineMap hr).mpr hcol
  simp_rw [← hr, dist_lineMap_right, dist_left_lineMap, Finset.prod_mul_distrib, ← norm_prod]
  rw [h, norm_neg]

variable [MetricSpace P] [NormedAddTorsor V P] in
/-- **Menelaus' theorem** for a triangle, expressed using division of distances. -/
theorem prod_dist_div_dist_eq_one_of_mem_line_of_collinear {t : Triangle 𝕜 P} {p : Fin 3 → P}
    (hp0 : ∀ i, p i ≠ t.points (i + 2))
    (hp : ∀ i : Fin 3, p i ∈ line[𝕜, t.points (i + 1), t.points (i + 2)])
    (hcol : Collinear 𝕜 {p 0, p 1, p 2}) :
    ∏ i, dist (t.points (i + 1)) (p i) / dist (p i) (t.points (i + 2)) = 1 := by
  have h := prod_dist_eq_prod_dist_of_mem_line_of_collinear hp hcol
  rw [Finset.prod_div_distrib, h, div_self]
  exact Finset.prod_ne_zero_iff.2 fun i _ ↦ by grind [dist_ne_zero]

section Real

variable {V P : Type*}
variable [SeminormedAddCommGroup V] [NormedSpace ℝ V]
variable [MetricSpace P] [NormedAddTorsor V P]

/-- The converse to **Menelaus' theorem** for a triangle, expressed as an equality of products.
The odd cardinality assumption records that an odd number of the points lie outside the
corresponding closed segments.
-/
theorem collinear_of_prod_dist_eq_prod_dist_of_odd_card
    {t : Triangle ℝ P} {p : Fin 3 → P}
    [DecidablePred fun i ↦ ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))]
    (hp : ∀ i, p i ∈ line[ℝ, t.points (i + 1), t.points (i + 2)])
    (hodd : Odd #{i | ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))})
    (hprod : (∏ i, dist (t.points (i + 1)) (p i)) = ∏ i, dist (p i) (t.points (i + 2))) :
    Collinear ℝ {p 0, p 1, p 2} := by
  simp_rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  choose r hr using hp
  have hside_ne (i : Fin 3) : t.points (i + 1) ≠ t.points (i + 2) := by
    intro h
    have hidx : (i + 1 : Fin 3) ≠ (i + 2 : Fin 3) := by fin_cases i <;> simp
    exact hidx (t.independent.injective h)
  have hsides : ∏ i, dist (t.points (i + 1)) (t.points (i + 2)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ dist_ne_zero.mpr (hside_ne i)
  simp_rw [← hr, dist_left_lineMap, dist_lineMap_right, Finset.prod_mul_distrib, ← norm_prod,
    Real.norm_eq_abs] at hprod
  apply (t.prod_eq_neg_prod_one_sub_iff_collinear_of_lineMap hr).mp
  rcases abs_eq_abs.mp (mul_right_cancel₀ hsides hprod) with heq | heq
  · by_cases hz : ∏ i, r i = 0
    · rw [← heq, hz, neg_zero]
    have hne : ∏ i, r i * (1 - r i) ≠ 0 := by
      rw [Finset.prod_mul_distrib, ← heq]
      exact mul_ne_zero hz hz
    have hneg : ∏ i, r i * (1 - r i) < 0 := by
      apply (Finset.prod_neg_iff_odd_card_neg (Finset.prod_ne_zero_iff.mp hne)).mpr
      convert hodd using 2
      apply Finset.filter_congr
      intro i _
      rw [← hr i, wbtw_lineMap_iff, or_iff_right (hside_ne i), Set.mem_Icc, mul_neg_iff]
      grind
    rw [Finset.prod_mul_distrib, ← heq] at hneg
    exact (not_lt_of_ge (mul_self_nonneg _) hneg).elim
  · exact heq

/-- The converse to **Menelaus' theorem** for a triangle, expressed using division of distances. -/
theorem collinear_of_prod_dist_div_dist_eq_one_of_odd_card
    {t : Triangle ℝ P} {p : Fin 3 → P}
    [DecidablePred fun i ↦ ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))]
    (hp : ∀ i, p i ∈ line[ℝ, t.points (i + 1), t.points (i + 2)])
    (hodd : Odd #{i | ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))})
    (hprod : ∏ i, dist (t.points (i + 1)) (p i) / dist (p i) (t.points (i + 2)) = 1) :
    Collinear ℝ {p 0, p 1, p 2} := by
  rw [Finset.prod_div_distrib] at hprod
  have hprod_ne : (∏ i, dist (p i) (t.points (i + 2))) ≠ 0 := by grind
  exact collinear_of_prod_dist_eq_prod_dist_of_odd_card hp hodd <|
    (div_eq_one_iff_eq hprod_ne).mp hprod

/-- The distance form of the converse to **Menelaus' theorem** is an equivalence when the
points do not coincide with the corresponding second vertex. -/
theorem prod_dist_div_dist_eq_one_iff_collinear_of_mem_line_of_odd_card
    {t : Triangle ℝ P} {p : Fin 3 → P}
    [DecidablePred fun i ↦ ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))]
    (hp0 : ∀ i, p i ≠ t.points (i + 2))
    (hp : ∀ i, p i ∈ line[ℝ, t.points (i + 1), t.points (i + 2)])
    (hodd : Odd #{i | ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))}) :
    (∏ i, dist (t.points (i + 1)) (p i) / dist (p i) (t.points (i + 2)) = 1) ↔
      Collinear ℝ {p 0, p 1, p 2} :=
  ⟨collinear_of_prod_dist_div_dist_eq_one_of_odd_card hp hodd,
    prod_dist_div_dist_eq_one_of_mem_line_of_collinear hp0 hp⟩

/-- The distance form of **Menelaus' theorem**, expressed as an equality of products. -/
theorem prod_dist_eq_prod_dist_iff_collinear_of_mem_line_of_odd_card
    {t : Triangle ℝ P} {p : Fin 3 → P}
    [DecidablePred fun i ↦ ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))]
    (hp : ∀ i, p i ∈ line[ℝ, t.points (i + 1), t.points (i + 2)])
    (hodd : Odd #{i | ¬ Wbtw ℝ (t.points (i + 1)) (p i) (t.points (i + 2))}) :
    (∏ i, dist (t.points (i + 1)) (p i)) =
      (∏ i, dist (p i) (t.points (i + 2))) ↔ Collinear ℝ {p 0, p 1, p 2} :=
  ⟨collinear_of_prod_dist_eq_prod_dist_of_odd_card hp hodd,
    prod_dist_eq_prod_dist_of_mem_line_of_collinear hp⟩

end Real

end Affine.Triangle
