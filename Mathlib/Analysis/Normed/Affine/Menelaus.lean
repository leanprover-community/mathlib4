/-
Copyright (c) 2026 Changrui Yao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changrui Yao
-/
module

public import Mathlib.Analysis.Normed.Affine.AddTorsor
public import Mathlib.LinearAlgebra.AffineSpace.Menelaus

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Menelaus's theorem.

This file proves versions of Menelaus's theorem in a `NormedAddTorsor`, complementing
`Mathlib.Analysis.Normed.Affine.Ceva`.

## References

* {url}`https://en.wikipedia.org/wiki/Menelaus%27s_theorem`
-/

public section

open scoped Affine

variable {𝕜 V P : Type*} [SeminormedAddCommGroup V] [NormedField 𝕜] [NormedSpace 𝕜 V]

namespace Affine.Triangle

variable [PseudoMetricSpace P] [NormedAddTorsor V P] in
/-- **Menelaus's theorem** for a triangle, expressed in terms of multiplying distances. -/
lemma prod_dist_eq_prod_dist_of_mem_line_of_collinear {t : Triangle 𝕜 P} {p : Fin 3 → P}
    (hp : ∀ i : Fin 3, p i ∈ line[𝕜, t.points (i + 1), t.points (i + 2)])
    (hcol : Collinear 𝕜 (Set.range p)) :
    ∏ i, dist (t.points (i + 1)) (p i) = ∏ i, dist (p i) (t.points (i + 2)) := by
  simp_rw [mem_affineSpan_pair_iff_exists_lineMap_eq] at hp
  choose r hr using hp
  have hcol' : Collinear 𝕜 (Set.range fun i : Fin 3 ↦
      AffineMap.lineMap (t.points (i + 1)) (t.points (i + 2)) (r i)) := by
    simpa only [hr] using hcol
  have hprod := collinear_range_lineMap_iff.1 hcol'
  simp_rw [← hr, dist_lineMap_right, dist_left_lineMap, Finset.prod_mul_distrib, ← norm_prod,
    hprod, norm_neg]

variable [MetricSpace P] [NormedAddTorsor V P] in
/-- **Menelaus's theorem** for a triangle, expressed using division of distances. -/
lemma prod_dist_div_dist_eq_one_of_mem_line_of_collinear {t : Triangle 𝕜 P} {p : Fin 3 → P}
    (hp0 : ∀ i, p i ≠ t.points (i + 2))
    (hp : ∀ i : Fin 3, p i ∈ line[𝕜, t.points (i + 1), t.points (i + 2)])
    (hcol : Collinear 𝕜 (Set.range p)) :
    ∏ i, dist (t.points (i + 1)) (p i) / dist (p i) (t.points (i + 2)) = 1 := by
  have aux (i) : dist (p i) (t.points (i + 2)) ≠ 0 := by simpa using hp0 i
  have key := prod_dist_eq_prod_dist_of_mem_line_of_collinear hp hcol
  rw [Fin.prod_univ_three] at key ⊢
  rw [Fin.prod_univ_three] at key
  have := aux 0
  have := aux 1
  have := aux 2
  field_simp
  exact key

end Affine.Triangle
