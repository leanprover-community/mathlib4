/-
Copyright (c) 2026 Changrui Yao. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Changrui Yao
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Ford circles and Ford's theorem.

This file defines Ford circles in `EuclideanSpace ℝ (Fin 2)` and proves Ford's theorem
characterizing when two Ford circles are externally tangent
(`EuclideanGeometry.Sphere.IsExtTangent`).

## Main definitions

* `EuclideanGeometry.Sphere.ford`: the Ford circle `C(p / q)` centered at `(p / q, 1 / (2 q²))`
  with radius `1 / (2 q²)`.
* `EuclideanGeometry.Sphere.fordRat`: the Ford circle associated to `x : ℚ` via its canonical
  reduced numerator and denominator.

## Main results

* `EuclideanGeometry.Sphere.disjoint_ball_ford`: any two distinct Ford circles have disjoint open
  interiors.
* `EuclideanGeometry.Sphere.isExtTangent_ford_iff`: **Ford's theorem** for integer fractions
  (`0 < q`, `0 < s`).
* `EuclideanGeometry.Sphere.isExtTangent_fordRat_iff`: **Ford's theorem** for rational numbers.

## References

* L. R. Ford, *Fractions*, Amer. Math. Monthly 45 (1938), no. 9, 586–601.
* {url}`https://en.wikipedia.org/wiki/Ford_circle`
-/

@[expose] public section

noncomputable section

namespace EuclideanGeometry.Sphere

/-- The **Ford circle** `C(p / q)` in `EuclideanSpace ℝ (Fin 2)`, centered at
`(p / q, 1 / (2 q²))` with radius `1 / (2 q²)`. -/
def ford (p q : ℤ) : Sphere (EuclideanSpace ℝ (Fin 2)) where
  center := WithLp.toLp 2 ![(p : ℝ) / (q : ℝ), 1 / (2 * (q : ℝ) ^ 2)]
  radius := 1 / (2 * (q : ℝ) ^ 2)

/-- The **Ford circle** associated to a rational number `x : ℚ` via its reduced numerator and
denominator. -/
def fordRat (x : ℚ) : Sphere (EuclideanSpace ℝ (Fin 2)) :=
  ford x.num x.den

@[simp]
lemma ford_radius (p q : ℤ) : (ford p q).radius = 1 / (2 * (q : ℝ) ^ 2) := rfl

lemma ford_radius_nonneg (p q : ℤ) : 0 ≤ (ford p q).radius := by
  rw [ford_radius]
  positivity

lemma ford_radius_pos {p q : ℤ} (hq : q ≠ 0) : 0 < (ford p q).radius := by
  rw [ford_radius]
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  positivity

private lemma dist_sq_toLp_fin2 (x₁ y₁ x₂ y₂ : ℝ) :
    dist (WithLp.toLp 2 ![x₁, y₁]) (WithLp.toLp 2 ![x₂, y₂]) ^ 2 =
      (x₁ - x₂) ^ 2 + (y₁ - y₂) ^ 2 := by
  rw [EuclideanSpace.dist_sq_eq, Fin.sum_univ_two]
  simp [Real.dist_eq, sq_abs]

/-- Every Ford circle `C(p / q)` (`q ≠ 0`) touches the horizontal axis at `(p / q, 0)`. -/
lemma mem_ford_xAxis {p q : ℤ} (hq : q ≠ 0) :
    WithLp.toLp 2 ![(p : ℝ) / (q : ℝ), 0] ∈ ford p q := by
  rw [mem_sphere, ← sq_eq_sq₀ dist_nonneg (ford_radius_nonneg p q)]
  dsimp [ford]
  rw [dist_sq_toLp_fin2]
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  field_simp [hqR]
  ring

/-- Fundamental algebraic identity of L. R. Ford (1938) for two Ford circles (`q ≠ 0`, `s ≠ 0`):
`dist(c₁, c₂)² - (r₁ + r₂)² = ((p * s - q * r)² - 1) / (q² * s²)`. -/
lemma dist_center_ford_sq_sub_radius_add_sq {p q r s : ℤ} (hq : q ≠ 0) (hs : s ≠ 0) :
    dist (ford p q).center (ford r s).center ^ 2 -
        ((ford p q).radius + (ford r s).radius) ^ 2 =
      (((p * s - q * r : ℤ) : ℝ) ^ 2 - 1) / ((q : ℝ) ^ 2 * (s : ℝ) ^ 2) := by
  have hqR : (q : ℝ) ≠ 0 := Int.cast_ne_zero.2 hq
  have hsR : (s : ℝ) ≠ 0 := Int.cast_ne_zero.2 hs
  dsimp [ford]
  rw [dist_sq_toLp_fin2]
  push_cast
  field_simp [hqR, hsR]
  ring

/-- Any two distinct Ford circles (`p * s ≠ q * r`) satisfy `r₁ + r₂ ≤ dist c₁ c₂`. -/
lemma radius_add_le_dist_center_ford {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (hne : p * s ≠ q * r) :
    (ford p q).radius + (ford r s).radius ≤ dist (ford p q).center (ford r s).center := by
  have hr_nonneg : 0 ≤ (ford p q).radius + (ford r s).radius :=
    add_nonneg (ford_radius_nonneg p q) (ford_radius_nonneg r s)
  rw [← sq_le_sq₀ hr_nonneg dist_nonneg, ← sub_nonneg,
    dist_center_ford_sq_sub_radius_add_sq hq.ne' hs.ne']
  have hone_le_int : (1 : ℤ) ≤ (p * s - q * r) ^ 2 := by
    have habs : 1 ≤ |p * s - q * r| := Int.one_le_abs (sub_ne_zero.2 hne)
    nlinarith [sq_abs (p * s - q * r)]
  have hone_le_real : (1 : ℝ) ≤ ((p * s - q * r : ℤ) : ℝ) ^ 2 := by
    exact_mod_cast hone_le_int
  have hden : (0 : ℝ) < (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := Int.cast_pos.2 hq
    have : (0 : ℝ) < s := Int.cast_pos.2 hs
    positivity
  exact div_nonneg (sub_nonneg.2 hone_le_real) hden.le

/-- Any two distinct Ford circles have disjoint open disks. -/
lemma disjoint_ball_ford {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s) (hne : p * s ≠ q * r) :
    Disjoint (Metric.ball (ford p q).center (ford p q).radius)
      (Metric.ball (ford r s).center (ford r s).radius) := by
  rw [Set.disjoint_left]
  intro y hy₁ hy₂
  rw [Metric.mem_ball] at hy₁ hy₂
  have hle := radius_add_le_dist_center_ford hq hs hne
  have htri : dist (ford p q).center (ford r s).center ≤
      dist y (ford p q).center + dist y (ford r s).center := by
    simpa [dist_comm] using dist_triangle (ford p q).center y (ford r s).center
  linarith

/-- **Ford's theorem** for integer fractions (`0 < q`, `0 < s`):
the Ford circles `C(p / q)` and `C(r / s)` are externally tangent if and only if
`|p * s - q * r| = 1`. -/
theorem isExtTangent_ford_iff {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s) :
    (ford p q).IsExtTangent (ford r s) ↔ |p * s - q * r| = 1 := by
  have hr₁ : 0 ≤ (ford p q).radius := ford_radius_nonneg p q
  have hr₂ : 0 ≤ (ford r s).radius := ford_radius_nonneg r s
  have hden : (0 : ℝ) < (q : ℝ) ^ 2 * (s : ℝ) ^ 2 := by
    have : (0 : ℝ) < q := Int.cast_pos.2 hq
    have : (0 : ℝ) < s := Int.cast_pos.2 hs
    positivity
  rw [isExtTangent_iff_dist_center]
  simp only [hr₁, hr₂, and_true]
  rw [← sq_eq_sq₀ dist_nonneg (add_nonneg hr₁ hr₂), ← sub_eq_zero,
    dist_center_ford_sq_sub_radius_add_sq hq.ne' hs.ne', div_eq_zero_iff]
  simp only [hden.ne', or_false, sub_eq_zero]
  norm_cast
  rw [sq_eq_one_iff, abs_eq (by norm_num : (0 : ℤ) ≤ 1)]

/-- If two Ford circles `C(p / q)` and `C(r / s)` (`0 < q`, `0 < s`) are externally tangent,
then both fractions are automatically in lowest terms. -/
lemma isCoprime_of_isExtTangent_ford {p q r s : ℤ} (hq : 0 < q) (hs : 0 < s)
    (h : (ford p q).IsExtTangent (ford r s)) : IsCoprime p q ∧ IsCoprime r s := by
  rw [isExtTangent_ford_iff hq hs, abs_eq (by norm_num : (0 : ℤ) ≤ 1)] at h
  rcases h with h1 | h1
  · exact ⟨⟨s, -r, by linarith⟩, ⟨-q, p, by linarith⟩⟩
  · exact ⟨⟨-s, r, by linarith⟩, ⟨q, -p, by linarith⟩⟩

/-- **Ford's theorem** for rational numbers `x, y : ℚ`. -/
theorem isExtTangent_fordRat_iff (x y : ℚ) :
    (fordRat x).IsExtTangent (fordRat y) ↔
      |x.num * (y.den : ℤ) - (x.den : ℤ) * y.num| = 1 :=
  isExtTangent_ford_iff (Int.natCast_pos.2 x.den_pos) (Int.natCast_pos.2 y.den_pos)

/-- Distinct rational numbers have disjoint open Ford disks. -/
lemma disjoint_ball_fordRat {x y : ℚ} (hxy : x ≠ y) :
    Disjoint (Metric.ball (fordRat x).center (fordRat x).radius)
      (Metric.ball (fordRat y).center (fordRat y).radius) := by
  refine disjoint_ball_ford (Int.natCast_pos.2 x.den_pos) (Int.natCast_pos.2 y.den_pos) ?_
  intro heq
  apply hxy
  rw [← Rat.num_div_den x, ← Rat.num_div_den y]
  have hx0 : (x.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 x.den_ne_zero
  have hy0 : (y.den : ℚ) ≠ 0 := Nat.cast_ne_zero.2 y.den_ne_zero
  rw [div_eq_div_iff hx0 hy0]
  have heq' : x.num * (y.den : ℤ) = y.num * (x.den : ℤ) := by linarith
  exact_mod_cast heq'

end EuclideanGeometry.Sphere
