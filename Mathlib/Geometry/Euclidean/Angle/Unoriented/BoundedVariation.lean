/-
Copyright (c) 2026 Gawain E. Kang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gawain E. Kang
-/
module

public import Mathlib.Geometry.Euclidean.Angle.Unoriented.Basic
public import Mathlib.Topology.EMetricSpace.BoundedVariation

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Geometry.Euclidean.Angle.Unoriented.TriangleInequality
import Mathlib.Topology.UniformSpace.HeineCantor

/-!
# Angles along a path of unit vectors

This file bounds the angle between the endpoints of a continuous path of unit vectors by the
length of the path, measured by `eVariationOn`.

## Main results

* `InnerProductGeometry.ofReal_angle_le_eVariationOn`: if `u` is a continuous path of unit
  vectors on `[a, b]`, then `ENNReal.ofReal (angle (u a) (u b)) ≤ eVariationOn u (Icc a b)`.
-/

public section

open Real Set Finset
open scoped RealInnerProductSpace

namespace InnerProductGeometry

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- For unit vectors, `angle x y * ‖x + y‖ ≤ 2 * ‖x - y‖`. -/
private theorem angle_mul_norm_add_le {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    angle x y * ‖x + y‖ ≤ 2 * ‖x - y‖ := by
  obtain ⟨s, hs⟩ : ∃ s, s = angle x y / 2 := ⟨_, rfl⟩
  have hθ : angle x y = 2 * s := by linarith
  have hs0 : 0 ≤ s := by linarith [angle_nonneg x y]
  have hsπ : s ≤ π / 2 := by linarith [angle_le_pi x y]
  have hcos : 0 ≤ cos s := cos_nonneg_of_mem_Icc ⟨by linarith [pi_pos], hsπ⟩
  have hsin : 0 ≤ sin s := sin_nonneg_of_nonneg_of_le_pi hs0 (by linarith [pi_pos])
  have hinner : ⟪x, y⟫ = 2 * cos s ^ 2 - 1 := by
    rw [inner_eq_cos_angle_of_norm_eq_one hx hy, hθ, cos_two_mul]
  have hadd : ‖x + y‖ = 2 * cos s := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_add_sq_real, hx, hy, hinner]
    ring
  have hsub : ‖x - y‖ = 2 * sin s := by
    refine (pow_left_inj₀ (norm_nonneg _) (by positivity) two_ne_zero).1 ?_
    rw [norm_sub_sq_real, hx, hy, hinner]
    linear_combination (-4) * sin_sq_add_cos_sq s
  -- `s * cos s ≤ sin s` on `[0, π / 2]`.
  have key : s * cos s ≤ sin s := by
    rcases hsπ.lt_or_eq with h | h
    · have := le_tan hs0 h
      rwa [tan_eq_sin_div_cos, le_div_iff₀ (cos_pos_of_mem_Ioo ⟨by linarith [pi_pos], h⟩)] at this
    · rw [h, cos_pi_div_two, mul_zero, sin_pi_div_two]
      exact zero_le_one
  rw [hθ, hadd, hsub]
  linarith

/-- **Angle and path length.** If `u` is a continuous path of unit vectors on `[a, b]`, then the
angle between `u a` and `u b` is at most the length `eVariationOn u (Icc a b)` of `u`. -/
theorem ofReal_angle_le_eVariationOn {u : ℝ → E} {a b : ℝ} (hab : a ≤ b)
    (hu : ContinuousOn u (Icc a b)) (hnorm : ∀ x ∈ Icc a b, ‖u x‖ = 1) :
    ENNReal.ofReal (angle (u a) (u b)) ≤ eVariationOn u (Icc a b) := by
  set V := eVariationOn u (Icc a b)
  rcases eq_or_ne V ⊤ with hV | hV
  · simp [hV]
  rw [ENNReal.ofReal_le_iff_le_toReal hV]
  -- Split `[a, b]` into `n` steps on which `u` moves by less than `η`.
  have key : ∀ η, 0 < η → η ≤ 1 → angle (u a) (u b) * (2 - η) ≤ 2 * V.toReal := by
    intro η hη hη1
    obtain ⟨ρ, hρ, hρu⟩ := Metric.uniformContinuousOn_iff.1
      (isCompact_Icc.uniformContinuousOn_of_continuous hu) η hη
    obtain ⟨n, hn⟩ := exists_nat_gt ((b - a) / ρ)
    have hn0 : (0 : ℝ) < n := (div_nonneg (sub_nonneg.2 hab) hρ.le).trans_lt hn
    have hnh : (n : ℝ) * ((b - a) / n) = b - a := by field_simp
    have hh : 0 ≤ (b - a) / n := div_nonneg (sub_nonneg.2 hab) hn0.le
    have hhρ : (b - a) / n < ρ := by
      rw [div_lt_iff₀ hρ] at hn
      rw [div_lt_iff₀ hn0]
      linarith
    set t : ℕ → ℝ := fun i ↦ a + min (i : ℝ) n * ((b - a) / n) with ht_def
    have ht : Monotone t := fun i j hij ↦ by
      simp only [ht_def]
      gcongr
    have htI : ∀ i, t i ∈ Icc a b := fun i ↦ by
      have : min (i : ℝ) n * ((b - a) / n) ≤ n * ((b - a) / n) := by gcongr; exact min_le_right _ _
      simp only [ht_def, Set.mem_Icc]
      constructor <;> nlinarith [le_min (Nat.cast_nonneg (α := ℝ) i) hn0.le]
    have ht0 : t 0 = a := by simp [ht_def]
    have htn : t n = b := by simp only [ht_def, min_self, hnh]; ring
    have hstep : ∀ i, dist (t (i + 1)) (t i) < ρ := fun i ↦ by
      rw [Real.dist_eq]
      rcases lt_or_ge i n with hi | hi
      · have hi' : (i : ℝ) + 1 ≤ n := by exact_mod_cast hi
        have : t (i + 1) - t i = (b - a) / n := by
          simp only [ht_def, Nat.cast_add, Nat.cast_one, min_eq_left hi',
            min_eq_left (by linarith : (i : ℝ) ≤ n)]
          ring
        rwa [this, abs_of_nonneg hh]
      · have hi' : (n : ℝ) ≤ i := by exact_mod_cast hi
        have : t (i + 1) - t i = 0 := by
          simp only [ht_def, Nat.cast_add, Nat.cast_one, min_eq_right hi',
            min_eq_right (by linarith : (n : ℝ) ≤ i + 1)]
          ring
        rwa [this, abs_zero]
    have hloc : ∀ i, angle (u (t i)) (u (t (i + 1))) * (2 - η) ≤
        2 * dist (u (t (i + 1))) (u (t i)) := fun i ↦ by
      have hx := hnorm _ (htI i)
      have hy := hnorm _ (htI (i + 1))
      have h1 := angle_mul_norm_add_le hx hy
      have h2 : ‖u (t (i + 1)) + u (t (i + 1))‖ ≤
          ‖u (t i) + u (t (i + 1))‖ + ‖u (t i) - u (t (i + 1))‖ := by
        calc ‖u (t (i + 1)) + u (t (i + 1))‖
            = ‖(u (t i) + u (t (i + 1))) - (u (t i) - u (t (i + 1)))‖ := by congr 1; abel
          _ ≤ _ := norm_sub_le _ _
      have h3 : ‖u (t (i + 1)) + u (t (i + 1))‖ = 2 := by
        rw [← two_smul ℝ, norm_smul, hy]
        norm_num
      have h4 : ‖u (t i) - u (t (i + 1))‖ < η := by
        rw [← dist_eq_norm, dist_comm]
        exact hρu _ (htI _) _ (htI _) (hstep i)
      rw [dist_eq_norm, norm_sub_rev]
      nlinarith [mul_nonneg (angle_nonneg (u (t i)) (u (t (i + 1))))
        (by linarith : (0 : ℝ) ≤ ‖u (t i) + u (t (i + 1))‖ - (2 - η))]
    have htri : ∀ m, angle (u (t 0)) (u (t m)) ≤
        ∑ i ∈ range m, angle (u (t i)) (u (t (i + 1))) := by
      intro m
      induction m with
      | zero =>
        have : u (t 0) ≠ 0 := norm_ne_zero_iff.1 (by rw [hnorm _ (htI 0)]; norm_num)
        simp [angle_self this]
      | succ m ih =>
        rw [sum_range_succ]
        exact (angle_le_angle_add_angle _ (u (t m)) _).trans (by linarith)
    have hsum : ∑ i ∈ range n, dist (u (t (i + 1))) (u (t i)) ≤ V.toReal := by
      have := ENNReal.toReal_mono hV (eVariationOn.sum_le (f := u) (n := n) ht htI)
      rwa [ENNReal.toReal_sum fun i _ ↦ edist_ne_top _ _, ← sum_congr rfl
        fun i _ ↦ dist_edist (u (t (i + 1))) (u (t i))] at this
    have := htri n
    rw [ht0, htn] at this
    calc angle (u a) (u b) * (2 - η)
        ≤ (∑ i ∈ range n, angle (u (t i)) (u (t (i + 1)))) * (2 - η) := by gcongr; linarith
      _ = ∑ i ∈ range n, angle (u (t i)) (u (t (i + 1))) * (2 - η) := sum_mul ..
      _ ≤ ∑ i ∈ range n, 2 * dist (u (t (i + 1))) (u (t i)) := sum_le_sum fun i _ ↦ hloc i
      _ = 2 * ∑ i ∈ range n, dist (u (t (i + 1))) (u (t i)) := (mul_sum ..).symm
      _ ≤ 2 * V.toReal := by gcongr
  -- Let `η → 0`.
  by_contra! hlt
  have hθ : 0 < angle (u a) (u b) := ENNReal.toReal_nonneg.trans_lt hlt
  have h := key ((angle (u a) (u b) - V.toReal) / angle (u a) (u b))
    (div_pos (by linarith) hθ) ((div_le_one hθ).2 (by linarith [ENNReal.toReal_nonneg (a := V)]))
  have e : angle (u a) (u b) * ((angle (u a) (u b) - V.toReal) / angle (u a) (u b)) =
      angle (u a) (u b) - V.toReal := by field_simp
  nlinarith

end InnerProductGeometry
