/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Covering theorems for Lebesgue measure in one dimension

We have a general theory of covering theorems for doubling measures, developed notably
in `DensityTheorem.lean`. In this file, we expand the API for this theory in one dimension,
by showing that intervals belong to the relevant Vitali (filter) family.
-/

public section

open Set MeasureTheory IsUnifLocDoublingMeasure Filter

open scoped Topology

namespace Real

theorem Icc_mem_vitaliFamily_at_right {x y : ℝ} (hxy : x < y) :
    Icc x y ∈ (vitaliFamily (volume : Measure ℝ) 1).setsAt x := by
  rw [Icc_eq_closedBall]
  refine closedBall_mem_vitaliFamily_of_dist_le_mul _ ?_ (by linarith)
  rw [dist_comm, Real.dist_eq, abs_of_nonneg] <;> linarith

theorem tendsto_Icc_vitaliFamily_right (x : ℝ) :
    Tendsto (fun y => Icc x y) (𝓝[>] x) ((vitaliFamily (volume : Measure ℝ) 1).filterAt x) := by
  refine (VitaliFamily.tendsto_filterAt_iff _).2 ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using Icc_mem_vitaliFamily_at_right hy
  · intro ε εpos
    filter_upwards [Icc_mem_nhdsGT <| show x < x + ε by linarith] with y hy
    rw [closedBall_eq_Icc]
    exact Icc_subset_Icc (by linarith) hy.2

theorem Icc_mem_vitaliFamily_at_left {x y : ℝ} (hxy : x < y) :
    Icc x y ∈ (vitaliFamily (volume : Measure ℝ) 1).setsAt y := by
  rw [Icc_eq_closedBall]
  refine closedBall_mem_vitaliFamily_of_dist_le_mul _ ?_ (by linarith)
  rw [Real.dist_eq, abs_of_nonneg] <;> linarith

theorem tendsto_Icc_vitaliFamily_left (x : ℝ) :
    Tendsto (fun y => Icc y x) (𝓝[<] x) ((vitaliFamily (volume : Measure ℝ) 1).filterAt x) := by
  refine (VitaliFamily.tendsto_filterAt_iff _).2 ⟨?_, ?_⟩
  · filter_upwards [self_mem_nhdsWithin] with y hy using Icc_mem_vitaliFamily_at_left hy
  · intro ε εpos
    filter_upwards [Icc_mem_nhdsLT <| show x - ε < x by linarith] with y hy
    rw [closedBall_eq_Icc]
    exact Icc_subset_Icc hy.1 (by linarith)

/-- The intervals `Icc x y` converge to `x` along the family `VitaliFilterFamily.vitali volume`
as `y` tends to `x` from the right. -/
theorem tendsto_Icc_filterAt_vitali_right (x : ℝ) :
    Tendsto (fun y ↦ Icc x y) (𝓝[>] x)
      ((VitaliFilterFamily.vitali (volume : Measure ℝ)).filterAt x) := by
  simp only [Icc_eq_closedBall]
  refine tendsto_closedBall_filterAt_vitali (K := 1) _ _ _ (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) ?_
  · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  · filter_upwards [self_mem_nhdsWithin] with y hy using half_pos (sub_pos.2 hy)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : x < y)
    rw [one_mul, ← Icc_eq_closedBall]
    exact left_mem_Icc.2 hy.le

/-- The intervals `Icc y x` converge to `x` along the family `VitaliFilterFamily.vitali volume`
as `y` tends to `x` from the left. -/
theorem tendsto_Icc_filterAt_vitali_left (x : ℝ) :
    Tendsto (fun y ↦ Icc y x) (𝓝[<] x)
      ((VitaliFilterFamily.vitali (volume : Measure ℝ)).filterAt x) := by
  simp only [Icc_eq_closedBall]
  refine tendsto_closedBall_filterAt_vitali (K := 1) _ _ _ (tendsto_nhdsWithin_iff.2 ⟨?_, ?_⟩) ?_
  · exact tendsto_nhdsWithin_of_tendsto_nhds (Continuous.tendsto' (by fun_prop) _ _ (by simp))
  · filter_upwards [self_mem_nhdsWithin] with y hy using half_pos (sub_pos.2 hy)
  · filter_upwards [self_mem_nhdsWithin] with y (hy : y < x)
    rw [one_mul, ← Icc_eq_closedBall]
    exact right_mem_Icc.2 hy.le

end Real
