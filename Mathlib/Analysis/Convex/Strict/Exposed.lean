/-
Copyright (c) 2026 Bjørn Solheim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Solheim
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.StrictConvexSpace

import Mathlib.Analysis.Convex.Strict.Extreme
import Mathlib.Analysis.LocallyConvex.Separation

/-!
# Exposed points of strictly convex sets

This file proves that a point of a strictly convex set at which a nonzero continuous linear
functional attains an extremum is an exposed point, and that in a real topological vector space
every non-interior point of a strictly convex set is exposed.

In a real strictly convex normed space it follows that every point of a sphere is an exposed
point of the corresponding closed ball. Furthermore, a point maximizing distance to a fixed center
on any set is exposed. In a nontrivial space, the exposed points of a closed ball are exactly its
sphere.

## Main results

* `StrictConvex.mem_exposedPoints_of_isExtrOn`: a point of a strictly convex set at which a nonzero
  continuous linear functional attains an extremum is an exposed point.
* `StrictConvex.sdiff_interior_subset_exposedPoints`: when `s` is a strictly convex set in a real
  topological vector space, `s \ interior s ⊆ s.exposedPoints ℝ`.
* `StrictConvexSpace.sphere_subset_exposedPoints_closedBall`: every point of a sphere is an exposed
  point of the corresponding closed ball.
* `StrictConvexSpace.mem_exposedPoints_of_isMaxOn_dist`: a point of a set that maximizes distance
  to a fixed center is an exposed point.
* `StrictConvexSpace.exposedPoints_closedBall_eq_sphere`: in a nontrivial space, the exposed points
  of a closed ball are exactly its sphere.
-/

public section

open Set Metric

/-- If a nonzero continuous linear functional attains an extremum on a strictly convex set `s`
at a point `y`, then `y` is exposed in `s`. -/
theorem StrictConvex.mem_exposedPoints_of_isExtrOn {𝕜 E : Type*} [Field 𝕜] [LinearOrder 𝕜]
    [IsStrictOrderedRing 𝕜] [TopologicalSpace 𝕜] [OrderTopology 𝕜] [AddCommGroup E] [Module 𝕜 E]
    [TopologicalSpace E] [ContinuousAdd E] [ContinuousSMul 𝕜 E] {s : Set E}
    (hs : StrictConvex 𝕜 s) {f : StrongDual 𝕜 E} (hf : f ≠ 0) {y : E} (hy : y ∈ s)
    (h : IsExtrOn f s y) : y ∈ s.exposedPoints 𝕜 := by
  wlog hmax : IsMaxOn f s y generalizing f
  · exact this (neg_ne_zero.mpr hf) h.neg (h.resolve_right hmax).neg
  refine ⟨hy, f, fun x hx ↦ ⟨hmax hx, fun hxy ↦ ?_⟩⟩
  by_contra hne
  -- otherwise `f` is also maximal at the midpoint of `x` and `y`, an interior point of `s`
  -- contradicting the fact that `f` is an open map
  suffices hfm : f ((1 / 2 : 𝕜) • x + (1 / 2 : 𝕜) • y) = f y by
    apply hmax.congr (eqOn_refl f s) hfm.symm |>.isLocalMaxOn.notMem_interior_of_isOpenMap
      (f.isOpenMap_of_ne_zero hf) <| hs hx hy hne ?_ ?_ ?_
    all_goals grind
  simp [(hmax hx).antisymm hxy]
  ring

/-- In a topological `ℝ`-vector space, non-interior points of a strictly convex set are exposed. -/
theorem StrictConvex.sdiff_interior_subset_exposedPoints {E : Type*} [TopologicalSpace E]
    [AddCommGroup E] [Module ℝ E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {s : Set E}
    (hs : StrictConvex ℝ s) : s \ interior s ⊆ s.exposedPoints ℝ := by
  rintro x ⟨hxs, hxi⟩
  obtain hi | hi := (interior s).eq_empty_or_nonempty
  · refine ⟨hxs, 0, fun y hy ↦ ⟨le_rfl, fun _ ↦ ?_⟩⟩
    by_contra hyx
    simpa [hi] using hs hy hxs hyx (half_pos one_pos) (half_pos one_pos) (add_halves 1)
  · obtain ⟨f, hf, hfx⟩ := geometric_hahn_banach_of_nonempty_interior_point hs.convex hxi hi
    exact hs.mem_exposedPoints_of_isExtrOn hf hxs (IsMaxOn.isExtrOn hfx)

namespace StrictConvexSpace

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [StrictConvexSpace ℝ E]

/-- In a real strictly convex normed space, every point of a sphere is an exposed point of the
corresponding closed ball. -/
theorem sphere_subset_exposedPoints_closedBall (z : E) (r : ℝ) :
    sphere z r ⊆ (closedBall z r).exposedPoints ℝ := by
  intro y hy
  obtain rfl | hr := eq_or_ne r 0
  · simp_all [exposedPoints]
  rw [← frontier_closedBall _ hr, frontier, closure_closedBall] at hy
  exact (strictConvex_closedBall ℝ z r).sdiff_interior_subset_exposedPoints hy

/-- In a real strictly convex normed space, a point `y ∈ S` that maximizes distance
to a fixed center `z` is an exposed point of `S`. -/
theorem mem_exposedPoints_of_isMaxOn_dist {S : Set E} {z y : E} (hy : y ∈ S)
    (h : IsMaxOn (fun x ↦ dist x z) S y) : y ∈ S.exposedPoints ℝ := by
  obtain ⟨_, f, hf⟩ := sphere_subset_exposedPoints_closedBall z (dist y z) (mem_sphere.mpr rfl)
  exact ⟨hy, f, fun x hx ↦ hf x (mem_closedBall.2 (h hx))⟩

/-- In a nontrivial real strictly convex normed space, the exposed points of a closed ball
are exactly its sphere. -/
theorem exposedPoints_closedBall_eq_sphere [Nontrivial E] {z : E} {r : ℝ} :
    (closedBall z r).exposedPoints ℝ = sphere z r :=
  subset_antisymm
    (exposedPoints_subset_extremePoints.trans extremePoints_closedBall_subset_sphere)
    (sphere_subset_exposedPoints_closedBall z r)

end StrictConvexSpace
