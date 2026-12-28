/-
Copyright (c) 2026 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Analysis.Convex.Exposed
public import Mathlib.Analysis.Convex.StrictConvexSpace

import Mathlib.Algebra.CharP.Invertible
import Mathlib.Analysis.LocallyConvex.Separation

/-! # Extreme points of (strictly convex) sets

This file collects some results of extreme points of (strictly convex) sets.

## Main results

* `disjoint_interior_extremePoints`: the interior and extreme points of a set in a
  nontrivial topological vector space are disjoint.
* `extremePoints_subset_sdiff_interior`: the extreme points of a set `S` in a nontrivial real
  topological vector space are contained in `S \ interior S`.
* `StrictConvex.sdiff_interior_subset_extremePoints`:
  when `C` is a strictly convex set then `C \ interior C ⊆ extremePoints 𝕜 C`.
* `StrictConvex.extremePoints_eq_sdiff_interior`: the extreme points of a strictly convex set `S`
  in a nontrivial real topological vector space are exactly `S \ interior S`.
* `StrictConvex.exposedPoints_eq_extremePoints`: the exposed points of a strictly convex set in a
  real topological vector space are exactly its extreme points.

Corollaries of the above is that, in a nontrivial normed space, the extreme points of the
closed ball is contained in the sphere (see `extremePoints_closedBall_subset_sphere`).
And in a nontrivial strictly convex space, the extreme points of the closed ball is exactly the
sphere (see `StrictConvexSpace.extremePoints_closedBall_eq_sphere`).
-/

public section

open Set Metric

open Filter in
open scoped Topology in
theorem disjoint_interior_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Nontrivial E]
    (S : Set E) : Disjoint (interior S) (extremePoints ℝ S) := by
  refine Set.disjoint_iff.mpr fun x ⟨x_int, x_ext⟩ ↦ ?_
  rw [mem_interior_iff_mem_nhds] at x_int
  have h₁ : ∀ᶠ v in 𝓝[≠] 0, x - v ∈ S :=
    (tendsto_inf_left <| (continuous_sub_left _).tendsto' _ _ (sub_zero _)).eventually x_int
  have h₂ : ∀ᶠ v in 𝓝[≠] 0, x + v ∈ S :=
    (tendsto_inf_left <| (continuous_const_add _).tendsto' _ _ (add_zero _)).eventually x_int
  obtain ⟨v, ⟨hv₁, hv₂⟩, (v_ne : v ≠ 0)⟩ := h₁.and h₂ |>.and eventually_mem_nhdsWithin |>.exists
  have key : x ∈ openSegment ℝ (x - v) (x + v) := mem_openSegment_sub_add _ _
  grind only [x_ext.2 hv₁ hv₂ key]

lemma StrictConvex.sdiff_interior_subset_extremePoints {𝕜 A : Type*} [Semiring 𝕜]
    [PartialOrder 𝕜] [AddCommMonoid A] [Module 𝕜 A] [TopologicalSpace A] {C : Set A}
    (hc : StrictConvex 𝕜 C) : C \ interior C ⊆ extremePoints 𝕜 C := by
  refine fun x hx ↦ ⟨hx.1, fun y hy z hz ⟨a, b, ha, hb, hab, hxab⟩ ↦ ?_⟩
  have hyz : y = z := by
    by_contra
    exact hx.2 <| hxab ▸ hc hy hz this ha hb hab
  rwa [← hyz, ← add_smul, hab, one_smul] at hxab

@[deprecated (since := "2026-06-03")]
alias StrictConvex.diff_interior_subset_extremePoints :=
  StrictConvex.sdiff_interior_subset_extremePoints

/-- In a nontrivial topological `ℝ`-vector space, the extreme points of a set `S` are contained in
`S \ interior S`. -/
theorem extremePoints_subset_sdiff_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Nontrivial E]
    {S : Set E} : extremePoints ℝ S ⊆ S \ interior S :=
  subset_sdiff.mpr ⟨extremePoints_subset, (disjoint_interior_extremePoints S).symm⟩

/-- In a nontrivial topological `ℝ`-vector space, the extreme points of a strictly convex set `S`
are exactly `S \ interior S`. -/
theorem StrictConvex.extremePoints_eq_sdiff_interior {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [Nontrivial E]
    {S : Set E} (hS : StrictConvex ℝ S) : extremePoints ℝ S = S \ interior S :=
  extremePoints_subset_sdiff_interior.antisymm hS.sdiff_interior_subset_extremePoints

@[deprecated (since := "2026-06-03")]
alias StrictConvex.extremePoints_eq_diff_interior := StrictConvex.extremePoints_eq_sdiff_interior

/-- In a topological `ℝ`-vector space, the exposed points of a strictly convex set are exactly its
extreme points. -/
theorem StrictConvex.exposedPoints_eq_extremePoints {E : Type*} [AddCommGroup E] [Module ℝ E]
    [TopologicalSpace E] [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] {S : Set E}
    (hS : StrictConvex ℝ S) : S.exposedPoints ℝ = S.extremePoints ℝ := by
  nontriviality E
  refine exposedPoints_subset_extremePoints.antisymm fun x hx ↦ ?_
  obtain ⟨f, hf⟩ := geometric_hahn_banach_open_point hS.convex.interior isOpen_interior
    fun hi ↦ (disjoint_interior_extremePoints S).ne_of_mem hi hx rfl
  refine ⟨hx.1, f, fun y hy ↦ ?_⟩
  obtain rfl | hyx := eq_or_ne y x
  · simp
  -- the midpoint of `y` and `x` is in the interior, so `f y < f x`
  have := hf _ <| hS hy hx.1 hyx (half_pos one_pos) (half_pos one_pos) (add_halves 1)
  simp only [map_add, map_smul, smul_eq_mul] at this
  constructor <;> [skip; intro] <;> linarith

section Normed
variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

/-- In a nontrivial normed space, the extreme points of the closed ball is contained in
the sphere. -/
theorem extremePoints_closedBall_subset_sphere [Nontrivial A] {x : A} {r : ℝ} :
    extremePoints ℝ (closedBall x r) ⊆ sphere x r := by
  rw [← closedBall_sdiff_ball, ← interior_closedBall' _]
  exact extremePoints_subset_sdiff_interior

/-- In a strictly convex space, the sphere is contained in the extreme points of the closed ball.
In a nontrivial space, they are equal, see `extremePoints_closedBall_eq_sphere`. -/
lemma StrictConvexSpace.sphere_subset_extremePoints_closedBall [StrictConvexSpace ℝ A]
    (a : A) (r : ℝ) : sphere a r ⊆ extremePoints ℝ (closedBall a r) := by
  rcases eq_or_ne r 0 with rfl | hr
  · simp
  intro _ hx
  rw [← frontier_closedBall _ hr, frontier, closure_closedBall] at hx
  exact (strictConvex_closedBall ℝ _ _).sdiff_interior_subset_extremePoints hx

theorem StrictConvexSpace.extremePoints_closedBall_eq_sphere [Nontrivial A] {x : A} {r : ℝ}
    [StrictConvexSpace ℝ A] : extremePoints ℝ (closedBall x r) = sphere x r := by
  rw [(strictConvex_closedBall ℝ x r).extremePoints_eq_sdiff_interior, interior_closedBall',
    closedBall_sdiff_ball]

end Normed

@[simp] lemma Set.extremePoints_Icc {a b : ℝ} (hab : a ≤ b) :
    extremePoints ℝ (Icc a b) = {a, b} := by
  rw [Real.Icc_eq_closedBall, StrictConvexSpace.extremePoints_closedBall_eq_sphere]
  grind [Real.sphere_eq_pair]
