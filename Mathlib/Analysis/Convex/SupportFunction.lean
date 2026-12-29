/-
Copyright (c) 2026 Zhide Duan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhide Duan
-/
module

public import Mathlib.Analysis.Convex.Body
public import Mathlib.Analysis.InnerProductSpace.Defs

import Mathlib.Analysis.InnerProductSpace.Continuous
import Mathlib.Analysis.InnerProductSpace.Projection.Minimal

/-!
# Support functions of convex bodies

This file defines the support function `ConvexBody.supportFunction` of a convex body `K` in a real
inner product space `E`, and establishes its basic algebraic, topological, and metric properties:

* `ConvexBody.exists_mem_supportFunction_eq`: the supremum defining `K.supportFunction u` is
  attained at some `x ∈ K`.
* `ConvexBody.supportFunction_add`, `ConvexBody.supportFunction_smul`, and
  `ConvexBody.supportFunction_smul_right`: additivity with respect to Minkowski sum, equivariance
  under scalar multiplication, and positive homogeneity.
* `ConvexBody.lipschitzWith_supportFunction` and `ConvexBody.continuous_supportFunction`:
  `K.supportFunction` is Lipschitz continuous.
* `ConvexBody.mem_iff_forall_inner_le_supportFunction`: a point `x` lies in `K` iff
  `⟪u, x⟫_ℝ ≤ K.supportFunction u` for every unit vector `u`.
* `ConvexBody.dist_le_iff_forall_abs_supportFunction_sub_le`: for `0 ≤ r`, the Hausdorff distance
  `dist K L ≤ r` iff `|K.supportFunction u - L.supportFunction u| ≤ r` for all unit vectors `u`.
-/

@[expose] public section

noncomputable section

open Metric Set
open scoped NNReal RealInnerProductSpace

namespace ConvexBody

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- The support function of a convex body `K` in a real inner product space, evaluated at `u`. -/
def supportFunction (K : ConvexBody E) (u : E) : ℝ :=
  sSup ((fun x ↦ ⟪u, x⟫) '' (K : Set E))

theorem supportFunction_eq_of_isMaxOn {K : ConvexBody E} {u x : E}
    (hx : x ∈ K) (hm : IsMaxOn (fun y : E ↦ ⟪u, y⟫) (K : Set E) x) :
    K.supportFunction u = ⟪u, x⟫ :=
  (hm.isLUB hx).csSup_eq (K.nonempty.image _)

/-- The supremum defining the support function is attained at some point of the body. -/
theorem exists_mem_supportFunction_eq (K : ConvexBody E) (u : E) :
    ∃ x ∈ K, K.supportFunction u = ⟪u, x⟫ ∧ IsMaxOn (fun y : E ↦ ⟪u, y⟫) (K : Set E) x := by
  have hcont : Continuous (fun y : E ↦ ⟪u, y⟫) := continuous_const.inner continuous_id
  obtain ⟨x, hx, hmax⟩ := K.isCompact.exists_isMaxOn K.nonempty hcont.continuousOn
  exact ⟨x, hx, supportFunction_eq_of_isMaxOn hx hmax, hmax⟩

theorem inner_le_supportFunction {K : ConvexBody E} {x : E} (hx : x ∈ K) (u : E) :
    ⟪u, x⟫ ≤ K.supportFunction u := by
  obtain ⟨_, _, h, hmax⟩ := K.exists_mem_supportFunction_eq u
  exact (hmax hx).trans_eq h.symm

theorem supportFunction_le_iff {K : ConvexBody E} {u : E} {r : ℝ} :
    K.supportFunction u ≤ r ↔ ∀ x ∈ K, ⟪u, x⟫ ≤ r := by
  refine ⟨fun h x hx ↦ (inner_le_supportFunction hx u).trans h, fun h ↦ ?_⟩
  obtain ⟨x, hx, hx', _⟩ := K.exists_mem_supportFunction_eq u
  exact hx'.trans_le (h x hx)

@[simp]
theorem supportFunction_zero_right (K : ConvexBody E) : K.supportFunction 0 = 0 := by
  obtain ⟨_, _, h, _⟩ := K.exists_mem_supportFunction_eq 0
  simpa using h

@[simp]
theorem supportFunction_zero_left (u : E) : (0 : ConvexBody E).supportFunction u = 0 := by
  simp [supportFunction]

theorem supportFunction_mono {K L : ConvexBody E} (h : K ≤ L) (u : E) :
    K.supportFunction u ≤ L.supportFunction u :=
  supportFunction_le_iff.mpr fun _ hx ↦ inner_le_supportFunction (h hx) u

@[simp]
theorem supportFunction_add (K L : ConvexBody E) (u : E) :
    (K + L).supportFunction u = K.supportFunction u + L.supportFunction u := by
  obtain ⟨x, hx, hx', hxmax⟩ := K.exists_mem_supportFunction_eq u
  obtain ⟨y, hy, hy', hymax⟩ := L.exists_mem_supportFunction_eq u
  rw [hx', hy', ← inner_add_right]
  refine supportFunction_eq_of_isMaxOn (x := x + y) (Set.add_mem_add hx hy)
    (isMaxOn_iff.mpr ?_)
  rintro _ ⟨a, ha, b, hb, rfl⟩
  rw [inner_add_right, inner_add_right]
  exact add_le_add (hxmax ha) (hymax hb)

theorem supportFunction_smul_right {K : ConvexBody E} {c : ℝ} (hc : 0 ≤ c) (u : E) :
    K.supportFunction (c • u) = c * K.supportFunction u := by
  obtain ⟨x, hx, hx', hxmax⟩ := K.exists_mem_supportFunction_eq u
  rw [hx', ← real_inner_smul_left]
  refine supportFunction_eq_of_isMaxOn hx (isMaxOn_iff.mpr fun y hy ↦ ?_)
  rw [real_inner_smul_left, real_inner_smul_left]
  exact mul_le_mul_of_nonneg_left (hxmax hy) hc

@[simp]
theorem supportFunction_smul (c : ℝ) (K : ConvexBody E) (u : E) :
    (c • K).supportFunction u = K.supportFunction (c • u) := by
  obtain ⟨x, hx, hx', hxmax⟩ := K.exists_mem_supportFunction_eq (c • u)
  rw [hx', real_inner_smul_left, ← real_inner_smul_right]
  refine supportFunction_eq_of_isMaxOn (Set.smul_mem_smul_set hx) (isMaxOn_iff.mpr ?_)
  rintro _ ⟨y, hy, rfl⟩
  rw [real_inner_smul_right, real_inner_smul_right, ← real_inner_smul_left, ← real_inner_smul_left]
  exact hxmax hy

@[simp]
theorem supportFunction_smul_left (c : ℝ≥0) (K : ConvexBody E) (u : E) :
    (c • K).supportFunction u = c * K.supportFunction u := by
  change ((c : ℝ) • K).supportFunction u = c * K.supportFunction u
  rw [supportFunction_smul, supportFunction_smul_right c.coe_nonneg]

theorem supportFunction_add_right_le (K : ConvexBody E) (u v : E) :
    K.supportFunction (u + v) ≤ K.supportFunction u + K.supportFunction v :=
  supportFunction_le_iff.mpr fun x hx ↦ by
    rw [inner_add_left]
    exact add_le_add (inner_le_supportFunction hx u) (inner_le_supportFunction hx v)

theorem supportFunction_sub_le_mul_dist (K : ConvexBody E) {C : ℝ}
    (hC : ∀ x ∈ K, ‖x‖ ≤ C) (u v : E) :
    K.supportFunction u - K.supportFunction v ≤ C * dist u v := by
  obtain ⟨x, hx, hx', _⟩ := K.exists_mem_supportFunction_eq u
  have h1 : ⟪u - v, x⟫ ≤ ‖u - v‖ * ‖x‖ := real_inner_le_norm (u - v) x
  rw [inner_sub_left, ← dist_eq_norm] at h1
  have h2 : dist u v * ‖x‖ ≤ C * dist u v := by
    rw [mul_comm C]
    exact mul_le_mul_of_nonneg_left (hC x hx) dist_nonneg
  linarith [inner_le_supportFunction hx v]

theorem lipschitzWith_supportFunction (K : ConvexBody E) {C : ℝ≥0}
    (hC : ∀ x ∈ K, ‖x‖ ≤ C) : LipschitzWith C K.supportFunction :=
  LipschitzWith.of_le_add_mul C fun u v ↦
    sub_le_iff_le_add'.mp (K.supportFunction_sub_le_mul_dist hC u v)

theorem continuous_supportFunction (K : ConvexBody E) : Continuous K.supportFunction := by
  obtain ⟨C, hCpos, hC⟩ := K.isBounded.exists_pos_norm_le
  exact (K.lipschitzWith_supportFunction (C := ⟨C, hCpos.le⟩) hC).continuous

private lemma exists_mem_dist_le_of_supportFunction (K : ConvexBody E) {x : E} {r : ℝ}
    (hr : 0 ≤ r) (h : ∀ u : E, ‖u‖ = 1 → ⟪u, x⟫ ≤ K.supportFunction u + r) :
    ∃ y ∈ K, dist x y ≤ r := by
  obtain ⟨y, hy, he⟩ := exists_norm_eq_iInf_of_complete_convex
    K.nonempty K.isCompact.isComplete K.convex x
  refine ⟨y, hy, ?_⟩
  rw [dist_eq_norm]
  by_cases hxy : x - y = 0
  · simpa [hxy] using hr
  have hpos : 0 < ‖x - y‖ := norm_pos_iff.mpr hxy
  let u : E := ‖x - y‖⁻¹ • (x - y)
  have hu : ‖u‖ = 1 := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hpos), inv_mul_cancel₀ hpos.ne']
  have hinner : ⟪u, x - y⟫ = ‖x - y‖ := by
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq]
    field_simp
  have hsupp : K.supportFunction u = ⟪u, y⟫ := by
    refine supportFunction_eq_of_isMaxOn hy (isMaxOn_iff.mpr fun z hz ↦ ?_)
    rw [← sub_nonpos, ← inner_sub_right, real_inner_smul_left]
    exact mul_nonpos_of_nonneg_of_nonpos (inv_nonneg.mpr hpos.le)
      ((norm_eq_iInf_iff_real_inner_le_zero K.convex hy).mp he z hz)
  rw [inner_sub_right] at hinner
  linarith [h u hu]

/-- A point belongs to a convex body `K` if and only if its inner product with every unit vector
is bounded above by `K.supportFunction`. -/
theorem mem_iff_forall_inner_le_supportFunction (K : ConvexBody E) (x : E) :
    x ∈ K ↔ ∀ u : E, ‖u‖ = 1 → ⟪u, x⟫ ≤ K.supportFunction u := by
  refine ⟨fun hx u _ ↦ inner_le_supportFunction hx u, fun h ↦ ?_⟩
  obtain ⟨y, hy, hdist⟩ := exists_mem_dist_le_of_supportFunction K le_rfl (by simpa using h)
  rwa [dist_eq_zero.mp (le_antisymm hdist dist_nonneg)]

theorem le_iff_forall_supportFunction_le (K L : ConvexBody E) :
    K ≤ L ↔ ∀ u : E, ‖u‖ = 1 → K.supportFunction u ≤ L.supportFunction u := by
  refine ⟨fun h u _ ↦ supportFunction_mono h u, fun h x hx ↦ ?_⟩
  rw [mem_iff_forall_inner_le_supportFunction]
  exact fun u hu ↦ (inner_le_supportFunction hx u).trans (h u hu)

theorem ext_supportFunction {K L : ConvexBody E}
    (h : ∀ u : E, ‖u‖ = 1 → K.supportFunction u = L.supportFunction u) : K = L :=
  le_antisymm ((le_iff_forall_supportFunction_le K L).mpr fun u hu ↦ (h u hu).le)
    ((le_iff_forall_supportFunction_le L K).mpr fun u hu ↦ (h u hu).ge)

private lemma supportFunction_sub_le_dist (K L : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    K.supportFunction u - L.supportFunction u ≤ dist K L := by
  obtain ⟨x, hx, hx', _⟩ := K.exists_mem_supportFunction_eq u
  obtain ⟨y, hy, he⟩ := L.isCompact.exists_infDist_eq_dist L.nonempty x
  have hxy : dist x y ≤ dist K L :=
    he.symm.trans_le (infDist_le_hausdorffDist_of_mem hx ConvexBody.hausdorffEDist_ne_top)
  have hcs := real_inner_le_norm u (x - y)
  rw [inner_sub_right, hu, one_mul, ← dist_eq_norm] at hcs
  linarith [inner_le_supportFunction hy u]

/-- The difference of support functions at any unit vector is bounded by the Hausdorff distance. -/
theorem abs_supportFunction_sub_le_dist (K L : ConvexBody E) {u : E} (hu : ‖u‖ = 1) :
    |K.supportFunction u - L.supportFunction u| ≤ dist K L :=
  abs_le.mpr ⟨by linarith [supportFunction_sub_le_dist L K hu, dist_comm K L],
    supportFunction_sub_le_dist K L hu⟩

/-- **Hausdorff distance via support functions**: for `0 ≤ r`, two convex bodies satisfy
`dist K L ≤ r` if and only if their support functions differ by at most `r` on the unit sphere. -/
theorem dist_le_iff_forall_abs_supportFunction_sub_le (K L : ConvexBody E) {r : ℝ} (hr : 0 ≤ r) :
    dist K L ≤ r ↔ ∀ u : E, ‖u‖ = 1 → |K.supportFunction u - L.supportFunction u| ≤ r := by
  refine ⟨fun h _ hu ↦ (abs_supportFunction_sub_le_dist K L hu).trans h, fun h ↦ ?_⟩
  refine hausdorffDist_le_of_mem_dist hr (fun x hx ↦ ?_) (fun x hx ↦ ?_)
  · refine exists_mem_dist_le_of_supportFunction L hr fun u hu ↦ ?_
    linarith [inner_le_supportFunction hx u, (abs_le.mp (h u hu)).2]
  · refine exists_mem_dist_le_of_supportFunction K hr fun u hu ↦ ?_
    linarith [inner_le_supportFunction hx u, (abs_le.mp (h u hu)).1]

end ConvexBody
