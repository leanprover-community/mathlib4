/-
Copyright (c) 2026 Bjørn Solheim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Solheim
-/
module

public import Mathlib.Analysis.Convex.Cone.Basic
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.LinearAlgebra.FiniteDimensional.Defs

import Mathlib.Analysis.Convex.Cone.Dual
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Normed.Operator.Bilinear
import Mathlib.Analysis.Normed.Operator.Completeness
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module

/-!
# Bases of cones

A *base* of a cone `C` is a convex set `B ⊆ C` such that every nonzero element of `C` is a
positive multiple of exactly one element of `B`. We do not define bases in general. Instead we
study the sets `↑C ∩ f ⁻¹' {1}` cut out by a linear functional `f`, which are bases of `C`
exactly when `f` is positive on the nonzero elements of `C`.

A functional that is nonnegative on `C` is an element of the dual cone of `C`. A `ProperCone` is a
closed convex cone containing zero, and such a cone `C` is salient (`C.IsPointed`) if it contains
no lines through the origin. The classical results proved here are that a closed salient cone in a
separable normed space has a base of this form, and that in a finite-dimensional space such a base
is compact.

## Main results

* `PointedCone.existsUnique_smul_mem_inter_preimage_one`: the set `↑C ∩ f ⁻¹' {1}` contains
  exactly one positive multiple of each `x ∈ C` with `0 < f x`. In particular it is a base of `C`
  if `f` is positive on the nonzero elements of `C`.
* `ProperCone.exists_forall_pos_of_isPointed`: a closed salient cone in a separable normed space
  admits a continuous linear functional that is positive on its nonzero elements.
* `ProperCone.isPointed_iff_exists_forall_pos`: a closed cone in a finite-dimensional space is
  salient if and only if some continuous linear functional is positive on its nonzero elements.
* `ProperCone.exists_pos_forall_mul_norm_le`: on a closed cone in a finite-dimensional normed
  space, a continuous linear functional that is positive on the nonzero elements of the cone is
  bounded below by a positive multiple of the norm.
* `ProperCone.isCompact_inter_preimage_Iic`, `ProperCone.isCompact_inter_preimage_singleton`: in a
  closed cone in a finite-dimensional space, the sublevel sets and the level sets of a continuous
  linear functional that is positive on the nonzero elements of the cone are compact. In
  particular the base `↑C ∩ f ⁻¹' {1}` is compact.

## Implementation notes

In an infinite-dimensional separable normed space the base `↑C ∩ f ⁻¹' {1}` need not be compact,
and `f` need not be bounded below by a positive multiple of the norm on `C`.
-/

open Set Metric TopologicalSpace

public section

section Base

variable {𝕜 E F : Type*} [Field 𝕜] [LinearOrder 𝕜] [IsStrictOrderedRing 𝕜]
  [AddCommGroup E] [Module 𝕜 E] [FunLike F E 𝕜] [LinearMapClass F 𝕜 E 𝕜]

/-- The set `↑C ∩ f ⁻¹' {1}` contains exactly one positive multiple of each element of the cone
`C` at which the linear functional `f` is positive. In particular it is a base of `C` if `f` is
positive on the nonzero elements of `C`. -/
theorem PointedCone.existsUnique_smul_mem_inter_preimage_one (C : PointedCone 𝕜 E) {f : F}
    {x : E} (hx : x ∈ C) (hfx : 0 < f x) : ∃! t : 𝕜, 0 < t ∧ t • x ∈ (C : Set E) ∩ f ⁻¹' {1} := by
  refine ⟨(f x)⁻¹, ⟨inv_pos.mpr hfx, C.smul_mem (inv_pos.mpr hfx).le hx, ?_⟩, fun t ⟨_, _, ht⟩ ↦ ?_⟩
  · simp [hfx.ne']
  · rw [mem_preimage, mem_singleton_iff, map_smul, smul_eq_mul] at ht
    exact eq_inv_of_mul_eq_one_left ht

end Base

section Separable

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [SeparableSpace E]

/-- A closed salient cone in a separable normed space admits a continuous linear functional that
is positive on its nonzero elements. -/
theorem ProperCone.exists_forall_pos_of_isPointed (C : ProperCone ℝ E) (hC : C.IsPointed) :
    ∃ f : StrongDual ℝ E, ∀ x ∈ C, x ≠ 0 → 0 < f x := by
  -- Countably many functionals that are nonnegative on `C` suffice to detect its nonzero elements.
  let D := {g : StrongDual ℝ E | ∀ y ∈ C, 0 ≤ g y}
  obtain ⟨T, hT, hTU⟩ := isOpen_iUnion_countable (fun g : D ↦ {y : E | 0 < g.val y})
    fun g ↦ isOpen_lt continuous_const g.val.continuous
  have := hT.toEncodable
  let φ : T → StrongDual ℝ E := fun g ↦ g.val.val
  -- Take a convergent positive combination of them.
  let w : T → ℝ := fun g ↦ (1 / 2) ^ Encodable.encode g / (1 + ‖φ g‖)
  have hw : ∀ g, 0 < w g := fun g ↦ by positivity
  have hsum : Summable fun g ↦ w g • φ g := by
    refine .of_norm_bounded summable_geometric_two_encode fun g ↦ ?_
    rw [norm_smul, Real.norm_of_nonneg (hw g).le, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    gcongr
    exact le_add_of_nonneg_left zero_le_one
  refine ⟨∑' g, w g • φ g, fun x hx hx0 ↦ ?_⟩
  have hsx := (ContinuousLinearMap.apply ℝ ℝ x).hasSum hsum.hasSum
  obtain ⟨g, hgC, hg⟩ := C.hyperplane_separation_point (fun hnx ↦ hx0 (hC x hx hnx))
  have hxU : x ∈ ⋃ g : D, {y : E | 0 < g.val y} := mem_iUnion.mpr ⟨⟨g, hgC⟩, by simpa using hg⟩
  rw [← hTU] at hxU
  obtain ⟨g', hg'T, hg'x⟩ := mem_iUnion₂.mp hxU
  exact hasSum_lt (fun g ↦ mul_nonneg (hw g).le (g.val.property x hx))
    (mul_pos (hw ⟨g', hg'T⟩) hg'x) hasSum_zero hsx

end Separable

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

/-- On a closed cone in a finite-dimensional normed space, a continuous linear functional that is
positive on the nonzero elements of the cone is bounded below by a positive multiple of the
norm. -/
theorem ProperCone.exists_pos_forall_mul_norm_le (C : ProperCone ℝ E) {f : StrongDual ℝ E}
    (hf : ∀ x ∈ C, x ≠ 0 → 0 < f x) : ∃ c : ℝ, 0 < c ∧ ∀ x ∈ C, c * ‖x‖ ≤ f x := by
  obtain ⟨c, hc, hle⟩ := ((isCompact_sphere (0 : E) 1).inter_left C.isClosed).exists_forall_le'
    f.continuous.continuousOn (a := 0) fun y hy ↦ hf y hy.1 (ne_of_mem_sphere hy.2 one_ne_zero)
  refine ⟨c, hc, fun x hx ↦ ?_⟩
  obtain rfl | hx0 := eq_or_ne x 0
  · simp
  have h0 : 0 < ‖x‖ := norm_pos_iff.mpr hx0
  have h := hle (‖x‖⁻¹ • x) ⟨C.smul_mem hx (inv_nonneg.mpr h0.le), by simp [norm_smul, h0.ne']⟩
  rwa [map_smul, smul_eq_mul, ← div_eq_inv_mul, le_div_iff₀ h0] at h

end Normed

section FiniteDimensional

variable {E : Type*} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
  [IsTopologicalAddGroup E] [ContinuousSMul ℝ E] [FiniteDimensional ℝ E]

/-- A closed cone in a finite-dimensional space is salient if and only if some continuous linear
functional is positive on its nonzero elements. -/
theorem ProperCone.isPointed_iff_exists_forall_pos (C : ProperCone ℝ E) :
    C.IsPointed ↔ ∃ f : StrongDual ℝ E, ∀ x ∈ C, x ≠ 0 → 0 < f x := by
  refine ⟨fun hC ↦ ?_, fun ⟨f, hf⟩ ↦ PointedCone.isPointed_of_forall_pos (C : PointedCone ℝ E) hf⟩
  have := C.t2Space_of_isPointed hC
  have := isNormableSpace_of_finiteDimensional (𝕜 := ℝ) (E := E)
  let : SeminormedAddCommGroup E := IsNormableSpace.toSeminormedAddCommGroup ℝ E
  let : NormedSpace ℝ E := IsNormableSpace.toNormedSpace ℝ E
  let : NormedAddCommGroup E := { ‹SeminormedAddCommGroup E›,
    MetricSpace.ofT0PseudoMetricSpace E with }
  exact C.exists_forall_pos_of_isPointed hC

/-- In a closed cone in a finite-dimensional space, the sublevel sets of a continuous linear
functional that is positive on the nonzero elements of the cone are compact. -/
theorem ProperCone.isCompact_inter_preimage_Iic (C : ProperCone ℝ E) {f : StrongDual ℝ E}
    (hf : ∀ x ∈ C, x ≠ 0 → 0 < f x) (a : ℝ) : IsCompact ((C : Set E) ∩ f ⁻¹' Iic a) := by
  have := C.t2Space_of_isPointed (PointedCone.isPointed_of_forall_pos (C : PointedCone ℝ E) hf)
  have := isNormableSpace_of_finiteDimensional (𝕜 := ℝ) (E := E)
  let : SeminormedAddCommGroup E := IsNormableSpace.toSeminormedAddCommGroup ℝ E
  let : NormedSpace ℝ E := IsNormableSpace.toNormedSpace ℝ E
  let : NormedAddCommGroup E := { ‹SeminormedAddCommGroup E›,
    MetricSpace.ofT0PseudoMetricSpace E with }
  obtain ⟨c, hc, hle⟩ := C.exists_pos_forall_mul_norm_le hf
  refine (isCompact_closedBall (0 : E) (a / c)).of_isClosed_subset
    (C.isClosed.inter (isClosed_Iic.preimage f.continuous)) ?_
  rintro x ⟨hx, hxa : f x ≤ a⟩
  simpa [le_div_iff₀ hc, mul_comm] using (hle x hx).trans hxa

/-- In a closed cone in a finite-dimensional space, the level sets of a continuous linear
functional that is positive on the nonzero elements of the cone are compact. -/
theorem ProperCone.isCompact_inter_preimage_singleton (C : ProperCone ℝ E) {f : StrongDual ℝ E}
    (hf : ∀ x ∈ C, x ≠ 0 → 0 < f x) (a : ℝ) : IsCompact ((C : Set E) ∩ f ⁻¹' {a}) := by
  rw [← Icc_self a, ← Iic_inter_Ici, preimage_inter, ← inter_assoc]
  exact (C.isCompact_inter_preimage_Iic hf a).inter_right (isClosed_Ici.preimage f.continuous)

end FiniteDimensional
