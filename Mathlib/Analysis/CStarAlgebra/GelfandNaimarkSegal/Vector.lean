/-
Copyright (c) 2025 Gregory Wickham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory Wickham
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal.Hom
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-!
# The GNS (Gelfand-Naimark-Segal) Construction of the Vector

This file (to-do: fill in this description)

## Main results

* `f.GNSvec` : a vector associated to the GNS representation that has certain desirable properties

## TODO

* Explicitly define the unital case.
* Prove that a ↦ ⟨(f.gns(NonUnital)StarAlgHom a) \* ζ, ζ⟩ is a state on `A` for both unital and
  non-unital cases.
-/

@[expose] public section
open Filter Topology CStarAlgebra Metric Set Filter.Eventually UniformSpace UniformSpace.Completion
open Function ComplexOrder Complex InnerProductSpace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] (f : A →ₚ[ℂ] ℂ)

namespace CStarAlgebra

/--
This is the set of non-negative elements of a C⋆-algebra that are contained in the closed unit ball.
This set is in contained in `approximateUnit A` and its elements have various nice properties of
which simp and grind make susbstantial use.
-/
abbrev unitInterval (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A] :=
  {a : A | 0 ≤ a ∧ ‖a‖ ≤ 1}

@[simp, grind →]
lemma unitInterval.nonneg (a : A) (ha : a ∈ unitInterval A := by grind) : 0 ≤ a :=
  (Set.mem_ofPred.mp ha).1

@[simp, grind →]
lemma unitInterval.inUnitBall (a : A) (ha : a ∈ unitInterval A := by grind) :
    ‖a‖ ≤ 1 :=
  (Set.mem_ofPred.mp ha).2

@[simp, grind .]
lemma unitInterval_mem_approximateUnit (A : Type*) [NonUnitalCStarAlgebra A]
  [PartialOrder A] [StarOrderedRing A] :
    unitInterval A ∈ approximateUnit A := by
  apply (HasBasis.mem_iff' (hasBasis_approximateUnit A) (t := unitInterval A)).mpr
  use 0
  rw [← Set.ofPred_and]
  simp

variable [StarOrderedRing A]

@[simp, grind →]
lemma unitInterval.IsSelfAdjoint (a : A) (ha : a ∈ unitInterval A := by grind) :
    IsSelfAdjoint a :=
  IsSelfAdjoint.of_nonneg (unitInterval.nonneg a ha)

@[simp, grind →]
lemma unitInterval.star_eq (a : A) (ha : a ∈ unitInterval A := by grind) :
    star a = a :=
  unitInterval.IsSelfAdjoint a ha

end CStarAlgebra

variable [StarOrderedRing A]

private
lemma aux (x : A) (hyp : x ∈ unitInterval A := by grind) : ‖f‖ - f x = ‖f x - ‖f‖‖ := by
    have := (PositiveLinearMap.id ℂ ℂ).ofSelfAdjointNonneg_eq_norm
      ((‖f‖ - ‖f x‖) : ℂ) (IsSelfAdjoint.sub (by simp [IsSelfAdjoint]) (by simp [IsSelfAdjoint]))
      (by simp [f.unitBallBoundedByOpNorm x (unitInterval.inUnitBall x)])
    simp only [PositiveLinearMap.id_apply] at this
    rw [f.ofSelfAdjointNonneg_eq_norm x (unitInterval.star_eq x),
      norm_sub_rev, ← this]
    simp [CStarAlgebra.unitInterval.nonneg x]

theorem PositiveLinearMap.GNSvec_exists :
    ∃ x, Tendsto (fun x ↦ ((f.toPreGNS x) : f.GNS)) (approximateUnit A) (𝓝 x) := by
  apply cauchy_map_iff_exists_tendsto.mp ∘ Metric.cauchy_iff.mpr
  simp only [map_neBot, gt_iff_lt, mem_map, true_and]
  /- The overall strategy is to prove the filter is Cauchy by using ε to choose/construct a set that
  is 'far enough' along the filter that its diameter is less then ε.
  That is, we construct the set `mainSet` in the filter so that ∀ x, y ∈ mainSet, dist x y < ε. -/
  intro ε _
  /- `set1` and `set2` are other sets in the filter whose radii are sufficiently small to help us
  construct `mainSet` out of their intersection -/
  obtain ⟨set1⟩ := exists_mem (tendsto_nhds.mp (f.tendsto_nhds_opNorm) (ε ^ 2 / 16) (by positivity))
  -- We choose this α to use as the third element in the triangle inequality with x and y
  obtain ⟨α⟩ := nonempty_def.mp (forall_mem_nonempty_iff_neBot (f := approximateUnit A).mpr
    (instNeBotApproximateUnit A) (unitInterval A ∩ set1) (by simp_all))
  obtain ⟨set2, _, set2Prop⟩ := exists_mem (Metric.tendsto_nhds.mp ((increasingApproximateUnit
    A).tendsto_mul_right α) (ε ^ 2 / (16 * (‖f‖ + 1))) (by bound [f.opNorm_nonneg]))
  -- We construct the set to use as t. It inherits all the desirable properties from the prior sets
  let mainSet := unitInterval A ∩ set1 ∩ set2
  have mainSetInFilter : mainSet ∈ approximateUnit A := by simp_all [mainSet]
  use mainSet.image (f.toPreGNS ·)
  simp only [mem_of_superset mainSetInFilter (subset_preimage_image _ _), mem_image, true_and,
  forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, Completion.dist_eq]
  intro x hx y hy
  -- We simplify the goal using the triangle inequality with element `α`
  suffices ∀ b ∈ mainSet, dist (f.toPreGNS b) (f.toPreGNS α) < ε / 2 by
    grw [dist_triangle]
    nth_rw 2 [dist_comm]
    linarith [this x (by grind), this y (by grind)]
  intro b hb
  -- Change the goal to use dist ^ 2 instead of dist
  suffices (dist (f.toPreGNS b) (f.toPreGNS α)) ^ 2 < ε ^ 2 / 4 by nlinarith
  -- Do the tedious calculations to prove the goal
  have lower_bound_aux : - ε ^ 2 / 16 ≤ (f (b * α - α)).re := by
    simp only [dist_eq_norm] at set2Prop
    have : -ε ^ 2 / 16 = -(ε ^ 2 / 16) := by field_simp
    grw [this, ← neg_neg (f (b * α - α)), neg_re, re_le_norm _, norm_neg, f.le_opNorm _,
      set2Prop b (mem_of_mem_inter_right hb)] <;> (field_simp; bound [f.opNorm_nonneg])
  have : ‖f‖ - f α < ε ^ 2 / 16 := by rw [aux f α]; norm_cast; grind [dist_eq_norm]
  have : ‖f‖ - ε ^ 2 / 16 < (f α).re := by exact_mod_cast (lt_def.mp (sub_lt_comm.mp this)).left
  calc
    _ ≤ (f ((b - α) * (b - α))).re := by
      simp [dist_eq_norm, preGNS_norm_sq_re, unitInterval.star_eq b, unitInterval.star_eq α]
    _ ≤ (f b).re - (f (α * b)).re - (f (b * α)).re + (f α).re := by
      noncomm_ring; (repeat grw [mul_self_le_of_nonneg_of_norm_le_one (by grind) (by grind)]); simp
    _ = (f b).re - (f (b * α)).re - (f (b * α)).re + (f α).re := by
      congr 3; rw [← Complex.conj_re, starRingEnd_apply, ← map_star f _, star_mul]; grind
    _ = (f b).re - 2 * (f (b * α)).re + (f α).re := by ring
    _ < (f b).re - 2 * (‖f‖ - (ε ^ 2 / 8)) + (f α).re := by gcongr; calc
      _ < - ε ^ 2 / 16 + (f α).re := by field_simp; nlinarith
      _ ≤ (f (b * α)).re := by grw [lower_bound_aux]; simp
    _ ≤ ε ^ 2 / 4 := by (repeat grw [f.unitBallBoundedByOpNorm_re _]); ring_nf; rfl

/--
The vector associated to the GNS representation. Defined as the limit in `f.GNS` of the approximate
unit of A.
-/
noncomputable
def PositiveLinearMap.GNSvec : f.GNS :=
  (approximateUnit A).limUnder (fun x ↦ ((f.toPreGNS x) : f.GNS))

lemma PositiveLinearMap.GNSvec_def :
    Tendsto (fun x ↦ ((f.toPreGNS x) : f.GNS)) (approximateUnit A) (𝓝 f.GNSvec) :=
  tendsto_nhds_limUnder f.GNSvec_exists
