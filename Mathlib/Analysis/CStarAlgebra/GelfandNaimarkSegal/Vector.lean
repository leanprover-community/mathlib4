/-
Copyright (c) 2025 Gregory Wickham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory Wickham
-/
module

public import Mathlib.Analysis.CStarAlgebra.GelfandNaimarkSegal.Hom
public import Mathlib.Analysis.CStarAlgebra.PositiveLinearFunctional

/-!
# The GNS (Gelfand-Naimark-Segal) construction

This file contains the constructions and definitions that produce a ⋆-homomorphism from an arbitrary
C⋆-algebra into the algebra of bounded linear operators on an appropriately constructed Hilbert
space.

## Main results

* `f.PreGNS` : a type synonym of `A` that bundles in a fixed positive linear functional `f` so that
  we can construct an inner product and inner product-induced norm.
* `f.GNS` : the Hilbert space completion of `f.preGNS`.
* `f.gnsNonUnitalStarAlgHom` : The non-unital ⋆-homomorphism from a non-unital `A` into the bounded
  linear operators on `f.GNS`.
* `f.gnsStarAlgHom` : The unital ⋆-homomorphism from a unital `A` into the bounded linear operators
  on `f.GNS`.

## TODO

* Explicitly construct a unit norm cyclic vector ζ such that
  a ↦ ⟨(f.gns(NonUnital)StarAlgHom a) \* ζ, ζ⟩ is a state on `A` for both unital and non-unital
  cases.
-/

@[expose] public section
open Filter Topology CStarAlgebra Metric Set Filter.Eventually UniformSpace UniformSpace.Completion
open Function ComplexOrder Complex InnerProductSpace

variable {A : Type*} [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

abbrev CStarAlgebra.unitInterval (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
    [StarOrderedRing A] :=
  {a : A | 0 ≤ a ∧ ‖a‖ ≤ 1}

@[simp, grind →]
lemma CStarAlgebra.unitInterval.nonneg (a : A) (ha : a ∈ unitInterval A := by grind) : 0 ≤ a :=
  (Set.mem_ofPred.mp ha).1

@[simp, grind →]
lemma CStarAlgebra.unitInterval.IsSelfAdjoint (a : A) (ha : a ∈ unitInterval A := by grind) :
    IsSelfAdjoint a :=
  IsSelfAdjoint.of_nonneg (unitInterval.nonneg a ha)

@[simp, grind →]
lemma CStarAlgebra.unitInterval.star_eq (a : A) (ha : a ∈ unitInterval A := by grind) :
    star a = a :=
  unitInterval.IsSelfAdjoint a ha

@[simp, grind →]
lemma CStarAlgebra.unitInterval.inUnitBall (a : A) (ha : a ∈ unitInterval A := by grind) :
    ‖a‖ ≤ 1 :=
  (Set.mem_ofPred.mp ha).2

@[simp, grind .]
lemma CStarAlgebra.unitInterval.inApproxUnit (A : Type*) [NonUnitalCStarAlgebra A] [PartialOrder A]
  [StarOrderedRing A] :
    unitInterval A ∈ approximateUnit A := by
  apply (HasBasis.mem_iff' (hasBasis_approximateUnit A) (t := unitInterval A)).mpr
  use 0
  rw [← Set.ofPred_and]
  simp

private
lemma aux (x : A) (hyp : x ∈ unitInterval A := by grind) : ‖f x - ‖f‖‖ = ‖f‖ - f x := by
    have := (PositiveLinearMap.id ℂ ℂ).ofSelfAdjointNonneg_eq_norm
      ((‖f‖ - ‖f x‖) : ℂ) (IsSelfAdjoint.sub (by simp [IsSelfAdjoint]) (by simp [IsSelfAdjoint]))
      (by simp [f.unitBallBoundedByOpNorm x (unitInterval.inUnitBall x)])
    simp only [PositiveLinearMap.id_apply] at this
    rw [f.ofSelfAdjointNonneg_eq_norm x (unitInterval.star_eq x),
      norm_sub_rev, ← this]
    simp [CStarAlgebra.unitInterval.nonneg x]

theorem PositiveLinearMap.GNSvec_exists :
    ∃ x, Tendsto (fun x ↦ ((f.toPreGNS x) : f.GNS)) (approximateUnit A) (𝓝 x) := by
  -- We prove the filter is Cauchy with respect to the metric on f.GNS
  apply cauchy_map_iff_exists_tendsto.mp
  apply Metric.cauchy_iff.mpr
  simp only [map_neBot, gt_iff_lt, mem_map, true_and]
  intro ε _
  -- We establish that f x gets within ε ^ 2 / 64 of ‖f‖
  have eventually_withinNormf : ∀ᶠ (x : A) in approximateUnit A, ‖(f x) - ‖f‖‖ < ε ^ 2 / 64 := by
    simpa [dist_eq_norm] using tendsto_nhds.mp (f.tendsto_nhds_opNorm) (ε^2 / 64) (by positivity)
  /- We choose/construct a set from 'far enough' along our filter that all elements are
    self-adjoint, non-negative, and in the unit ball,
    and their image under f is within ε ^ 2 / 64 of ‖f‖ -/
  obtain ⟨withinNormSet, _, _⟩ :=
    exists_mem eventually_withinNormf
  let almostSet := unitInterval A ∩ withinNormSet
  -- We choose an element from that set to use in the triangle inequality later on
  obtain ⟨α, _⟩ := nonempty_def.mp (forall_mem_nonempty_iff_neBot (f := approximateUnit A).mpr
    (instNeBotApproximateUnit A) almostSet (by simp_all [almostSet]))
  -- We put this fact in the environment so that positivity, simp, and grind can use it later
  have : 0 ≤ ‖f‖ := f.opNorm_nonneg
  /- We use the approximate unit property to choose a set even further along our filter so that
  dist (y * α) α < ε ^ 2 / (64 * (‖f‖ + 1)) for any y in our new set -/
  obtain ⟨withinNorm2Set, _, _⟩ := exists_mem (Metric.tendsto_nhds.mp
    ((increasingApproximateUnit A).tendsto_mul_right α) (ε^2 / (64 * (‖f‖ + 1))) (by positivity))
  /- We define the set in our filter whose elements have all the desirable properties. So, our
  goal is now essentially to prove that the set's diameter is less than ε -/
  let mainSet := almostSet ∩ withinNorm2Set
  have mainSetInFilter : mainSet ∈ approximateUnit A := by simp_all [mainSet, almostSet]
  use mainSet.image ((fun (x : f.PreGNS) ↦ (x : f.GNS)) ∘ f.toPreGNS)
  simp only [Set.mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
    Function.comp_apply]
  constructor
  · exact mem_of_superset mainSetInFilter (subset_preimage_image _ _)
  intro x hx y hy
  -- Is there a way to shorten these 3 lines to 1?
  rw [dist_eq_norm]
  norm_cast
  rw [norm_coe]
  -- Simplify goal via triangle inequality
  suffices ∀ b ∈ mainSet, dist (f.toPreGNS b) (f.toPreGNS α) < ε / 4 by
    rw [← dist_eq_norm]
    have h := dist_triangle (x := (f.toPreGNS x)) (z := (f.toPreGNS y)) (y := f.toPreGNS α)
    nth_rw 3 [dist_comm] at h
    linarith [this x (by grind), this y (by grind)]
  -- change the goal to use normSq instead of norm
  suffices ∀ b ∈ mainSet, ‖(f.toPreGNS b : f.GNS) - (f.toPreGNS α : f.GNS)‖ ^ 2 < ε ^ 2 / 16 by
    intro b hb
    have h := this b hb
    norm_cast at h
    simp only [norm_coe, ← dist_eq_norm] at h
    nlinarith [norm_nonneg (↑(f.toPreGNS b) - ↑(f.toPreGNS α))]
  -- The next few 'have's establish facts to use in the final calculational step (or prior lemmas)
  have lower_bound_aux (b : A) (hb : b ∈ mainSet) : - ε ^ 2 / 64 ≤ (f (b * α - α)).re := by
    have h2 : -(ε ^ 2 / 64) = -ε ^ 2 / 64 := by field_simp
    have h1 : -(-f (b * α - α)).re = (f (b * α - α)).re := by simp
    rw [← h2, ← h1]
    apply neg_le_neg
    calc
      _ ≤ ‖- f (b * α - α)‖ := by exact re_le_norm _
      _ = ‖-1 * f (b * α - α)‖ := by simp
      _ = ‖-1‖ * ‖f (b * α - α)‖ := by rw [Complex.norm_mul]; simp
      _ = ‖f (b * α - α)‖ := by simp
      _ ≤ ‖f‖ * ‖b * α - α‖ := f.le_opNorm _
      _ ≤ ‖f‖ * (ε ^ 2 / (64 * (‖f‖ + 1))) := by gcongr; grind [dist_eq_norm]
      _ = (‖f‖ / (‖f‖ + 1)) * (ε ^ 2 / 64) := by field_simp
      _ ≤ 1 * (ε ^ 2 / 64) := by field_simp; simp
      _ = ε ^ 2 / 64 := by simp
  have : ‖f‖ - f α < ε ^ 2 / 64 := by rw [← aux f α]; norm_cast; grind
  have : ‖f‖ - ε ^ 2 / 64 < f α := by grind
  have := (Complex.lt_def.mp (this)).left
  norm_cast at this
  have (b : A) (hb : b ∈ mainSet) : ‖f‖ - (ε^2/32) < (f (b * α)).re := calc
    ‖f‖ - (ε ^ 2 / 32) = - ε ^ 2 / 64 + ‖f‖ - ε ^ 2/64 := by field
    _ < - ε ^ 2 / 64 + (f α).re := by nlinarith
    _ ≤ (f (b*α-α)).re+(f α).re := by grw [lower_bound_aux b hb]
    _ ≤ (f (b * α)).re := by simp
  intro b hb
  norm_cast
  simp only [norm_coe, preGNS_norm_sq_re, map_sub, f.ofPreGNS_toPreGNS, star_sub,
    unitInterval.star_eq b, unitInterval.star_eq α]
  calc
    _ = (f (b * b)).re - (f (α * b)).re - ((f (b * α)).re - (f (α * α)).re) := by noncomm_ring; simp
    _ ≤ (f b).re - (f (α * b)).re - ((f (b * α)).re - (f (α * α)).re) := by
      grw [tsub_le_iff_right, sub_add_cancel,
        mul_self_le_of_nonneg_of_norm_le_one (e := b) (by grind) (by grind)]
    _ = (f b).re - (f (α * b)).re - (f (b * α)).re + (f (α * α)).re := by module
    _ ≤ (f b).re - (f (α * b)).re - (f (b * α)).re + (f α).re := by
      grw [add_le_add_iff_left,
        mul_self_le_of_nonneg_of_norm_le_one (e := α) (by grind) (by grind)]
    _ < (f b).re - (f (α * b)).re - (‖f‖ - (ε ^ 2 / 32)) + (f α).re := by simp [this b hb]
    _ = (f b).re - (f (b * α)).re - (‖f‖ - (ε ^ 2 / 32)) + (f α).re := by
      congr 3; rw [← Complex.conj_re, starRingEnd_apply, ← map_star f _, star_mul]; grind
    _ < (f b).re - (‖f‖ - (ε ^ 2 / 32)) - (‖f‖ - (ε ^ 2 / 32)) + (f α).re := by simp [this b hb]
    _ = (f b).re - 2 * ‖f‖ + (ε ^ 2 / 16) + (f α).re := by field
    _ ≤ ‖f‖ - 2 * ‖f‖ + (ε ^ 2 / 16) + (f α).re := by grw [f.unitBallBoundedByOpNorm_re b]
    _ ≤ ‖f‖ - 2 * ‖f‖ + (ε ^ 2 / 16) + ‖f‖ := by grw [f.unitBallBoundedByOpNorm_re α]
    _ = ε ^ 2 / 16 := by field

noncomputable
def PositiveLinearMap.GNSvec : f.GNS :=
  (approximateUnit A).limUnder (fun x ↦ ((f.toPreGNS x) : f.GNS))

lemma PositiveLinearMap.GNSvec_def :
    Tendsto (fun x ↦ ((f.toPreGNS x) : f.GNS)) (approximateUnit A) (𝓝 f.GNSvec) :=
  tendsto_nhds_limUnder f.GNSvec_exists
