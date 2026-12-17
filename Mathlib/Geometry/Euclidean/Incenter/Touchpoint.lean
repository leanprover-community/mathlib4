/-
Copyright (c) 2025 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Geometry.Euclidean.Incenter.Basic
public import Mathlib.Geometry.Euclidean.Sphere.Tangent

import Mathlib.Topology.Instances.Sign

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Touchpoints and tangency for inspheres and exspheres.

This file defines the touchpoints where the insphere and exspheres of a simplex are tangent to the
faces.

## Main definitions

* `Affine.Simplex.touchpoint` for the point where an exsphere of a simplex is tangent to one of
  the faces.
* `Affine.Simplex.touchpointWeights` for the weights of a touchpoint as an affine combination of
  the vertices.
-/

public section


open EuclideanGeometry
open scoped Finset RealInnerProductSpace

variable {V P : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P]
variable [NormedAddTorsor V P]
variable {V₂ P₂ : Type*} [NormedAddCommGroup V₂] [InnerProductSpace ℝ V₂] [MetricSpace P₂]
variable [NormedAddTorsor V₂ P₂]

noncomputable section

namespace Affine

namespace Simplex

variable {m n : ℕ} [NeZero m] [NeZero n] (s : Simplex ℝ P n)

/-- A touchpoint is where an exsphere of a simplex is tangent to one of the faces. -/
@[expose] def touchpoint (signs : Finset (Fin (n + 1))) (i : Fin (n + 1)) : P :=
  (s.faceOpposite i).orthogonalProjectionSpan (s.excenter signs)

lemma touchpoint_reindex (e : Fin (n + 1) ≃ Fin (m + 1)) (signs : Finset (Fin (m + 1)))
    (i : Fin (m + 1)) :
    (s.reindex e).touchpoint signs i = s.touchpoint (signs.map e.symm) (e.symm i) :=
  orthogonalProjectionSpan_congr (s.range_faceOpposite_reindex _ _) (s.excenter_reindex _ _)

set_option backward.isDefEq.respectTransparency false in
variable {s} in
@[simp] lemma ExcenterExists.touchpoint_map {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (f : P →ᵃⁱ[ℝ] P₂) (i : Fin (n + 1)) :
    (s.map f.toAffineMap f.injective).touchpoint signs i = f (s.touchpoint signs i) := by
  simp [touchpoint, h.excenter_map, ← orthogonalProjectionSpan_map]

variable {s} in
@[simp] lemma ExcenterExists.touchpoint_restrict {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (S : AffineSubspace ℝ P)
    (hS : affineSpan ℝ (Set.range s.points) ≤ S) (i : Fin (n + 1)) :
    haveI := Nonempty.map (AffineSubspace.inclusion hS) inferInstance
    (s.restrict S hS).touchpoint signs i = s.touchpoint signs i := by
  rw [← s.excenterExists_restrict S hS] at h
  have := Nonempty.map (AffineSubspace.inclusion hS) inferInstance
  exact (h.touchpoint_map S.subtypeₐᵢ i).symm

lemma touchpoint_mem_affineSpan (signs : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    s.touchpoint signs i ∈ affineSpan ℝ (Set.range (s.faceOpposite i).points) :=
  orthogonalProjection_mem _

/-- A weaker version of `touchpoint_mem_affineSpan`. -/
lemma touchpoint_mem_affineSpan_simplex (signs : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    s.touchpoint signs i ∈ affineSpan ℝ (Set.range s.points) := by
  refine mem_of_le_of_mem (affineSpan_mono _ ?_) (s.touchpoint_mem_affineSpan signs i)
  simp

lemma touchpoint_eq_point_rev (s : Simplex ℝ P 1) (signs : Finset (Fin 2)) (i : Fin 2) :
    s.touchpoint signs i = s.points i.rev :=
  s.orthogonalProjectionSpan_faceOpposite_eq_point_rev _ _

variable {s} in
/-- The distance between the excenter and its projection in the plane of each face is the
exradius. -/
lemma ExcenterExists.dist_excenter {signs : Finset (Fin (n + 1))} (h : s.ExcenterExists signs)
    (i : Fin (n + 1)) :
    dist (s.excenter signs) (s.touchpoint signs i) = s.exradius signs := by
  rw [touchpoint,
    ← abs_signedInfDist_eq_dist_of_mem_affineSpan_range i h.excenter_mem_affineSpan_range,
    h.signedInfDist_excenter, abs_mul, abs_mul, abs_of_nonneg (s.exradius_nonneg signs)]
  simp only [abs_ite, abs_neg, abs_one, ite_self, one_mul]
  rcases lt_trichotomy 0 (∑ i, s.excenterWeightsUnnorm signs i) with h' | h' | h'
  · simp [h']
  · simp [h h'.symm]
  · simp [h']

/-- The distance between the incenter and its projection in the plane of each face is the
inradius. -/
lemma dist_incenter (i : Fin (n + 1)) :
    dist s.incenter (s.touchpoint ∅ i) = s.inradius :=
  s.excenterExists_empty.dist_excenter _

variable {s} in
/-- An excenter is equidistant to any two of its touchpoints. -/
lemma ExcenterExists.dist_excenter_eq_dist_excenter {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (i₁ i₂ : Fin (n + 1)) :
    dist (s.excenter signs) (s.touchpoint signs i₁) =
      dist (s.excenter signs) (s.touchpoint signs i₂) := by
  simp_rw [h.dist_excenter]

/-- The incenter is equidistant to any two of its touchpoints. -/
lemma dist_incenter_eq_dist_incenter (i₁ i₂ : Fin (n + 1)) :
    dist s.incenter (s.touchpoint ∅ i₁) = dist s.incenter (s.touchpoint ∅ i₂) :=
  s.excenterExists_empty.dist_excenter_eq_dist_excenter _ _

variable {s} in
lemma ExcenterExists.touchpoint_mem_exsphere {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (i : Fin (n + 1)) : s.touchpoint signs i ∈ s.exsphere signs :=
  mem_sphere'.2 (h.dist_excenter i)

lemma touchpoint_mem_insphere (i : Fin (n + 1)) : s.touchpoint ∅ i ∈ s.insphere :=
  s.excenterExists_empty.touchpoint_mem_exsphere _

variable {s} in
lemma ExcenterExists.isTangentAt_touchpoint {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (i : Fin (n + 1)) :
    (s.exsphere signs).IsTangentAt (s.touchpoint signs i)
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) := by
  rw [touchpoint, orthogonalProjectionSpan, excenter,
    ← EuclideanGeometry.Sphere.dist_orthogonalProjection_eq_radius_iff_isTangentAt,
    ← orthogonalProjectionSpan, ← excenter, ← exradius, ← touchpoint, h.dist_excenter]

lemma isTangentAt_insphere_touchpoint (i : Fin (n + 1)) :
    s.insphere.IsTangentAt (s.touchpoint ∅ i)
      (affineSpan ℝ (Set.range (s.faceOpposite i).points)) :=
  s.excenterExists_empty.isTangentAt_touchpoint i

variable {s} in
lemma eq_touchpoint_of_isTangentAt_exsphere {signs : Finset (Fin (n + 1))} {i : Fin (n + 1)} {p : P}
    (ht : (s.exsphere signs).IsTangentAt p (affineSpan ℝ (Set.range (s.faceOpposite i).points))) :
    p = s.touchpoint signs i := by
  rw [ht.eq_orthogonalProjection, touchpoint, orthogonalProjectionSpan, excenter]

variable {s} in
lemma ExcenterExists.isTangentAt_exsphere_iff_eq_touchpoint {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) {i : Fin (n + 1)} {p : P} :
    (s.exsphere signs).IsTangentAt p (affineSpan ℝ (Set.range (s.faceOpposite i).points)) ↔
      p = s.touchpoint signs i := by
  refine ⟨eq_touchpoint_of_isTangentAt_exsphere, ?_⟩
  rintro rfl
  exact h.isTangentAt_touchpoint i

variable {s} in
lemma isTangentAt_insphere_iff_eq_touchpoint {i : Fin (n + 1)} {p : P} :
    s.insphere.IsTangentAt p (affineSpan ℝ (Set.range (s.faceOpposite i).points)) ↔
      p = s.touchpoint ∅ i :=
  s.excenterExists_empty.isTangentAt_exsphere_iff_eq_touchpoint

variable {s} in
lemma ExcenterExists.affineSpan_faceOpposite_eq_orthRadius [hf : Fact (Module.finrank ℝ V = n)]
    {signs : Finset (Fin (n + 1))} (h : s.ExcenterExists signs) (i : Fin (n + 1)) :
    affineSpan ℝ (Set.range (s.faceOpposite i).points) =
      (s.exsphere signs).orthRadius (s.touchpoint signs i) := by
  refine (h.isTangentAt_touchpoint i).eq_orthRadius_of_finrank_add_one_eq (h.exradius_pos.ne') ?_
  rw [direction_affineSpan, (s.faceOpposite i).independent.finrank_vectorSpan_add_one,
    Fintype.card_fin, hf.out]
  have := NeZero.ne n
  lia

lemma affineSpan_faceOpposite_eq_orthRadius_insphere [Fact (Module.finrank ℝ V = n)]
    (i : Fin (n + 1)) :
    affineSpan ℝ (Set.range (s.faceOpposite i).points) = s.insphere.orthRadius (s.touchpoint ∅ i) :=
  s.excenterExists_empty.affineSpan_faceOpposite_eq_orthRadius i

variable {s} in
/-- The affine span of a face lies in the tangent set of an exsphere. -/
lemma ExcenterExists.affineSpan_faceOpposite_mem_tangentSet [Fact (Module.finrank ℝ V = n)]
    {signs : Finset (Fin (n + 1))} (h : s.ExcenterExists signs) (i : Fin (n + 1)) :
    affineSpan ℝ (Set.range (s.faceOpposite i).points) ∈ (s.exsphere signs).tangentSet := by
  rw [h.affineSpan_faceOpposite_eq_orthRadius]
  exact Set.mem_image_of_mem _ (h.touchpoint_mem_exsphere _)

/-- The affine span of a face lies in the tangent set of the insphere. -/
lemma affineSpan_faceOpposite_mem_tangentSet_insphere [Fact (Module.finrank ℝ V = n)]
    (i : Fin (n + 1)) :
    affineSpan ℝ (Set.range (s.faceOpposite i).points) ∈ s.insphere.tangentSet :=
  s.excenterExists_empty.affineSpan_faceOpposite_mem_tangentSet _

variable {s} in
/-- The affine span of a face is a tangent to an exsphere from a vertex. -/
lemma ExcenterExists.affineSpan_faceOpposite_mem_tangentsFrom [Fact (Module.finrank ℝ V = n)]
    {signs : Finset (Fin (n + 1))} (h : s.ExcenterExists signs) {i j : Fin (n + 1)} (hij : i ≠ j) :
    affineSpan ℝ (Set.range (s.faceOpposite i).points) ∈
      (s.exsphere signs).tangentsFrom (s.points j) := by
  refine ⟨h.affineSpan_faceOpposite_mem_tangentSet _, mem_affineSpan _ ?_⟩
  simp only [range_faceOpposite_points, Set.mem_image, Set.mem_compl_iff, Set.mem_singleton_iff]
  exact ⟨j, hij.symm, rfl⟩

/-- The affine span of a face is a tangent to the insphere from a vertex. -/
lemma affineSpan_faceOpposite_mem_tangentsFrom_insphere [Fact (Module.finrank ℝ V = n)]
    {i j : Fin (n + 1)} (hij : i ≠ j) :
    affineSpan ℝ (Set.range (s.faceOpposite i).points) ∈ s.insphere.tangentsFrom (s.points j) :=
  s.excenterExists_empty.affineSpan_faceOpposite_mem_tangentsFrom hij

variable {s} in
lemma ExcenterExists.touchpoint_injective {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) : Function.Injective (s.touchpoint signs) := by
  intro i j hij
  by_contra hne
  by_cases hn1 : n = 1
  · subst hn1
    rw [s.touchpoint_eq_point_rev signs i, s.touchpoint_eq_point_rev signs j] at hij
    apply s.independent.injective.ne hne
    convert hij.symm <;> clear hij <;> decide +revert
  · suffices s.excenter signs -ᵥ s.touchpoint signs i ∈ (vectorSpan ℝ (Set.range s.points))ᗮ by
      have h' : s.excenter signs -ᵥ s.touchpoint signs i ∈ (vectorSpan ℝ (Set.range s.points)) := by
        rw [← direction_affineSpan]
        exact AffineSubspace.vsub_mem_direction h.excenter_mem_affineSpan_range
          (s.touchpoint_mem_affineSpan_simplex _ _)
      have h0 : s.excenter signs -ᵥ s.touchpoint signs i = 0 := by
        rw [← Submodule.mem_bot ℝ,
          ← Submodule.inf_orthogonal_eq_bot (vectorSpan ℝ (Set.range s.points))]
        exact ⟨h', this⟩
      rw [← norm_eq_zero, ← dist_eq_norm_vsub, h.dist_excenter] at h0
      exact h.exradius_pos.ne' h0
    obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := Fin.exists_ne_and_ne_of_two_lt i j (by lia)
    have hu : Set.range s.points =
        Set.range (s.faceOpposite i).points ∪ Set.range (s.faceOpposite j).points := by
      simp only [range_faceOpposite_points, ← Set.image_union, ← Set.compl_inter]
      convert Set.image_univ.symm
      simp [Ne.symm hne]
    rw [hu, range_faceOpposite_points, range_faceOpposite_points,
      AffineSubspace.vectorSpan_union_of_mem_of_mem ℝ (p := s.points k)
        (Set.mem_image_of_mem _ (by simp [hki])) (Set.mem_image_of_mem _ (by simp [hkj])),
      ← Submodule.inf_orthogonal]
    refine ⟨?_, ?_⟩
    · rw [← direction_affineSpan, ← range_faceOpposite_points]
      exact vsub_orthogonalProjection_mem_direction_orthogonal _ _
    · rw [hij, ← direction_affineSpan, ← range_faceOpposite_points]
      exact vsub_orthogonalProjection_mem_direction_orthogonal _ _

lemma touchpoint_empty_injective : Function.Injective (s.touchpoint ∅) :=
  s.excenterExists_empty.touchpoint_injective

variable {s} in
lemma ExcenterExists.touchpoint_notMem_affineSpan_of_ne {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) {i j : Fin (n + 1)} (hne : i ≠ j) :
    s.touchpoint signs i ∉ affineSpan ℝ (Set.range (s.faceOpposite j).points) :=
  fun hm ↦ h.touchpoint_injective.ne hne
    ((h.isTangentAt_touchpoint j).eq_of_mem_of_mem (h.touchpoint_mem_exsphere i) hm)

lemma touchpoint_empty_notMem_affineSpan_of_ne {i j : Fin (n + 1)} (hne : i ≠ j) :
    s.touchpoint ∅ i ∉ affineSpan ℝ (Set.range (s.faceOpposite j).points) :=
  s.excenterExists_empty.touchpoint_notMem_affineSpan_of_ne hne

variable {s} in
lemma ExcenterExists.sign_signedInfDist_lineMap_excenter_touchpoint {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) {i j : Fin (n + 1)} (hne : i ≠ j) {r : ℝ} (hr : r ∈ Set.Icc 0 1) :
    SignType.sign
      (s.signedInfDist j (AffineMap.lineMap (s.excenter signs) (s.touchpoint signs i) r)) =
      SignType.sign (s.signedInfDist j (s.excenter signs)) := by
  have hc : ContinuousOn (fun (t : ℝ) ↦ SignType.sign
      (s.signedInfDist j (AffineMap.lineMap (s.excenter signs) (s.touchpoint signs i) t)))
      (Set.Icc 0 1) := by
    refine continuousOn_of_forall_continuousAt
      fun t ht ↦ ((continuousAt_sign_of_ne_zero ?_).comp
        (((s.signedInfDist j).cont.comp ?_).continuousAt))
    · intro h0
      rw [← abs_eq_zero, abs_signedInfDist_eq_dist_of_mem_affineSpan_range] at h0
      · rw [orthogonalProjectionSpan, dist_orthogonalProjection_eq_zero_iff] at h0
        by_cases ht1 : t = 1
        · subst ht1
          rw [AffineMap.lineMap_apply_one] at h0
          exact h.touchpoint_notMem_affineSpan_of_ne hne h0
        · refine (h.isTangentAt_touchpoint j).isTangent.notMem_of_dist_lt ?_ h0
          simp only [exsphere_center, dist_lineMap_left, Real.norm_eq_abs, h.dist_excenter,
            exsphere_radius, h.exradius_pos, mul_lt_iff_lt_one_left]
          rw [abs_lt]
          rcases ht with ⟨ht0, ht1'⟩
          exact ⟨by linarith, ht1'.lt_of_ne ht1⟩
      · exact AffineMap.lineMap_mem _ h.excenter_mem_affineSpan_range
          (s.touchpoint_mem_affineSpan_simplex _ _)
    · rw [← ContinuousAffineMap.lineMap_toAffineMap]
      exact ContinuousAffineMap.cont _
  refine ((isConnected_Icc zero_le_one).image _ hc).isPreconnected.subsingleton
    (Set.mem_image_of_mem _ hr) ?_
  convert Set.mem_image_of_mem _ (Set.left_mem_Icc.2 (zero_le_one' ℝ))
  simp

lemma sign_signedInfDist_lineMap_incenter_touchpoint {i j : Fin (n + 1)} (hne : i ≠ j) {r : ℝ}
    (hr : r ∈ Set.Icc 0 1) :
    SignType.sign
      (s.signedInfDist j (AffineMap.lineMap s.incenter (s.touchpoint ∅ i) r)) =
      SignType.sign (s.signedInfDist j s.incenter) :=
  s.excenterExists_empty.sign_signedInfDist_lineMap_excenter_touchpoint hne hr

variable {s} in
lemma ExcenterExists.sign_signedInfDist_touchpoint {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) {i j : Fin (n + 1)} (hne : i ≠ j) :
    SignType.sign (s.signedInfDist j (s.touchpoint signs i)) =
      SignType.sign (s.signedInfDist j (s.excenter signs)) := by
  rw [← h.sign_signedInfDist_lineMap_excenter_touchpoint hne (r := 1) ⟨zero_le_one, le_rfl⟩]
  simp

lemma sign_signedInfDist_touchpoint_empty {i j : Fin (n + 1)} (hne : i ≠ j) :
    SignType.sign (s.signedInfDist j (s.touchpoint ∅ i)) =
      SignType.sign (s.signedInfDist j s.incenter) :=
  s.excenterExists_empty.sign_signedInfDist_touchpoint hne

/-- The unique weights of the vertices in an affine combination equal to the given touchpoint. -/
def touchpointWeights (signs : Finset (Fin (n + 1))) (i : Fin (n + 1)) : Fin (n + 1) → ℝ :=
  (eq_affineCombination_of_mem_affineSpan_of_fintype
    (s.touchpoint_mem_affineSpan_simplex signs i)).choose

@[simp] lemma sum_touchpointWeights (signs : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    ∑ j, s.touchpointWeights signs i j = 1 :=
  (eq_affineCombination_of_mem_affineSpan_of_fintype
    (s.touchpoint_mem_affineSpan_simplex signs i)).choose_spec.1

@[simp] lemma affineCombination_touchpointWeights (signs : Finset (Fin (n + 1))) (i : Fin (n + 1)) :
    Finset.univ.affineCombination ℝ s.points (s.touchpointWeights signs i) = s.touchpoint signs i :=
  (eq_affineCombination_of_mem_affineSpan_of_fintype
    (s.touchpoint_mem_affineSpan_simplex signs i)).choose_spec.2.symm

variable {s} in
@[simp] lemma affineCombination_eq_touchpoint_iff {signs : Finset (Fin (n + 1))} {i : Fin (n + 1)}
    {w : Fin (n + 1) → ℝ} (hw : ∑ j, w j = 1) :
    Finset.univ.affineCombination ℝ s.points w = s.touchpoint signs i ↔
      w = s.touchpointWeights signs i := by
  constructor
  · rw [← s.affineCombination_touchpointWeights]
    exact fun h ↦ (affineIndependent_iff_eq_of_fintype_affineCombination_eq ℝ s.points).1
      s.independent _ _ hw (s.sum_touchpointWeights _ _) h
  · rintro rfl
    simp

lemma touchpointWeights_reindex (e : Fin (n + 1) ≃ Fin (m + 1)) (signs : Finset (Fin (m + 1)))
    (i : Fin (m + 1)) :
    (s.reindex e).touchpointWeights signs i =
      s.touchpointWeights (signs.map e.symm) (e.symm i) ∘ e.symm := by
  rw [eq_comm, ← affineCombination_eq_touchpoint_iff]
  · rw [touchpoint_reindex, ← affineCombination_touchpointWeights, reindex]
    dsimp only
    rw [← Equiv.coe_toEmbedding, ← Finset.affineCombination_map]
    simp
  · rw [Finset.sum_comp_equiv]
    simp

variable {s} in
@[simp] lemma ExcenterExists.touchpointWeights_map {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (f : P →ᵃⁱ[ℝ] P₂) :
    (s.map f.toAffineMap f.injective).touchpointWeights signs = s.touchpointWeights signs := by
  ext i : 1
  rw [← affineCombination_eq_touchpoint_iff
    ((s.map f.toAffineMap f.injective).sum_touchpointWeights _ _)]
  have hc := (s.map f.toAffineMap f.injective).affineCombination_touchpointWeights signs i
  rwa [h.touchpoint_map, map_points, ← Finset.univ.map_affineCombination _ _
    ((s.map f.toAffineMap f.injective).sum_touchpointWeights _ _), AffineIsometry.coe_toAffineMap,
    AffineIsometry.map_eq_iff] at hc

variable {s} in
@[simp] lemma ExcenterExists.touchpointWeights_restrict {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (S : AffineSubspace ℝ P)
    (hS : affineSpan ℝ (Set.range s.points) ≤ S) :
    haveI := Nonempty.map (AffineSubspace.inclusion hS) inferInstance
    (s.restrict S hS).touchpointWeights signs = s.touchpointWeights signs := by
  rw [← s.excenterExists_restrict S hS] at h
  have := Nonempty.map (AffineSubspace.inclusion hS) inferInstance
  exact (h.touchpointWeights_map S.subtypeₐᵢ).symm

variable {s} in
lemma ExcenterExists.sign_touchpointWeights {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) {i j : Fin (n + 1)} (hne : i ≠ j) :
    SignType.sign (s.touchpointWeights signs i j) = SignType.sign (s.excenterWeights signs j) := by
  have hs := h.sign_signedInfDist_touchpoint hne
  rw [← s.affineCombination_touchpointWeights signs i, h.sign_signedInfDist_excenter,
    s.signedInfDist_affineCombination j (by simp)] at hs
  rw [← hs, sign_mul]
  convert (mul_one _).symm
  rw [sign_eq_one_iff, ← dist_eq_norm_vsub]
  exact s.height_pos _

lemma sign_touchpointWeights_empty {i j : Fin (n + 1)} (hne : i ≠ j) :
    SignType.sign (s.touchpointWeights ∅ i j) = 1 := by
  rw [s.excenterExists_empty.sign_touchpointWeights hne]
  simp

variable {s} in
@[simp] lemma touchpointWeights_eq_zero {signs : Finset (Fin (n + 1))} (i : Fin (n + 1)) :
    s.touchpointWeights signs i i = 0 := by
  refine s.independent.eq_zero_of_affineCombination_mem_affineSpan
    (s.sum_touchpointWeights signs i) ?_ (Finset.mem_univ _)
    (Set.notMem_compl_iff.2 (Set.mem_singleton _))
  rw [s.affineCombination_touchpointWeights]
  convert s.touchpoint_mem_affineSpan _ _
  simp

lemma touchpointWeights_empty_pos {i j : Fin (n + 1)} (hne : i ≠ j) :
    0 < s.touchpointWeights ∅ i j := by
  simpa [sign_eq_one_iff] using s.sign_touchpointWeights_empty hne

attribute [local instance] Nat.AtLeastTwo.neZero_sub_one

lemma touchpoint_empty_mem_interior_faceOpposite [Nat.AtLeastTwo n] (i : Fin (n + 1)) :
    s.touchpoint ∅ i ∈ (s.faceOpposite i).interior := by
  rw [faceOpposite, ← affineCombination_touchpointWeights,
    s.affineCombination_mem_interior_face_iff_pos _ (s.sum_touchpointWeights _ _)]
  simp only [Finset.mem_compl, Finset.mem_singleton, Decidable.not_not, forall_eq,
    touchpointWeights_eq_zero, and_true]
  intro j hj
  exact s.touchpointWeights_empty_pos (Ne.symm hj)

lemma sign_touchpointWeights_singleton_pos [Nat.AtLeastTwo n] {i j : Fin (n + 1)} (hne : i ≠ j) :
    SignType.sign (s.touchpointWeights {i} i j) = 1 := by
  rw [(s.excenterExists_singleton i).sign_touchpointWeights hne,
    s.sign_excenterWeights_singleton_pos hne]

lemma touchpointWeights_singleton_pos [Nat.AtLeastTwo n] {i j : Fin (n + 1)} (hne : i ≠ j) :
    0 < s.touchpointWeights {i} i j := by
  simpa [sign_eq_one_iff] using s.sign_touchpointWeights_singleton_pos hne

lemma touchpoint_singleton_mem_interior_faceOpposite [Nat.AtLeastTwo n] (i : Fin (n + 1)) :
    s.touchpoint {i} i ∈ (s.faceOpposite i).interior := by
  rw [faceOpposite, ← affineCombination_touchpointWeights,
    s.affineCombination_mem_interior_face_iff_pos _ (s.sum_touchpointWeights _ _)]
  simp only [Finset.mem_compl, Finset.mem_singleton, Decidable.not_not, forall_eq,
    touchpointWeights_eq_zero, and_true]
  intro j hj
  exact s.touchpointWeights_singleton_pos (Ne.symm hj)

lemma sign_touchpointWeights_singleton_neg [Nat.AtLeastTwo n] {i j : Fin (n + 1)} (hne : i ≠ j) :
    SignType.sign (s.touchpointWeights {i} j i) = -1 := by
  rw [(s.excenterExists_singleton i).sign_touchpointWeights hne.symm,
    s.sign_excenterWeights_singleton_neg]

lemma touchpointWeights_singleton_neg [Nat.AtLeastTwo n] {i j : Fin (n + 1)} (hne : i ≠ j) :
    s.touchpointWeights {i} j i < 0 := by
  simpa [sign_eq_neg_one_iff] using s.sign_touchpointWeights_singleton_neg hne

variable {s} in
lemma ExcenterExists.touchpoint_ne_point [Nat.AtLeastTwo n] {signs : Finset (Fin (n + 1))}
    (h : s.ExcenterExists signs) (i j : Fin (n + 1)) : s.touchpoint signs i ≠ s.points j := by
  intro he
  rw [eq_comm, ← Finset.univ.affineCombination_piSingle ℝ s.points (Finset.mem_univ _),
    affineCombination_eq_touchpoint_iff (Fintype.sum_pi_single' _ _)] at he
  have : 1 < n := Nat.AtLeastTwo.one_lt
  obtain ⟨k, hki, hkj⟩ : ∃ k, k ≠ i ∧ k ≠ j := Fin.exists_ne_and_ne_of_two_lt i j (by lia)
  have he' := congr(SignType.sign ($he k))
  rw [Pi.single_eq_of_ne hkj, sign_zero, eq_comm, h.sign_touchpointWeights hki.symm,
    sign_eq_zero_iff, excenterWeights] at he'
  rw [ExcenterExists] at h
  simp only [Pi.smul_apply, smul_eq_mul, mul_eq_zero, inv_eq_zero, h, false_or] at he'
  rw [excenterWeightsUnnorm] at he'
  by_cases hk : k ∈ signs <;> simp [hk, (s.height_pos k).ne'] at he'

lemma touchpoint_empty_ne_point [Nat.AtLeastTwo n] (i j : Fin (n + 1)) :
    s.touchpoint ∅ i ≠ s.points j :=
  s.excenterExists_empty.touchpoint_ne_point i j

variable {s} in
lemma ExcenterExists.exradius_lt_dist_point_excenter [Nat.AtLeastTwo n]
    {signs : Finset (Fin (n + 1))} (h : s.ExcenterExists signs) (i : Fin (n + 1)) :
    s.exradius signs < dist (s.points i) (s.excenter signs) := by
  obtain ⟨j, hj⟩ : ∃ j, j ≠ i := exists_ne _
  refine (h.isTangentAt_touchpoint j).radius_lt_dist_center ?_ (h.touchpoint_ne_point _ _).symm
  simp [hj.symm]

lemma inradius_lt_dist_point_incenter [Nat.AtLeastTwo n] (i : Fin (n + 1)) :
    s.inradius < dist (s.points i) s.incenter :=
  s.excenterExists_empty.exradius_lt_dist_point_excenter _

end Simplex

namespace Triangle

variable (t : Triangle ℝ P)

lemma affineSpan_pair_eq_orthRadius [Fact (Module.finrank ℝ V = 2)] (signs : Finset (Fin 3))
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    line[ℝ, t.points i₂, t.points i₃] =
      (t.exsphere signs).orthRadius (t.touchpoint signs i₁) := by
  convert (t.excenterExists signs).affineSpan_faceOpposite_eq_orthRadius i₁
  have hc : {i₁}ᶜ = ({i₂, i₃} : Set (Fin 3)) := by grind
  simp [Simplex.range_faceOpposite_points, hc]

lemma affineSpan_pair_eq_orthRadius_insphere [Fact (Module.finrank ℝ V = 2)]
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    line[ℝ, t.points i₂, t.points i₃] = t.insphere.orthRadius (t.touchpoint ∅ i₁) :=
  t.affineSpan_pair_eq_orthRadius ∅ h₁₂ h₁₃ h₂₃

/-- A side line of a triangle lies in the tangent set of an excircle. -/
lemma affineSpan_pair_mem_tangentSet [Fact (Module.finrank ℝ V = 2)] (signs : Finset (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) :
    line[ℝ, t.points i, t.points j] ∈ (t.exsphere signs).tangentSet := by
  obtain ⟨i', hc⟩ : ∃ i' : Fin 3, {i'}ᶜ = ({i, j} : Finset (Fin 3)) := by decide +revert
  simp only [← Finset.coe_inj, Finset.coe_compl, Finset.coe_singleton, Finset.coe_insert] at hc
  convert (t.excenterExists signs).affineSpan_faceOpposite_mem_tangentSet i'
  simp [Simplex.range_faceOpposite_points, hc, Set.image_insert_eq]

/-- A side line of a triangle lies in the tangent set of the incircle. -/
lemma affineSpan_pair_mem_tangentSet_insphere [Fact (Module.finrank ℝ V = 2)]
    {i j : Fin 3} (hij : i ≠ j) :
    line[ℝ, t.points i, t.points j] ∈ t.insphere.tangentSet :=
  t.affineSpan_pair_mem_tangentSet ∅ hij

/-- A side line of a triangle is a tangent to an excircle from a vertex. -/
lemma affineSpan_pair_mem_tangentsFrom [Fact (Module.finrank ℝ V = 2)] (signs : Finset (Fin 3))
    {i j : Fin 3} (hij : i ≠ j) :
    line[ℝ, t.points i, t.points j] ∈ (t.exsphere signs).tangentsFrom (t.points i) := by
  obtain ⟨i', hi'i, hc⟩ : ∃ i' : Fin 3, i' ≠ i ∧ {i'}ᶜ = ({i, j} : Finset (Fin 3)) := by
    decide +revert
  simp only [← Finset.coe_inj, Finset.coe_compl, Finset.coe_singleton, Finset.coe_insert] at hc
  convert (t.excenterExists signs).affineSpan_faceOpposite_mem_tangentsFrom hi'i
  simp [Simplex.range_faceOpposite_points, hc, Set.image_insert_eq]

/-- A side line of a triangle is a tangent to the incircle from a vertex. -/
lemma affineSpan_pair_mem_tangentsFrom_insphere [Fact (Module.finrank ℝ V = 2)]
    {i j : Fin 3} (hij : i ≠ j) :
    line[ℝ, t.points i, t.points j] ∈ t.insphere.tangentsFrom (t.points i) :=
  t.affineSpan_pair_mem_tangentsFrom ∅ hij

/-- There are exactly two tangents from a vertex to an excircle. -/
@[simp] lemma ncard_tangentsFrom [Fact (Module.finrank ℝ V = 2)] (signs : Finset (Fin 3))
    (i : Fin 3) : ((t.exsphere signs).tangentsFrom (t.points i)).ncard = 2 :=
  (t.exsphere signs).ncard_tangentsFrom_eq_two_of_radius_lt_dist
    (t.excenterExists signs).exradius_pos
    ((t.excenterExists signs).exradius_lt_dist_point_excenter _)

/-- There are exactly two tangents from a vertex to the incircle. -/
@[simp] lemma ncard_tangentsFrom_insphere [Fact (Module.finrank ℝ V = 2)] (i : Fin 3) :
    (t.insphere.tangentsFrom (t.points i)).ncard = 2 :=
  t.ncard_tangentsFrom ∅ _

/-- The tangents from a vertex to an excircle are the side lines through that vertex. -/
lemma tangentsFrom_eq_pair_affineSpan_pair [Fact (Module.finrank ℝ V = 2)]
    (signs : Finset (Fin 3)) {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    (t.exsphere signs).tangentsFrom (t.points i₁) =
      {line[ℝ, t.points i₁, t.points i₂], line[ℝ, t.points i₁, t.points i₃]} := by
  rw [eq_comm]
  refine Set.eq_of_subset_of_ncard_le ?_ ?_ (Set.finite_of_ncard_ne_zero (by simp))
  · rw [Set.insert_subset_iff, Set.singleton_subset_iff]
    exact ⟨t.affineSpan_pair_mem_tangentsFrom _ h₁₂, t.affineSpan_pair_mem_tangentsFrom _ h₁₃⟩
  · rw [ncard_tangentsFrom]
    refine (Set.ncard_pair ?_).ge
    simp_rw [← Set.image_pair]
    apply t.independent.injective_affineSpan_image.ne
    grind

/-- The tangents from a vertex to the incircle are the side lines through that vertex. -/
lemma tangentsFrom_insphere_eq_pair_affineSpan_pair [Fact (Module.finrank ℝ V = 2)]
    {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    t.insphere.tangentsFrom (t.points i₁) =
      {line[ℝ, t.points i₁, t.points i₂], line[ℝ, t.points i₁, t.points i₃]} :=
  t.tangentsFrom_eq_pair_affineSpan_pair ∅ h₁₂ h₁₃ h₂₃

lemma sbtw_touchpoint_empty {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Sbtw ℝ (t.points i₁) (t.touchpoint ∅ i₂) (t.points i₃) := by
  rw [← t.mem_interior_face_iff_sbtw h₁₃]
  convert t.touchpoint_empty_mem_interior_faceOpposite i₂
  rw [Affine.Simplex.faceOpposite]
  convert rfl using 2
  decide +revert

lemma sbtw_touchpoint_singleton {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Sbtw ℝ (t.points i₁) (t.touchpoint {i₂} i₂) (t.points i₃) := by
  rw [← t.mem_interior_face_iff_sbtw h₁₃]
  convert t.touchpoint_singleton_mem_interior_faceOpposite i₂
  rw [Affine.Simplex.faceOpposite]
  convert rfl using 2
  decide +revert

lemma touchpoint_singleton_sbtw {i₁ i₂ i₃ : Fin 3} (h₁₂ : i₁ ≠ i₂) (h₁₃ : i₁ ≠ i₃) (h₂₃ : i₂ ≠ i₃) :
    Sbtw ℝ (t.touchpoint {i₁} i₂) (t.points i₃) (t.points i₁) := by
  rw [← Affine.Simplex.affineCombination_touchpointWeights]
  have hw := t.sum_touchpointWeights {i₁} i₂
  rw [(by clear hw; decide +revert : (Finset.univ : Finset (Fin 3)) = {i₁, i₂, i₃})] at hw
  simp only [Nat.reduceAdd, Finset.mem_insert, h₁₂, Finset.mem_singleton, h₁₃, or_self,
    not_false_eq_true, Finset.sum_insert, h₂₃, Simplex.touchpointWeights_eq_zero,
    Finset.sum_singleton, zero_add] at hw
  have h : t.touchpointWeights {i₁} i₂ =
      Finset.affineCombinationLineMapWeights i₁ i₃ (t.touchpointWeights {i₁} i₂ i₃) := by
    ext i
    have h : i = i₁ ∨ i = i₂ ∨ i = i₃ := by clear hw; decide +revert
    rcases h with rfl | rfl | rfl
    · rw [Finset.affineCombinationLineMapWeights_apply_left h₁₃]
      simp [← hw]
    · simp [h₁₂.symm, h₂₃]
    · simp [h₁₃]
  rw [h, Finset.univ.affineCombination_affineCombinationLineMapWeights _ (Finset.mem_univ _)
    (Finset.mem_univ _), sbtw_iff_right_ne_and_left_mem_image_Ioi]
  simp [t.independent.injective.ne h₁₃, ← hw, t.touchpointWeights_singleton_neg h₁₂]

end Triangle

end Affine
