/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Geometry.Euclidean.Sphere.Tangent

/-!
# Relationship between two spheres

In this file, we introduce three non-tangent relations between two spheres. They are defined in
terms of the set relation between one sphere and the interior or exterior of the other sphere:
* `EuclideanGeometry.Sphere.IsSeparated`: each sphere is completely outside of the other.
* `EuclideanGeometry.Sphere.IsNested`: one sphere is completely inside of the other.
* `EuclideanGeometry.Sphere.IsCrossing`: one sphere is partially inside and partially outside of
  the other.

For non-degenerate spheres, they are also characterized by radii `r₁` and `r₂`, and the distance
between centers `d`:
* `EuclideanGeometry.Sphere.isSeparated_iff_dist_center`: `r₁ + r₂ < d`
* `EuclideanGeometry.Sphere.isNested_iff_dist_center`: `r₁ + d < r₂`
* `EuclideanGeometry.Sphere.isCrossing_iff_dist_center`: `|r₁ - r₂| < d < r₁ + r₂`

Together with the two tangent relations `EuclideanGeometry.Sphere.IsIntTangent` and
`EuclideanGeometry.Sphere.IsExtTangent`, they classify all possible relations between two spheres
(see `EuclideanGeometry.Sphere.heptachotomy`). They are mutually exclusive for distinct
non-degenerate spheres, for which we provide `EuclideanGeometry.Sphere.Is{A}.not_is{B}` for each
pair of relations `A` and `B`.
-/

@[expose] public section

namespace EuclideanGeometry.Sphere
variable {V P : Type*} [NormedAddCommGroup V] [MetricSpace P] [NormedAddTorsor V P]
variable {s₁ s₂ s₃ : Sphere P}

section NormedSpace
variable [NormedSpace ℝ V]

/-- Two spheres are called separated if all points on each sphere are outside of the other. -/
def IsSeparated (s₁ s₂ : Sphere P) : Prop :=
  (s₁ : Set P) ⊆ (Metric.closedBall s₂.center s₂.radius)ᶜ ∧
  (s₂ : Set P) ⊆ (Metric.closedBall s₁.center s₁.radius)ᶜ

theorem isSeparated_iff_dist :
    s₁.IsSeparated s₂ ↔
    (∀ p, dist p s₁.center = s₁.radius → s₂.radius < dist p s₂.center) ∧
    (∀ p, dist p s₂.center = s₂.radius → s₁.radius < dist p s₁.center) := by
  simp [IsSeparated, Set.subset_def]

theorem IsSeparated.symm (h : s₁.IsSeparated s₂) : s₂.IsSeparated s₁ :=
  And.symm h

theorem isSeparated_comm : s₁.IsSeparated s₂ ↔ s₂.IsSeparated s₁ :=
  And.comm

theorem isSeparated_of_disjoint_closedBall
    (h : Disjoint (Metric.closedBall s₁.center s₁.radius) (Metric.closedBall s₂.center s₂.radius)) :
    s₁.IsSeparated s₂ :=
  ⟨Metric.sphere_subset_closedBall.trans h.subset_compl_right,
    Metric.sphere_subset_closedBall.trans h.subset_compl_left⟩

theorem isSeparated_of_dist_center (h : s₁.radius + s₂.radius < dist s₁.center s₂.center) :
    s₁.IsSeparated s₂ :=
  isSeparated_of_disjoint_closedBall <| Metric.closedBall_disjoint_closedBall h

theorem isSeparated_iff_dist_center [Nontrivial V] (h₁ : 0 ≤ s₁.radius) (h₂ : 0 ≤ s₂.radius) :
    s₁.IsSeparated s₂ ↔ s₁.radius + s₂.radius < dist s₁.center s₂.center := by
  refine ⟨fun h ↦ ?_, isSeparated_of_dist_center⟩
  obtain ⟨a, ha, ha'⟩ := exists_dist_eq_abs_sub h₁ s₂.center
  obtain ⟨b, hb, hb'⟩ := exists_dist_eq_abs_sub h₂ s₁.center
  rw [dist_comm s₂.center s₁.center] at hb'
  have := (isSeparated_iff_dist.mp h).1 a ha
  have := (isSeparated_iff_dist.mp h).2 b hb
  grind [dist_nonneg]

theorem isSeparated_iff_disjoint_closedBall [Nontrivial V] :
    s₁.IsSeparated s₂ ↔
      Disjoint (Metric.closedBall s₁.center s₁.radius) (Metric.closedBall s₂.center s₂.radius) := by
  refine ⟨fun h ↦ ?_, isSeparated_of_disjoint_closedBall⟩
  by_cases! h₁ : s₁.radius < 0
  · simp [Metric.closedBall_eq_empty.mpr h₁]
  by_cases! h₂ : s₂.radius < 0
  · simp [Metric.closedBall_eq_empty.mpr h₂]
  exact Metric.closedBall_disjoint_closedBall <| (isSeparated_iff_dist_center h₁ h₂).mp h

/-- Sphere `s₁` is called nested in `s₂` if all points on `s₁` are inside `s₂`. -/
def IsNested (s₁ s₂ : Sphere P) : Prop :=
  (s₁ : Set P) ⊆ Metric.ball s₂.center s₂.radius

theorem isNested_of_closedBall_subset_ball
    (h : Metric.closedBall s₁.center s₁.radius ⊆ Metric.ball s₂.center s₂.radius) :
    s₁.IsNested s₂ :=
  Metric.sphere_subset_closedBall.trans h

theorem isNested_of_dist_center (h : s₁.radius + dist s₁.center s₂.center < s₂.radius) :
    s₁.IsNested s₂ :=
  isNested_of_closedBall_subset_ball <| Metric.closedBall_subset_ball' h

theorem isNested_iff_dist_center [Nontrivial V] (h₁ : 0 ≤ s₁.radius) :
    s₁.IsNested s₂ ↔ s₁.radius + dist s₁.center s₂.center < s₂.radius := by
  refine ⟨fun h ↦ ?_, isNested_of_dist_center⟩
  obtain ⟨q, hq, hq'⟩ := exists_dist_eq_add h₁ s₂.center
  simpa [hq', add_comm] using h hq

theorem isNested_iff_closedBall_subset_ball [Nontrivial V] :
    s₁.IsNested s₂ ↔ Metric.closedBall s₁.center s₁.radius ⊆ Metric.ball s₂.center s₂.radius := by
  refine ⟨fun h ↦ ?_, isNested_of_closedBall_subset_ball⟩
  by_cases! h₁ : s₁.radius < 0
  · simp [Metric.closedBall_eq_empty.mpr h₁]
  exact Metric.closedBall_subset_ball' <| (isNested_iff_dist_center h₁).mp h

theorem IsNested.asymm [Nontrivial V] (h : s₁.IsNested s₂) (h₂ : 0 ≤ s₂.radius) :
    ¬ s₂.IsNested s₁ := by
  intro h'
  rw [isNested_iff_dist_center h₂] at h'
  have hd : 0 ≤ dist s₂.center s₁.center := dist_nonneg
  rw [isNested_iff_dist_center (by linarith), dist_comm] at h
  linarith

theorem IsNested.trans [Nontrivial V] (h₁₂ : s₁.IsNested s₂) (h₂₃ : s₂.IsNested s₃) :
    s₁.IsNested s₃ :=
  Set.Subset.trans h₁₂ <| Metric.ball_subset_closedBall.trans <|
    isNested_iff_closedBall_subset_ball.mp h₂₃

theorem IsNested.trans_isSeparated [Nontrivial V] (h₁₂ : s₁.IsNested s₂) (h₂₃ : s₂.IsSeparated s₃) :
    s₁.IsSeparated s₃ :=
  isSeparated_of_disjoint_closedBall <| (isSeparated_iff_disjoint_closedBall.mp h₂₃).mono_left <|
    (isNested_iff_closedBall_subset_ball.mp h₁₂).trans Metric.ball_subset_closedBall

theorem IsSeparated.trans_isNested [Nontrivial V] (h₁₂ : s₁.IsSeparated s₂) (h₃₂ : s₃.IsNested s₂) :
    s₁.IsSeparated s₃ :=
  (h₃₂.trans_isSeparated h₁₂.symm).symm

theorem IsNested.not_isSeparated [Nontrivial V] (h : s₁.IsNested s₂) (h₁ : 0 ≤ s₁.radius) :
    ¬ s₁.IsSeparated s₂ := by
  obtain ⟨p, hp⟩ := Sphere.nonempty_iff.mpr h₁
  exact fun h' ↦ h'.1 hp (Metric.ball_subset_closedBall (h hp))

theorem IsSeparated.not_isNested [Nontrivial V] (h : s₁.IsSeparated s₂) (h₁ : 0 ≤ s₁.radius) :
    ¬ s₁.IsNested s₂ :=
  fun h' ↦ h'.not_isSeparated h₁ h

/-- Spheres `s₁` and `s₂` are called crossing if `s₁` is partially inside and partially outside of
`s₂`. In Euclidean space with dimension two or above, it is equivalent to say the two distinct
spheres share at least two common points (TODO: prove this). -/
def IsCrossing (s₁ s₂ : Sphere P) : Prop :=
  ((s₁ : Set P) ∩ Metric.ball s₂.center s₂.radius).Nonempty ∧
  ((s₁ : Set P) ∩ (Metric.closedBall s₂.center s₂.radius)ᶜ).Nonempty

theorem IsCrossing.abs_sub_lt_dist (h : s₁.IsCrossing s₂) :
    |s₁.radius - s₂.radius| < dist s₁.center s₂.center := by
  obtain ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩ := h
  have := dist_triangle_right p s₁.center s₂.center
  have := dist_triangle q s₁.center s₂.center
  grind [Metric.mem_closedBall, Metric.mem_sphere, Metric.mem_ball]

theorem IsCrossing.dist_lt_radius_add_radius (h : s₁.IsCrossing s₂) :
    dist s₁.center s₂.center < s₁.radius + s₂.radius := by
  obtain ⟨⟨p, hp, hp'⟩, ⟨q, hq, hq'⟩⟩ := h
  have := dist_triangle_left s₁.center s₂.center p
  grind [Metric.mem_ball, Metric.mem_sphere]

include V in
theorem isCrossing_iff_dist_center :
    s₁.IsCrossing s₂ ↔ |s₁.radius - s₂.radius| < dist s₁.center s₂.center ∧
      dist s₁.center s₂.center < s₁.radius + s₂.radius := by
  refine ⟨fun h ↦ ⟨h.abs_sub_lt_dist, h.dist_lt_radius_add_radius⟩, fun ⟨h, h'⟩ ↦ ?_⟩
  have : Nontrivial V :=
    ⟨s₁.center -ᵥ s₂.center, 0, vsub_ne_zero.mpr <| dist_pos.mp ((abs_nonneg _).trans_lt h)⟩
  rw [abs_lt] at h
  have h₁ : 0 ≤ s₁.radius := by linarith
  obtain ⟨p, hp, hp'⟩ := exists_dist_eq_abs_sub h₁ s₂.center
  obtain ⟨q, hq, hq'⟩ := exists_dist_eq_add h₁ s₂.center
  exact ⟨⟨p, hp, by grind [Metric.mem_ball]⟩, ⟨q, hq, by grind [Metric.mem_closedBall]⟩⟩

include V in
theorem isCrossing_comm : s₁.IsCrossing s₂ ↔ s₂.IsCrossing s₁ := by
  rw [isCrossing_iff_dist_center, isCrossing_iff_dist_center]
  grind [dist_comm]

include V in
theorem IsCrossing.symm (h : s₁.IsCrossing s₂) : s₂.IsCrossing s₁ :=
  isCrossing_comm.mp h

theorem IsCrossing.not_isSeparated (h : s₁.IsCrossing s₂) : ¬ s₁.IsSeparated s₂ := by
  obtain ⟨⟨p, hp, hp'⟩, -⟩ := h
  exact fun h' ↦ h'.1 hp (Metric.ball_subset_closedBall hp')

theorem IsSeparated.not_isCrossing (h : s₁.IsSeparated s₂) : ¬ s₁.IsCrossing s₂ :=
  fun h' ↦ h'.not_isSeparated h

theorem IsCrossing.not_isNested (h : s₁.IsCrossing s₂) : ¬ s₁.IsNested s₂ := by
  obtain ⟨-, q, hq, hq'⟩ := h
  exact fun h' ↦ hq' (Metric.ball_subset_closedBall (h' hq))

include V in
theorem IsCrossing.not_isNested' (h : s₁.IsCrossing s₂) : ¬ s₂.IsNested s₁ :=
  h.symm.not_isNested

theorem IsNested.not_isCrossing (h : s₁.IsNested s₂) : ¬ s₁.IsCrossing s₂ :=
  fun h' ↦ h'.not_isNested h

end NormedSpace

section InnerProductSpace
variable [InnerProductSpace ℝ V]

theorem IsSeparated.not_isExtTangent (h : s₁.IsSeparated s₂) : ¬ s₁.IsExtTangent s₂ := by
  rintro ⟨p, hp₁, hp₂, -⟩
  exact h.1 hp₁ (Metric.sphere_subset_closedBall hp₂)

theorem IsExtTangent.not_isSeparated (h : s₁.IsExtTangent s₂) : ¬ s₁.IsSeparated s₂ :=
  fun h' ↦ h'.not_isExtTangent h

theorem IsSeparated.not_isIntTangent (h : s₁.IsSeparated s₂) : ¬ s₁.IsIntTangent s₂ := by
  rintro ⟨p, hp₁, hp₂, -⟩
  exact h.1 hp₁ (Metric.sphere_subset_closedBall hp₂)

theorem IsIntTangent.not_isSeparated (h : s₁.IsIntTangent s₂) : ¬ s₁.IsSeparated s₂ :=
  fun h' ↦ h'.not_isIntTangent h

theorem IsNested.not_isExtTangent (h : s₁.IsNested s₂) : ¬ s₁.IsExtTangent s₂ := by
  rintro ⟨p, hp₁, hp₂, -⟩
  exact (Metric.mem_ball.mp (h hp₁)).ne hp₂

theorem IsExtTangent.not_isNested (h : s₁.IsExtTangent s₂) : ¬ s₁.IsNested s₂ :=
  fun h' ↦ h'.not_isExtTangent h

theorem IsNested.not_isIntTangent (h : s₁.IsNested s₂) : ¬ s₁.IsIntTangent s₂ := by
  rintro ⟨p, hp₁, hp₂, -⟩
  exact (Metric.mem_ball.mp (h hp₁)).ne hp₂

theorem IsIntTangent.not_isNested (h : s₁.IsIntTangent s₂) : ¬ s₁.IsNested s₂ :=
  fun h' ↦ h'.not_isIntTangent h

theorem IsNested.not_isIntTangent' (h : s₁.IsNested s₂) : ¬ s₂.IsIntTangent s₁ := by
  rintro ⟨p, hp₂, hp₁, -⟩
  exact (Metric.mem_ball.mp (h hp₁)).ne hp₂

theorem IsIntTangent.not_isNested' (h : s₁.IsIntTangent s₂) : ¬ s₂.IsNested s₁ :=
  fun h' ↦ h'.not_isIntTangent' h

theorem IsCrossing.not_isExtTangent (h : s₁.IsCrossing s₂) : ¬ s₁.IsExtTangent s₂ :=
  fun h' ↦ h.dist_lt_radius_add_radius.ne h'.dist_center

theorem IsExtTangent.not_isCrossing (h : s₁.IsExtTangent s₂) : ¬ s₁.IsCrossing s₂ :=
  fun h' ↦ h'.not_isExtTangent h

theorem IsCrossing.not_isIntTangent (h : s₁.IsCrossing s₂) : ¬ s₁.IsIntTangent s₂ := by
  intro h'
  have := h.abs_sub_lt_dist
  rw [h'.dist_center, abs_sub_comm] at this
  exact this.not_ge (le_abs_self _)

theorem IsIntTangent.not_isCrossing (h : s₁.IsIntTangent s₂) : ¬ s₁.IsCrossing s₂ :=
  fun h' ↦ h'.not_isIntTangent h

theorem heptachotomy :
    s₁.IsSeparated s₂ ∨ s₁.IsExtTangent s₂ ∨ s₁.IsCrossing s₂ ∨ s₁.IsIntTangent s₂ ∨
    s₂.IsIntTangent s₁ ∨ s₁.IsNested s₂ ∨ s₂.IsNested s₁ := by
  rcases (s₁ : Set P).eq_empty_or_nonempty with he₁ | ⟨p, hp⟩
  · simp [IsNested, he₁]
  rcases (s₂ : Set P).eq_empty_or_nonempty with he₂ | ⟨q, hq⟩
  · simp [IsNested, he₂]
  have h₁ : 0 ≤ s₁.radius := radius_nonneg_of_mem hp
  have h₂ : 0 ≤ s₂.radius := radius_nonneg_of_mem hq
  rcases subsingleton_or_nontrivial V with _ | _
  · suffices s₁.IsIntTangent s₂ by simp [this]
    have : Subsingleton P := (AddTorsor.subsingleton_iff V P).mp inferInstance
    exact ⟨p, hp, Subsingleton.elim p q ▸ hq, by simp [Subsingleton.elim s₁.center p]⟩
  rw [isSeparated_iff_dist_center h₁ h₂, isExtTangent_iff_dist_center,
    isCrossing_iff_dist_center, isIntTangent_iff_dist_center, isIntTangent_iff_dist_center,
    isNested_iff_dist_center h₁, isNested_iff_dist_center h₂]
  grind [dist_comm]

end InnerProductSpace

end EuclideanGeometry.Sphere
