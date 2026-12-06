/-
Copyright (c) 2026 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Star.PartialIsometry

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Partial isometries on star ordered rings

This file collects some results on star partial isometries on star ordered rings.
In particular, an element is a star projection if and only if it is a nonnegative
star partial isometry. -/

public section

variable {R : Type*}
  [NonUnitalRing R] [StarRing R] [PartialOrder R] [StarOrderedRing R] [IsProperStar R]

/-- In a star-ordered ring with a proper star, a nonnegative star partial isometry is a
star projection. -/
lemma IsStarPartialIsometry.isStarProjection_of_nonneg {x : R}
    (hx : IsStarPartialIsometry x) (hx₀ : 0 ≤ x) : IsStarProjection x := by
  have h₃ : x * x * x = x := by simpa [hx₀.star_eq] using hx.mul_star_mul_self
  have hx' : IsSelfAdjoint (x * x - x) := by simp [IsSelfAdjoint, hx₀.star_eq]
  refine ⟨sub_eq_zero.mp <| star_mul_self_eq_zero.mp ?_, hx₀.star_eq⟩
  refine le_antisymm (neg_nonneg.mp ?_) (star_mul_self_nonneg _)
  calc
    0 ≤ (x * x - x) * x * (x * x - x) := hx'.conjugate_nonneg hx₀
    _ = -(star (x * x - x) * (x * x - x)) := by noncomm_ring [h₃, ↓hx'.star_eq]

lemma isStarProjection_iff_isStarPartialIsometry_and_nonneg {x : R} :
    IsStarProjection x ↔ IsStarPartialIsometry x ∧ 0 ≤ x :=
  ⟨fun hx ↦ ⟨hx.isStarPartialIsometry, hx.nonneg⟩, fun hx ↦ hx.1.isStarProjection_of_nonneg hx.2⟩

/-- In a star-ordered ring with a proper star, star partial isometries are nonnegative
if and only if they are idempotent. -/
lemma IsStarPartialIsometry.nonneg_iff_isIdempotentElem {x : R} (hx : IsStarPartialIsometry x) :
    0 ≤ x ↔ IsIdempotentElem x := by
  revert hx
  rw [← and_congr_left_iff, and_comm, ← isStarProjection_iff_isStarPartialIsometry_and_nonneg,
    isStarProjection_iff_isIdempotentElem_and_isStarPartialIsometry]
