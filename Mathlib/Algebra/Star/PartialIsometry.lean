/-
Copyright (c) 2026 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Algebra.Star.Unitary

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Partial isometries on ⋆-rings

In this file we define partial isometries on ⋆-rings.
An element `x` is *partial isometry* (`IsPartialIsometry`) when `x * star x * x = x`.

A partial isometry is equivalent to `star x * x` being a star projection.
This is of course equivalent to `star x * x` being an idempotent.
See `isPartialIsometry_tfae` for a list of equivalences. -/

public section

/-- An element `x` is a partial isometry when `x * star x * x = x`.

This is equivalent to `star x * x` being a star projection
(see `isPartialIsometry_iff_isStarProjection_star_mul_self`
and `isPartialIsometry_tfae`). -/
def IsPartialIsometry {R : Type*} [Mul R] [Star R] (x : R) : Prop := x * star x * x = x

lemma isPartialIsometry_iff {R : Type*} [Mul R] [Star R] {x : R} :
    IsPartialIsometry x ↔ x * star x * x = x := .rfl

namespace IsPartialIsometry
variable {R : Type*} {x : R}

lemma mul_star_mul_self [Mul R] [Star R] (h : IsPartialIsometry x) : x * star x * x = x := h

variable (R) in
@[simp] protected lemma zero [MulZeroClass R] [Star R] : IsPartialIsometry (0 : R) := by
  simp [isPartialIsometry_iff]

variable (R) in
@[simp] protected lemma one [NonAssocSemiring R] [StarRing R] : IsPartialIsometry (1 : R) := by
  simp [isPartialIsometry_iff]

protected lemma _root_.IsStarProjection.isPartialIsometry [Mul R] [Star R]
    (hx : IsStarProjection x) : IsPartialIsometry x := by
  simp [isPartialIsometry_iff, hx.isSelfAdjoint.star_eq, hx.isIdempotentElem.eq]

section Semigroup
variable [Semigroup R] [StarMul R]

protected lemma star (hx : IsPartialIsometry x) :
    IsPartialIsometry (star x) := by
  simpa [isPartialIsometry_iff, mul_assoc] using congr(star $hx)

@[simp] lemma _root_.isPartialIsometry_star_iff :
    IsPartialIsometry (star x) ↔ IsPartialIsometry x :=
  ⟨fun hx ↦ by simpa using hx.star, .star⟩

lemma star_mul_mul_star_self (hx : IsPartialIsometry x) :
    star x * x * star x = star x := by
  simpa using hx.star.mul_star_mul_self

lemma isStarProjection_star_mul_self (hx : IsPartialIsometry x) :
    IsStarProjection (star x * x) := by
  grind [IsPartialIsometry, isStarProjection_iff', IsSelfAdjoint.star_mul_self]

lemma isStarProjection_mul_star_self (hx : IsPartialIsometry x) :
    IsStarProjection (x * star x) := by
  simpa using hx.star.isStarProjection_star_mul_self

end Semigroup

section Monoid
variable [Monoid R]

lemma of_star_mul_self_eq_one [Star R] (hx : star x * x = 1) :
    IsPartialIsometry x := by
  simp [isPartialIsometry_iff, mul_assoc, hx]

lemma of_mul_star_self_eq_one [Star R] (hx : x * star x = 1) :
    IsPartialIsometry x := by
  simp [isPartialIsometry_iff, hx]

lemma of_mem_unitary [StarMul R] (hx : x ∈ unitary R) :
    IsPartialIsometry x :=
  of_star_mul_self_eq_one (Unitary.mem_iff.mp hx).1

end Monoid

@[simp] lemma _root_.isStarProjection_star_iff [Mul R] [StarMul R] :
    IsStarProjection (star x) ↔ IsStarProjection x := by
  simp [isStarProjection_iff, IsIdempotentElem, ← star_mul]

alias ⟨_, _root_.IsStarProjection.star⟩ := isStarProjection_star_iff

lemma _root_.isPartialIsometry_iff_isStarProjection_star_mul_self
    [NonUnitalRing R] [StarRing R] [IsProperStar R] :
    IsPartialIsometry x ↔ IsStarProjection (star x * x) := by
  refine ⟨isStarProjection_star_mul_self, fun hx ↦ ?_⟩
  rw [isPartialIsometry_iff, ← sub_eq_zero, ← star_mul_self_eq_zero]
  simp [sub_mul, mul_sub, ← mul_assoc]
  grind [hx.isIdempotentElem.eq]

lemma _root_.isPartialIsometry_iff_isStarProjection_mul_star_self
    [NonUnitalRing R] [StarRing R] [IsProperStar R] {x : R} :
    IsPartialIsometry x ↔ IsStarProjection (x * star x) := by
  simpa using isPartialIsometry_iff_isStarProjection_star_mul_self (x := star x)

/-- Given an element `x` in a ⋆-ring with a proper star, the following are equivalent:
1. `x` is a partial isometry,
2. `star x` is a partial isometry,
3. `x * star x * x = x`,
4. `star x * x * star x = star x`,
5. `star x * x` is a star projection,
6. `x * star x` is a star projection,
7. `star x * x` is an idempotent,
8. `x * star x` is an idempotent. -/
lemma isPartialIsometry_tfae [NonUnitalRing R] [StarRing R] [IsProperStar R] {x : R} :
    List.TFAE
      [ IsPartialIsometry x,
        IsPartialIsometry (star x),
        x * star x * x = x,
        star x * x * star x = star x,
        IsStarProjection (star x * x),
        IsStarProjection (x * star x),
        IsIdempotentElem (star x * x),
        IsIdempotentElem (x * star x) ] := by
  tfae_have 1 ↔ 2 := by simp
  tfae_have 1 ↔ 3 := isPartialIsometry_iff
  tfae_have 3 ↔ 4 := by constructor <;> intro h <;> simpa [mul_assoc] using congr(star $h)
  tfae_have 1 ↔ 5 := isPartialIsometry_iff_isStarProjection_star_mul_self
  tfae_have 1 ↔ 6 := isPartialIsometry_iff_isStarProjection_mul_star_self
  tfae_have 5 ↔ 7 := by simp [isStarProjection_iff]
  tfae_have 6 ↔ 8 := by simp [isStarProjection_iff]
  tfae_finish

lemma isIdempotentElem_star_mul_self_iff_isIdempotentElem_self_mul_star
    [NonUnitalRing R] [StarRing R] [IsProperStar R] :
    IsIdempotentElem (star x * x) ↔ IsIdempotentElem (x * star x) :=
  isPartialIsometry_tfae.out 7 8

---

-- open ContinuousLinearMap in
-- example
--     {𝕜 E : Type*} [RCLike 𝕜] [NormedAddCommGroup E] [InnerProductSpace 𝕜 E] [CompleteSpace E]
--     {T : E →L[𝕜] E} : IsPartialIsometry T ↔ ∀ x ∈ T.kerᗮ, ‖T x‖ = ‖x‖ := by
--   sorry

end IsPartialIsometry
