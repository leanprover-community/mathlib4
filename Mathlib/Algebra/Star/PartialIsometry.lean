/-
Copyright (c) 2026 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Algebra.Star.Unitary

/-! # Partial isometries on ⋆-rings

In this file we define partial isometries on ⋆-rings.
An element `x` is a _star partial isometry_ (`IsStarPartialIsometry`) when `x * star x * x = x`.

In a ⋆-ring with a proper star, a partial isometry `x` is equivalent to `star x * x`
being a star projection.
This is of course equivalent to `star x * x` being an idempotent.
See `isStarPartialIsometry_tfae` for a list of equivalences.

In a ⋆-ring with a proper star, star projections are precisely idempotent normal elements,
and also idempotent star partial isometries. See `IsIdempotentElem.isStarProjection_tfae` for a list
of equivalences for idempotent elements. -/

public section

/-- An element `x` is a _star partial isometry_ when `x * star x * x = x`.

This is equivalent to `star x * x` being a star projection
(see `isStarPartialIsometry_iff_isStarProjection_star_mul_self` and
`isStarPartialIsometry_tfae`). -/
def IsStarPartialIsometry {R : Type*} [Mul R] [Star R] (x : R) : Prop := x * star x * x = x

lemma isStarPartialIsometry_iff {R : Type*} [Mul R] [Star R] {x : R} :
    IsStarPartialIsometry x ↔ x * star x * x = x := .rfl

variable {R : Type*} {x : R}

namespace IsStarPartialIsometry

lemma mul_star_mul_self [Mul R] [Star R] (h : IsStarPartialIsometry x) : x * star x * x = x := h

protected lemma _root_.IsStarProjection.isStarPartialIsometry [Mul R] [Star R]
    (hx : IsStarProjection x) : IsStarPartialIsometry x := by
  simp [isStarPartialIsometry_iff, hx.isSelfAdjoint.star_eq, hx.isIdempotentElem.eq]

variable (R) in
@[simp] protected lemma zero [MulZeroClass R] [Star R] : IsStarPartialIsometry (0 : R) := by
  simp [isStarPartialIsometry_iff]

variable (R) in
@[simp] protected lemma one [MulOneClass R] [Star R] [InvolutiveStar R] [StarMul R] :
    IsStarPartialIsometry (1 : R) :=
  (IsStarProjection.one R).isStarPartialIsometry

section map
variable {S : Type*} [Mul R] [Star R] [Mul S] [Star S]
    {F : Type*} [FunLike F R S] [StarHomClass F R S] [MulHomClass F R S]

protected lemma map (hx : IsStarPartialIsometry x) (f : F) :
    IsStarPartialIsometry (f x) := by
  simp [isStarPartialIsometry_iff, ← map_star, ← map_mul, hx.mul_star_mul_self]

protected lemma _root_.Function.Injective.isStarPartialIsometry_iff (f : F)
    (hf : Function.Injective f) : IsStarPartialIsometry (f x) ↔ IsStarPartialIsometry x := by
  simp [isStarPartialIsometry_iff, ← map_star, ← map_mul, hf.eq_iff]

alias ⟨of_map, _⟩ := Function.Injective.isStarPartialIsometry_iff

end map

@[simp] lemma _root_.isStarPartialIsometry_neg_iff [NonUnitalNonAssocRing R] [Star R]
    [StarAddMonoid R] : IsStarPartialIsometry (-x) ↔ IsStarPartialIsometry x := by
  simp [isStarPartialIsometry_iff, star_neg, neg_mul]

protected alias ⟨_, neg⟩ := isStarPartialIsometry_neg_iff

section Semigroup
variable [Semigroup R] [Star R] [InvolutiveStar R] [StarMul R]

protected lemma star (hx : IsStarPartialIsometry x) :
    IsStarPartialIsometry (star x) := by
  simpa [isStarPartialIsometry_iff, mul_assoc] using congr(star $hx)

@[simp] lemma _root_.isStarPartialIsometry_star_iff :
    IsStarPartialIsometry (star x) ↔ IsStarPartialIsometry x :=
  ⟨fun hx ↦ by simpa using hx.star, .star⟩

lemma star_mul_mul_star_self (hx : IsStarPartialIsometry x) :
    star x * x * star x = star x := by
  simpa using hx.star.mul_star_mul_self

lemma isStarProjection_star_mul_self (hx : IsStarPartialIsometry x) :
    IsStarProjection (star x * x) := by
  grind [IsStarPartialIsometry, isStarProjection_iff', IsSelfAdjoint.star_mul_self]

lemma isStarProjection_mul_star_self (hx : IsStarPartialIsometry x) :
    IsStarProjection (x * star x) := by
  simpa using hx.star.isStarProjection_star_mul_self

end Semigroup

lemma mul_eq_zero_iff [SemigroupWithZero R] [Star R] (hx : IsStarPartialIsometry x) {y : R} :
    x * y = 0 ↔ star x * x * y = 0 := by
  refine ⟨fun h ↦ by simp [mul_assoc, h], fun h ↦ ?_⟩
  simpa [← mul_assoc, hx.mul_star_mul_self] using congr(x * $h)

section Monoid
variable [Monoid R]

lemma of_star_mul_self_eq_one [Star R] (hx : star x * x = 1) :
    IsStarPartialIsometry x := by
  simp [isStarPartialIsometry_iff, mul_assoc, hx]

lemma of_mul_star_self_eq_one [Star R] (hx : x * star x = 1) :
    IsStarPartialIsometry x := by
  simp [isStarPartialIsometry_iff, hx]

lemma of_mem_unitary [Star R] [InvolutiveStar R] [StarMul R] (hx : x ∈ unitary R) :
    IsStarPartialIsometry x :=
  of_star_mul_self_eq_one (Unitary.mem_iff.mp hx).1

lemma _root_.mem_unitary_iff_isStarPartialIsometry_and_isUnit [Star R] [InvolutiveStar R]
    [StarMul R] : x ∈ unitary R ↔ IsStarPartialIsometry x ∧ IsUnit x := by
  refine ⟨fun h ↦ ⟨.of_mem_unitary h, isUnit_of_mem_unitary h⟩, fun ⟨hx, hu⟩ ↦ ?_⟩
  rw [hu.mem_unitary_iff_star_mul_self, ← hu.mul_eq_left, ← mul_assoc, hx.mul_star_mul_self]

end Monoid
end IsStarPartialIsometry

section IsProperStar
variable [NonUnitalRing R] [Star R] [StarRing R] [IsProperStar R]

lemma isStarPartialIsometry_iff_isStarProjection_star_mul_self :
    IsStarPartialIsometry x ↔ IsStarProjection (star x * x) := by
  refine ⟨IsStarPartialIsometry.isStarProjection_star_mul_self, fun hx ↦ ?_⟩
  rw [isStarPartialIsometry_iff, ← sub_eq_zero, ← star_mul_self_eq_zero]
  simp [sub_mul, mul_sub, ← mul_assoc]
  grind [hx.isIdempotentElem.eq]

lemma isStarPartialIsometry_iff_isStarProjection_mul_star_self :
    IsStarPartialIsometry x ↔ IsStarProjection (x * star x) := by
  simpa using isStarPartialIsometry_iff_isStarProjection_star_mul_self (x := star x)

/-- Given an element `x` in a ⋆-ring with a proper star, the following are equivalent:
1. `x` is a star partial isometry,
2. `star x` is a star partial isometry,
3. `x * star x * x = x`,
4. `star x * x * star x = star x`,
5. `star x * x` is a star projection,
6. `x * star x` is a star projection,
7. `star x * x` is an idempotent,
8. `x * star x` is an idempotent. -/
lemma isStarPartialIsometry_tfae :
    List.TFAE
      [ IsStarPartialIsometry x,
        IsStarPartialIsometry (star x),
        x * star x * x = x,
        star x * x * star x = star x,
        IsStarProjection (star x * x),
        IsStarProjection (x * star x),
        IsIdempotentElem (star x * x),
        IsIdempotentElem (x * star x) ] := by
  tfae_have 1 ↔ 2 := by simp
  tfae_have 1 ↔ 3 := isStarPartialIsometry_iff
  tfae_have 3 ↔ 4 := by constructor <;> intro h <;> simpa [mul_assoc] using congr(star $h)
  tfae_have 1 ↔ 5 := isStarPartialIsometry_iff_isStarProjection_star_mul_self
  tfae_have 1 ↔ 6 := isStarPartialIsometry_iff_isStarProjection_mul_star_self
  tfae_have 5 ↔ 7 := by simp [isStarProjection_iff]
  tfae_have 6 ↔ 8 := by simp [isStarProjection_iff]
  tfae_finish

lemma isStarProjection_star_mul_self_iff_isStarProjection_mul_star_self :
    IsStarProjection (star x * x) ↔ IsStarProjection (x * star x) :=
  isStarPartialIsometry_tfae.out 5 6

lemma isIdempotentElem_star_mul_self_iff_isIdempotentElem_mul_star_self :
    IsIdempotentElem (star x * x) ↔ IsIdempotentElem (x * star x) :=
  isStarPartialIsometry_tfae.out 7 8

@[deprecated (since := "2026-12-04")] alias
  isIdempotentElem_star_mul_self_iff_isIdempotentElem_self_mul_star :=
  isIdempotentElem_star_mul_self_iff_isIdempotentElem_mul_star_self

/-- In a ⋆-ring with a proper star, an element is a star projection if and only if it is
idempotent and a star partial isometry. -/
lemma isStarProjection_iff_isIdempotentElem_and_isStarPartialIsometry :
    IsStarProjection x ↔ IsIdempotentElem x ∧ IsStarPartialIsometry x := by
  refine ⟨fun h ↦ ⟨h.isIdempotentElem, h.isStarPartialIsometry⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  rw [isStarProjection_iff_star_mul_self_eq_self, ← sub_eq_zero, ← star_mul_self_eq_zero]
  simp only [star_sub, star_mul, star_star, mul_sub, ← mul_assoc, sub_mul,
    hx₂.star_mul_mul_star_self]
  simp [← star_mul, hx₁.eq, mul_assoc]

/-- In a ⋆-ring with a proper star, an element is a star projection if and only if it is
idempotent and normal. -/
lemma isStarProjection_iff_isIdempotentElem_and_isStarNormal :
    IsStarProjection x ↔ IsIdempotentElem x ∧ IsStarNormal x := by
  refine ⟨fun h ↦ ⟨h.isIdempotentElem, h.isStarNormal⟩, fun ⟨hx₁, hx₂⟩ ↦ ?_⟩
  rw [isStarProjection_iff_star_mul_self_eq_self, ← sub_eq_zero, ← star_mul_self_eq_zero]
  simp [sub_mul, mul_sub]
  grind [IsIdempotentElem.eq]

/-- Given an element `x` in a ⋆-ring with a proper star, the following are equivalent:
1. `x` is a star projection,
2. `x` is self-adjoint,
3. `x` is normal,
4. `x` is a star partial isometry. -/
lemma IsIdempotentElem.isStarProjection_tfae (hx : IsIdempotentElem x) :
    List.TFAE
      [ IsStarProjection x,
        IsSelfAdjoint x,
        IsStarNormal x,
        IsStarPartialIsometry x ] := by
  tfae_have 1 ↔ 2 := by simp [isStarProjection_iff, hx]
  tfae_have 1 ↔ 3 := by simp [isStarProjection_iff_isIdempotentElem_and_isStarNormal, hx]
  tfae_have 1 ↔ 4 := by simp [isStarProjection_iff_isIdempotentElem_and_isStarPartialIsometry, hx]
  tfae_finish

/-- In a ⋆-ring with a proper star, idempotent elements are self-adjoint if and only if
they are normal. -/
lemma IsIdempotentElem.isSelfAdjoint_iff_isStarNormal (hx : IsIdempotentElem x) :
    IsSelfAdjoint x ↔ IsStarNormal x := hx.isStarProjection_tfae.out 2 3

/-- In a ⋆-ring with a proper star, idempotent elements are self-adjoint if and only if
they are star partial isometries. -/
lemma IsIdempotentElem.isSelfAdjoint_iff_isStarPartialIsometry (hx : IsIdempotentElem x) :
    IsSelfAdjoint x ↔ IsStarPartialIsometry x := hx.isStarProjection_tfae.out 2 4

/-- In a ⋆-ring with a proper star, idempotent elements are normal if and only if
they are star partial isometries. -/
lemma IsIdempotentElem.isStarNormal_iff_isStarPartialIsometry (hx : IsIdempotentElem x) :
    IsStarNormal x ↔ IsStarPartialIsometry x := hx.isStarProjection_tfae.out 3 4

lemma IsStarPartialIsometry.isStarPartialIsometry_mul_iff_commute {y : R}
    (hx : IsStarPartialIsometry x) (hy : IsStarPartialIsometry y) :
    IsStarPartialIsometry (x * y) ↔ Commute (star x * x) (y * star y) := by
  refine ⟨fun hxy ↦ ?_, fun h ↦ ?_⟩
  · suffices IsStarProjection (star x * x * (y * star y)) by
      rwa [← hx.isStarProjection_star_mul_self.isStarProjection_mul_iff_commute
        hy.isStarProjection_mul_star_self]
    rw [isStarProjection_iff_isIdempotentElem_and_isStarPartialIsometry]
    simp only [isStarPartialIsometry_iff, star_mul, star_star]
    grind [isStarPartialIsometry_iff, isIdempotentElem_iff, star_mul]
  · grind [isStarPartialIsometry_iff, star_mul]

end IsProperStar
