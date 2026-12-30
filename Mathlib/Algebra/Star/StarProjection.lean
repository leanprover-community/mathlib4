/-
Copyright (c) 2025 Monica Omar. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Monica Omar
-/
module

public import Mathlib.Algebra.Ring.Idempotent
public import Mathlib.Algebra.Star.SelfAdjoint

/-!
# Star projections

This file defines star projections, which are self-adjoint idempotents.
Equivalently, `p` is a star projection if and only if `star p * p = p`
(equivalently, `p * star p = p`) - see `isStarProjection_iff_star_mul_self_eq_self`
and `isStarProjection_iff_mul_star_self_eq_self`.

In star-ordered rings, star projections are non-negative.
(See `IsStarProjection.nonneg` in `Mathlib/Algebra/Order/Star/Basic.lean`.)
-/

public section

variable {R : Type*}

/-- A star projection is a self-adjoint idempotent. -/
@[mk_iff]
structure IsStarProjection [Mul R] [Star R] (p : R) : Prop where
  protected isIdempotentElem : IsIdempotentElem p
  protected isSelfAdjoint : IsSelfAdjoint p

attribute [grind →, aesop safe forward]
  IsStarProjection.isIdempotentElem IsStarProjection.isSelfAdjoint

namespace IsStarProjection

variable {p q : R}

lemma _root_.isStarProjection_iff' [Mul R] [Star R] :
    IsStarProjection p ↔ p * p = p ∧ star p = p :=
  isStarProjection_iff _

@[simp] lemma _root_.isStarProjection_star_iff [Mul R] [Star R] [InvolutiveStar R] [StarMul R]
    {x : R} : IsStarProjection (star x) ↔ IsStarProjection x := by
  simp [isStarProjection_iff, isIdempotentElem_iff, ← star_mul]

protected alias ⟨_, star⟩ := isStarProjection_star_iff

lemma _root_.isStarProjection_iff_star_mul_self_eq_self [Mul R] [Star R] [InvolutiveStar R]
    [StarMul R] : IsStarProjection p ↔ star p * p = p := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · simp [h.isSelfAdjoint.star_eq, h.isIdempotentElem.eq]
  · have : star p = p := by rw [← h]; simp
    grind [isStarProjection_iff']

lemma _root_.isStarProjection_iff_mul_star_self_eq_self [Mul R] [Star R] [InvolutiveStar R]
    [StarMul R] : IsStarProjection p ↔ p * star p = p := by
  simpa [← star_inj (y := p)] using isStarProjection_iff_star_mul_self_eq_self (p := star p)

theorem isStarNormal [Mul R] [Star R]
    (hp : IsStarProjection p) : IsStarNormal p :=
  hp.isSelfAdjoint.isStarNormal

protected theorem map {A B : Type*} [Mul A] [Star A] [Mul B] [Star B]
    {F : Type*} [FunLike F A B] [StarHomClass F A B] [MulHomClass F A B]
    {x : A} (hx : IsStarProjection x) (f : F) : IsStarProjection (f x) where
  isIdempotentElem := hx.isIdempotentElem.map f
  isSelfAdjoint := hx.isSelfAdjoint.map f

variable (R) in
@[simp]
protected theorem zero [NonUnitalNonAssocSemiring R] [Star R] [StarAddMonoid R] :
    IsStarProjection (0 : R) :=
  ⟨.zero, .zero _⟩

variable (R) in
@[simp]
protected theorem one [MulOneClass R] [Star R] [InvolutiveStar R] [StarMul R] :
    IsStarProjection (1 : R) :=
  ⟨.one, .one _⟩

theorem pow_eq [Monoid R] [Star R] (hp : IsStarProjection p) {n : ℕ} (hn : n ≠ 0) : p ^ n = p :=
  hp.isIdempotentElem.pow_eq hn

theorem pow_succ_eq [Monoid R] [Star R] (hp : IsStarProjection p) (n : ℕ) : p ^ (n + 1) = p :=
  hp.isIdempotentElem.pow_succ_eq n

section NonAssocRing
variable [NonAssocRing R]

theorem one_sub [Star R] [StarRing R] (hp : IsStarProjection p) : IsStarProjection (1 - p) where
  isIdempotentElem := hp.isIdempotentElem.one_sub
  isSelfAdjoint := .sub (.one _) hp.isSelfAdjoint

theorem _root_.isStarProjection_one_sub_iff [Star R] [StarRing R] :
    IsStarProjection (1 - p) ↔ IsStarProjection p :=
  ⟨fun h ↦ sub_sub_cancel 1 p ▸ h.one_sub, .one_sub⟩

alias ⟨of_one_sub, _⟩ := isStarProjection_one_sub_iff

lemma mul_one_sub_self [Star R] (hp : IsStarProjection p) : p * (1 - p) = 0 :=
  hp.isIdempotentElem.mul_one_sub_self

lemma one_sub_mul_self [Star R] (hp : IsStarProjection p) : (1 - p) * p = 0 :=
  hp.isIdempotentElem.one_sub_mul_self

end NonAssocRing

/-- The sum of star projections is a star projection if their product is `0`. -/
protected theorem add [NonUnitalNonAssocSemiring R] [Star R] [StarRing R] (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = 0) : IsStarProjection (p + q) where
  isSelfAdjoint := hp.isSelfAdjoint.add hq.isSelfAdjoint
  isIdempotentElem := hp.isIdempotentElem.add hq.isIdempotentElem <| by
    rw [hpq, zero_add]
    simpa [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congr(star $hpq)

/-- The product of star projections is a star projection if they commute. -/
protected theorem mul [NonUnitalSemiring R] [Star R] [StarRing R] (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : Commute p q) : IsStarProjection (p * q) where
  isSelfAdjoint := (IsSelfAdjoint.commute_iff hp.isSelfAdjoint hq.isSelfAdjoint).mp hpq
  isIdempotentElem := hp.isIdempotentElem.mul_of_commute hpq hq.isIdempotentElem

lemma isStarProjection_mul_iff_commute [NonUnitalSemiring R] [Star R] [StarRing R]
    (hp : IsStarProjection p) (hq : IsStarProjection q) :
    IsStarProjection (p * q) ↔ Commute p q := by
  refine ⟨fun h ↦ ?_, fun h ↦ hp.mul hq h⟩
  rw [hp.isSelfAdjoint.commute_iff hq.isSelfAdjoint]
  exact h.isSelfAdjoint

/-- `q - p` is a star projection when `p * q = p`. -/
theorem sub_of_mul_eq_left [NonUnitalNonAssocRing R] [Star R] [StarRing R] (hp : IsStarProjection p)
    (hq : IsStarProjection q) (hpq : p * q = p) : IsStarProjection (q - p) where
  isSelfAdjoint := hq.isSelfAdjoint.sub hp.isSelfAdjoint
  isIdempotentElem := hp.isIdempotentElem.sub
    hq.isIdempotentElem hpq
    (by simpa [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congr(star $hpq))

/-- `q - p` is a star projection when `q * p = p`. -/
theorem sub_of_mul_eq_right [NonUnitalNonAssocRing R] [Star R] [StarRing R]
    (hp : IsStarProjection p) (hq : IsStarProjection q) (hqp : q * p = p) :
    IsStarProjection (q - p) := hp.sub_of_mul_eq_left hq
  (by simpa [hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq] using congr(star $hqp))

/-- `q - p` is a star projection iff `p * q = p`. -/
theorem sub_iff_mul_eq_left [NonUnitalRing R] [Star R] [StarRing R] [HasUniqueDiv R] {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : IsStarProjection (q - p) ↔ p * q = p := by
  rw [isStarProjection_iff, hp.isIdempotentElem.sub_iff hq.isIdempotentElem]
  simp_rw [hq.isSelfAdjoint.sub hp.isSelfAdjoint, and_true]
  nth_rw 3 [← hp.isSelfAdjoint]
  nth_rw 2 [← hq.isSelfAdjoint]
  rw [← star_mul, star_eq_iff_star_eq, hp.isSelfAdjoint, eq_comm]
  simp_rw [and_self]

/-- `q - p` is a star projection iff `q * p = p`. -/
theorem sub_iff_mul_eq_right [NonUnitalRing R] [Star R] [StarRing R] [HasUniqueDiv R] {p q : R}
    (hp : IsStarProjection p) (hq : IsStarProjection q) : IsStarProjection (q - p) ↔ q * p = p := by
  rw [← star_inj]
  simp [star_mul, hp.isSelfAdjoint.star_eq, hq.isSelfAdjoint.star_eq,
    sub_iff_mul_eq_left hp hq]

theorem add_sub_mul_of_commute [NonUnitalRing R] [Star R] [StarRing R] (hpq : Commute p q)
    (hp : IsStarProjection p) (hq : IsStarProjection q) : IsStarProjection (p + q - p * q) where
  isIdempotentElem := hp.isIdempotentElem.add_sub_mul_of_commute hpq hq.isIdempotentElem
  isSelfAdjoint := .sub (hp.isSelfAdjoint.add hq.isSelfAdjoint)
    ((IsSelfAdjoint.commute_iff hp.isSelfAdjoint hq.isSelfAdjoint).mp hpq)

end IsStarProjection
