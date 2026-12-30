/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Algebra.Spectrum.Pi

/-! # Symmetric star rings

A non-unital star ring `R` is said to be _symmetric_ if `star x * x` is quasiregular
for every `x : R`, or equivalently, `1 + star x * x` is invertible in the unitization.
In a unital symmetric star ring, `1 + star x * x` is invertible in `R` itself.

Note that every complex C⋆-algebra is symmetric because the quasispectrum of `star x * x` is
nonnegative. Symmetry is precisely the condition necessary (and sufficient) to guarantee
that a Banach star `ℝ`-algebra with a C⋆-norm is a C⋆-algebra over `ℝ` (i.e., that its
complexification is a C⋆-algebra over `ℂ`). The canonical example of a Banach star `ℝ`-algebra
with a C⋆-norm that fails to be a real C⋆-algebra is `ℂ` itself, with the usual norm and the
trivial star operation `star z := z`. Then `1 + star I * I = 1 + I * I = 0` is not invertible
in `ℂ`, so `ℂ` is not symmetric as a star `ℝ`-algebra.

Symmetry is also equivalent to a handful of other properties; see the TODO section below.
We choose to define symmetry in terms of quasiregularity because it is the most general concept.

## Main declarations

* `IsSymmetricStarRing`: a typeclass guaranteeing `star x * x` is quasiregular for every `x`.
* `skewAdjoint.isQuasiregular_of_mem`

## TODO

Prove that the following are equivalent for a non-unital star ring `R`:

* `R` is symmetric.
* if `R` is an `ℝ`-algebra, the `ℝ`-quasispectrum of `star x * x` is nonnegative for every `x : R`.
* If `R` is a `ℂ`-algebra, the `ℂ`-quasispectrum of `star x * x` is nonnegative for every `x : R`.
* If `R` is a Banach `ℂ`-algebra, `R` is _Hermitian_; that is, every selfadjoint element
  has real `ℂ`-quasispectrum.
* If `R` is a real Banach star `ℝ`-algebra with a C⋆-norm,
  then `‖star x * x‖ ≤ ‖star x * x + star y * y‖` for any `x y : R`.
-/

public section

/-- A star ring is symmetric if `star x * x` is quasiregular for every `x`. -/
@[mk_iff]
class IsSymmetricStarRing (R : Type*) [NonUnitalSemiring R] [Star R] : Prop where
  isQuasiregular_star_mul_self (x : R) : IsQuasiregular (star x * x)

export IsSymmetricStarRing (isQuasiregular_star_mul_self)

attribute [simp] isQuasiregular_star_mul_self

section NonUnitalSemiring

variable {R : Type*} [NonUnitalSemiring R] [Star R] [StarRing R] [IsSymmetricStarRing R]

@[simp]
theorem isQuasiregular_mul_star_self (x : R) : IsQuasiregular (x * star x) :=
  congr(IsQuasiregular ($(star_star x) * star x)).mp (isQuasiregular_star_mul_self (star x))

omit [StarRing R] in
theorem IsSelfAdjoint.isQuasiregular_mul_self {x : R} (hx : IsSelfAdjoint x) :
    IsQuasiregular (x * x) :=
  congr(IsQuasiregular ($hx.star_eq * x)).mp (isQuasiregular_star_mul_self x)

omit [StarRing R] in
theorem isQuasiregular_star_mul_self_smul_star_mul_self {S : Type*} [Monoid S] [Star S]
    [MulAction S R] [StarModule S R] [IsScalarTower S R R] [SMulCommClass S R R] (s : S) (x : R) :
    IsQuasiregular ((star s * s) • (star x * x)) := by
  rw [← smul_mul_smul_comm, ← star_smul]
  exact isQuasiregular_star_mul_self (s • x)

end NonUnitalSemiring

section NonUnitalRing

variable {R : Type*} [NonUnitalRing R] [Star R] [StarRing R] [IsSymmetricStarRing R]

theorem skewAdjoint.isQuasiregular_of_mem {x : R} (hx : x ∈ skewAdjoint R) :
    IsQuasiregular x := by
  have h : x + -x + x * -x = star x * x := by
    rw [skewAdjoint.mem_iff.mp hx, add_neg_cancel, zero_add, mul_neg, neg_mul]
  exact ((Commute.refl x).neg_right.isQuasiregular_add_add_mul_iff.mp
    (congr(IsQuasiregular $h).mpr (isQuasiregular_star_mul_self x))).left

end NonUnitalRing

section Semiring

variable {R : Type*} [Semiring R] [Star R] [StarRing R] [IsSymmetricStarRing R]

omit [StarRing R] in
@[simp]
theorem isUnit_one_add_star_mul_self (x : R) : IsUnit (1 + star x * x) :=
  (isQuasiregular_star_mul_self x).isUnit_one_add

@[simp]
theorem isUnit_one_add_mul_star_self (x : R) : IsUnit (1 + x * star x) :=
  (isQuasiregular_mul_star_self x).isUnit_one_add

omit [StarRing R] in
theorem IsSelfAdjoint.isUnit_one_add_mul_self {x : R} (hx : IsSelfAdjoint x) :
    IsUnit (1 + x * x) :=
  hx.isQuasiregular_mul_self.isUnit_one_add

variable (R) in
theorem IsSymmetricStarRing.isUnit_two : IsUnit (2 : R) := by
  have h := isUnit_one_add_star_mul_self (1 : R)
  rwa [star_one, one_mul, one_add_one_eq_two] at h

end Semiring

section Ring

variable {R : Type*} [Ring R]

theorem isSymmetricStarRing_iff_forall_isUnit [Star R] :
    IsSymmetricStarRing R ↔ ∀ x : R, IsUnit (1 + star x * x) :=
  ⟨fun _ x ↦ (isQuasiregular_star_mul_self x).isUnit_one_add,
    fun h ↦ ⟨fun x ↦ isQuasiregular_iff_isUnit.mpr (h x)⟩⟩

variable [Star R] [StarRing R] [IsSymmetricStarRing R]

theorem skewAdjoint.isUnit_one_add_of_mem {x : R} (hx : x ∈ skewAdjoint R) : IsUnit (1 + x) :=
  (isQuasiregular_of_mem hx).isUnit_one_add

theorem skewAdjoint.isUnit_one_sub_of_mem {x : R} (hx : x ∈ skewAdjoint R) : IsUnit (1 - x) :=
  sub_eq_add_neg (1 : R) x ▸ isUnit_one_add_of_mem (neg_mem hx)

end Ring

namespace IsSymmetricStarRing

variable {R S : Type*} [NonUnitalSemiring R] [NonUnitalSemiring S]

theorem of_surjective {F : Type*} [Star R] [Star S] [IsSymmetricStarRing R] [FunLike F R S]
    [NonUnitalRingHomClass F R S] [StarHomClass F R S] (f : F) (hf : Function.Surjective f) :
    IsSymmetricStarRing S where
  isQuasiregular_star_mul_self y := by
    obtain ⟨x, rfl⟩ := hf y
    simpa [map_star] using (isQuasiregular_star_mul_self x).map f

instance [Star R] [Star S] [IsSymmetricStarRing R] [IsSymmetricStarRing S] :
    IsSymmetricStarRing (R × S) where
  isQuasiregular_star_mul_self x := (isQuasiregular_prod_iff _ _).mpr
    ⟨isQuasiregular_star_mul_self x.fst, isQuasiregular_star_mul_self x.snd⟩

instance {ι : Type*} {R : ι → Type*} [∀ i, NonUnitalSemiring (R i)] [∀ i, Star (R i)]
    [∀ i, IsSymmetricStarRing (R i)] : IsSymmetricStarRing (Π i, R i) where
  isQuasiregular_star_mul_self x :=
    (isQuasiregular_pi_iff _).mpr fun i ↦ isQuasiregular_star_mul_self (x i)

instance [Star R] [StarRing R] [IsSymmetricStarRing R] : IsSymmetricStarRing Rᵐᵒᵖ where
  isQuasiregular_star_mul_self x :=
    MulOpposite.isQuasiregular_op_iff.mpr (isQuasiregular_mul_star_self x.unop)

end IsSymmetricStarRing
