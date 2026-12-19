/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.FieldTheory.Minpoly.IsIntegrallyClosed

/-!
# Primitive minimal polynomials

For a normalized GCD domain `R` with fraction field `F`, `minpoly.primitive R F x` is the
polynomial over `R` obtained by clearing denominators in `minpoly F x`, taking its primitive part,
and normalizing. It is zero when `x` is transcendental over `F`. Over `ℤ`, a nonzero result has
positive leading coefficient.

## Main results

* `minpoly.primitive_dvd_iff`: the primitive minimal polynomial divides exactly the polynomials
  over `R` that vanish at `x`.
* `minpoly.map_primitive`: over `F`, the primitive minimal polynomial is the monic minimal
  polynomial multiplied by the leading coefficient of the former.
* `minpoly.primitive_eq_minpoly`: if `R` is integrally closed and `x` is integral over `R`, the
  primitive minimal polynomial agrees with `minpoly R x`.
-/

@[expose] public section

open Polynomial IsLocalization
open scoped nonZeroDivisors

namespace minpoly

variable (R F : Type*) [CommRing R] [NormalizedGCDMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F]

section Ring

variable {K : Type*} [Ring K] [Algebra F K] {x : K}

/-- The normalized primitive polynomial over `R` obtained from the minimal polynomial over its
fraction field `F`. This is zero if `x` is transcendental over `F`. -/
noncomputable def primitive (x : K) : R[X] :=
  normalizedPrimPartIntegerNormalization R⁰ (minpoly F x)

lemma primitive_eq_zero (hx : ¬IsIntegral F x) : primitive R F x = 0 := by
  simp [primitive, minpoly.eq_zero hx]

lemma primitive_eq_zero_iff : primitive R F x = 0 ↔ ¬IsIntegral F x := by
  rw [primitive, normalizedPrimPartIntegerNormalization_eq_zero_iff]
  exact ⟨fun h hx ↦ minpoly.ne_zero hx h, minpoly.eq_zero⟩

lemma primitive_ne_zero_iff : primitive R F x ≠ 0 ↔ IsIntegral F x := by
  rw [Ne, primitive_eq_zero_iff, not_not]

lemma primitive_ne_zero (hx : IsIntegral F x) : primitive R F x ≠ 0 :=
  (primitive_ne_zero_iff R F).2 hx

theorem primitive_isPrimitive (hx : IsIntegral F x) : (primitive R F x).IsPrimitive :=
  normalizedPrimPartIntegerNormalization_isPrimitive R⁰ (minpoly.ne_zero hx)

theorem content_primitive (hx : IsIntegral F x) : (primitive R F x).content = 1 :=
  (primitive_isPrimitive R F hx).content_eq_one

@[simp]
theorem normalize_primitive : normalize (primitive R F x) = primitive R F x :=
  normalize_normalizedPrimPartIntegerNormalization R⁰ (minpoly F x)

@[simp]
theorem natDegree_primitive : (primitive R F x).natDegree = (minpoly F x).natDegree :=
  natDegree_normalizedPrimPartIntegerNormalization R⁰ (minpoly F x)

@[simp]
theorem degree_primitive : (primitive R F x).degree = (minpoly F x).degree :=
  degree_normalizedPrimPartIntegerNormalization R⁰ (minpoly F x)

/-- The mapped primitive minimal polynomial divides the monic minimal polynomial. -/
theorem primitive_map_dvd : (primitive R F x).map (algebraMap R F) ∣ minpoly F x :=
  normalizedPrimPartIntegerNormalization_dvd R⁰ (minpoly F x)

/-- Over the fraction field, the primitive minimal polynomial is the monic minimal polynomial
multiplied by the leading coefficient of the former. -/
theorem map_primitive :
    (primitive R F x).map (algebraMap R F) =
      C (algebraMap R F (primitive R F x).leadingCoeff) * minpoly F x := by
  by_cases hx : IsIntegral F x
  · obtain ⟨c, hc⟩ : ∃ c : F, minpoly F x = C c * (primitive R F x).map (algebraMap R F) :=
      normalizedPrimPartIntegerNormalization_dvd' R⁰ (minpoly F x)
    have hl := congrArg leadingCoeff hc
    rw [(minpoly.monic hx).leadingCoeff, leadingCoeff_mul, leadingCoeff_C,
      leadingCoeff_map_of_injective (IsFractionRing.injective R F)] at hl
    ext n
    grind
  · simp [primitive_eq_zero R F hx, minpoly.eq_zero hx]

/-- The primitive minimal polynomial of an algebraic element of a domain is irreducible. -/
theorem primitive_irreducible [IsDomain K] (hx : IsIntegral F x) :
    Irreducible (primitive R F x) :=
  normalizedPrimPartIntegerNormalization_irreducible R⁰ (minpoly.natDegree_pos hx).ne'
    (minpoly.prime hx).irreducible

variable [Algebra R K] [IsScalarTower R F K]

@[simp]
theorem aeval_primitive : Polynomial.aeval x (primitive R F x) = 0 := by
  rw [← Polynomial.aeval_map_algebraMap F, map_primitive, map_mul, minpoly.aeval, mul_zero]

/-- The primitive minimal polynomial divides exactly the polynomials over `R` vanishing at `x`. -/
theorem primitive_dvd_iff {p : R[X]} : primitive R F x ∣ p ↔ Polynomial.aeval x p = 0 := by
  constructor
  · intro h
    exact aeval_eq_zero_of_dvd_aeval_eq_zero h (aeval_primitive R F)
  · intro h
    have hd := minpoly.dvd F x (p := p.map (algebraMap R F)) (by
      rwa [aeval_map_algebraMap])
    by_cases hx : IsIntegral F x
    · let : IsDomain R := (IsFractionRing.injective R F).isDomain (algebraMap R F)
      exact (primitive_isPrimitive R F hx).dvd_of_fraction_map_dvd_fraction_map
        ((primitive_map_dvd R F).trans hd)
    · rw [minpoly.eq_zero hx, zero_dvd_iff,
        Polynomial.map_eq_zero_iff (IsFractionRing.injective R F)] at hd
      simp [hd]

end Ring

/-- For an element integral over an integrally closed domain, the primitive minimal polynomial
agrees with the monic minimal polynomial over that domain. -/
theorem primitive_eq_minpoly [IsDomain R] [IsIntegrallyClosed R] {K : Type*} [CommRing K]
    [IsDomain K] [Algebra F K] [Algebra R K] [IsScalarTower R F K] {x : K}
    (hx : IsIntegral R x) : primitive R F x = minpoly R x := by
  unfold primitive
  rw [minpoly.isIntegrallyClosed_eq_field_fractions' F hx,
    normalizedPrimPartIntegerNormalization_algebraMap R⁰ (minpoly.ne_zero hx),
    (minpoly.monic hx).isPrimitive.primPart_eq, (minpoly.monic hx).normalize_eq_self]

end minpoly
