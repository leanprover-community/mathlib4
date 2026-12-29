/-
Copyright (c) 2026 Fabrizio Barroero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Fabrizio Barroero
-/
module

public import Mathlib.FieldTheory.Minpoly.Field
public import Mathlib.RingTheory.Polynomial.GaussLemma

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
* `minpoly.primitive_eq_minpoly`: if `x` is integral over `R`, the primitive minimal polynomial
  agrees with `minpoly R x`.
* `minpoly.primitive_eq_primitive`: the primitive minimal polynomial is independent of the choice
  of fraction field.
* `minpoly.primitive_monic_iff`: the primitive minimal polynomial is monic exactly when `x` is
  integral over `R`.
-/

@[expose] public section

open Polynomial IsLocalization
open scoped nonZeroDivisors

namespace minpoly

variable (R F : Type*) [CommRing R] [NormalizedGCDMonoid R]
  [Field F] [Algebra R F] [IsFractionRing R F]

variable {K : Type*} [Ring K] [Algebra F K] {x : K}

/-- The normalized primitive polynomial over `R` obtained from the minimal polynomial over its
fraction field `F`. This is zero if `x` is transcendental over `F`. -/
noncomputable def primitive (x : K) : R[X] :=
  primitiveNormalization R⁰ (minpoly F x)

lemma primitive_eq_zero (hx : ¬IsIntegral F x) : primitive R F x = 0 := by
  simp [primitive, minpoly.eq_zero hx]

lemma primitive_eq_zero_iff : primitive R F x = 0 ↔ ¬IsIntegral F x := by
  rw [primitive, primitiveNormalization_eq_zero_iff]
  exact ⟨fun h hx ↦ minpoly.ne_zero hx h, minpoly.eq_zero⟩

lemma primitive_ne_zero_iff : primitive R F x ≠ 0 ↔ IsIntegral F x := by
  rw [Ne, primitive_eq_zero_iff, not_not]

lemma primitive_ne_zero (hx : IsIntegral F x) : primitive R F x ≠ 0 :=
  (primitive_ne_zero_iff R F).2 hx

theorem primitive_isPrimitive (hx : IsIntegral F x) : (primitive R F x).IsPrimitive :=
  primitiveNormalization_isPrimitive R⁰ (minpoly.ne_zero hx)

theorem content_primitive (hx : IsIntegral F x) : (primitive R F x).content = 1 :=
  (primitive_isPrimitive R F hx).content_eq_one

@[simp]
theorem normalize_primitive : normalize (primitive R F x) = primitive R F x :=
  normalize_primitiveNormalization R⁰ (minpoly F x)

@[simp]
theorem natDegree_primitive : (primitive R F x).natDegree = (minpoly F x).natDegree :=
  natDegree_primitiveNormalization R⁰ (minpoly F x)

@[simp]
theorem degree_primitive : (primitive R F x).degree = (minpoly F x).degree :=
  degree_primitiveNormalization R⁰ (minpoly F x)

/-- The mapped primitive minimal polynomial divides the monic minimal polynomial. -/
theorem primitive_map_dvd : (primitive R F x).map (algebraMap R F) ∣ minpoly F x :=
  primitiveNormalization_dvd R⁰ (minpoly F x)

/-- Over the fraction field, the primitive minimal polynomial is the monic minimal polynomial
multiplied by the leading coefficient of the former. -/
theorem map_primitive :
    (primitive R F x).map (algebraMap R F) =
      C (algebraMap R F (primitive R F x).leadingCoeff) * minpoly F x := by
  by_cases hx : IsIntegral F x
  · obtain ⟨c, hc⟩ : ∃ c : F, minpoly F x = C c * (primitive R F x).map (algebraMap R F) :=
      primitiveNormalization_dvd' R⁰ (minpoly F x)
    rw [← leadingCoeff_map_of_injective (IsFractionRing.injective R F), hc, ← mul_assoc,
      ← map_mul, mul_comm _ c, ← leadingCoeff_C c, ← leadingCoeff_mul,
      ← congrArg leadingCoeff hc, (minpoly.monic hx).leadingCoeff, map_one, one_mul]
  · simp [primitive_eq_zero R F hx, minpoly.eq_zero hx]

/-- The primitive minimal polynomial of an algebraic element of a domain is irreducible. -/
theorem primitive_irreducible [IsDomain K] (hx : IsIntegral F x) :
    Irreducible (primitive R F x) :=
  primitiveNormalization_irreducible R⁰ (minpoly.natDegree_pos hx).ne'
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

/-- The primitive minimal polynomial is independent of the choice of fraction field. -/
theorem primitive_eq_primitive (E : Type*) [Field E] [Algebra R E] [IsFractionRing R E]
    [Algebra E K] [IsScalarTower R E K] : primitive R F x = primitive R E x := by
  exact dvd_antisymm_of_normalize_eq (normalize_primitive R F) (normalize_primitive R E)
    ((primitive_dvd_iff R F).mpr (aeval_primitive R E))
    ((primitive_dvd_iff R E).mpr (aeval_primitive R F))

/-- For an element integral over `R`, the primitive minimal polynomial agrees with the monic
minimal polynomial over `R`. -/
theorem primitive_eq_minpoly (hx : IsIntegral R x) : primitive R F x = minpoly R x := by
  let : IsDomain R := (IsFractionRing.injective R F).isDomain (algebraMap R F)
  have hd := (primitive_dvd_iff R F).mpr (minpoly.aeval R x)
  have hm : (primitive R F x).Monic := by
    rw [Monic, ← normalize_primitive R F, leadingCoeff_normalize, normalize_eq_one]
    exact (minpoly.monic hx).isUnit_leadingCoeff_of_dvd hd
  refine minpoly.unique' R x hm (aeval_primitive R F) fun q hq ↦ ?_
  exact or_iff_not_imp_left.mpr fun hq0 h ↦
    hq.not_ge (degree_le_of_dvd ((primitive_dvd_iff R F).mpr h) hq0)

/-- The primitive minimal polynomial of `x` is monic if and only if `x` is integral over `R`. -/
theorem primitive_monic_iff : (primitive R F x).Monic ↔ IsIntegral R x := by
  refine ⟨fun hm ↦ ⟨primitive R F x, hm, aeval_primitive R F⟩, fun hx ↦ ?_⟩
  rw [primitive_eq_minpoly R F hx]
  exact minpoly.monic hx

end minpoly
