/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.QuadraticAlgebra
public import Mathlib.RingTheory.Norm.Basic

/-!
# Quadratic fields

A quadratic field is a number field of degree `2` over `ℚ`, that is, a field of characteristic
zero which is a quadratic extension of `ℚ` in the sense of `Algebra.IsQuadraticExtension`.

## Main definitions

* `NumberField.QuadraticField.integralGen`: a generator of the ring of integers of a quadratic
  field over `ℤ`.

## Main results

* `NumberField.QuadraticField.isFundamentalDiscr_discr`: the discriminant of a quadratic field
  is a fundamental discriminant;
* `NumberField.QuadraticField.nonempty_algEquiv_quadraticAlgebra_int`: the ring of integers of a
  quadratic field is the quadratic algebra over `ℤ` of discriminant `d = discr K`, that is
  `ℤ[√d / 2]` if `d ≡ 0 mod 4` and `ℤ[(1 + √d) / 2]` if `d ≡ 1 mod 4`;
* `NumberField.QuadraticField.nonempty_algEquiv_quadraticAlgebra_discr`: every quadratic field
  is `ℚ(√(discr K))`;
* `NumberField.QuadraticField.nonempty_algEquiv_iff_discr_eq`: the discriminant is a complete
  invariant of quadratic fields;
* `NumberField.QuadraticField.adjoin_integralGen_eq_top`: the ring of integers of a quadratic
  field is generated over `ℤ` by the single element `integralGen K`.
-/

public section

open NumberField Polynomial

open scoped QuadraticAlgebra

namespace NumberField.QuadraticField

/-- If the ring of integers of `K` is `QuadraticAlgebra ℤ a b`, then the discriminant
of `K` is the discriminant of that quadratic algebra. -/
theorem discr_eq_quadraticAlgebra_discr {K : Type*} [Field K] [NumberField K] {a b : ℤ}
    (f : 𝓞 K ≃+* QuadraticAlgebra ℤ a b) :
    discr K = QuadraticAlgebra.discr a b := by
  rw [← discr_eq_discr K ((QuadraticAlgebra.basis a b).map f.toIntAlgEquiv.symm),
    Module.Basis.coe_map, RingEquiv.symm_toIntAlgEquiv, AlgEquiv.coe_toLinearEquiv,
    ← Algebra.discr_eq_discr_of_algEquiv, ← Algebra.discr_quadraticAlgebra]

variable (K : Type*) [Field K] [CharZero K] [Algebra.IsQuadraticExtension ℚ K]

/-- The discriminant of a quadratic field is a fundamental discriminant. -/
theorem isFundamentalDiscr_discr : Int.IsFundamentalDiscr (discr K) := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv]
  exact QuadraticAlgebra.Int.isIntegrallyClosed_iff.mp <| IsIntegrallyClosed.of_equiv f.toRingEquiv

/-- The ring of integers of a quadratic field `K` is the quadratic algebra of discriminant
`discr K`, see `QuadraticAlgebra.algEquivEdivEmod`.
Writing `d = discr K`, it is `ℤ[√d / 2]` if `d ≡ 0 mod 4` and `ℤ[(1 + √d) / 2]` if
`d ≡ 1 mod 4`. -/
theorem nonempty_algEquiv_quadraticAlgebra_int :
    Nonempty (𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)) := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv]
  exact ⟨f.trans (QuadraticAlgebra.algEquivEdivEmod a b)⟩

/-- Every quadratic field is `ℚ(√(discr K))`. -/
theorem nonempty_algEquiv_quadraticAlgebra_discr :
    Nonempty (K ≃ₐ[ℚ] QuadraticAlgebra ℚ (discr K : ℚ) 0) := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv, ← QuadraticAlgebra.discr_intCast]
  exact ⟨(IsFractionRing.ringEquivOfRingEquiv f.toRingEquiv).toRatAlgEquiv.trans
    (QuadraticAlgebra.algEquivDiscrZero (a : ℚ) b)⟩

/-- The square root of `discr K` lies in `K`. -/
theorem isSquare_intCast_discr : IsSquare (discr K : K) := by
  obtain ⟨e⟩ := nonempty_algEquiv_quadraticAlgebra_discr K
  exact ⟨e.symm QuadraticAlgebra.omega,
    by simp [← map_mul, QuadraticAlgebra.omega_mul_omega_eq_add]⟩

@[deprecated (since := "2026-12-23")] alias exists_sq_eq_discr := isSquare_intCast_discr

/-- The discriminant of a quadratic field is not a square. -/
theorem not_isSquare_discr : ¬ IsSquare (discr K) := by
  obtain ⟨a, b, ⟨f⟩⟩ :=
    Algebra.IsQuadraticExtension.exists_algEquiv_quadraticAlgebra (R := ℤ) (A := 𝓞 K)
  rw [discr_eq_quadraticAlgebra_discr f.toRingEquiv]
  exact QuadraticAlgebra.Int.isDomain_iff.mp (f.symm.toMulEquiv.isDomain _)

variable (F : Type*) [Field F] [CharZero F] [Algebra.IsQuadraticExtension ℚ F]

/-- The discriminant is a complete invariant of quadratic fields. -/
theorem nonempty_algEquiv_iff_discr_eq :
    Nonempty (K ≃ₐ[ℚ] F) ↔ discr K = discr F := by
  refine ⟨fun ⟨e⟩ ↦ discr_eq_discr_of_algEquiv K e, fun h ↦ ?_⟩
  obtain ⟨e₁⟩ := h ▸ nonempty_algEquiv_quadraticAlgebra_int K
  obtain ⟨e₂⟩ := nonempty_algEquiv_quadraticAlgebra_int F
  exact ⟨(IsFractionRing.ringEquivOfRingEquiv (L := F)
    (e₁.trans e₂.symm).toRingEquiv).toRatAlgEquiv⟩

/-- An isomorphism between `𝓞 K` and `QuadraticAlgebra ℤ (discr K / 4) (discr K % 4)`. -/
noncomputable def ringOfIntegersEquivQuadraticAlgebra :
    𝓞 K ≃ₐ[ℤ] QuadraticAlgebra ℤ (discr K / 4) (discr K % 4) :=
  (nonempty_algEquiv_quadraticAlgebra_int K).some

/-- A generator of `𝓞 K` over `ℤ`, see `adjoin_integralGen_eq_top`. -/
noncomputable def integralGen : 𝓞 K := (ringOfIntegersEquivQuadraticAlgebra K).symm ω

@[simp]
theorem ringOfIntegersEquivQuadraticAlgebra_integralGen :
    ringOfIntegersEquivQuadraticAlgebra K (integralGen K) = ω := by
  simp [integralGen]

@[simp]
theorem ringOfIntegersEquivQuadraticAlgebra_symm_omega :
    (ringOfIntegersEquivQuadraticAlgebra K).symm ω = integralGen K := by
  rw [integralGen]

theorem minpoly_integralGen :
    minpoly ℤ (integralGen K) = X ^ 2 - C (discr K % 4) * X - C (discr K / 4) := by
  rw [integralGen, minpoly.algEquiv_eq, QuadraticAlgebra.minpoly_omega]

@[simp]
theorem natDegree_minpoly_integralGen : (minpoly ℤ (integralGen K)).natDegree = 2 := by
  rw [minpoly_integralGen]
  compute_degree!

/-- The ring of integers of a quadratic field is monogenic. -/
theorem adjoin_integralGen_eq_top : Algebra.adjoin ℤ {integralGen K} = ⊤ := by
  rw [integralGen, ← AlgEquiv.coe_toAlgHom, ← AlgHom.map_adjoin_singleton,
    QuadraticAlgebra.adjoin_omega_eq_top, Algebra.map_top, AlgEquiv.range_eq_top]

/-- The power basis of `𝓞 K` over `ℤ` given by `integralGen K`. -/
@[expose, simps! gen dim]
noncomputable def integralPowerBasis : PowerBasis ℤ (𝓞 K) :=
  PowerBasis.ofAdjoinEqTop' (RingOfIntegers.isIntegral _) (adjoin_integralGen_eq_top K)

@[simp]
theorem discr_minpoly_integralGen : (minpoly ℤ (integralGen K)).discr = discr K := by
  rw [minpoly_integralGen, QuadraticAlgebra.polynomial_discr_eq_discr,
    QuadraticAlgebra.discr_ediv_emod (isFundamentalDiscr_discr K).emod_four_eq_zero_or_one]

@[simp]
theorem trace_integralGen : Algebra.trace ℤ (𝓞 K) (integralGen K) = discr K % 4 := by
  rw [integralGen, Algebra.trace_eq_of_algEquiv, Algebra.trace_quadraticAlgebra_apply,
    QuadraticAlgebra.trace_omega]

@[simp]
theorem norm_integralGen : Algebra.norm ℤ (integralGen K) = -(discr K / 4) := by
  rw [integralGen, Algebra.norm_eq_of_algEquiv, Algebra.norm_quadraticAlgebra_apply,
    QuadraticAlgebra.norm_omega]

end NumberField.QuadraticField
