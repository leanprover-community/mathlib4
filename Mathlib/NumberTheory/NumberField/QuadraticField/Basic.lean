/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.Data.Rat.Squarefree
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs
public import Mathlib.RingTheory.Polynomial.Resultant.Basic

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Quadratic fields

A quadratic field is a number field of degree `2` over `ℚ`, that is, a field of characteristic
zero which is a quadratic extension of `ℚ` in the sense of `Algebra.IsQuadraticExtension`.
For an integer `d` that is not a square, the quadratic field `ℚ(√d)` is realized as
`QuadraticAlgebra ℚ d 0`.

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
* `NumberField.QuadraticField.discr_quadraticAlgebra_of_emod_four_eq_two_or_three`,
  `NumberField.QuadraticField.discr_quadraticAlgebra_of_emod_four_eq_one`: if `d` is squarefree,
  then the discriminant of `ℚ(√d)` is `4 * d` if `d ≡ 2, 3 mod 4` and `d` if `d ≡ 1 mod 4` and
  not equal to `1`;
* `NumberField.QuadraticField.discr_quadraticAlgebra_intCast`: if `d = f ^ 2 * d₀` is not a
  square with `d₀` squarefree, then the discriminant of `ℚ(√d)` is `d₀` if `d₀ ≡ 1 mod 4`, and
  `4 * d₀` otherwise;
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

open QuadraticAlgebra

/-- If `QuadraticAlgebra.discr a b`, the discriminant of `X ^ 2 - b * X - a` (see
`QuadraticAlgebra.polynomial_discr_eq_discr`), is a fundamental discriminant other than `1`, then
it is equal to the discriminant of the number field `QuadraticAlgebra ℚ a b`. -/
theorem discr_quadraticAlgebra_eq_discr {a b : ℤ}
    (h : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b))
    (h₁ : QuadraticAlgebra.discr a b ≠ 1) :
    haveI : Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ))) := ⟨by
      rw [discr_intCast, Rat.isSquare_intCast_iff]
      exact h.not_isSquare h₁⟩
    discr (QuadraticAlgebra ℚ a b) = QuadraticAlgebra.discr a b := by
  generalize_proofs
  exact discr_eq_quadraticAlgebra_discr (Int.algEquivIntegralClosure h).toRingEquiv.symm

/-- If `d` is a fundamental discriminant other than `1`, then the discriminant of `ℚ(√d)` is
`d`. -/
theorem discr_quadraticAlgebra_of_isFundamentalDiscr {d : ℤ} (hd : Int.IsFundamentalDiscr d)
    (hd₁ : d ≠ 1) :
    haveI : Fact (¬ IsSquare (d : ℚ)) := ⟨Rat.isSquare_intCast_iff.not.mpr (hd.not_isSquare hd₁)⟩
    discr (QuadraticAlgebra ℚ d 0) = d := by
  generalize_proofs hF
  have h : QuadraticAlgebra.discr ((d / 4 : ℤ) : ℚ) ((d % 4 : ℤ) : ℚ) = d := by
    rw [discr_intCast, discr_ediv_emod hd.emod_four_eq_zero_or_one]
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr ((d / 4 : ℤ) : ℚ) ((d % 4 : ℤ) : ℚ))) :=
    ⟨by grind [→ IsSquare.exists_sq, hF.out]⟩
  rw [← discr_eq_discr_of_algEquiv _ (algEquivDiscrZero _ _ h),
    discr_quadraticAlgebra_eq_discr (by rwa [discr_ediv_emod hd.emod_four_eq_zero_or_one])
      (by rwa [discr_ediv_emod hd.emod_four_eq_zero_or_one]),
    discr_ediv_emod hd.emod_four_eq_zero_or_one]

/-- If `d` is squarefree and `d ≡ 2, 3 mod 4`, then the discriminant of `ℚ(√d)` is `4 * d`. -/
theorem discr_quadraticAlgebra_of_emod_four_eq_two_or_three {d : ℤ} (hd₁ : Squarefree d)
    (hd₂ : d % 4 = 2 ∨ d % 4 = 3) :
    haveI : Fact (¬ IsSquare (d : ℚ)) := ⟨hd₁.not_isSquare_intCast (by lia)⟩
    discr (QuadraticAlgebra ℚ d 0) = 4 * d := by
  generalize_proofs
  have hd : QuadraticAlgebra.discr (d : ℚ) 0 = (4 * d : ℤ) := by simp [discr_def]
  have : Fact (¬ IsSquare ((4 * d : ℤ) : ℚ)) :=
    ⟨hd ▸ isField_iff_not_isSquare_discr.mp <| Field.toIsField _⟩
  rw [discr_eq_discr_of_algEquiv _ (algEquivDiscrZero _ _ hd),
    discr_quadraticAlgebra_of_isFundamentalDiscr _ (by lia)]
  exact Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inr ⟨by simp, by simpa, by simpa⟩)

/-- If `d` is squarefree, `d ≡ 1 mod 4` and `d ≠ 1`, then the discriminant of `ℚ(√d)` is `d`. -/
theorem discr_quadraticAlgebra_of_emod_four_eq_one {d : ℤ}
    (hd₁ : Squarefree d) (hd₂ : d % 4 = 1) (hd₃ : d ≠ 1) :
    haveI : Fact (¬ IsSquare (d : ℚ)) := ⟨hd₁.not_isSquare_intCast hd₃⟩
    discr (QuadraticAlgebra ℚ d 0) = d :=
  discr_quadraticAlgebra_of_isFundamentalDiscr
    (Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hd₂, hd₁⟩)) hd₃

/-- If `d` is an integer that is not a square and `d = f ^ 2 * d₀` with `d₀` squarefree, then the
discriminant of `ℚ(√d)` is `d₀` if `d₀ ≡ 1 mod 4`, and `4 * d₀` otherwise. -/
theorem discr_quadraticAlgebra_intCast {d d₀ f : ℤ}
    (hd : ¬ IsSquare d) (hd₀ : Squarefree d₀) (hf : d = f ^ 2 * d₀) :
    haveI : Fact (¬ IsSquare (d : ℚ)) := ⟨Rat.isSquare_intCast_iff.not.mpr hd⟩
    discr (QuadraticAlgebra ℚ d 0) = if d₀ % 4 = 1 then d₀ else 4 * d₀ := by
  generalize_proofs
  obtain _ | hf₀ := eq_or_ne (f : ℚ) 0
  · exact (hd (by simp_all)).elim
  obtain rfl | hd₀' := eq_or_ne d₀ 1
  · grind
  have : Fact (¬ IsSquare (d₀ : ℚ)) := ⟨hd₀.not_isSquare_intCast hd₀'⟩
  rw [discr_eq_discr_of_algEquiv _ (changeGeneratorEquiv (d₀ : ℚ) 0 (Units.mk0 f hf₀) 0
    (by simp [hf]) (by simp))]
  split_ifs with h
  · exact discr_quadraticAlgebra_of_emod_four_eq_one hd₀ h hd₀'
  · apply discr_quadraticAlgebra_of_emod_four_eq_two_or_three hd₀
    grind [(Int.squarefree_iff_prime_sq_not_dvd.mp hd₀) 2 Nat.prime_two]

end NumberField.QuadraticField
