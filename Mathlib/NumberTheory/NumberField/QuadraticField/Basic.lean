/-
Copyright (c) 2026 Xavier Roblot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Xavier Roblot
-/
module

public import Mathlib.Algebra.QuadraticAlgebra.Int
public import Mathlib.Algebra.QuadraticAlgebra.IsQuadraticExtension
public import Mathlib.NumberTheory.NumberField.Discriminant.Defs

import Mathlib.Algebra.Algebra.Hom.Rat
import Mathlib.Algebra.CharP.Invertible
import Mathlib.RingTheory.QuadraticAlgebra

/-!
# Quadratic fields

A quadratic field is a number field of degree `2` over `ℚ`, that is, a field of characteristic
zero which is a quadratic extension of `ℚ` in the sense of `Algebra.IsQuadraticExtension`.
For an integer `d` that is not a square, the quadratic field `ℚ(√d)` is realized as
`QuadraticAlgebra ℚ d 0`.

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
* `NumberField.QuadraticField.discr_quadraticAlgebra_of_isFundamentalDiscr`: if `D` is a
  fundamental discriminant, then the discriminant of `ℚ(√D)` is `D`;
* `NumberField.QuadraticField.discr_quadraticAlgebra_of_emod_four_eq_two_or_three`,
  `NumberField.QuadraticField.discr_quadraticAlgebra_of_emod_four_eq_one`: if `d` is squarefree,
  then the discriminant of `ℚ(√d)` is `4 * d` if `d ≡ 2, 3 mod 4` and `d` if `d ≡ 1 mod 4`.

## Implementation notes

The quadratic algebra `QuadraticAlgebra ℚ a b` is a field, hence a number field, exactly when
`QuadraticAlgebra.discr a b` is not a rational square. The results of this file on these
quadratic algebras therefore take a `[Fact (¬ IsSquare (QuadraticAlgebra.discr a b))]`
assumption, or `[Fact (¬ IsSquare (d : ℚ))]` for `QuadraticAlgebra ℚ d 0`, from which instance
search gets the `Field`, hence the `NumberField`, instance needed to state them. This assumption
holds when `d` is squarefree and different from `1`, see `Squarefree.not_isSquare_intCast`, or
when `d` is a fundamental discriminant different from `1`, see
`Int.IsFundamentalDiscr.eq_one_of_isSquare`.
-/

public section

open NumberField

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
theorem exists_sq_eq_discr : ∃ x : K, x ^ 2 = discr K := by
  obtain ⟨e⟩ := nonempty_algEquiv_quadraticAlgebra_discr K
  exact ⟨e.symm QuadraticAlgebra.omega,
    by simp [← map_pow, QuadraticAlgebra.omega_pow_two_eq_add]⟩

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

/-- If `QuadraticAlgebra.discr a b` is a fundamental discriminant, then the discriminant of the
number field `QuadraticAlgebra ℚ a b` is `QuadraticAlgebra.discr a b`.
See the implementation notes in the module docstring for the `Fact` assumption. -/
theorem discr_quadraticAlgebra_eq_discr {a b : ℤ}
    [Fact (¬ IsSquare (QuadraticAlgebra.discr (a : ℚ) (b : ℚ)))]
    (h : Int.IsFundamentalDiscr (QuadraticAlgebra.discr a b)) :
    discr (QuadraticAlgebra ℚ a b) = QuadraticAlgebra.discr a b :=
  discr_eq_quadraticAlgebra_discr (QuadraticAlgebra.Int.algEquivIntegralClosure h).toRingEquiv.symm

/-- If `D` is a fundamental discriminant, then the discriminant of `ℚ(√D)` is `D`.
See the implementation notes in the module docstring for the `Fact` assumption. -/
theorem discr_quadraticAlgebra_of_isFundamentalDiscr {D : ℤ} [Fact (¬ IsSquare (D : ℚ))]
    (hD : Int.IsFundamentalDiscr D) :
    discr (QuadraticAlgebra ℚ (D : ℚ) 0) = D := by
  have hd : QuadraticAlgebra.discr (D / 4) (D % 4) = D :=
    QuadraticAlgebra.discr_ediv_emod hD.emod_four_eq_zero_or_one
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr ((D / 4 : ℤ) : ℚ) ((D % 4 : ℤ) : ℚ))) :=
    ⟨by rw [QuadraticAlgebra.discr_intCast, hd]; exact Fact.out⟩
  obtain ⟨e⟩ : Nonempty (QuadraticAlgebra ℚ (D : ℚ) 0 ≃ₐ[ℚ]
      QuadraticAlgebra ℚ (D / 4 : ℤ) (D % 4 : ℤ)) :=
    QuadraticAlgebra.nonempty_algEquiv_iff_of_invertible_two.mpr ⟨(isUnit_of_invertible 2).unit,
      by grind [IsUnit.unit_spec, QuadraticAlgebra.discr_intCast, QuadraticAlgebra.discr_def]⟩
  rw [discr_eq_discr_of_algEquiv _ e, discr_quadraticAlgebra_eq_discr (by rwa [hd]), hd]

/-- If `d` is squarefree and `d ≡ 2, 3 mod 4`, then the discriminant of `ℚ(√d)` is `4 * d`.
See the implementation notes in the module docstring for the `Fact` assumption. -/
theorem discr_quadraticAlgebra_of_emod_four_eq_two_or_three {d : ℤ} [Fact (¬ IsSquare (d : ℚ))]
    (hd₁ : Squarefree d) (hd₂ : d % 4 = 2 ∨ d % 4 = 3) :
    discr (QuadraticAlgebra ℚ (d : ℚ) 0) = 4 * d := by
  have h₁ : QuadraticAlgebra.discr d 0 = 4 * d := by simp [QuadraticAlgebra.discr_def]
  have h₂ : (QuadraticAlgebra.discr d 0).IsFundamentalDiscr :=
    h₁ ▸ Int.isFundamentalDiscr_four_mul.mpr ⟨hd₁, hd₂⟩
  have : Fact (¬ IsSquare (QuadraticAlgebra.discr (d : ℚ) ((0 : ℤ) : ℚ))) :=
    ⟨by rw [QuadraticAlgebra.discr_intCast, Rat.isSquare_intCast_iff]
        exact h₂.eq_one_of_isSquare.mt (by grind)⟩
  simpa [h₁] using discr_quadraticAlgebra_eq_discr h₂

/-- If `d` is squarefree and `d ≡ 1 mod 4`, then the discriminant of `ℚ(√d)` is `d`.
See the implementation notes in the module docstring for the `Fact` assumption. -/
theorem discr_quadraticAlgebra_of_emod_four_eq_one {d : ℤ} [Fact (¬ IsSquare (d : ℚ))]
    (hd₁ : Squarefree d) (hd₂ : d % 4 = 1) :
    discr (QuadraticAlgebra ℚ (d : ℚ) 0) = d :=
  discr_quadraticAlgebra_of_isFundamentalDiscr
    (Int.isFundamentalDiscr_iff_squarefree.mpr (Or.inl ⟨hd₂, hd₁⟩))

end NumberField.QuadraticField
