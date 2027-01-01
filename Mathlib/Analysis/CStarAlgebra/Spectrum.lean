/-
Copyright (c) 2022 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.CStarAlgebra.SelfAdjointSpectrum
public import Mathlib.Analysis.CStarAlgebra.Unitization

/-! # Spectral properties in C⋆-algebras

In this file, we establish various properties related to the spectrum of elements in C⋆-algebras.
Facts about the spectrum of unitary, selfadjoint and normal elements which do not depend on the
`CStarAlgebra` class can be found in `Mathlib/Analysis/CStarAlgebra/SelfAdjointSpectrum.lean`.

An essential feature of C⋆-algebras is *spectral permanence*. This is the property that the
spectrum of an element in a closed subalgebra is the same as the spectrum of the element in the
whole algebra. For Banach algebras more generally, and even for Banach ⋆-algebras, this fails.

A consequence of spectral permanence is that one may always enlarge the C⋆-algebra (via a unital
embedding) while preserving the spectrum of any element. In addition, it allows us to make sense of
the spectrum of elements in non-unital C⋆-algebras by considering them as elements in the
`Unitization` of the C⋆-algebra, or indeed _any_ unital C⋆-algebra. Of course, one may do this
(that is, consider the spectrum of an element in a non-unital by embedding it in a unital algebra)
for any Banach algebra, but the downside in that setting is that embedding in different unital
algebras results in varying spectra.

In Mathlib, we don't _define_ the spectrum of an element in a non-unital C⋆-algebra, and instead
simply consider the `quasispectrum` so as to avoid depending on a choice of unital algebra. However,
we can still establish a form of spectral permanence.

## Main statements

* `StarSubalgebra.coe_isUnit`: for `x : S` in a C⋆-Subalgebra `S` of `A`, then `↑x : A` is a Unit
  if and only if `x` is a unit.
* `StarSubalgebra.spectrum_eq`: *spectral permanence* for `x : S`, where `S` is a C⋆-Subalgebra
  of `A`, `spectrum ℂ x = spectrum ℂ (x : A)`.

## TODO

* prove a variation of spectral permanence using `StarAlgHom` instead of `StarSubalgebra`.
* prove a variation of spectral permanence for `quasispectrum`.
-/

public section

local postfix:max "⋆" => star

section

open Filter ENNReal spectrum CStarRing NormedSpace

section Quasispectrum

open scoped NNReal in
lemma CStarAlgebra.le_nnNorm_of_mem_quasispectrum {A : Type*} [NonUnitalCStarAlgebra A]
    {a : A} {x : ℝ≥0} (hx : x ∈ quasispectrum ℝ≥0 a) : x ≤ ‖a‖₊ := by
  rw [Unitization.quasispectrum_eq_spectrum_inr' ℝ≥0 ℂ] at hx
  simpa [Unitization.nnNorm_inr] using spectrum.le_nnNorm_of_mem hx

@[deprecated (since := "2026-10-31")]
alias CStarAlgebra.le_nnnorm_of_mem_quasispectrum := CStarAlgebra.le_nnNorm_of_mem_quasispectrum

end Quasispectrum

section ComplexScalars

open Complex

variable {A : Type*} [CStarAlgebra A]

/-- Any element of the spectrum of a selfadjoint is real. -/
@[deprecated "use `IsSelfAdjoint.spectrumRestricts` with \
  `SpectrumRestricts.real_iff`" (since := "2026-12-30")]
theorem IsSelfAdjoint.mem_spectrum_eq_re {a : A} (ha : IsSelfAdjoint a) {z : ℂ}
    (hz : z ∈ spectrum ℂ a) : z = z.re :=
  SpectrumRestricts.real_iff.mp ha.spectrumRestricts_of_cStarRing z hz

/-- Any element of the spectrum of a selfadjoint is real. -/
@[deprecated "use `IsSelfAdjoint.spectrumRestricts` with \
  `SpectrumRestricts.real_iff`" (since := "2026-12-30")]
theorem selfAdjoint.mem_spectrum_eq_re (a : selfAdjoint A) {z : ℂ}
    (hz : z ∈ spectrum ℂ (a : A)) : z = z.re :=
  SpectrumRestricts.real_iff.mp a.prop.spectrumRestricts_of_cStarRing z hz

/-- Any element of the spectrum of a selfadjoint is real. -/
@[deprecated "use `IsSelfAdjoint.spectrumRestricts` with \
  `SpectrumRestricts.real_iff`" (since := "2026-12-30")]
theorem IsSelfAdjoint.im_eq_zero_of_mem_spectrum {a : A} (ha : IsSelfAdjoint a)
    {z : ℂ} (hz : z ∈ spectrum ℂ a) : z.im = 0 := by
  rw [SpectrumRestricts.real_iff.mp ha.spectrumRestricts_of_cStarRing z hz, ofReal_im]

/-- The spectrum of a selfadjoint is real -/
@[deprecated "use `IsSelfAdjoint.spectrumRestricts` with \
  `SpectrumRestricts.algebraMap_image`" (since := "2026-12-30")]
theorem IsSelfAdjoint.val_re_map_spectrum {a : A} (ha : IsSelfAdjoint a) :
    spectrum ℂ a = ((↑) ∘ re '' spectrum ℂ a : Set ℂ) := by
  have h := ha.spectrumRestricts_of_cStarRing
  rw [Set.image_comp]
  exact (congr(_ '' $h.image).trans h.algebraMap_image).symm

/-- The spectrum of a selfadjoint is real -/
@[deprecated "use `IsSelfAdjoint.spectrumRestricts` with \
  `SpectrumRestricts.algebraMap_image`" (since := "2026-12-30")]
theorem selfAdjoint.val_re_map_spectrum (a : selfAdjoint A) :
    spectrum ℂ (a : A) = ((↑) ∘ re '' spectrum ℂ (a : A) : Set ℂ) :=
  a.property.val_re_map_spectrum

namespace StarSubalgebra

variable (S : StarSubalgebra ℂ A) [hS : IsClosed (S : Set A)]

/-- For a unital C⋆-subalgebra `S` of `A` and `x : S`, if `↑x : A` is invertible in `A`, then
`x` is invertible in `S`. -/
lemma coe_isUnit {a : S} : IsUnit (a : A) ↔ IsUnit a := by
  refine ⟨fun ha ↦ ?_, IsUnit.map S.subtype⟩
  have ha₁ := ha.star.mul ha
  have ha₂ := ha.mul ha.star
  have spec_eq {x : S} (hx : IsSelfAdjoint x) : spectrum ℂ x = spectrum ℂ (x : A) :=
    Subalgebra.spectrum_eq_of_isPreconnected_compl S _
      (hx.map S.subtype).isConnected_spectrum_compl.isPreconnected
  rw [← StarMemClass.coe_star, ← MulMemClass.coe_mul, ← spectrum.zero_notMem_iff ℂ, ← spec_eq,
    spectrum.zero_notMem_iff] at ha₁ ha₂
  · have h₁ : ha₁.unit⁻¹ * star a * a = 1 := mul_assoc _ _ a ▸ ha₁.val_inv_mul
    have h₂ : a * (star a * ha₂.unit⁻¹) = 1 := (mul_assoc a _ _).symm ▸ ha₂.mul_val_inv
    exact ⟨⟨a, ha₁.unit⁻¹ * star a, left_inv_eq_right_inv h₁ h₂ ▸ h₂, h₁⟩, rfl⟩
  · exact IsSelfAdjoint.mul_star_self a
  · exact IsSelfAdjoint.star_mul_self a

lemma mem_spectrum_iff {a : S} {z : ℂ} : z ∈ spectrum ℂ a ↔ z ∈ spectrum ℂ (a : A) :=
  not_iff_not.mpr S.coe_isUnit.symm

/-- *Spectral permanence.* The spectrum of an element is invariant of the (closed)
`StarSubalgebra` in which it is contained. -/
lemma spectrum_eq {a : S} : spectrum ℂ a = spectrum ℂ (a : A) :=
  Set.ext fun _ ↦ S.mem_spectrum_iff

end StarSubalgebra

end ComplexScalars

namespace NonUnitalStarAlgHom

variable {F A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B]
variable [FunLike F A B] [NonUnitalAlgHomClass F ℂ A B] [StarHomClass F A B]

open Unitization

/-- A non-unital star algebra homomorphism of complex C⋆-algebras is norm contractive. -/
lemma nnNorm_apply_le (φ : F) (a : A) : ‖φ a‖₊ ≤ ‖a‖₊ := by
  let ψ := starLift (inrNonUnitalStarAlgHom ℂ B |>.comp (.ofClass φ))
  suffices ∀ x, ‖ψ x‖₊ ≤ ‖x‖₊ by simpa [ψ, nnNorm_inr] using this a
  refine nnNorm_apply_le_of_isSelfAdjoint ψ fun s hs ↦ ?_
  suffices this : spectralRadius ℂ (ψ s) ≤ spectralRadius ℂ s by
    rwa [(hs.map ψ).spectralRadius_eq_nnNorm, hs.spectralRadius_eq_nnNorm, coe_le_coe] at this
  exact iSup_le_iSup_of_subset (NonUnitalAlgHom.quasispectrum_apply_subset ψ s)

@[deprecated (since := "2026-10-31")] alias nnnorm_apply_le := nnNorm_apply_le

/-- A non-unital star algebra homomorphism of complex C⋆-algebras is norm contractive. -/
lemma norm_apply_le (φ : F) (a : A) : ‖φ a‖ ≤ ‖a‖ := by
  exact mod_cast nnNorm_apply_le φ a

/-- Non-unital star algebra homomorphisms between C⋆-algebras are continuous linear maps.
See {library_note}`lower instance priority` -/
lemma instContinuousLinearMapClassComplex : ContinuousLinearMapClass F ℂ A B :=
  { NonUnitalAlgHomClass.instLinearMapClass with
    map_continuous := fun φ =>
      AddMonoidHomClass.continuous_of_bound φ 1 (by simpa only [one_mul] using! nnNorm_apply_le φ) }

scoped[CStarAlgebra] attribute [instance] NonUnitalStarAlgHom.instContinuousLinearMapClassComplex

end NonUnitalStarAlgHom

namespace StarAlgEquiv

variable {F A B : Type*} [NonUnitalCStarAlgebra A] [NonUnitalCStarAlgebra B] [EquivLike F A B]
variable [AlgEquivClass F ℂ A B] [StarHomClass F A B]

lemma nnNorm_map (φ : F) (a : A) : ‖φ a‖₊ = ‖a‖₊ :=
  le_antisymm (NonUnitalStarAlgHom.nnNorm_apply_le φ a) <| by
    simpa using! NonUnitalStarAlgHom.nnNorm_apply_le
      (symm (.ofClass φ : A ≃⋆ₐ[ℂ] B)) ((.ofClass φ : A ≃⋆ₐ[ℂ] B) a)

@[deprecated (since := "2026-10-31")] alias nnnorm_map := nnNorm_map

lemma norm_map (φ : F) (a : A) : ‖φ a‖ = ‖a‖ :=
  congr($(nnNorm_map φ a).toReal)

lemma isometry (φ : F) : Isometry φ :=
  AddMonoidHomClass.isometry_of_norm φ (norm_map φ)

end StarAlgEquiv

end

namespace WeakDual

variable {F A : Type*} [CStarAlgebra A] [FunLike F A ℂ] [hF : AlgHomClass F ℂ A ℂ]

/-- This instance is provided instead of `StarHomClass` to avoid type class inference loops.
See {library_note}`lower instance priority` -/
noncomputable instance (priority := 100) Complex.instStarHomClass : StarHomClass F A ℂ where
  map_star φ a := by
    suffices hsa : ∀ s : selfAdjoint A, (φ s)⋆ = φ s by
      rw [← realPart_add_I_smul_imaginaryPart a]
      simp only [map_add, map_smul, star_add, star_smul, hsa, selfAdjoint.star_val_eq]
    intro s
    rw [SpectrumRestricts.real_iff.mp s.property.spectrumRestricts_of_cStarRing _
      (AlgHom.apply_mem_spectrum φ (s : A))]
    simp

/-- This is not an instance to avoid type class inference loops. See
`WeakDual.Complex.instStarHomClass`. -/
lemma _root_.AlgHomClass.instStarHomClass : StarHomClass F A ℂ :=
  { WeakDual.Complex.instStarHomClass, hF with }

namespace CharacterSpace

noncomputable instance instStarHomClass : StarHomClass (characterSpace ℂ A) A ℂ :=
  { AlgHomClass.instStarHomClass with }

end CharacterSpace

end WeakDual
