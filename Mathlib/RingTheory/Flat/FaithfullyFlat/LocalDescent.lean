/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.LocalRing.ResidueField.Ideal
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.Spectrum.Prime.RingHom
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Descent along jointly surjective families of flat ring maps

Let `P` be a property of ring homomorphisms that descends along faithfully flat ring maps and can be
checked on a standard open cover of the source. We show that `P` descends along families of flat
ring maps with open image that are jointly surjective on prime spectra.

## Main results

* `RingHom.OfLocalizationSpan.pi`: If `P` can be checked on a standard open cover of the source, it
  is stable under finite products.
* `RingHom.CodescendsAlong.of_forall_flat`: `P` descends along jointly surjective families of flat
  ring maps with open image.
* `RingHom.CodescendsAlong.algHom_of_forall_exists_flat`: A version for morphisms of algebras.
-/

public section

universe u

open TensorProduct

/-- The image of `Spec (S ⊗[R] T) ⟶ Spec S` is the preimage of the image of `Spec T ⟶ Spec R`. -/
lemma PrimeSpectrum.range_comap_algebraMap_tensorProduct (R S T : Type*) [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] :
    Set.range (comap (algebraMap S (S ⊗[R] T))) =
      comap (algebraMap R S) ⁻¹' Set.range (comap (algebraMap R T)) := by
  ext p
  let r := comap (algebraMap R S) p
  rw [Set.mem_preimage, ← nontrivial_iff_mem_rangeComap, ← nontrivial_iff_mem_rangeComap]
  let κ := p.asIdeal.ResidueField
  let _ : Algebra r.asIdeal.ResidueField κ :=
    (Ideal.ResidueField.mapₐ r.asIdeal p.asIdeal (Algebra.ofId R S) rfl).toRingHom.toAlgebra
  have : IsScalarTower R r.asIdeal.ResidueField κ := .of_algebraMap_eq' <|
    (Ideal.ResidueField.mapₐ r.asIdeal p.asIdeal (Algebra.ofId R S) rfl).comp_algebraMap.symm
  let e₁ := AlgebraTensorModule.cancelBaseChange R S κ κ T
  let e₂ := AlgebraTensorModule.cancelBaseChange R r.asIdeal.ResidueField κ κ T
  rw [e₁.toEquiv.nontrivial_congr, ← e₂.toEquiv.nontrivial_congr]
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · by_contra h'
    have : Subsingleton (r.asIdeal.ResidueField ⊗[R] T) := not_nontrivial_iff_subsingleton.mp h'
    exact not_subsingleton (κ ⊗[r.asIdeal.ResidueField] (r.asIdeal.ResidueField ⊗[R] T))
      inferInstance
  · have : Nontrivial (r.asIdeal.ResidueField ⊗[R] T) := h
    infer_instance

namespace RingHom

variable {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}

/-- If `P` can be checked on a standard open cover of the source, it is stable under finite
products. -/
lemma OfLocalizationSpan.pi (hP : OfLocalizationSpan P) (hPi : RespectsIso P)
    {ι : Type u} [_root_.Finite ι] {R S : ι → Type u} [∀ i, CommRing (R i)]
    [∀ i, CommRing (S i)] (f : ∀ i, R i →+* S i) (hf : ∀ i, P (f i)) :
    P (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom R i)) := by
  classical
  apply hP.ofIsLocalization hPi _ _ (Ideal.span_single_eq_top R)
  rintro ⟨r, i, rfl⟩
  let i₁ : Algebra (∀ i, R i) (R i) := (Pi.evalRingHom R i).toAlgebra
  let i₂ : Algebra (∀ i, S i) (S i) := (Pi.evalRingHom S i).toAlgebra
  refine ⟨R i, S i, inferInstance, inferInstance, i₁, i₂, ?_, ?_, f i, rfl, hf i⟩
  · refine IsLocalization.away_of_isIdempotentElem ?_ (ker_evalRingHom _ _)
      (Pi.evalRingHom R i).surjective
    simp [IsIdempotentElem, ← Pi.single_mul_left]
  · have h : (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom R i)) (Pi.single i 1) =
        Pi.single i 1 := by
      ext j
      obtain rfl | h := eq_or_ne j i <;> simp [*]
    rw [h]
    refine IsLocalization.away_of_isIdempotentElem ?_ (ker_evalRingHom _ _)
      (Pi.evalRingHom S i).surjective
    simp [IsIdempotentElem, ← Pi.single_mul_left]

/-- Suppose `P` descends along faithfully flat ring maps and can be checked on a standard open
cover of the source. Then `P` descends along jointly surjective families of flat ring maps with
open image. -/
lemma CodescendsAlong.of_forall_flat (hP : CodescendsAlong P FaithfullyFlat)
    (hPi : RespectsIso P) (hPl : OfLocalizationSpan P)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    {ι : Type u} (T : ι → Type u) [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, Module.Flat R (T i)]
    (ho : ∀ i, IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R (T i)))))
    (hT : ⋃ i, Set.range (PrimeSpectrum.comap (algebraMap R (T i))) = Set.univ)
    (H : ∀ i, P (algebraMap (T i) (T i ⊗[R] S))) :
    P (algebraMap R S) := by
  classical
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ ho hT.ge
  let A : Type u := ∀ i : t, T i
  have : Module.FaithfullyFlat R A := by
    refine .of_comap_surjective fun p ↦ ?_
    obtain ⟨i, hi, q, rfl⟩ := Set.mem_iUnion₂.mp (ht (Set.mem_univ p))
    exact ⟨PrimeSpectrum.comap (Pi.evalRingHom (fun i : t ↦ T i) ⟨i, hi⟩) q, rfl⟩
  refine hP.algebraMap_tensorProduct _ R A S
    (faithfullyFlat_algebraMap_iff.mpr this) ?_
  let e : A ⊗[R] S ≃ₐ[R] ∀ i : t, T i ⊗[R] S :=
    (Algebra.TensorProduct.comm ..).trans <|
      (Algebra.TensorProduct.piRight R R S (fun i : t ↦ T i)).trans <|
        .piCongrRight fun i ↦ Algebra.TensorProduct.comm ..
  have h : algebraMap A (A ⊗[R] S) = e.symm.toRingEquiv.toRingHom.comp
      (RingHom.pi fun i : t ↦ (algebraMap (T i) (T i ⊗[R] S)).comp (Pi.evalRingHom _ i)) := by
    refine RingHom.ext fun a ↦ ((AlgEquiv.symm_apply_eq e).mpr ?_).symm
    ext i
    simp [e]
    rfl
  rw [h]
  exact hPi.1 _ _ (hPl.pi hPi _ fun i ↦ H i)

/-- Variant of `RingHom.CodescendsAlong.of_forall_flat` where the family is indexed by the
points of `Spec R`. -/
lemma CodescendsAlong.of_forall_exists_flat (hP : CodescendsAlong P FaithfullyFlat)
    (hPi : RespectsIso P) (hPl : OfLocalizationSpan P)
    {R S : Type u} [CommRing R] [CommRing S] [Algebra R S]
    (H : ∀ p : PrimeSpectrum R, ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) ∧ Module.Flat R T ∧
      IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R T))) ∧
      P (algebraMap T (T ⊗[R] S))) :
    P (algebraMap R S) := by
  choose T _ _ hmem _ ho hT using H
  exact hP.of_forall_flat hPi hPl T ho (Set.iUnion_eq_univ_iff.mpr fun p ↦ ⟨p, hmem p⟩) hT

/-- Variant of `RingHom.CodescendsAlong.of_forall_exists_flat` for morphisms of `R`-algebras. -/
lemma CodescendsAlong.algHom_of_forall_exists_flat (hP : CodescendsAlong P FaithfullyFlat)
    (hPi : RespectsIso P) (hPl : OfLocalizationSpan P)
    {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]
    (f : A →ₐ[R] B)
    (H : ∀ p : PrimeSpectrum R, ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) ∧ Module.Flat R T ∧
      IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R T))) ∧
      P (Algebra.TensorProduct.map (.id T T) f).toRingHom) :
    P f.toRingHom := by
  algebraize [f.toRingHom]
  refine hP.of_forall_exists_flat hPi hPl fun p ↦ ?_
  obtain ⟨T, _, _, hp, _, ho, hT⟩ := H (PrimeSpectrum.comap (algebraMap R A) p)
  have hrange := PrimeSpectrum.range_comap_algebraMap_tensorProduct R A T
  refine ⟨A ⊗[R] T, inferInstance, inferInstance, hrange ▸ hp, inferInstance,
    hrange ▸ ho.preimage (PrimeSpectrum.continuous_comap _), ?_⟩
  let e₁ : A ⊗[R] T ≃ₐ[R] T ⊗[R] A := Algebra.TensorProduct.comm R A T
  let e₂ : T ⊗[R] B ≃ₐ[R] (A ⊗[R] T) ⊗[A] B :=
    (Algebra.TensorProduct.comm R T B).trans <|
      ((Algebra.TensorProduct.cancelBaseChange R A A B T).symm.restrictScalars R).trans <|
        (Algebra.TensorProduct.comm A B (A ⊗[R] T)).restrictScalars R
  have h : IsScalarTower.toAlgHom R (A ⊗[R] T) ((A ⊗[R] T) ⊗[A] B) =
      (e₂.toAlgHom.comp ((Algebra.TensorProduct.map (.id T T) f).restrictScalars R)).comp
        e₁.toAlgHom := by
    ext a
    · have : (a ⊗ₜ[R] (1 : T)) ⊗ₜ[A] (1 : B) = (1 : A ⊗[R] T) ⊗ₜ[A] f a := by
        rw [← mul_one (f a), show f a * 1 = a • (1 : B) from (Algebra.smul_def a (1 : B)).symm,
          ← TensorProduct.smul_tmul, Algebra.TensorProduct.one_def, TensorProduct.smul_tmul',
          smul_eq_mul, mul_one]
      simpa [e₁, e₂, Algebra.TensorProduct.one_def] using this
    · simp [e₁, e₂]
  have h' : algebraMap (A ⊗[R] T) ((A ⊗[R] T) ⊗[A] B) =
      (e₂.toRingEquiv.toRingHom.comp (Algebra.TensorProduct.map (.id T T) f).toRingHom).comp
        e₁.toRingEquiv.toRingHom := congr($(h).toRingHom)
  rw [h']
  exact hPi.2 _ _ (hPi.1 _ _ hT)

end RingHom
