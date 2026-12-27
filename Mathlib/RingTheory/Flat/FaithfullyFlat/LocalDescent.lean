/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.RingTheory.LocalProperties.Basic
public import Mathlib.RingTheory.RingHom.FaithfullyFlat
public import Mathlib.RingTheory.TensorProduct.Pi

/-!
# Descent along jointly surjective families of flat ring maps

Let `P` be a property of ring homomorphisms that codescends along faithfully flat ring maps and can
be checked on a standard open cover of the source. We show that `P` descends along families of flat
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

namespace RingHom

variable {P : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
  (hPl : OfLocalizationSpan P)

include hPl

/-- If `P` can be checked on a standard open cover of the source, it is stable under finite
products. -/
lemma OfLocalizationSpan.pi (hPi : RespectsIso P) {ι : Type u} [_root_.Finite ι]
    {R S : ι → Type u} [∀ i, CommRing (R i)] [∀ i, CommRing (S i)] (f : ∀ i, R i →+* S i)
    (hf : ∀ i, P (f i)) :
    P (RingHom.pi fun i ↦ (f i).comp (Pi.evalRingHom R i)) := by
  classical
  refine hPl.ofIsLocalization hPi _ _ (Ideal.span_single_eq_top R) fun ⟨_, i, rfl⟩ ↦ ?_
  algebraize [Pi.evalRingHom R i, Pi.evalRingHom S i]
  have : IsLocalization.Away (RingHom.pi (fun i ↦ (f i).comp (Pi.evalRingHom R i))
      (Pi.single i 1)) (S i) := by
    convert IsLocalization.away_single (S := S) i rfl
    ext j
    obtain rfl | h := eq_or_ne j i <;> simp [*]
  exact ⟨R i, S i, _, _, _, _, IsLocalization.away_single i rfl, this, f i, rfl, hf i⟩

section CodescendsAlong

variable (hP : CodescendsAlong P FaithfullyFlat) {R : Type u} [CommRing R]

include hP

omit hPl in
/-- A property that codescends along faithfully flat ring maps respects isomorphisms. -/
lemma CodescendsAlong.respectsIso_of_faithfullyFlat : RespectsIso P :=
  hP.respectsIso fun e ↦ FaithfullyFlat.of_bijective e.bijective

/-- Suppose `P` codescends along faithfully flat ring maps and can be checked on a standard open
cover of the source. Then `P` descends along jointly surjective families of flat ring maps with
open image. By Chevalley's theorem, the images are open if the ring maps are of finite presentation,
see `PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation`. -/
lemma CodescendsAlong.of_forall_flat {S : Type u} [CommRing S] [Algebra R S]
    {ι : Type u} (T : ι → Type u) [∀ i, CommRing (T i)] [∀ i, Algebra R (T i)]
    [∀ i, Module.Flat R (T i)]
    (ho : ∀ i, IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R (T i)))))
    (hT : ⋃ i, Set.range (PrimeSpectrum.comap (algebraMap R (T i))) = Set.univ)
    (H : ∀ i, P (algebraMap (T i) (T i ⊗[R] S))) :
    P (algebraMap R S) := by
  classical
  have hPi := hP.respectsIso_of_faithfullyFlat
  obtain ⟨t, ht⟩ := isCompact_univ.elim_finite_subcover _ ho hT.ge
  let A : Type u := ∀ i : t, T i
  have : Module.FaithfullyFlat R A :=
    .pi_of_iUnion_range_comap_eq_univ _ <|
      (Set.iUnion_subtype ..).trans (Set.univ_subset_iff.mp ht)
  refine hP.algebraMap_tensorProduct _ R A S
    (faithfullyFlat_algebraMap_iff.mpr this) ?_
  let e : A ⊗[R] S ≃ₐ[R] ∀ i : t, T i ⊗[R] S :=
    (Algebra.TensorProduct.comm ..).trans <|
      (Algebra.TensorProduct.piRight R R S (fun i : t ↦ T i)).trans <|
        .piCongrRight fun i ↦ Algebra.TensorProduct.comm ..
  convert hPi.1 _ e.symm.toRingEquiv (hPl.pi hPi _ fun i ↦ H i) using 1
  refine RingHom.ext fun a ↦ e.injective ?_
  ext i
  simp [e]
  rfl

/-- Variant of `RingHom.CodescendsAlong.of_forall_flat` where the family is indexed by the
points of `Spec R`. -/
lemma CodescendsAlong.of_forall_exists_flat {S : Type u} [CommRing S] [Algebra R S]
    (H : ∀ p : PrimeSpectrum R, ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) ∧ Module.Flat R T ∧
      IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R T))) ∧
      P (algebraMap T (T ⊗[R] S))) :
    P (algebraMap R S) := by
  choose T _ _ hmem _ ho hT using H
  exact hP.of_forall_flat hPl T ho (Set.iUnion_eq_univ_iff.mpr fun p ↦ ⟨p, hmem p⟩) hT

/-- Variant of `RingHom.CodescendsAlong.of_forall_exists_flat` for morphisms of `R`-algebras. -/
lemma CodescendsAlong.algHom_of_forall_exists_flat {A B : Type u} [CommRing A] [CommRing B]
    [Algebra R A] [Algebra R B] (f : A →ₐ[R] B)
    (H : ∀ p ∈ Set.range (PrimeSpectrum.comap (algebraMap R A)),
      ∃ (T : Type u) (_ : CommRing T) (_ : Algebra R T),
      p ∈ Set.range (PrimeSpectrum.comap (algebraMap R T)) ∧ Module.Flat R T ∧
      IsOpen (Set.range (PrimeSpectrum.comap (algebraMap R T))) ∧
      P (Algebra.TensorProduct.map (.id T T) f).toRingHom) :
    P f.toRingHom := by
  have hPi := hP.respectsIso_of_faithfullyFlat
  algebraize [f.toRingHom]
  refine hP.of_forall_exists_flat hPl fun p ↦ ?_
  obtain ⟨T, _, _, hp, _, ho, hT⟩ := H _ ⟨p, rfl⟩
  have hrange := PrimeSpectrum.range_comap_algebraMap_tensorProduct R A T
  refine ⟨A ⊗[R] T, inferInstance, inferInstance, hrange ▸ hp, inferInstance,
    hrange ▸ ho.preimage (PrimeSpectrum.continuous_comap _), ?_⟩
  let e : T ⊗[R] B ≃ₐ[R] (A ⊗[R] T) ⊗[A] B :=
    (Algebra.TensorProduct.comm R T B).trans <|
      ((Algebra.TensorProduct.cancelBaseChange R A A B T).symm.restrictScalars R).trans <|
        (Algebra.TensorProduct.comm A B (A ⊗[R] T)).restrictScalars R
  convert hPi.2 _ (Algebra.TensorProduct.comm R A T).toRingEquiv
    (hPi.1 _ e.toRingEquiv hT) using 1
  ext a
  · simpa [e, Algebra.smul_def, Algebra.TensorProduct.one_def, RingHom.algebraMap_toAlgebra] using
      TensorProduct.smul_tmul a (1 : A ⊗[R] T) (1 : B)
  · simp [e]

end CodescendsAlong

end RingHom
