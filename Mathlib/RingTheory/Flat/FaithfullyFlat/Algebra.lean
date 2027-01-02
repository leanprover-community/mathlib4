/-
Copyright (c) 2025 Christian Merten, Yi Song, Sihan Su. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten, Yi Song, Sihan Su
-/
module

public import Mathlib.RingTheory.Flat.FaithfullyFlat.Basic
public import Mathlib.RingTheory.Ideal.GoingUp
public import Mathlib.RingTheory.Spectrum.Prime.RingHom

import Mathlib.RingTheory.Flat.Localization

/-!
# Properties of faithfully flat algebras

An `A`-algebra `B` is faithfully flat if `B` is faithfully flat as an `A`-module. In this
file we give equivalent characterizations of faithful flatness in the algebra case.

## Main results

Let `B` be a faithfully flat `A`-algebra:

* `Ideal.comap_map_eq_self_of_faithfullyFlat`: the contraction of the extension of any ideal of
  `A` to `B` is the ideal itself.
* `Module.FaithfullyFlat.tensorProduct_mk_injective`: The natural map `M →ₗ[A] B ⊗[A] M` is
  injective for any `A`-module `M`.
* `PrimeSpectrum.comap_surjective_of_faithfullyFlat`: The map on prime spectra induced by
  a faithfully flat ring map is surjective. See also
  `Ideal.exists_isPrime_liesOver_of_faithfullyFlat` for a version stated in terms of
  `Ideal.LiesOver`.

Conversely, let `B` be a flat `A`-algebra:

* `Module.FaithfullyFlat.of_comap_surjective`: `B` is faithfully flat over `A`,
  if the induced map on prime spectra is surjective.
* `Module.FaithfullyFlat.of_flat_of_isLocalHom`: flat + local implies faithfully flat
-/

public section

universe u v

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra A B]

open LinearMap
open scoped TensorProduct

/-- If `A →+* B` is flat and surjective on prime spectra, `B` is a faithfully flat `A`-algebra. -/
lemma Module.FaithfullyFlat.of_comap_surjective [Flat A B]
    (h : Function.Surjective (PrimeSpectrum.comap (algebraMap A B))) :
    Module.FaithfullyFlat A B := by
  refine ⟨fun m hm ↦ ?_⟩
  obtain ⟨m', hm'⟩ := h ⟨m, hm.isPrime⟩
  have : m = Ideal.comap (algebraMap A B) m'.asIdeal := by
    rw [← PrimeSpectrum.comap_asIdeal (algebraMap A B) m', hm']
  rw [Ideal.smul_top_eq_map, this]
  exact (Submodule.restrictScalars_eq_top_iff _ _ _).ne.mpr
    fun top ↦ m'.isPrime.ne_top <| top_le_iff.mp <| top ▸ Ideal.map_comap_le

lemma Module.FaithfullyFlat.pi_of_iUnion_range_comap_eq_univ {ι : Type*} [Finite ι]
    (B : ι → Type*) [∀ i, CommRing (B i)] [∀ i, Algebra A (B i)] [∀ i, Flat A (B i)]
    (h : ⋃ i, Set.range (PrimeSpectrum.comap (algebraMap A (B i))) = Set.univ) :
    Module.FaithfullyFlat A (∀ i, B i) := by
  refine .of_comap_surjective ?_
  rw [← Set.range_eq_univ, ← h, ← PrimeSpectrum.iUnion_range_comap_comp_evalRingHom]
  rfl

/-- If `A` is local and `B` is a local and flat `A`-algebra, then `B` is faithfully flat. -/
lemma Module.FaithfullyFlat.of_flat_of_isLocalHom [IsLocalRing A] [IsLocalRing B] [Flat A B]
    [IsLocalHom (algebraMap A B)] : Module.FaithfullyFlat A B := by
  refine ⟨fun m hm ↦ ?_⟩
  rw [Ideal.smul_top_eq_map, IsLocalRing.eq_maximalIdeal hm]
  by_contra eqt
  have : Submodule.restrictScalars A (Ideal.map (algebraMap A B) (IsLocalRing.maximalIdeal A)) ≤
      Submodule.restrictScalars A (IsLocalRing.maximalIdeal B) :=
    ((IsLocalRing.local_hom_tfae (algebraMap A B)).out 1 3).mp ‹_›
  rw [eqt, top_le_iff, Submodule.restrictScalars_eq_top_iff] at this
  exact Ideal.IsPrime.ne_top' this

instance [Module.Flat A B] (p : Ideal A) (q : Ideal B) [p.IsPrime] [q.IsPrime] [q.LiesOver p]
    [Algebra (Localization.AtPrime p) (Localization.AtPrime q)]
    [IsScalarTower A (Localization.AtPrime p) (Localization.AtPrime q)] :
    Module.FaithfullyFlat (Localization.AtPrime p) (Localization.AtPrime q) :=
  Module.FaithfullyFlat.of_flat_of_isLocalHom

instance Module.FaithfullyFlat.of_isIntegral_of_isDomain [IsDomain B] [Module.Flat A B]
    [Algebra.IsIntegral A B] [FaithfulSMul A B] :
    Module.FaithfullyFlat A B := by
  refine Module.FaithfullyFlat.of_comap_surjective fun P ↦ ?_
  obtain ⟨P, hP₁, hP₂⟩ := Ideal.exists_ideal_over_prime_of_isIntegral_of_isDomain P.asIdeal (S := B)
    (by simp [(RingHom.injective_iff_ker_eq_bot _).mp (FaithfulSMul.algebraMap_injective A B)])
  exact ⟨⟨P, hP₁⟩, PrimeSpectrum.ext_iff.mpr hP₂⟩

variable [Module.FaithfullyFlat A B]

/--
If `B` is a faithfully flat `A`-module and `M` is any `A`-module, the canonical
map `M →ₗ[A] B ⊗[A] M` is injective.

See also `Module.Flat.tensorProduct_mk_injective`.
-/
lemma Module.FaithfullyFlat.tensorProduct_mk_injective (M : Type*) [AddCommGroup M] [Module A M] :
    Function.Injective (TensorProduct.mk A B M 1) := by
  rw [← Module.FaithfullyFlat.lTensor_injective_iff_injective A B]
  have : (lTensor B <| TensorProduct.mk A B M 1) =
      (TensorProduct.leftComm A B B M).symm.comp (TensorProduct.mk A B (B ⊗[A] M) 1) := by
    apply TensorProduct.ext'
    intro x y
    simp
  rw [this, coe_comp, LinearEquiv.coe_toLinearMap, EmbeddingLike.comp_injective]
  exact Algebra.TensorProduct.mk_one_injective_of_isScalarTower _

instance Module.FaithfullyFlat.faithfulSMul : FaithfulSMul A B := by
  constructor
  intro a₁ a₂ ha
  apply Module.FaithfullyFlat.tensorProduct_mk_injective (A := A) (B := B) A
  simp only [TensorProduct.mk_apply]
  rw [← mul_one a₁, ← mul_one a₂]
  simp only [← smul_eq_mul, ← TensorProduct.smul_tmul, ha (1 : B)]

open Algebra.TensorProduct in
/-- If `B` is a faithfully flat `A`-algebra, the preimage of the pushforward of any
ideal `I` is again `I`. -/
lemma Ideal.comap_map_eq_self_of_faithfullyFlat (I : Ideal A) :
    (I.map (algebraMap A B)).comap (algebraMap A B) = I := by
  refine le_antisymm ?_ le_comap_map
  have inj : Function.Injective
      ((quotIdealMapEquivTensorQuot B I).symm.toLinearMap.restrictScalars _ ∘ₗ
        TensorProduct.mk A B (A ⧸ I) 1) := by
    rw [LinearMap.coe_comp, AlgEquiv.toLinearMap, ← LinearEquiv.restrictScalars_toLinearMap]
    exact (LinearEquiv.injective _).comp <|
      Module.FaithfullyFlat.tensorProduct_mk_injective (A ⧸ I)
  intro x hx
  rw [Ideal.mem_comap] at hx
  rw [← Ideal.Quotient.eq_zero_iff_mem] at hx ⊢
  apply inj
  have : ((quotIdealMapEquivTensorQuot B I).symm.toLinearEquiv.toLinearMap.restrictScalars _ ∘ₗ
      TensorProduct.mk A B (A ⧸ I) 1) x = 0 := by
    simp [← Algebra.algebraMap_eq_smul_one, hx]
  simpa using this

/-- If `B` is a faithfully-flat `A`-algebra, every ideal in `A` is the preimage of some ideal
in `B`. -/
lemma Ideal.comap_surjective_of_faithfullyFlat :
    Function.Surjective (Ideal.comap (algebraMap A B)) :=
  fun I ↦ ⟨I.map (algebraMap A B), comap_map_eq_self_of_faithfullyFlat I⟩

/-- If `B` is a faithfully-flat `A`-algebra, the lifting an ideal in `A` to `B` is injective. -/
lemma Ideal.map_injective_of_faithfullyFlat :
    Function.Injective (map (algebraMap A B)) :=
  fun _ _ h ↦ by simpa [comap_map_eq_self_of_faithfullyFlat]
    using congr(Ideal.comap (algebraMap A B) $h)

/-- If `B` is faithfully flat over `A`, every prime of `A` comes from a prime of `B`. -/
lemma Ideal.exists_isPrime_liesOver_of_faithfullyFlat (p : Ideal A) [p.IsPrime] :
    ∃ (P : Ideal B), P.IsPrime ∧ P.LiesOver p := by
  obtain ⟨P, _, hP⟩ := (Ideal.comap_map_eq_self_iff_of_isPrime p).mp <|
    p.comap_map_eq_self_of_faithfullyFlat (B := B)
  exact ⟨P, inferInstance, ⟨hP.symm⟩⟩

/-- If `B` is a faithfully flat `A`-algebra, the induced map on the prime spectrum is
surjective. -/
lemma PrimeSpectrum.comap_surjective_of_faithfullyFlat :
    Function.Surjective (comap (algebraMap A B)) := fun I ↦
  (PrimeSpectrum.mem_range_comap_iff (algebraMap A B)).mpr
    I.asIdeal.comap_map_eq_self_of_faithfullyFlat

section IsLocalRing

variable (A B)

instance Module.FaithfullyFlat.isLocalHom : IsLocalHom (algebraMap A B) :=
  IsLocalHom.of_comap_surjective (algebraMap A B) PrimeSpectrum.comap_surjective_of_faithfullyFlat

/-- Let `B` be a faithfully flat `A`-algebra, then `A` is a local ring if `B` is. -/
theorem Module.FaithfullyFlat.isLocalRing [IsLocalRing B] : IsLocalRing A :=
  (algebraMap A B).domain_isLocalRing

end IsLocalRing

namespace PrimeSpectrum

lemma range_comap_algebraMap_of_isPushout (R S R' S' : Type*) [CommRing R] [CommRing S]
    [CommRing R'] [CommRing S'] [Algebra R S] [Algebra R R'] [Algebra S S'] [Algebra R' S']
    [Algebra R S'] [IsScalarTower R S S'] [IsScalarTower R R' S'] [Algebra.IsPushout R S R' S'] :
    Set.range (comap (algebraMap S S')) =
      comap (algebraMap R S) ⁻¹' Set.range (comap (algebraMap R R')) := by
  ext p
  let r := comap (algebraMap R S) p
  let κ := p.asIdeal.ResidueField
  let κ' := r.asIdeal.ResidueField
  algebraize [(Ideal.ResidueField.mapₐ r.asIdeal p.asIdeal (Algebra.ofId R S) rfl).toRingHom]
  let e₁ : κ ⊗[S] S' ≃ₗ[S] κ ⊗[R] R' := Algebra.IsPushout.out.tensorEquiv κ
  let e₂ : κ ⊗[κ'] (κ' ⊗[R] R') ≃ₗ[κ] κ ⊗[R] R' :=
    AlgebraTensorModule.cancelBaseChange R κ' κ κ R'
  rw [Set.mem_preimage, ← nontrivial_iff_mem_rangeComap, ← nontrivial_iff_mem_rangeComap,
    e₁.toEquiv.nontrivial_congr, ← e₂.toEquiv.nontrivial_congr,
    Module.FaithfullyFlat.nontrivial_tensorProduct_iff_right]

/-- The image of `Spec (S ⊗[R] T) ⟶ Spec S` is the preimage of the image of `Spec T ⟶ Spec R`. -/
lemma range_comap_algebraMap_tensorProduct (R S T : Type*) [CommRing R]
    [CommRing S] [CommRing T] [Algebra R S] [Algebra R T] :
    Set.range (comap (algebraMap S (S ⊗[R] T))) =
      comap (algebraMap R S) ⁻¹' Set.range (comap (algebraMap R T)) :=
  let _ : Algebra T (S ⊗[R] T) := Algebra.TensorProduct.rightAlgebra
  range_comap_algebraMap_of_isPushout R S T (S ⊗[R] T)

end PrimeSpectrum
