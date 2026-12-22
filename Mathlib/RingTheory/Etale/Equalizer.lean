/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.Logic.Function.Coequalizer
public import Mathlib.RingTheory.Flat.Equalizer
public import Mathlib.RingTheory.RingHom.Etale
public import Mathlib.RingTheory.RingHom.Finite
public import Mathlib.RingTheory.TotallySplit

import Mathlib.RingTheory.Etale.Descent
import Mathlib.RingTheory.Finiteness.Descent
import Mathlib.RingTheory.Flat.FaithfullyFlat.Descent
import Mathlib.RingTheory.Flat.FaithfullyFlat.LocalDescent
import Mathlib.RingTheory.RingHom.Bijective
import Mathlib.RingTheory.Spectrum.Prime.Chevalley

/-!
# Equalizers of finite étale algebras

Let `f` and `g` be two maps between finite étale `R`-algebras. Étale locally on `R`, both are given
by reindexing (see `AlgHom.exists_eq_compRight_of_etale`), so their equalizer is the algebra of
functions on a coequalizer of finite sets. By descent, we conclude that the equalizer of `f` and `g`
is finite étale and commutes with arbitrary base change.

## Main results

* `Algebra.IsFiniteSplit.finite_and_etale_of_forall_exists`: An algebra is finite étale if it is
  finite split étale locally on the base.
* `AlgHom.finite_and_etale_equalizer`: The equalizer of two maps between finite étale algebras is
  finite étale.
* `AlgHom.bijective_tensorEqualizer_of_etale`: The equalizer of two maps between finite étale
  algebras commutes with arbitrary base change.
-/

@[expose] public section

open TensorProduct

universe u

section SplitPair

variable {R : Type*} (S : Type*) [CommRing R] [CommRing S] [Algebra R S] {E F : Type*}

instance [_root_.Finite F] (σ τ : E → F) : _root_.Finite (Function.Coequalizer σ τ) :=
  .of_surjective _ (Function.Coequalizer.mk_surjective σ τ)

/-- The equalizer of two reindexing maps is the algebra of functions on the coequalizer. -/
def AlgHom.equalizerCompRightEquiv (σ τ : E → F) :
    AlgHom.equalizer (AlgHom.compRight R (fun _ ↦ S) σ) (AlgHom.compRight R (fun _ ↦ S) τ) ≃ₐ[R]
      (Function.Coequalizer σ τ → S) :=
  .ofAlgHom
    (AlgHom.pi (Function.Coequalizer.desc σ τ
      (fun i ↦ (Pi.evalAlgHom R (fun _ ↦ S) i).comp (AlgHom.equalizer _ _).val)
      (by ext i ⟨x, hx⟩; exact congr_fun hx i)))
    (AlgHom.codRestrict (.compRight R (fun _ ↦ S) (Function.Coequalizer.mk σ τ)) _
      fun x ↦ funext fun i ↦ congr_arg x (Function.Coequalizer.condition σ τ i))
    (by
      ext x i
      obtain ⟨i, rfl⟩ := Function.Coequalizer.mk_surjective _ _ i
      rfl)
    (by ext x i; rfl)

@[simp]
lemma AlgHom.equalizerCompRightEquiv_apply_mk (σ τ : E → F)
    (x : AlgHom.equalizer (AlgHom.compRight R (fun _ ↦ S) σ) (AlgHom.compRight R (fun _ ↦ S) τ))
    (i : F) :
    AlgHom.equalizerCompRightEquiv S σ τ x (.mk σ τ i) = x.val i :=
  rfl

variable {A B : Type*} [CommRing A] [CommRing B] [Algebra R A] [Algebra R B] {f g : A →ₐ[R] B}
  (eA : A ≃ₐ[R] (F → R)) (eB : B ≃ₐ[R] (E → R)) {σ τ : E → F}
  (hf : eB.toAlgHom.comp f = (AlgHom.compRight R _ σ).comp eA.toAlgHom)
  (hg : eB.toAlgHom.comp g = (AlgHom.compRight R _ τ).comp eA.toAlgHom)

include hf hg

lemma AlgHom.isFiniteSplit_equalizer [_root_.Finite F] :
    Algebra.IsFiniteSplit R (AlgHom.equalizer f g) :=
  .of_algEquiv ((AlgHom.equalizerCongr eA eB hf hg).trans
    (AlgHom.equalizerCompRightEquiv R σ τ)).symm

lemma AlgHom.bijective_tensorEqualizer_of_compRight [_root_.Finite E] [_root_.Finite F] :
    Function.Bijective (f.tensorEqualizer R S g) := by
  classical
  cases nonempty_fintype E
  cases nonempty_fintype F
  cases nonempty_fintype (Function.Coequalizer σ τ)
  let e := (AlgHom.equalizerCongr eA eB hf hg).trans (AlgHom.equalizerCompRightEquiv R σ τ)
  let ψ := (Algebra.TensorProduct.congr (.refl : S ≃ₐ[S] S) e).trans
    (Algebra.TensorProduct.piScalarRight R S S _)
  let eA' := (Algebra.TensorProduct.congr (.refl : S ≃ₐ[S] S) eA).trans
    (Algebra.TensorProduct.piScalarRight R S S _)
  let eB' := (Algebra.TensorProduct.congr (.refl : S ≃ₐ[S] S) eB).trans
    (Algebra.TensorProduct.piScalarRight R S S _)
  have h (x) (i : F) : eA' (f.tensorEqualizer R S g x).val i = ψ x (.mk σ τ i) := by
    induction x with
    | add x y hx hy => simp_all
    | tmul s a => simp [eA', ψ, e]
  have h2 {u : A →ₐ[R] B} {ρ : E → F}
      (hu : eB.toAlgHom.comp u = (AlgHom.compRight R _ ρ).comp eA.toAlgHom) (y : S ⊗[R] A) (i : E) :
      eB' (Algebra.TensorProduct.map (.id R S) u y) i = eA' y (ρ i) := by
    induction y with
    | add x y hx hy => simp_all
    | tmul s a => simp [eA', eB', dsimp% congr($hu a i)]
  refine ⟨fun x y hxy ↦ ψ.injective ?_, fun y ↦ ?_⟩
  · ext i
    obtain ⟨i, rfl⟩ := Function.Coequalizer.mk_surjective _ _ i
    rw [← h, ← h, hxy]
  · have h3 : eA' y.val ∘ σ = eA' y.val ∘ τ := by
      ext i
      simp [← h2 hf, ← h2 hg, show _ = _ from y.property]
    refine ⟨ψ.symm (Function.Coequalizer.desc σ τ _ h3), Subtype.ext <| eA'.injective ?_⟩
    ext i
    rw [h, AlgEquiv.apply_symm_apply, Function.Coequalizer.desc_mk]

end SplitPair

variable {R A B : Type u} [CommRing R] [CommRing A] [CommRing B] [Algebra R A] [Algebra R B]

/-- An algebra is finite étale if it is finite split étale locally on the base. -/
lemma Algebra.IsFiniteSplit.finite_and_etale_of_forall_exists
    (H : ∀ p : PrimeSpectrum R, ∃ (S : Type u) (_ : CommRing S) (_ : Algebra R S),
      Algebra.Etale R S ∧ p ∈ Set.range (PrimeSpectrum.comap (algebraMap R S)) ∧
      Algebra.IsFiniteSplit S (S ⊗[R] A)) :
    Module.Finite R A ∧ Algebra.Etale R A := by
  rw [← RingHom.finite_algebraMap, ← RingHom.etale_algebraMap]
  constructor
  · refine RingHom.Finite.codescendsAlong_faithfullyFlat.of_forall_exists_flat
      RingHom.finite_ofLocalizationSpan fun p ↦ ?_
    obtain ⟨S, _, _, _, hp, _⟩ := H p
    exact ⟨S, _, _, hp, inferInstance,
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation).isOpen_range,
      RingHom.finite_algebraMap.mpr inferInstance⟩
  · refine RingHom.Etale.codescendsAlong_faithfullyFlat.of_forall_exists_flat
      RingHom.Etale.ofLocalizationSpan fun p ↦ ?_
    obtain ⟨S, _, _, _, hp, _⟩ := H p
    exact ⟨S, _, _, hp, inferInstance,
      (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation).isOpen_range,
      RingHom.etale_algebraMap.mpr inferInstance⟩

variable [Module.Finite R A] [Algebra.Etale R A] [Module.Finite R B] [Algebra.Etale R B]
  (f g : A →ₐ[R] B)

/-- The equalizer of two maps between finite étale algebras is finite étale. -/
theorem AlgHom.finite_and_etale_equalizer :
    Module.Finite R (AlgHom.equalizer f g) ∧ Algebra.Etale R (AlgHom.equalizer f g) := by
  refine Algebra.IsFiniteSplit.finite_and_etale_of_forall_exists fun p ↦ ?_
  obtain ⟨S, _, _, _, hp, n, m, eA, eB, σ, τ, hf, hg⟩ := f.exists_eq_compRight_of_etale g p
  have := AlgHom.isFiniteSplit_equalizer eA eB hf hg
  exact ⟨S, _, _, inferInstance, hp, .of_algEquiv (f.tensorEqualizerEquiv S S g).symm⟩

instance : Module.Finite R (AlgHom.equalizer f g) :=
  (f.finite_and_etale_equalizer g).1

instance : Algebra.Etale R (AlgHom.equalizer f g) :=
  (f.finite_and_etale_equalizer g).2

/-- Equalizers of maps between finite étale algebras commute with arbitrary base change. -/
theorem AlgHom.bijective_tensorEqualizer_of_etale (S : Type u) [CommRing S] [Algebra R S] :
    Function.Bijective (f.tensorEqualizer R S g) := by
  refine RingHom.FaithfullyFlat.codescendsAlong_bijective.algHom_of_forall_exists_flat
    RingHom.Bijective.ofLocalizationSpan (f.tensorEqualizer R S g) fun p _ ↦ ?_
  obtain ⟨T, _, _, _, hp, n, m, eA, eB, σ, τ, hf, hg⟩ := f.exists_eq_compRight_of_etale g p
  exact ⟨T, _, _, hp, inferInstance,
    (PrimeSpectrum.isOpenMap_comap_of_hasGoingDown_of_finitePresentation).isOpen_range,
    (Algebra.TensorProduct.bijective_map_tensorEqualizer_iff ..).mpr <|
      AlgHom.bijective_tensorEqualizer_of_compRight _ eA eB hf hg⟩

namespace RingHom

lemma hasEqualizers_finite_and_etale : HasEqualizers.{u} fun f ↦ f.Finite ∧ f.Etale := by
  introv R hS hT
  simp only [finite_algebraMap, etale_algebraMap] at hS hT ⊢
  obtain ⟨_, _⟩ := hS
  obtain ⟨_, _⟩ := hT
  exact f.finite_and_etale_equalizer g

lemma hasStableEqualizers_finite_and_etale :
    HasStableEqualizers.{u} fun f ↦ f.Finite ∧ f.Etale := by
  introv R hA hB
  simp only [finite_algebraMap, etale_algebraMap] at hA hB
  obtain ⟨_, _⟩ := hA
  obtain ⟨_, _⟩ := hB
  exact f.bijective_tensorEqualizer_of_etale g S

end RingHom
