/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten, Antoine Chambert-Loir
-/
module

public import Mathlib.LinearAlgebra.TensorProduct.Pi
public import Mathlib.RingTheory.Localization.BaseChange
public import Mathlib.RingTheory.TensorProduct.IsBaseChangeSemilinear

import Mathlib.LinearAlgebra.TensorProduct.Prod

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Base change properties

This file proves that several constructions in linear algebra
commute with base change, as expressed by `IsBaseChange`.

* `IsBaseChange.prodMap`, `IsBaseChange.pi`: binary and finite products.
* `IsBaseChange.semilinearMap_prodMap`: the base change of a ring endomorphism is componentwise on
  binary products.
* An instance `Module.BaseChange A (M × N) B (M' × N')`: the chosen base change of a product is
  the product of the chosen base changes.

In particular, localization of modules commutes with binary and finite products.

* `IsBaseChange.directSum`: base change for direct sums
* Homomorphism modules
-/

public section

variable {R S : Type*} [CommSemiring R] [CommSemiring S] [Algebra R S]

namespace IsBaseChange

open TensorProduct

/-- Base change commutes with binary products. -/
lemma prodMap {M N M' N' : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [AddCommMonoid M'] [AddCommMonoid N'] [Module R M'] [Module R N']
    [Module S M'] [Module S N'] [IsScalarTower R S M'] [IsScalarTower R S N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N') (hf : IsBaseChange S f) (hg : IsBaseChange S g) :
    IsBaseChange S (f.prodMap g) := by
  apply of_equiv (prodRight R _ S M N ≪≫ₗ hf.equiv.prodCongr hg.equiv)
  intro p
  simp [equiv_tmul]

/-- Base change commutes with finite products. -/
lemma pi {ι : Type*} [Finite ι]
    {M M' : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (M' i)]
    [∀ i, Module R (M i)] [∀ i, Module R (M' i)] [∀ i, Module S (M' i)]
    [∀ i, IsScalarTower R S (M' i)]
    (f : ∀ i, M i →ₗ[R] M' i) (hf : ∀ i, IsBaseChange S (f i)) :
    IsBaseChange S (.pi fun i ↦ f i ∘ₗ .proj i) := by
  classical
  cases nonempty_fintype ι
  apply of_equiv <| piRight R S _ M ≪≫ₗ .piCongrRight fun i ↦ (hf i).equiv
  intro x
  ext i
  simp [equiv_tmul]

theorem finitePow (ι : Type*) [Finite ι]
    {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R M'] [Module S M'] [IsScalarTower R S M']
    {f : M →ₗ[R] M'} (hf : IsBaseChange S f) :
    IsBaseChange S (f.compLeft ι) :=
  IsBaseChange.pi (f := fun _ ↦ f) (fun _ ↦ hf)

end IsBaseChange

namespace IsLocalizedModule

variable (S : Submonoid R)

attribute [local instance] IsLocalizedModule.isScalarTower_module

/-- Localization of modules commutes with binary products. -/
instance prodMap {M N M' N' : Type*}
    [AddCommMonoid M] [AddCommMonoid N] [Module R M] [Module R N]
    [AddCommMonoid M'] [AddCommMonoid N'] [Module R M'] [Module R N']
    (f : M →ₗ[R] M') (g : N →ₗ[R] N')
    [IsLocalizedModule S f] [IsLocalizedModule S g] :
    IsLocalizedModule S (f.prodMap g) := by
  let : Module (Localization S) M' := IsLocalizedModule.module S f
  let : Module (Localization S) N' := IsLocalizedModule.module S g
  rw [isLocalizedModule_iff_isBaseChange S (Localization S)]
  apply IsBaseChange.prodMap
  · rw [← isLocalizedModule_iff_isBaseChange S]
    infer_instance
  · rw [← isLocalizedModule_iff_isBaseChange S]
    infer_instance

/-- Localization of modules commutes with finite products. -/
instance pi {ι : Type*} [Finite ι]
    {M M' : ι → Type*} [∀ i, AddCommMonoid (M i)] [∀ i, AddCommMonoid (M' i)]
    [∀ i, Module R (M i)] [∀ i, Module R (M' i)]
    (f : ∀ i, M i →ₗ[R] M' i) [∀ i, IsLocalizedModule S (f i)] :
    IsLocalizedModule S (.pi fun i ↦ f i ∘ₗ .proj i) := by
  let (i : ι) : Module (Localization S) (M' i) := IsLocalizedModule.module S (f i)
  rw [isLocalizedModule_iff_isBaseChange S (Localization S)]
  apply IsBaseChange.pi
  intro i
  rw [← isLocalizedModule_iff_isBaseChange S]
  infer_instance

end IsLocalizedModule

namespace IsBaseChange

section DirectSum

open TensorProduct LinearMap DirectSum

variable {ι : Type*}
    {N : ι → Type*} [(i : ι) → AddCommMonoid (N i)] [(i : ι) → Module R (N i)]
    {P : ι → Type*} [∀ i, AddCommMonoid (P i)] [∀ i, Module R (P i)]
    [∀ i, Module S (P i)] [∀ i, IsScalarTower R S (P i)]
    {ε : (i : ι) → N i →ₗ[R] P i}

/-- Base change for direct sums. -/
theorem directSum (ibc : ∀ i, IsBaseChange S (ε i)) :
    IsBaseChange S (lmap ε) := by
  classical
  apply of_equiv <| directSumRight R S S N ≪≫ₗ congrLinearEquiv fun i ↦ (ibc i).equiv
  intros; ext
  simp [coe_directSumRight, coe_congrLinearEquiv, equiv_tmul]

variable (ι)
    {M M' : Type*} [AddCommMonoid M] [AddCommMonoid M']
    [Module R M] [Module R M'] [Module S M'] [IsScalarTower R S M']
    {ε : M →ₗ[R] M'}

/-- Base change for direct sums of a constant module. -/
theorem directSumPow (ibc : IsBaseChange S ε) :
    IsBaseChange S (lmap fun _ : ι ↦ ε) :=
  directSum (fun _ : ι ↦ ibc)

theorem finsuppPow (ibc : IsBaseChange S ε) :
    IsBaseChange S (Finsupp.mapRange.linearMap (α := ι) ε) := by
  classical
  apply of_equiv <|
    LinearEquiv.baseChange R S _ _ (finsuppLEquivDirectSum ..) ≪≫ₗ
      (directSum (fun _ ↦ ibc)).equiv ≪≫ₗ (finsuppLEquivDirectSum ..).symm
  intro x
  rw [LinearEquiv.trans_apply, Finsupp.mapRange.linearMap_apply,
    LinearEquiv.symm_apply_eq]
  ext
  simp [LinearEquiv.baseChange_tmul, IsBaseChange.equiv_tmul, lmap_finsuppLEquivDirectSum_eq]

end DirectSum

section Semilinear

variable {A B M N M' N' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid N] [Module A N] [Module B N]
  [IsScalarTower A B N] {f : M →ₗ[A] N} (h : IsBaseChange B f)
  {σ : B →+* B} (hσ : ∀ a : A, σ (algebraMap A B a) = algebraMap A B a)
  [AddCommMonoid M'] [Module A M'] [AddCommMonoid N'] [Module A N'] [Module B N']
  [IsScalarTower A B N'] {f' : M' →ₗ[A] N'} (h' : IsBaseChange B f')

/-- The base change of `σ` on a product is componentwise. -/
@[simp]
theorem semilinearMap_prodMap (x : N × N') :
    (prodMap f f' h h').semilinearMap hσ x = (h.semilinearMap hσ x.1, h'.semilinearMap hσ x.2) := by
  induction x using (prodMap f f' h h').inductionOn with
  | tmul m =>
    rw [semilinearMap_eq]
    simp only [LinearMap.prodMap_apply, semilinearMap_eq]
  | smul b x ih => simp [map_smulₛₗ, ih]
  | add x y hx hy => simp [hx, hy]

end Semilinear

end IsBaseChange

namespace Module.BaseChange

variable {A M B M' N N' : Type*} [CommSemiring A] [CommSemiring B] [Algebra A B]
  [AddCommMonoid M] [Module A M] [AddCommMonoid M'] [Module A M'] [Module B M']
  [IsScalarTower A B M'] [AddCommMonoid N] [Module A N] [AddCommMonoid N'] [Module A N']
  [Module B N'] [IsScalarTower A B N'] [BaseChange A M B M'] [BaseChange A N B N']

/-- The product `M' × N'` of base changes is a base change of `M × N`, with structure map
`ι × ι`. -/
instance : BaseChange A (M × N) B (M' × N') where
  toLinearMap := (ι A B : M →ₗ[A] M').prodMap (ι A B : N →ₗ[A] N')
  isBaseChange' := .prodMap _ _ (isBaseChange A M B M') (isBaseChange A N B N')

@[simp]
theorem ι_prod (x : M × N) :
    ι A B (M' := M' × N') x = (ι A B (M' := M') x.1, ι A B (M' := N') x.2) := rfl

theorem ι_prod_eq_prodMap :
    ι A B (M := M × N) (M' := M' × N') = (ι A B (M' := M')).prodMap (ι A B (M' := N')) := rfl

end Module.BaseChange
