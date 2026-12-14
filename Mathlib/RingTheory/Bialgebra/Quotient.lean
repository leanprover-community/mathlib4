/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.RingTheory.Bialgebra.Hom
public import Mathlib.RingTheory.Coalgebra.CoassocSimps
public import Mathlib.RingTheory.Coalgebra.Quotient
public import Mathlib.RingTheory.Congruence.Hom
public import Mathlib.RingTheory.Ideal.Quotient.Operations

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Bialgebra structure on quotients

If the counit and comultiplication of an `R`-bialgebra `A` descend along a ring congruence `c`,
then `c.Quotient` is again an `R`-bialgebra. Likewise, if `I` is a two-sided ideal of `A` whose
underlying `R`-submodule is a coideal, then `A ⧸ I` is an `R`-bialgebra.

## Main definitions

* `RingCon.IsBialgebraCon R c` : the counit and comultiplication descend to `c.Quotient`.
* `RingCon.mkBialgHom` : `c.mkₐ` as a bialgebra homomorphism.
* `Bialgebra.Quotient.counitAlgHom` : the counit on `A ⧸ I`, as an `R`-algebra homomorphism.
* `Bialgebra.Quotient.comulAlgHom` : comultiplication on `A ⧸ I` as an `R`-algebra homomorphism.
* `Bialgebra.Quotient.mkBialgHom` : `Ideal.Quotient.mkₐ` as a bialgebra homomorphism.

## Main results

* `Bialgebra R c.Quotient` instance when `[c.IsBialgebraCon R]`.
* `Bialgebra R (A ⧸ I)` instance when `[I.IsTwoSided]` and `[(I.restrictScalars R).IsCoideal]`.
-/

@[expose] public section

namespace RingCon

open Bialgebra Coalgebra TensorProduct

variable {R A : Type*} [CommSemiring R] [Semiring A] [Bialgebra R A]

variable (R) in
/-- A ring congruence `c` on an `R`-bialgebra is a bialgebra congruence if the counit and
comultiplication descend to `c.Quotient`. -/
@[mk_iff]
class IsBialgebraCon (c : RingCon A) : Prop where
  counit_eq : ∀ ⦃x y : A⦄, c x y → counit (R := R) x = counit y
  comul_eq : ∀ ⦃x y : A⦄, c x y →
    Algebra.TensorProduct.map (c.mkₐ R) (c.mkₐ R) (comul x) =
      Algebra.TensorProduct.map (c.mkₐ R) (c.mkₐ R) (comul y)

/-- A ring congruence is a bialgebra congruence if it lies below the kernels of the counit and
of the comultiplication followed by the quotient map on both factors. -/
lemma IsBialgebraCon.of_le_ker {c : RingCon A} (hcounit : c ≤ ker (counitAlgHom R A).toRingHom)
    (hcomul : c ≤ ker
      ((Algebra.TensorProduct.map (c.mkₐ R) (c.mkₐ R)).comp (comulAlgHom R A)).toRingHom) :
    c.IsBialgebraCon R :=
  ⟨hcounit, hcomul⟩

variable (c : RingCon A) [hc : c.IsBialgebraCon R]

variable (R) in
lemma IsBialgebraCon.le_ker_counit : c ≤ ker (counitAlgHom R A).toRingHom :=
  hc.counit_eq

variable (R) in
lemma IsBialgebraCon.le_ker_comul :
    c ≤ ker ((Algebra.TensorProduct.map (c.mkₐ R) (c.mkₐ R)).comp (comulAlgHom R A)).toRingHom :=
  hc.comul_eq

/-- The counit on `c.Quotient`, as an `R`-algebra homomorphism. -/
def Quotient.counitAlgHom : c.Quotient →ₐ[R] R :=
  c.liftₐ (Bialgebra.counitAlgHom R A) hc.counit_eq

/-- The comultiplication on `c.Quotient`, as an `R`-algebra homomorphism. -/
def Quotient.comulAlgHom : c.Quotient →ₐ[R] c.Quotient ⊗[R] c.Quotient :=
  c.liftₐ ((Algebra.TensorProduct.map (c.mkₐ R) (c.mkₐ R)).comp (Bialgebra.comulAlgHom R A))
    hc.comul_eq

lemma Quotient.counit_comp_mkₐ :
    (counitAlgHom c).toLinearMap ∘ₗ (c.mkₐ R).toLinearMap = counit := rfl

lemma Quotient.comul_comp_mkₐ :
    (comulAlgHom c).toLinearMap ∘ₗ (c.mkₐ R).toLinearMap =
      TensorProduct.map (c.mkₐ R).toLinearMap (c.mkₐ R).toLinearMap ∘ₗ comul := rfl

/-- The bialgebra structure on `c.Quotient` when `c` is a bialgebra congruence. -/
instance Quotient.instBialgebra : Bialgebra R c.Quotient := by
  refine .ofAlgHom (comulAlgHom c) (counitAlgHom c) ?_ ?_ ?_ <;>
    refine Quotient.hom_extₐ (AlgHom.toLinearMap_injective ?_) <;>
    simp only [coassoc_simps, AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      comul_comp_mkₐ, counit_comp_mkₐ]
  · simp [coassoc_simps]
  · rw [CoassocSimps.map_counit_comp_comul_left]; rfl
  · rw [CoassocSimps.map_counit_comp_comul_right]; rfl

@[simp] lemma counit_coe (a : A) : counit (R := R) (a : c.Quotient) = counit a := rfl

@[simp] lemma comul_coe (a : A) :
    comul (R := R) (a : c.Quotient) = Algebra.TensorProduct.map (c.mkₐ R) (c.mkₐ R) (comul a) :=
  rfl

variable (R) in
/-- `c.mkₐ` as a bialgebra homomorphism. -/
def mkBialgHom : A →ₐc[R] c.Quotient :=
  .ofAlgHom (c.mkₐ R) rfl rfl

@[simp] lemma mkBialgHom_apply (a : A) : c.mkBialgHom R a = a := rfl

variable (R) in
lemma mkBialgHom_surjective : Function.Surjective (c.mkBialgHom R) :=
  c.mk'_surjective

end RingCon

section Ideal

open Bialgebra Coalgebra LinearMap TensorProduct

variable {R A : Type*} [CommRing R] [Ring A] [Bialgebra R A]
variable (I : Ideal A) [I.IsTwoSided] [(I.restrictScalars R).IsCoideal]

namespace Bialgebra.Quotient

/-- The counit on `A ⧸ I`, as an `R`-algebra homomorphism. -/
def counitAlgHom : (A ⧸ I) →ₐ[R] R :=
  Ideal.Quotient.liftₐ I (Bialgebra.counitAlgHom R A)
    (Submodule.IsCoideal.counit_eq_zero (I := I.restrictScalars R))

/-- The comultiplication on `A ⧸ I`, as an `R`-algebra homomorphism. -/
def comulAlgHom : (A ⧸ I) →ₐ[R] (A ⧸ I) ⊗[R] (A ⧸ I) :=
  Ideal.Quotient.liftₐ I
    ((Algebra.TensorProduct.map (Ideal.Quotient.mkₐ R I) (Ideal.Quotient.mkₐ R I)).comp
      (Bialgebra.comulAlgHom R A))
    (Submodule.IsCoideal.map_mkQ_comul_eq_zero (I := I.restrictScalars R))

lemma counit_comp_mkₐ :
    (counitAlgHom I).toLinearMap ∘ₗ (Ideal.Quotient.mkₐ R I).toLinearMap = counit := rfl

lemma comul_comp_mkₐ :
    (comulAlgHom (R := R) I).toLinearMap ∘ₗ (Ideal.Quotient.mkₐ R I).toLinearMap =
      map (Ideal.Quotient.mkₐ R I).toLinearMap (Ideal.Quotient.mkₐ R I).toLinearMap ∘ₗ comul := rfl

/-- The bialgebra structure on `A ⧸ I` when `I` is a biideal. -/
instance : Bialgebra R (A ⧸ I) := by
  refine .ofAlgHom (comulAlgHom I) (counitAlgHom I) ?_ ?_ ?_ <;>
    refine Ideal.Quotient.algHom_ext R (AlgHom.toLinearMap_injective ?_) <;>
    simp only [coassoc_simps, AlgHom.comp_toLinearMap, Algebra.TensorProduct.toLinearMap_map,
      comul_comp_mkₐ, counit_comp_mkₐ]
  · simp [coassoc_simps]
  · rw [CoassocSimps.map_counit_comp_comul_left]; rfl
  · rw [CoassocSimps.map_counit_comp_comul_right]; rfl

@[simp] lemma counit_mk (a : A) :
    counit (R := R) (Ideal.Quotient.mk I a) = counit a := rfl

@[simp] lemma comul_mk (a : A) :
    comul (R := R) (Ideal.Quotient.mk I a) =
      map (Ideal.Quotient.mkₐ R I).toLinearMap (Ideal.Quotient.mkₐ R I).toLinearMap (comul a) :=
  rfl

/-- `Ideal.Quotient.mkₐ` as a bialgebra homomorphism. -/
def mkBialgHom : A →ₐc[R] A ⧸ I := .ofAlgHom (Ideal.Quotient.mkₐ R I) rfl rfl

@[simp] lemma mkBialgHom_apply (a : A) :
    mkBialgHom (R := R) I a = Ideal.Quotient.mk I a := rfl

end Bialgebra.Quotient

end Ideal
