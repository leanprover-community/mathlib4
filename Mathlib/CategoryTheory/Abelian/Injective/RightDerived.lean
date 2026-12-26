/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus
public import Mathlib.Algebra.Homology.DerivedCategory.SingleTrianglePlus
public import Mathlib.Algebra.Homology.Embedding.ExtendSingleHomology
public import Mathlib.Algebra.Homology.ShortComplex.ExactFunctor
public import Mathlib.CategoryTheory.Abelian.Injective.DerivedCategory

/-!
# The sequence of right derived functors of a functor between abelian categories

Let `F : C ⥤ D` be an additive functor between abelian categories. Assume that
`C` has enough injectives. In the file
`Mathlib.Algebra.Homology.DerivedCategory.RightDerivedFunctorPlus`, we defined
the total derived functor
`F.rightDerivedFunctorPlus : DerivedCategory.Plus C ⥤ DerivedCategory.Plus D`
of `F` on the bounded below derived categories. In this file, by applying
this functor to single complexes (in degree `0`) attached to objects in `C`
and by taking the homology in all degrees `n : ℕ`, we define the sequence
of right derived functors `F.rightDerived n : C ⥤ D` for all `n : ℕ`.

We define a natural transformation `F.toRightDerivedZero : F ⟶ F.rightDerived 0`
which is an isomorphism when `F` is left exact (see `Functor.isoRightDerivedZero`).
We show that `(F.rightDerived n).obj X` can be computed using an injective
resolution of `X`, see `InjectiveResolution.isoRightDerivedObj`.
We also construct the connecting homomorphism `Functor.rightDerivedδ` attached
to a short exact sequence in `C`, and we show that it is part of a long exact
sequence.

## Implementation notes

The definitions and the proofs of the properties of right derived functors
are based on the use of derived categories. As a result,
all definitions and statements which involve the right derived functors
require assumptions `HasDerivedCategory C` and `HasDerivedCategory D`,
which involve extra parameters for the universes where the types of morphisms
in these derived categories live. If the derived functors are only
used in proofs, one may use `HasDerivedCategory.standard`.

-/

@[expose] public section

open CategoryTheory Limits Pretriangulated

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] [Abelian C] [Abelian D]
  [HasDerivedCategory C] [HasDerivedCategory D] [EnoughInjectives C]

namespace Functor

variable (F : C ⥤ D) [F.Additive]

/-- If `F : C ⥤ D` is an additive functor between abelian categories,
with enough injectives in `C`, and `n : ℕ`, this is `n`th right derived
functors of `F`. It is defined using the (total) right derived
functor `F.rightDerivedFunctorPlus` on the bounded below derived categories. -/
@[implicit_reducible, simps! -isSimp obj map]
noncomputable def rightDerived (n : ℕ) : C ⥤ D :=
  DerivedCategory.Plus.singleFunctor C 0 ⋙ F.rightDerivedFunctorPlus ⋙
    DerivedCategory.Plus.homologyFunctor D n

instance (n : ℕ) : (F.rightDerived n).Additive := by
  dsimp [rightDerived]
  infer_instance

instance (X : C) (n : ℤ) [Injective X] :
    IsIso (F.rightDerivedFunctorPlusUnit.app
      ((CochainComplex.Plus.singleFunctor C n).obj X)) :=
  isIso_rightDerivedFunctorPlusUnit_app_of_injective _ _
    (by dsimp; infer_instance)

instance (X : C) [Injective X] (n : ℤ) :
    (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C n).obj X)).IsLE n := by
  simp only [ObjectProperty.tStructure_isLE_iff]
  let e :
      (F.rightDerivedFunctorPlus.obj ((DerivedCategory.Plus.singleFunctor C n).obj X)).obj ≅
        (DerivedCategory.singleFunctor D n).obj (F.obj X) :=
    (ObjectProperty.ι _).mapIso
      (asIso (F.rightDerivedFunctorPlusUnit.app
        ((CochainComplex.Plus.singleFunctor C n).obj X))).symm ≪≫
    (DerivedCategory.Plus.QCompιIso D).app _ ≪≫
    DerivedCategory.Q.mapIso ((F.mapCochainComplexSingleFunctor n).app _) ≪≫
    (DerivedCategory.singleFunctorIsoCompQ D n).symm.app (F.obj X)
  rw [Triangulated.TStructure.isLE_iff_of_iso _ e]
  infer_instance

/-- The higher derived functors vanish on injective objects. -/
lemma isZero_rightDerived_obj_injective_succ (n : ℕ) (X : C) [Injective X] :
    IsZero ((F.rightDerived (n + 1)).obj X) :=
  (DerivedCategory.Plus.isZero_homology_of_isLE
    (F.rightDerivedFunctorPlus.obj
      ((DerivedCategory.Plus.singleFunctor C 0).obj X)) 0 (n + 1) (by lia) :)

/-- The natural transformation `F ⟶ F.rightDerived 0` when `F : C ⥤ D`
is an additive functor between abelian categories, where `C` has enough injectives.
This is an isomorphism when `F` is left exact, see `Functor.isoRightDerivedZero`. -/
noncomputable def toRightDerivedZero : F ⟶ F.rightDerived 0 :=
  F.rightUnitor.inv ≫
  whiskerLeft _ ((DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso D 0).inv ≫
    whiskerRight (DerivedCategory.Plus.singleFunctorIso D 0).inv _ ≫ (associator _ _ _).hom) ≫
  (associator _ _ _).inv ≫ whiskerRight (F.singleMapCochainComplexPlus 0).inv _ ≫
  (associator _ _ _).inv ≫ whiskerRight (associator _ _ _).hom _ ≫
  (associator _ _ _).hom ≫ whiskerLeft (CochainComplex.Plus.singleFunctor C 0)
  (whiskerRight F.rightDerivedFunctorPlusUnit (DerivedCategory.Plus.homologyFunctor D 0)) ≫
  whiskerLeft _ (associator _ _ _).hom ≫ (associator _ _ _).inv ≫
  whiskerRight (DerivedCategory.Plus.singleFunctorIso C 0).hom _

instance (X : C) [Injective X] : IsIso (F.toRightDerivedZero.app X) := by
  dsimp [toRightDerivedZero]
  infer_instance

section

variable {S : ShortComplex C} (hS : S.ShortExact)

/-- The connecting morphism for the long exact sequence of right derived
functors of an additive functor `F : C ⥤ D` between abelian categories (with
enough injectives in `C`) and a short exact sequence `S` in `C`. -/
noncomputable def rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerived n₀).obj S.X₃ ⟶ (F.rightDerived n₁).obj S.X₁ :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequenceδ
    (F.rightDerivedFunctorPlus.mapTriangle.obj hS.singleTrianglePlus) n₀ n₁ (by lia)

include hS in
lemma mono_rightDerived_map_f :
    Mono ((F.rightDerived 0).map S.f) :=
  ((DerivedCategory.Plus.homologyFunctor D 0).homologySequence_exact₁ _
    (F.rightDerivedFunctorPlus.map_distinguished _
      hS.singleTrianglePlus_distinguished) (-1) 0 (by simp)).mono_g
        ((DerivedCategory.Plus.isZero_homology_of_isGE
          (F.rightDerivedFunctorPlus.obj
            ((DerivedCategory.Plus.singleFunctor C 0).obj S.X₃)) 0 (-1) (by lia)).eq_of_src _ _)

include hS in
lemma rightDerived_exact₂ (n : ℕ) :
    (ShortComplex.mk ((F.rightDerived n).map S.f) ((F.rightDerived n).map S.g)
      (by rw [← Functor.map_comp, S.zero, Functor.map_zero])).Exact :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequence_exact₂ _
    (F.rightDerivedFunctorPlus.map_distinguished _
      hS.singleTrianglePlus_distinguished) _

@[reassoc (attr := simp)]
lemma rightDerivedδ_comp (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    F.rightDerivedδ hS n₀ n₁ h ≫ (F.rightDerived n₁).map S.f = 0 :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequenceδ_comp
    _ (F.rightDerivedFunctorPlus.map_distinguished _
      hS.singleTrianglePlus_distinguished) _ _ _

@[reassoc (attr := simp)]
lemma comp_rightDerivedδ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerived n₀).map S.g ≫ F.rightDerivedδ hS n₀ n₁ h = 0 :=
  (DerivedCategory.Plus.homologyFunctor D 0).comp_homologySequenceδ
    _ (F.rightDerivedFunctorPlus.map_distinguished _
      hS.singleTrianglePlus_distinguished) _ _ _

lemma rightDerived_exact₁ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (ShortComplex.mk (F.rightDerivedδ hS n₀ n₁ h) ((F.rightDerived n₁).map S.f)
      (by simp)).Exact :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequence_exact₁ _
    (F.rightDerivedFunctorPlus.map_distinguished _
      hS.singleTrianglePlus_distinguished) _ _ _

lemma rightDerived_exact₃ (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (ShortComplex.mk ((F.rightDerived n₀).map S.g) (F.rightDerivedδ hS n₀ n₁ h)
      (by simp)).Exact :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequence_exact₃ _
    (F.rightDerivedFunctorPlus.map_distinguished _
      hS.singleTrianglePlus_distinguished) _ _ _

end

@[reassoc]
lemma rightDerivedδ_naturality {S₁ S₂ : ShortComplex C} (φ : S₁ ⟶ S₂)
    (hS₁ : S₁.ShortExact) (hS₂ : S₂.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (F.rightDerived n₀).map φ.τ₃ ≫ F.rightDerivedδ hS₂ n₀ n₁ h  =
      F.rightDerivedδ hS₁ n₀ n₁ h ≫ (F.rightDerived n₁).map φ.τ₁ :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequenceδ_naturality
    (F.rightDerivedFunctorPlus.mapTriangle.map
      (ShortComplex.ShortExact.singleTrianglePlus.map φ hS₁ hS₂)) n₀ n₁ (by lia)

instance : (F.rightDerived 0).PreservesMonomorphisms where
  preserves f _ := by
    have : (ShortComplex.mk _ _ (cokernel.condition f)).ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
    simpa using F.mono_rightDerived_map_f this

variable [PreservesFiniteLimits F]

instance (X : C) : Mono (F.toRightDerivedZero.app X) :=
  mono_of_mono_fac (F.toRightDerivedZero.naturality (Injective.ι X)).symm

instance (X : C) : IsIso (F.toRightDerivedZero.app X) := by
  let S := ShortComplex.mk _ _ (cokernel.condition (Injective.ι X))
  have hS : S.ShortExact :=
      { exact := ShortComplex.exact_of_g_is_cokernel _ (cokernelIsCokernel _) }
  let φ := S.mapNatTrans F.toRightDerivedZero
  have : Mono φ.τ₁ := by
    simp only [φ, S, ShortComplex.mapNatTrans_τ₁]
    infer_instance
  have : Epi φ.τ₁ :=
    ShortComplex.epi_of_mono_of_epi_of_mono φ
      (F.preservesFiniteLimits_iff_forall_exact_map_and_mono.mp inferInstance _ hS).1
      (by dsimp; infer_instance)
      (by simp only [ShortComplex.mapNatTrans_τ₂, φ]; infer_instance)
      (by simp only [ShortComplex.mapNatTrans_τ₃, φ]; infer_instance)
  exact isIso_of_mono_of_epi φ.τ₁

instance : IsIso F.toRightDerivedZero := NatIso.isIso_of_isIso_app _

/-- The natural isomorphism `F ≅ F.rightDerived 0` when `F : C ⥤ D`
is a left exact functor between abelian categories, where `C` has enough injectives. -/
@[simps! hom]
noncomputable def isoRightDerivedZero : F ≅ F.rightDerived 0 :=
  asIso F.toRightDerivedZero

@[reassoc (attr := simp)]
lemma isoRightDerivedZero_hom_inv_id :
    F.toRightDerivedZero ≫ F.isoRightDerivedZero.inv = 𝟙 _ :=
  F.isoRightDerivedZero.hom_inv_id

@[reassoc (attr := simp)]
lemma isoRightDerivedZero_inv_hom_id :
    F.isoRightDerivedZero.inv ≫ F.toRightDerivedZero = 𝟙 _ :=
  F.isoRightDerivedZero.inv_hom_id

@[reassoc (attr := simp)]
lemma isoRightDerivedZero_hom_inv_id_app (X : C) :
    F.toRightDerivedZero.app X ≫ F.isoRightDerivedZero.inv.app X = 𝟙 _ :=
  F.isoRightDerivedZero.hom_inv_id_app X

@[reassoc (attr := simp)]
lemma isoRightDerivedZero_inv_hom_id_app (X : C) :
    F.isoRightDerivedZero.inv.app X ≫ F.toRightDerivedZero.app X = 𝟙 _ :=
  F.isoRightDerivedZero.inv_hom_id_app X

end Functor

namespace NatTrans

variable {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]

/-- The natural transformations between right derived functors that are
induced by a natural transformation between additive functors `C ⥤ D`
between abelian categories, when `C` has enough injectives. -/
@[simps! -isSimp app]
noncomputable def rightDerived (τ : F₁ ⟶ F₂) (n : ℕ) :
    F₁.rightDerived n ⟶ F₂.rightDerived n :=
  Functor.whiskerLeft _ (Functor.whiskerRight τ.rightDerivedFunctorPlus _)

attribute [local simp] rightDerived_app in
variable (F₁) in
lemma rightDerived_id (n : ℕ) :
    rightDerived (𝟙 F₁) n = 𝟙 _ := by
  cat_disch

attribute [local simp] rightDerived_app rightDerivedFunctorPlus_comp in
@[reassoc]
lemma rightDerived_comp (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) (n : ℕ) :
    (τ ≫ τ').rightDerived n = τ.rightDerived n ≫ τ'.rightDerived n := by
  cat_disch

@[reassoc (attr := simp)]
lemma toRightDerivedZero_app_rightDerived_app (τ : F₁ ⟶ F₂) (X : C) :
    F₁.toRightDerivedZero.app X ≫ (τ.rightDerived 0).app X =
      τ.app X ≫ F₂.toRightDerivedZero.app X := by
  dsimp [Functor.toRightDerivedZero]
  simp only [DerivedCategory.Plus.singleFunctorIso_inv_app, Category.comp_id, Functor.map_id,
    DerivedCategory.Plus.singleFunctorIso_hom_app, Category.id_comp, ← Functor.map_comp,
    ← Functor.map_comp_assoc, Category.assoc, rightDerived_app, Int.cast_ofNat_Int,
    DerivedCategory.Plus.singleFunctor_obj, DerivedCategory.Plus.singleFunctor_map,
    τ.rightDerivedFunctorPlus_fac_app ((CochainComplex.Plus.singleFunctor C 0).obj X),
    dsimp% (DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso D 0).inv.naturality_assoc,
    τ.mapCochainComplexPlus_app_singleFunctor_obj, Iso.inv_hom_id_app_assoc]

@[reassoc (attr := simp)]
lemma toRightDerivedZero_rightDerived (τ : F₁ ⟶ F₂) :
    F₁.toRightDerivedZero ≫ τ.rightDerived 0 =
      τ ≫ F₂.toRightDerivedZero := by
  cat_disch

lemma rightDerivedδ_naturality
    (τ : F₁ ⟶ F₂) {S : ShortComplex C} (hS : S.ShortExact) (n₀ n₁ : ℕ) (h : n₀ + 1 = n₁ := by lia) :
    (τ.rightDerived n₀).app S.X₃ ≫ F₂.rightDerivedδ hS n₀ n₁ =
      F₁.rightDerivedδ hS n₀ n₁ ≫ (τ.rightDerived n₁).app S.X₁ :=
  (DerivedCategory.Plus.homologyFunctor D 0).homologySequenceδ_naturality
    (τ.rightDerivedFunctorPlus.mapTriangle.app hS.singleTrianglePlus) n₀ n₁ (by lia)

end NatTrans

namespace InjectiveResolution

variable {X Y : C} (I : InjectiveResolution X) (J : InjectiveResolution Y)
    (f : X ⟶ Y) (φ : I.Hom J f) (F : C ⥤ D) [F.Additive]

instance : IsIso (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus) :=
  F.isIso_rightDerivedFunctorPlusUnit_app_of_injective _

/-- We can compute a right derived functor using a chosen injective resolution. -/
noncomputable def isoRightDerivedObj (n : ℕ) :
    (F.rightDerived n).obj X ≅
      ((F.mapHomologicalComplex _).obj I.cocomplex).homology n :=
  (DerivedCategory.Plus.homologyFunctor D n).mapIso
    (F.rightDerivedFunctorPlus.mapIso I.isoPlusQ ≪≫
  (asIso (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus)).symm) ≪≫
  (DerivedCategory.Plus.ιCompHomologyFunctorIso D n).symm.app _ ≪≫
  (DerivedCategory.homologyFunctor D n).mapIso
    ((DerivedCategory.Plus.QCompιIso _).app _) ≪≫
  (DerivedCategory.homologyFunctorFactors D n).app _ ≪≫
  (HomologicalComplex.homologyMapIso
    (I.cocomplex.mapHomologicalComplexExtendIso
      ComplexShape.embeddingUpNat F) n).symm ≪≫
        HomologicalComplex.extendHomologyIso _ _ (by simp)

@[reassoc]
lemma toRightDerivedZero_app_isoRightDerivedObj_hom :
    F.toRightDerivedZero.app X ≫ (I.isoRightDerivedObj F 0).hom =
      (HomologicalComplex.singleObjHomologySelfIso _ _ _).inv ≫
        HomologicalComplex.homologyMap
          ((HomologicalComplex.singleMapHomologicalComplex F (.up ℕ) 0).inv.app X) _ ≫
        HomologicalComplex.homologyMap ((F.mapHomologicalComplex _).map I.ι) 0 := by
  -- needs cleaning up
  dsimp [Functor.toRightDerivedZero, isoRightDerivedObj]
  simp only [Category.comp_id, Functor.map_id, Category.id_comp, ← Functor.map_comp, Category.assoc,
    isoPlusQ_hom, Functor.comp_obj, HomologicalComplex.homologyMapIso_inv,
    NatTrans.naturality_assoc, ObjectProperty.ι_obj, Functor.comp_map, ObjectProperty.ι_map,
    ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom_assoc,
    Iso.hom_inv_id_app_assoc, ← dsimp% F.rightDerivedFunctorPlusUnit.naturality_assoc I.ιPlus,
    IsIso.hom_inv_id, Iso.hom_inv_id,
    ← cancel_mono (((F.mapHomologicalComplex (ComplexShape.up ℕ)).obj I.cocomplex).extendHomologyIso
        ComplexShape.embeddingUpNat (j := 0) (j' := 0) (by simp)).inv,
    ← cancel_mono (HomologicalComplex.homologyMap
        (HomologicalComplex.mapHomologicalComplexExtendIso I.cocomplex
          ComplexShape.embeddingUpNat F).hom 0),
    ← HomologicalComplex.homologyMap_comp, Iso.inv_hom_id, HomologicalComplex.homologyMap_id]
  rw [DerivedCategory.Plus.singleFunctorCompHomologyFunctorIso_inv_app]
  rw [HomologicalComplex.extendHomologyIso_inv_naturality_assoc]
  rw [← ComplexShape.Embedding.singleObjHomologySelfIso_inv_homologyMap_extendSingleIso_inv_assoc]
  simp only [Category.assoc]
  congr 1
  trans
    HomologicalComplex.homologyMap
      ((HomologicalComplex.singleMapHomologicalComplex F (.up ℤ) 0).inv.app _ ≫
        (F.mapHomologicalComplex _).map I.ι') 0
  · dsimp
    rw [Functor.map_comp_assoc, Functor.map_comp_assoc, Functor.map_comp]
    dsimp
    rw [Functor.map_comp_assoc, HomologicalComplex.homologyMap_comp]
    rw [← dsimp% NatIso.naturality_1 ((Functor.isoWhiskerLeft (F.mapHomologicalComplex _)
      (DerivedCategory.homologyFunctorFactors D 0))) I.ι']
    simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
    rw [← Functor.map_comp, dsimp% (DerivedCategory.Plus.QCompιIso D).hom.naturality,
      Functor.map_comp]
    simp only [← Category.assoc]; congr 1; simp only [Category.assoc]
    rw [dsimp% (DerivedCategory.homologyFunctorFactors D 0).inv.naturality]
    congr 1
    simp only [← Functor.map_comp]
    -- needs very much a cleaning up...
    dsimp [Functor.singleMapCochainComplexPlus, DerivedCategory.Plus.Q]
    simp only [DerivedCategory.Plus.singleFunctorIso_inv_app, ObjectProperty.FullSubcategory.id_hom,
      DerivedCategory.Plus.QCompιIso_hom_app, Functor.mapCochainComplexPlus_obj_obj,
      CochainComplex.Plus.singleFunctor_obj_obj, Category.comp_id, Functor.map_comp]
    erw [Functor.map_id, Category.id_comp, Category.id_comp,]
  · simp only [← HomologicalComplex.homologyMap_comp]
    congr 1
    rw [HomologicalComplex.extendMap_comp_assoc,
      HomologicalComplex.mapHomologicalComplexExtendIso_hom_naturality]
    dsimp [InjectiveResolution.ι']
    simp only [Functor.map_comp]
    simp only [← Category.assoc]
    congr 1
    rw [HomologicalComplex.extendMap_singleMapHomologicalComplex_inv_app _ _
      (i := 0) (i' := 0) (by simp)]
    simp

variable {F} in
@[reassoc]
lemma rightDerived_app_eq
    {G : C ⥤ D} [G.Additive] (τ : F ⟶ G) (n : ℕ) :
    (NatTrans.rightDerived τ n).app X =
      (I.isoRightDerivedObj F n).hom ≫
        HomologicalComplex.homologyMap ((NatTrans.mapHomologicalComplex τ _).app _) n ≫
          (I.isoRightDerivedObj G n).inv := by
  simp only [← cancel_mono (I.isoRightDerivedObj G n).hom, Category.assoc, Iso.inv_hom_id,
    Category.comp_id, NatTrans.rightDerived_app]
  dsimp [isoRightDerivedObj]
  have := NatTrans.rightDerivedFunctorPlus_fac_app τ I.cochainComplexPlus
  rw [← cancel_epi (inv (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus)),
    IsIso.inv_hom_id_assoc] at this
  simp only [Category.assoc, HomologicalComplex.homologyMapIso_inv]
  rw [← Functor.map_comp_assoc, NatTrans.naturality_assoc, NatTrans.naturality_assoc,
    ← (NatTrans.rightDerivedFunctorPlus τ).naturality_2_assoc I.isoPlusQ,
    Iso.inv_hom_id_map_assoc, reassoc_of% this, IsIso.hom_inv_id, Category.comp_id,
    Functor.map_comp_assoc, Functor.map_comp_assoc, Functor.map_comp_assoc]
  dsimp
  congr 3
  rw [← Functor.map_comp_assoc, dsimp% (DerivedCategory.Plus.QCompιIso D).hom.naturality,
    Functor.map_comp_assoc]
  dsimp
  rw [NatTrans.mapCochainComplexPlus_app_hom,
    dsimp% (DerivedCategory.homologyFunctorFactors D n).hom.naturality_assoc,
    ← HomologicalComplex.homologyMap_comp_assoc,
    τ.mapHomologicalComplexExtendIso_inv_naturality,
    HomologicalComplex.homologyMap_comp_assoc,
    HomologicalComplex.extendHomologyIso_hom_naturality]

open HomologicalComplex in
variable {I J f} in
@[reassoc]
lemma Hom.isoRightDerivedObj_hom_naturality (n : ℕ) :
    (F.rightDerived n).map f ≫ (J.isoRightDerivedObj F n).hom =
    (I.isoRightDerivedObj F n).hom ≫
      homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) n := by
  dsimp [isoRightDerivedObj, Functor.rightDerived_map, -DerivedCategory.Plus.QCompιIso_hom_app]
  simp only [Functor.map_comp, Functor.map_inv, Category.assoc, homologyMapIso_inv]
  rw [← Functor.map_comp_assoc, ← Functor.map_comp,
    φ.isoPlusQ_hom_naturality, Functor.map_comp, Functor.map_comp_assoc]
  congr 1
  rw [← cancel_epi ((DerivedCategory.Plus.homologyFunctor D n).map
    (F.rightDerivedFunctorPlusUnit.app I.cochainComplexPlus)), IsIso.hom_inv_id_assoc,
    ← Functor.map_comp_assoc, ← dsimp% F.rightDerivedFunctorPlusUnit.naturality φ.homPlus,
    Functor.map_comp_assoc, IsIso.hom_inv_id_assoc, NatTrans.naturality_assoc]
  dsimp
  rw [← Functor.map_comp_assoc, dsimp% (DerivedCategory.Plus.QCompιIso D).hom.naturality,
    Functor.map_comp_assoc]
  simp [dsimp% (DerivedCategory.homologyFunctorFactors D n).hom.naturality_assoc,
    ← extendHomologyIso_hom_naturality, ← homologyMap_comp_assoc, ← homologyMap_comp_assoc,
    ← mapHomologicalComplexExtendIso_inv_naturality]

open HomologicalComplex in
variable {I J f} in
@[reassoc]
lemma Hom.isoRightDerivedObj_inv_naturality (n : ℕ) :
    homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) n ≫
      (J.isoRightDerivedObj F n).inv =
    (I.isoRightDerivedObj F n).inv ≫ (F.rightDerived n).map f := by
  simp [← cancel_epi (I.isoRightDerivedObj F n).hom,
    ← isoRightDerivedObj_hom_naturality_assoc]

open HomologicalComplex in
variable {I J f} in
@[reassoc]
theorem rightDerived_map_eq (n : ℕ) :
    (F.rightDerived n).map f =
      (I.isoRightDerivedObj F n).hom ≫
      homologyMap ((F.mapHomologicalComplex (.up ℕ)).map φ.hom) n ≫
      (J.isoRightDerivedObj F n).inv := by
  simp [← φ.isoRightDerivedObj_hom_naturality_assoc]

end InjectiveResolution

end CategoryTheory
