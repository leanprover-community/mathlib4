/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.Embedding.CochainComplex
public import Mathlib.CategoryTheory.ObjectProperty.Shift

import Mathlib.Algebra.Homology.HomotopyCategory.Shift

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Bounded below cochain complexes

In this file, we consider the full subcategory `CochainComplex.Plus C`
of `CochainComplex C ℤ` consisting of bounded below cochain complexes
in a category `C`.

This file should be kept in sync with `Mathlib/Algebra/Homology/CochainComplexMinus.lean`.
-/

@[expose] public section

open CategoryTheory Limits

namespace CochainComplex

variable (C : Type*) [Category* C]

/-- The property of cochain complexes that are bounded below. -/
protected def plus [HasZeroMorphisms C] : ObjectProperty (CochainComplex C ℤ) :=
  fun K ↦ ∃ (n : ℤ), K.IsStrictlyGE n

lemma plus_iff [HasZeroMorphisms C] (K : CochainComplex C ℤ) :
    CochainComplex.plus C K ↔ ∃ (n : ℤ), K.IsStrictlyGE n := Iff.rfl

instance [HasZeroMorphisms C] : (CochainComplex.plus C).IsClosedUnderIsomorphisms where
  of_iso := by
    rintro _ _ e ⟨n, _⟩
    exact ⟨n, isStrictlyGE_of_iso e n⟩

/-- The full subcategory of `CochainComplex C ℤ` consisting of bounded below complexes. -/
abbrev Plus [HasZeroMorphisms C] :=
  (CochainComplex.plus C).FullSubcategory

namespace Plus

section

variable [HasZeroMorphisms C]

/-- The inclusion of the full subcategory of bounded below cochain complexes. -/
abbrev ι : Plus C ⥤ CochainComplex C ℤ := ObjectProperty.ι _

/-- The inclusion of the full subcategory of bounded below cochain complexes
is fully faithful. -/
def fullyFaithfulι : (ι C).FullyFaithful :=
  ObjectProperty.fullyFaithfulι _

instance (J : Type*) [SmallCategory J] [FinCategory J] [HasLimitsOfShape J C] :
    (CochainComplex.plus C).IsClosedUnderLimitsOfShape J where
  limitsOfShape_le := by
    rintro K ⟨p⟩
    obtain ⟨n, hn⟩ : ∃ (n : ℤ), ∀ (j : J), (p.diag.obj j).IsStrictlyGE n := by
      choose n hn using p.prop_diag_obj
      exact ⟨Finset.min' (Finset.image n ⊤ ∪ {0}) ⟨0, by grind⟩, fun j ↦
        (p.diag.obj j).isStrictlyGE_of_ge _ _ (Finset.min'_le _ (n j) (by simp))⟩
    refine ⟨n, ?_⟩
    rw [isStrictlyGE_iff]
    intro i hi
    rw [IsZero.iff_id_eq_zero]
    exact (isLimitOfPreserves (HomologicalComplex.eval _ _ i) p.isLimit).hom_ext
      (fun j ↦ (isZero_of_isStrictlyGE (p.diag.obj j) n i).eq_of_tgt _ _)

instance (J : Type*) [SmallCategory J] [FinCategory J] [HasColimitsOfShape J C] :
    (CochainComplex.plus C).IsClosedUnderColimitsOfShape J where
  colimitsOfShape_le := by
    rintro K ⟨p⟩
    obtain ⟨n, hn⟩ : ∃ (n : ℤ), ∀ (j : J), (p.diag.obj j).IsStrictlyGE n := by
      choose n hn using p.prop_diag_obj
      exact ⟨Finset.min' (Finset.image n ⊤ ∪ {0}) ⟨0, by grind⟩, fun j ↦
        (p.diag.obj j).isStrictlyGE_of_ge _ _ (Finset.min'_le _ (n j) (by simp))⟩
    refine ⟨n, ?_⟩
    rw [isStrictlyGE_iff]
    intro i hi
    rw [IsZero.iff_id_eq_zero]
    exact (isColimitOfPreserves (HomologicalComplex.eval _ _ i) p.isColimit).hom_ext
      (fun j ↦ (isZero_of_isStrictlyGE (p.diag.obj j) n i).eq_of_src _ _)

instance [HasFiniteLimits C] : HasFiniteLimits (Plus C) where
  out J _ _ := by infer_instance

instance [HasFiniteColimits C] : HasFiniteColimits (Plus C) where
  out J _ _ := by infer_instance

variable {C} in
lemma mono_iff [HasLimitsOfShape WalkingCospan C] {X Y : Plus C} (f : X ⟶ Y) :
    Mono f ↔ Mono f.hom :=
  ⟨fun _ ↦ inferInstanceAs (Mono ((ι C).map f)),
    fun _ ↦ Functor.mono_of_mono_map (ι C) (by assumption)⟩

instance [HasLimitsOfShape WalkingCospan C] {X Y : Plus C} (f : X ⟶ Y) [Mono f] :
    Mono f.hom := by
  rwa [← mono_iff]

variable {C} in
lemma epi_iff [HasColimitsOfShape WalkingSpan C] {X Y : Plus C} (f : X ⟶ Y) :
    Epi f ↔ Epi f.hom :=
  ⟨fun _ ↦ inferInstanceAs (Epi ((ι C).map f)),
    fun _ ↦ Functor.epi_of_epi_map (ι C) (by assumption)⟩

instance [HasColimitsOfShape WalkingSpan C] {X Y : Plus C} (f : X ⟶ Y) [Epi f] :
    Epi f.hom := by
  rwa [← epi_iff]

/-- The class of quasi-isomorphisms in the category of bounded
below cochain complexes. -/
def quasiIso [CategoryWithHomology C] : MorphismProperty (Plus C) :=
  (HomologicalComplex.quasiIso C (ComplexShape.up ℤ)).inverseImage (ι C)

lemma quasiIso_iff [CategoryWithHomology C] {X Y : Plus C} (f : X ⟶ Y) :
    quasiIso C f ↔ QuasiIso f.hom := Iff.rfl

instance [CategoryWithHomology C] : (quasiIso C).HasTwoOutOfThreeProperty := by
  dsimp [quasiIso]
  infer_instance

instance [CategoryWithHomology C] : (quasiIso C).IsStableUnderRetracts := by
  dsimp [quasiIso]
  infer_instance

/-- The functor `C ⥤ CochainComplex.Plus C` which sends an object `X` to the
bounded below cochain complex consisting only of `X` in degree `n`. -/
@[implicit_reducible, simps! obj_obj map]
noncomputable def singleFunctor [HasZeroObject C] (n : ℤ) : C ⥤ CochainComplex.Plus C :=
  ObjectProperty.lift _ (HomologicalComplex.single C (.up ℤ) n) (fun _ ↦ ⟨n, inferInstance⟩)

end

instance [Preadditive C] : (CochainComplex.plus C).IsStableUnderShift ℤ where
  isStableUnderShiftBy n :=
    ⟨fun K ⟨k, hk⟩ ↦ ⟨k - n, K.isStrictlyGE_shift k n _ (by lia)⟩⟩

instance [Preadditive C] [CategoryWithHomology C] :
    (CochainComplex.Plus.quasiIso C).IsCompatibleWithShift ℤ where
  condition a := by
    ext K L f
    have := MorphismProperty.IsCompatibleWithShift.iff (HomologicalComplex.quasiIso _ _) f.hom a
    simp only [HomologicalComplex.mem_quasiIso_iff,
      MorphismProperty.inverseImage_iff, quasiIso_iff] at this ⊢
    rw [← this]
    exact quasiIso_iff_of_arrow_mk_iso _ _
      (((Functor.mapArrowFunctor _ _).mapIso ((Plus.ι C).commShiftIso a)).app (Arrow.mk f))

end Plus

end CochainComplex

namespace CategoryTheory

namespace Functor

variable {C D : Type*} [Category* C] [Category* D] (F : C ⥤ D)

section

variable [HasZeroMorphisms C] [HasZeroMorphisms D] [F.PreservesZeroMorphisms]

/-- The functor on categories of bounded below cochain complexes that
is induced by a functor (which preserves zero morphisms). -/
@[implicit_reducible, simps! obj_obj map_hom]
def mapCochainComplexPlus : CochainComplex.Plus C ⥤ CochainComplex.Plus D :=
  ObjectProperty.lift _ (CochainComplex.Plus.ι C ⋙ F.mapHomologicalComplex _) (fun K => by
    obtain ⟨i, hi⟩ := K.property
    refine ⟨i, ?_⟩
    dsimp [CochainComplex.Plus.ι]
    infer_instance)

/-- The isomorphism between `F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D`
and `CochainComplex.Plus.ι C ⋙ F.mapHomologicalComplex _` when `F : C ⥤ D`
is a functor which preserves zero morphisms -/
@[simps! hom_app inv_app]
def mapCochainComplexPlusCompι :
    F.mapCochainComplexPlus ⋙ CochainComplex.Plus.ι D ≅
      CochainComplex.Plus.ι C ⋙ F.mapHomologicalComplex _ := Iso.refl _

lemma mem_essImage_mapCochainComplexPlus_iff [F.Faithful] [F.Full] (K : CochainComplex.Plus D) :
    F.mapCochainComplexPlus.essImage K ↔ ∀ (n : ℤ), F.essImage (K.obj.X n) :=
  ⟨fun ⟨L, ⟨e⟩⟩ n ↦ ⟨_, ⟨(ObjectProperty.ι _ ⋙ HomologicalComplex.eval _ _ n).mapIso e⟩⟩,
    fun hK ↦ by
      choose X hX using hK
      let e (n : ℤ) := (hX n).some
      refine ⟨⟨{
        X := X
        d i j := F.preimage ((e i).hom ≫ K.obj.d i j ≫ (e j).inv)
        d_comp_d' _ _ _ _ _ := F.map_injective (by simp)
        shape _ _ h := F.map_injective (by simp [K.obj.shape _ _ h]) }, ?_⟩,
        ⟨ObjectProperty.isoMk _ (HomologicalComplex.Hom.isoOfComponents e (by simp))⟩⟩
      obtain ⟨n, hn⟩ := K.property
      refine ⟨n, (CochainComplex.isStrictlyGE_iff ..).2 (fun i hi ↦ ?_)⟩
      rw [IsZero.iff_id_eq_zero]
      exact F.map_injective ((IsZero.of_iso (K.obj.isZero_of_isStrictlyGE n i)
        (e i)).eq_of_src ..)⟩

section

variable [HasZeroObject C] [HasZeroObject D]

open HomologicalComplex in
/-- If `F : C ⥤ D` preserves zero morphisms, this is the natural isomorphism
between `CochainComplex.Plus.singleFunctor C n ⋙ F.mapCochainComplexPlus` and
`F ⋙ CochainComplex.Plus.singleFunctor D n`. -/
@[simps! hom_app_hom inv_app_hom]
noncomputable def singleMapCochainComplexPlus (n : ℤ) :
    CochainComplex.Plus.singleFunctor C n ⋙ F.mapCochainComplexPlus ≅
      F ⋙ CochainComplex.Plus.singleFunctor D n :=
  NatIso.ofComponents (fun X ↦ ObjectProperty.isoMk _
    ((singleMapHomologicalComplex F _ _).app X)) (fun f ↦ by
      ext : 1
      apply (singleMapHomologicalComplex F (.up ℤ) n).hom.naturality)

end

end

section

variable [Preadditive C] [Preadditive D] [F.Additive]

noncomputable instance : F.mapCochainComplexPlus.CommShift ℤ :=
  ObjectProperty.commShiftLift ..

instance : NatTrans.CommShift F.mapCochainComplexPlusCompι.hom ℤ :=
  ObjectProperty.commShift_liftCompιIso_hom ..

open HomologicalComplex in
lemma homotopyEquivalences_mapCochainComplexPlus_map {K L : CochainComplex.Plus C} (f : K ⟶ L)
    (hf : homotopyEquivalences C (.up ℤ) f.hom) :
    homotopyEquivalences D (.up ℤ) (F.mapCochainComplexPlus.map f).hom :=
  F.homotopyEquivalences_mapHomologicalComplex_map _ hf

end

end Functor

namespace NatTrans

variable {C D : Type*} [Category* C] [Category* D] [Preadditive C] [Preadditive D]
    {F₁ F₂ F₃ : C ⥤ D} [F₁.Additive] [F₂.Additive] [F₃.Additive]

/-- The natural transformation `F₁.mapCochainComplexPlus ⟶ F₂.mapCochainComplexPlus`
induced by a natural transformation `F₁ ⟶ F₂`. -/
@[simps! app_hom]
def mapCochainComplexPlus (τ : F₁ ⟶ F₂) :
    F₁.mapCochainComplexPlus ⟶ F₂.mapCochainComplexPlus where
  app K := ObjectProperty.homMk ((NatTrans.mapHomologicalComplex τ _).app _)

@[reassoc]
lemma mapCochainComplexPlus_app_singleFunctor_obj
    [HasZeroObject C] [HasZeroObject D] (τ : F₁ ⟶ F₂) (X : C) (n : ℤ) :
    τ.mapCochainComplexPlus.app ((CochainComplex.Plus.singleFunctor C n).obj X) =
      (F₁.singleMapCochainComplexPlus n).hom.app X ≫
        (CochainComplex.Plus.singleFunctor D n).map (τ.app X) ≫
        (F₂.singleMapCochainComplexPlus n).inv.app X := by
  ext : 1
  apply HomologicalComplex.natTransMapHomologicalComplex_app_single_obj

@[simp]
lemma mapCochainComplexPlus_add (τ τ' : F₁ ⟶ F₂) :
    (τ + τ').mapCochainComplexPlus = τ.mapCochainComplexPlus + τ'.mapCochainComplexPlus := rfl

variable (F₁) in
@[simp]
lemma mapCochainComplexPlus_id :
    NatTrans.mapCochainComplexPlus (𝟙 F₁) = 𝟙 _ := by cat_disch

@[reassoc]
lemma mapCochainComplexPlus_comp (τ : F₁ ⟶ F₂) (τ' : F₂ ⟶ F₃) :
    (τ ≫ τ').mapCochainComplexPlus =
      τ.mapCochainComplexPlus ≫ τ'.mapCochainComplexPlus := by cat_disch

instance (τ : F₁ ⟶ F₂) : τ.mapCochainComplexPlus.CommShift ℤ :=
  NatTrans.CommShift.of_comp_faithful (ObjectProperty.ι _) (by
    have :
        Functor.whiskerRight τ.mapCochainComplexPlus (CochainComplex.Plus.ι D) =
          F₁.mapCochainComplexPlusCompι.hom ≫ Functor.whiskerLeft _ (τ.mapHomologicalComplex _) ≫
            F₂.mapCochainComplexPlusCompι.inv := by cat_disch
    rw [this]
    infer_instance)

end NatTrans

end CategoryTheory
