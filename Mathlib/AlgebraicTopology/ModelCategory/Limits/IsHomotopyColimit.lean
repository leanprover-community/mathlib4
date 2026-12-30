/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.DerivedFunctor
public import Mathlib.AlgebraicTopology.ModelCategory.FunctorCategory.QuillenAdjunction

/-!
# Homotopy colimits

-/

public section

open CategoryTheory MorphismProperty Limits

namespace HomotopicalAlgebra

variable {J C D E : Type*} [Category* J] [Category* C] [Category* D] [Category* E]

section

variable [CategoryWithWeakEquivalences C]

variable (J C) in
/-- If `C` is a category with weak equivalences and `J` is a category, this typeclass
assumes that colimits of shape `J` exist in `C` and that the colimit functor
`(J ⥤ C) ⥤ C` admits a left derived functor. This allows to define the homotopy colimit
functor `HomotopyCategory (J ⥤ C) ⥤ HomotopyCategory C`, see `homotopyColimitFunctor`
and `homotopyColimitFunctor'`. -/
class HasHomotopyColimitsOfShape where
  hasColimitsOfShape : HasColimitsOfShape J C := by infer_instance
  hasLeftDerivedFunctor :
      (colim ⋙ (weakEquivalences C).Q).HasLeftDerivedFunctor (weakEquivalences (J ⥤ C)) := by
    infer_instance

namespace HasHomotopyColimitsOfShape

attribute [instance] hasColimitsOfShape hasLeftDerivedFunctor

open Localization Functor in
lemma mk' [HasColimitsOfShape J C] (L : C ⥤ D) [L.IsHomotopyCategory]
    (_ : (colim ⋙ L).HasLeftDerivedFunctor (weakEquivalences (J ⥤ C)) := by infer_instance) :
    HasHomotopyColimitsOfShape J C where
  hasLeftDerivedFunctor := by
    rw [← Functor.hasLeftDerivedFunctor_iff_of_iso
      (associator _ _ _ ≪≫ isoWhiskerLeft _
        (compUniqFunctor L (weakEquivalences C).Q (weakEquivalences C)))]
    infer_instance

variable [HasHomotopyColimitsOfShape J C]

open Localization Functor in
instance (L : C ⥤ D) [L.IsHomotopyCategory] :
    (colim ⋙ L).HasLeftDerivedFunctor (weakEquivalences (J ⥤ C)) := by
  rw [← Functor.hasLeftDerivedFunctor_iff_of_iso
    (associator _ _ _ ≪≫ isoWhiskerLeft _
      (compUniqFunctor (weakEquivalences C).Q _ (weakEquivalences C)))]
  infer_instance

end HasHomotopyColimitsOfShape

variable [HasHomotopyColimitsOfShape J C]

section

variable (L₁ : C ⥤ D) [L₁.IsHomotopyCategory]
  (L₂ : (J ⥤ C) ⥤ E) [L₂.IsHomotopyCategory]

/-- If `C` is a category with weak equivalences, `J` is a category such that
`HasHomotopyColimitsOfShape J C` holds, and `L₁ : C ⥤ D` and `L₂ : (J ⥤ C) ⥤ E`
are localization functors with respect to weak equivalences, this is the
homotopy colimit functor `E ⥤ D`, as a left derived functor of `colim : (J ⥤ C) ⥤ C`. -/
noncomputable abbrev homotopyColimitFunctor : E ⥤ D :=
  (colim ⋙ L₁).totalLeftDerived L₂ (weakEquivalences _)

/-- The natural transformation which exhibits `homotopyColimitFunctor`
as a left derived functor of `colim : (J ⥤ C) ⥤ C`. -/
noncomputable abbrev homotopyColimitFunctorCounit :
    L₂ ⋙ homotopyColimitFunctor L₁ L₂ ⟶ colim ⋙ L₁ :=
  (colim ⋙ L₁).totalLeftDerivedCounit L₂ (weakEquivalences _)

section

variable (J C) [HasHomotopyCategory C] [HasHomotopyCategory (J ⥤ C)]

/-- If `C` is a category with weak equivalences, `J` is a category such that
`HasHomotopyColimitsOfShape J C` holds, this is the left derived functor
`HomotopyCategory (J ⥤ C) ⥤ HomotopyCategory C` of `colim : (J ⥤ C) ⥤ C`. -/
noncomputable abbrev homotopyColimitFunctor' : HomotopyCategory (J ⥤ C) ⥤ HomotopyCategory C :=
  homotopyColimitFunctor toHomotopyCategory toHomotopyCategory

/-- The natural transformation which exhibits `homotopyColimitFunctor'`
as a left derived functor of `colim : (J ⥤ C) ⥤ C`. -/
noncomputable abbrev homotopyColimitFunctorCounit' :
    toHomotopyCategory ⋙ homotopyColimitFunctor' J C ⟶ colim ⋙ toHomotopyCategory :=
  homotopyColimitFunctorCounit toHomotopyCategory toHomotopyCategory

end

namespace HasHomotopyColimitsOfShape

open Functor Localization

variable {D' E' : Type*} [Category* D'] [Category* E']
  (L₁' : C ⥤ D') [L₁'.IsHomotopyCategory]
  (L₂' : (J ⥤ C) ⥤ E') [L₂'.IsHomotopyCategory]
  (e₁ : D ≌ D') (iso₁ : L₁ ⋙ e₁.functor ≅ L₁')
  (e₂ : E ≌ E') (iso₂ : L₂ ⋙ e₂.functor ≅ L₂')
  {F : J ⥤ C} (c : Cocone F)

noncomputable abbrev postcompNatTrans :
    L₂ ⋙ homotopyColimitFunctor L₁ L₂ ⋙ e₁.functor ⟶ (colim ⋙ L₁) ⋙ e₁.functor :=
  ((associator _ _ _).inv ≫
    whiskerRight (homotopyColimitFunctorCounit L₁ L₂) e₁.functor)

noncomputable abbrev precompNatTrans :
    L₂ ⋙ e₂.functor ⋙ homotopyColimitFunctor L₁' L₂' ⟶ colim ⋙ L₁' :=
    ((associator _ _ _).inv ≫ whiskerRight iso₂.hom _ ≫
      (homotopyColimitFunctorCounit L₁' L₂'))

noncomputable def congrHomotopyColimitFunctor :
    homotopyColimitFunctor L₁ L₂ ⋙ e₁.functor ≅
      e₂.functor ⋙ homotopyColimitFunctor L₁' L₂' :=
  leftDerivedNatIso _ _ (postcompNatTrans L₁ L₂ e₁) (precompNatTrans L₂ L₁' L₂' e₂ iso₂)
    (weakEquivalences _) (associator _ _ _ ≪≫ isoWhiskerLeft _ iso₁)

variable (F) in
@[reassoc (attr := simp)]
lemma congrHomotopyColimitFunctor_hom_app_comp :
    (congrHomotopyColimitFunctor L₁ L₂ L₁' L₂' e₁ iso₁ e₂ iso₂).hom.app (L₂.obj F) ≫
    (homotopyColimitFunctor L₁' L₂').map (iso₂.hom.app F) ≫
    (homotopyColimitFunctorCounit L₁' L₂').app F =
    e₁.functor.map ((homotopyColimitFunctorCounit L₁ L₂).app F) ≫ iso₁.hom.app (colimit F) :=
  calc _ = (congrHomotopyColimitFunctor L₁ L₂ L₁' L₂' e₁ iso₁ e₂ iso₂).hom.app (L₂.obj F) ≫
    (precompNatTrans L₂ L₁' L₂' e₂ iso₂).app F := by simp
      _ = _ := by
        simp only [congrHomotopyColimitFunctor, leftDerivedNatIso_hom, leftDerivedNatTrans_app]
        simp

noncomputable def arrowIso' :
    Arrow.mk (e₁.functor.map ((homotopyColimitFunctorCounit L₁ L₂).app F ≫
        L₁.map (colimit.desc F c))) ≅
    Arrow.mk ((homotopyColimitFunctorCounit L₁' L₂').app F ≫ L₁'.map (colimit.desc F c)) :=
  Arrow.isoMk
    ((congrHomotopyColimitFunctor L₁ L₂ L₁' L₂' e₁ iso₁ e₂ iso₂).app (L₂.obj F) ≪≫
      (homotopyColimitFunctor L₁' L₂').mapIso (iso₂.app F))
    (iso₁.app c.pt) (by simp [dsimp% iso₁.hom.naturality (colimit.desc F c)])

noncomputable def arrowIso :
    Arrow.mk (e₁.functor.map ((homotopyColimitFunctorCounit L₁ L₂).app F ≫
        L₁.map (colimit.desc F c))) ≅
    Arrow.mk ((homotopyColimitFunctorCounit L₁' L₂').app F ≫ L₁'.map (colimit.desc F c)) :=
  arrowIso' L₁ L₂ L₁' L₂' e₁ iso₁ _
    (compUniqFunctor L₂ L₂' (weakEquivalences (J ⥤ C))) c

end HasHomotopyColimitsOfShape

end

structure IsHomotopyColimit {F : J ⥤ C} (c : Cocone F) : Prop where
  isIso' : IsIso ((homotopyColimitFunctorCounit (weakEquivalences C).Q
      (weakEquivalences (J ⥤ C)).Q).app F ≫ (weakEquivalences C).Q.map (colimit.desc F c)) := by
    infer_instance

variable {F F' : J ⥤ C} {c : Cocone F}

namespace IsHomotopyColimit

section

variable (L₁ : C ⥤ D) [L₁.IsHomotopyCategory] (L₂ : (J ⥤ C) ⥤ E) [L₂.IsHomotopyCategory]

open Localization in
lemma iff :
    IsHomotopyColimit c ↔
      IsIso ((homotopyColimitFunctorCounit L₁ L₂).app F ≫ L₁.map (colimit.desc F c)) := by
  have := (isomorphisms _).arrow_mk_iso_iff
    (HasHomotopyColimitsOfShape.arrowIso (weakEquivalences C).Q (weakEquivalences _).Q L₁ L₂
    _ (compUniqFunctor (weakEquivalences C).Q L₁ (weakEquivalences C)) c)
  simp only [isomorphisms.iff] at this
  rw [← this, isIso_iff_of_reflects_iso]
  exact ⟨fun ⟨_⟩ ↦ inferInstance, fun _ ↦ ⟨inferInstance⟩⟩

end

lemma iff_of_hasHomotopyCategory [HasHomotopyCategory C] [HasHomotopyCategory (J ⥤ C)] :
    IsHomotopyColimit c ↔
      IsIso ((homotopyColimitFunctorCounit' J C).app F ≫
        toHomotopyCategory.map (colimit.desc F c)) := by
  rw [iff toHomotopyCategory toHomotopyCategory]

attribute [local instance] HasHomotopyCategory.standard in
lemma iff_of_weakEquivalence
    {c' : Cocone F} (f : c ⟶ c') (hf : WeakEquivalence f.hom := by infer_instance) :
    IsHomotopyColimit c ↔ IsHomotopyColimit c' := by
  simp only [IsHomotopyColimit.iff_of_hasHomotopyCategory]
  refine (isomorphisms _).arrow_mk_iso_iff (Arrow.isoMk (Iso.refl _)
    (asIso (toHomotopyCategory.map f.hom)) ?_)
  dsimp
  simp only [Category.id_comp, Category.assoc, ← Functor.map_comp]
  congr 2
  cat_disch

lemma of_weakEquivalence
    (hc : IsHomotopyColimit c) {c' : Cocone F} (f : c ⟶ c') (hf : WeakEquivalence f.hom) :
    IsHomotopyColimit c' := by
  rwa [← iff_of_weakEquivalence f]

lemma of_weakEquivalence'
    (hc : IsHomotopyColimit c) {c' : Cocone F} (f : c' ⟶ c) (hf : WeakEquivalence f.hom) :
    IsHomotopyColimit c' := by
  rwa [iff_of_weakEquivalence f]

attribute [local instance] HasHomotopyCategory.standard in
lemma iff_of_weakEquivalences
    {c' : Cocone F'} (τ : F ⟶ F') (f : c.pt ⟶ c'.pt)
    (comm : τ ≫ c'.ι = c.ι ≫ (Functor.const J).map f := by cat_disch)
    (hτ : WeakEquivalence τ := by infer_instance)
    (hf : WeakEquivalence f := by infer_instance) :
    IsHomotopyColimit c ↔ IsHomotopyColimit c' := by
  simp only [IsHomotopyColimit.iff_of_hasHomotopyCategory]
  refine (isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk ((homotopyColimitFunctor' J C).mapIso
      (asIso (toHomotopyCategory.map τ))) (asIso (toHomotopyCategory.map f)) ?_)
  simp only [Functor.mapIso_hom, asIso_hom, Arrow.mk_hom, ← Functor.map_comp, Category.assoc,
    dsimp% (homotopyColimitFunctorCounit' J C).naturality_assoc τ]
  congr 2
  cat_disch

end IsHomotopyColimit

end

attribute [local instance] FunctorCategory.projectiveModelStructure.modelCategory in
instance [ModelCategory C] [HasColimitsOfShape J C]
    [FunctorCategory.HasProjectiveModelStructure J C] :
    HasHomotopyColimitsOfShape J C where

end HomotopicalAlgebra
