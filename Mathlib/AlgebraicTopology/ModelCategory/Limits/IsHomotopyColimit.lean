/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.DerivedFunctor
public import Mathlib.AlgebraicTopology.ModelCategory.FunctorCategory.QuillenAdjunction
public import Mathlib.AlgebraicTopology.ModelCategory.WeakEquivalenceIffIsIso
public import Mathlib.CategoryTheory.Localization.FunctorCategory

/-!
# Homotopy colimits

Let `C` be a category with weak equivalences and `J` be any category.
We introduce a typeclass `HasHomotopyColimitsOfShape J C` which allows
to consider homotopy colimits of shape `J` in `C`. The assumptions
are that `C` has colimits of shape `J` and that the colimit functor
`(J ⥤ C) ⥤ C` admits a left derived functor (with respect to
weak equivalences in `C` and weak equivalences in `J ⥤ C`).
Under this assumption, we introduce a property `IsHomotopyColimit`
of a cocone `c` for a functor `F : J ⥤ C` by saying that the
canonical morphism from the value on `F` of the left derived
functor of the colimit functor towards the point of `c` is an
isomorphism in the homotopy category of `C`.

These definitions only depend on the notion of weak equivalences in `C`.
If `C` is a model category, we show that `HasHomotopyColimitsOfShape J C`
holds if `C` has colimits of shape `J` and that the projective
model structure on `J ⥤ C` exists.

-/

public section

open CategoryTheory Limits

namespace HomotopicalAlgebra

variable {J C D E E' : Type*} [Category* J] [Category* C] [Category* D]
  [Category* E] [Category* E']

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

instance : (homotopyColimitFunctor L₁ L₂).IsLeftDerivedFunctor
    (homotopyColimitFunctorCounit L₁ L₂) ((weakEquivalences C).functorCategory J) := by
  simp only [← FunctorCategory.weakEquivalences_eq]
  infer_instance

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

variable {J' : Type*} [Category* J'] [HasHomotopyColimitsOfShape J' C]
  {G : J' ⥤ J} (L₁ : C ⥤ D) [L₁.IsHomotopyCategory]
  {L₂ : (J ⥤ C) ⥤ E} [L₂.IsHomotopyCategory] {L₂' : (J' ⥤ C) ⥤ E'} [L₂'.IsHomotopyCategory]
  {G' : E ⥤ E'}
  (iso : L₂ ⋙ G' ≅ (Functor.whiskeringLeft J' J C).obj G ⋙ L₂')

open Functor

noncomputable def whiskerCounit :
    L₂ ⋙ G' ⋙ homotopyColimitFunctor L₁ L₂' ⟶ colim ⋙ L₁ :=
  (associator _ _ _).inv ≫ whiskerRight iso.hom _ ≫ (associator _ _ _).hom ≫
    whiskerLeft _ (homotopyColimitFunctorCounit L₁ L₂') ≫
    (associator _ _ _).inv ≫ whiskerRight (colim.pre G) _

variable [G.IsEquivalence] [(weakEquivalences C).RespectsIso]

instance :
    (G' ⋙ homotopyColimitFunctor L₁ L₂').IsLeftDerivedFunctor
      (whiskerCounit L₁ iso) (weakEquivalences _) := by
  let Φ := LocalizerMorphism.whiskeringLeft (weakEquivalences C) G
  have : CatCommSq Φ.functor L₂ L₂' G' := ⟨iso.symm⟩
  have := Φ.isEquivalence L₂ L₂' G'
  simp only [FunctorCategory.weakEquivalences_eq,
    ← Φ.isLeftDerivedFunctor_iff_precomp
      L₂ L₂' _ iso.symm (whiskerCounit L₁ iso) (homotopyColimitFunctorCounit L₁ L₂')
      ((associator _ _ _).symm ≪≫ isoWhiskerRight (asIso (colim.pre G)) _)
      (Iso.refl _)]
  infer_instance

noncomputable def whiskerNatIso :
    G' ⋙ homotopyColimitFunctor L₁ L₂' ≅ homotopyColimitFunctor L₁ L₂ :=
  leftDerivedNatIso _ _ (whiskerCounit L₁ iso)
    (homotopyColimitFunctorCounit L₁ L₂) (weakEquivalences _) (Iso.refl _)

@[reassoc (attr := simp)]
lemma whiskerNatIso_hom_app_comp (F : J ⥤ C) :
    (whiskerNatIso L₁ iso).hom.app (L₂.obj F) ≫ (homotopyColimitFunctorCounit L₁ L₂).app F =
    (homotopyColimitFunctor L₁ L₂').map (iso.hom.app F) ≫
      (homotopyColimitFunctorCounit L₁ L₂').app (G ⋙ F) ≫ L₁.map (colimit.pre F G) := by
  simp [whiskerNatIso, whiskerCounit]

noncomputable def whiskerArrowIso {F : J ⥤ C} (c : Cocone F) :
    Arrow.mk ((homotopyColimitFunctorCounit L₁ L₂').app (G ⋙ F) ≫
      L₁.map (colimit.desc (G ⋙ F) (c.whisker G))) ≅
    Arrow.mk ((homotopyColimitFunctorCounit L₁ L₂).app F ≫ L₁.map (colimit.desc F c)) :=
  Arrow.isoMk ((homotopyColimitFunctor L₁ L₂').mapIso (iso.symm.app _) ≪≫
    (whiskerNatIso L₁ iso).app (L₂.obj F)) (Iso.refl _)
      (by simp [← Functor.map_comp])

end HasHomotopyColimitsOfShape

namespace HasHomotopyColimitsOfShape

open Functor Localization

variable {D' E' : Type*} [Category* D'] [Category* E']
  (L₁' : C ⥤ D') [L₁'.IsHomotopyCategory]
  (L₂' : (J ⥤ C) ⥤ E') [L₂'.IsHomotopyCategory]
  (e₁ : D ≌ D') (iso₁ : L₁ ⋙ e₁.functor ≅ L₁')
  (e₂ : E ≌ E') (iso₂ : L₂ ⋙ e₂.functor ≅ L₂')
  {F : J ⥤ C} (c : Cocone F)

/-- Auxiliary definition for `congrHomotopyColimitFunctor`. -/
noncomputable abbrev postcompNatTrans :
    L₂ ⋙ homotopyColimitFunctor L₁ L₂ ⋙ e₁.functor ⟶ (colim ⋙ L₁) ⋙ e₁.functor :=
  ((associator _ _ _).inv ≫
    whiskerRight (homotopyColimitFunctorCounit L₁ L₂) e₁.functor)

/-- Auxiliary definition for `congrHomotopyColimitFunctor`. -/
noncomputable abbrev precompNatTrans :
    L₂ ⋙ e₂.functor ⋙ homotopyColimitFunctor L₁' L₂' ⟶ colim ⋙ L₁' :=
    ((associator _ _ _).inv ≫ whiskerRight iso₂.hom _ ≫
      (homotopyColimitFunctorCounit L₁' L₂'))

/-- This is the isomorphism which shows that essentially, `homotopyColimitFunctor`
does not depend on the choice of the homotopy categories of `C` and `J ⥤ C`. -/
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

/-- The isomorphism of arrows which allows to prove that the definition of homotopy
colimit cocones is independent on the choices of the homotopy categories of `C` and `J ⥤ C`. -/
noncomputable def arrowIso' :
    Arrow.mk (e₁.functor.map ((homotopyColimitFunctorCounit L₁ L₂).app F ≫
        L₁.map (colimit.desc F c))) ≅
    Arrow.mk ((homotopyColimitFunctorCounit L₁' L₂').app F ≫ L₁'.map (colimit.desc F c)) :=
  Arrow.isoMk
    ((congrHomotopyColimitFunctor L₁ L₂ L₁' L₂' e₁ iso₁ e₂ iso₂).app (L₂.obj F) ≪≫
      (homotopyColimitFunctor L₁' L₂').mapIso (iso₂.app F))
    (iso₁.app c.pt) (by simp [dsimp% iso₁.hom.naturality (colimit.desc F c)])

@[inherit_doc arrowIso']
noncomputable def arrowIso :
    Arrow.mk (e₁.functor.map ((homotopyColimitFunctorCounit L₁ L₂).app F ≫
        L₁.map (colimit.desc F c))) ≅
    Arrow.mk ((homotopyColimitFunctorCounit L₁' L₂').app F ≫ L₁'.map (colimit.desc F c)) :=
  arrowIso' L₁ L₂ L₁' L₂' e₁ iso₁ _
    (compUniqFunctor L₂ L₂' (weakEquivalences (J ⥤ C))) c

end HasHomotopyColimitsOfShape

end

/-- A cocone `c` for a functor `F : J ⥤ C` is a homotopy colimit if
the morphism from the value of homotopy colimit functor on `F` towards
the point of `c` is an isomorphism in the homotopy category of `C`.
Use constructors `IsHomotopyColimit.mk` or `IsHomotopyColimit.mk'`. -/
structure IsHomotopyColimit {F : J ⥤ C} (c : Cocone F) : Prop where private mk'' ::
  private isIso' : IsIso ((homotopyColimitFunctorCounit (weakEquivalences C).Q
      (weakEquivalences (J ⥤ C)).Q).app F ≫ (weakEquivalences C).Q.map (colimit.desc F c)) := by
    infer_instance

variable {F F' : J ⥤ C} {c : Cocone F}

namespace IsHomotopyColimit

section

variable (L₁ : C ⥤ D) [L₁.IsHomotopyCategory] (L₂ : (J ⥤ C) ⥤ E) [L₂.IsHomotopyCategory]

open Localization MorphismProperty in
lemma iff :
    IsHomotopyColimit c ↔
      IsIso ((homotopyColimitFunctorCounit L₁ L₂).app F ≫ L₁.map (colimit.desc F c)) := by
  have := (isomorphisms _).arrow_mk_iso_iff
    (HasHomotopyColimitsOfShape.arrowIso (weakEquivalences C).Q (weakEquivalences _).Q L₁ L₂
    _ (compUniqFunctor (weakEquivalences C).Q L₁ (weakEquivalences C)) c)
  simp only [isomorphisms.iff] at this
  rw [← this, isIso_iff_of_reflects_iso]
  exact ⟨fun ⟨_⟩ ↦ inferInstance, fun _ ↦ ⟨inferInstance⟩⟩

lemma mk
    (_ : IsIso ((homotopyColimitFunctorCounit L₁ L₂).app F ≫ L₁.map (colimit.desc F c)) :=
      by infer_instance) :
    IsHomotopyColimit c := by
  rwa [iff L₁ L₂]

end

lemma iff' [HasHomotopyCategory C] [HasHomotopyCategory (J ⥤ C)] :
    IsHomotopyColimit c ↔
      IsIso ((homotopyColimitFunctorCounit' J C).app F ≫
        toHomotopyCategory.map (colimit.desc F c)) := by
  rw [iff toHomotopyCategory toHomotopyCategory]

lemma mk' [HasHomotopyCategory C] [HasHomotopyCategory (J ⥤ C)]
    (_ : IsIso ((homotopyColimitFunctorCounit' J C).app F ≫
        toHomotopyCategory.map (colimit.desc F c)) := by infer_instance) :
    IsHomotopyColimit c := by
  rwa [iff']

attribute [local instance] HasHomotopyCategory.standard in
lemma iff_of_weakEquivalence
    {c' : Cocone F} (f : c ⟶ c') (hf : WeakEquivalence f.hom := by infer_instance) :
    IsHomotopyColimit c ↔ IsHomotopyColimit c' := by
  simp only [IsHomotopyColimit.iff']
  refine (MorphismProperty.isomorphisms _).arrow_mk_iso_iff (Arrow.isoMk (Iso.refl _)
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
  simp only [IsHomotopyColimit.iff']
  refine (MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk ((homotopyColimitFunctor' J C).mapIso
      (asIso (toHomotopyCategory.map τ))) (asIso (toHomotopyCategory.map f)) ?_)
  simp only [Functor.mapIso_hom, asIso_hom, Arrow.mk_hom, ← Functor.map_comp, Category.assoc,
    dsimp% (homotopyColimitFunctorCounit' J C).naturality_assoc τ]
  congr 2
  cat_disch

@[simp]
lemma precompose_iff [(weakEquivalences C).ContainsIdentities]
    (τ : F' ⟶ F) (hτ : WeakEquivalence τ := by infer_instance) :
    IsHomotopyColimit ((Cocone.precompose τ).obj c) ↔ IsHomotopyColimit c :=
  iff_of_weakEquivalences τ (𝟙 _)

lemma precompose [(weakEquivalences C).ContainsIdentities]
    (hc : IsHomotopyColimit c) (τ : F' ⟶ F)
    (hτ : WeakEquivalence τ := by infer_instance) :
    IsHomotopyColimit ((Cocone.precompose τ).obj c) := by
  simpa

lemma of_precompose [(weakEquivalences C).ContainsIdentities]
    (τ : F' ⟶ F)
    (hc : IsHomotopyColimit ((Cocone.precompose τ).obj c))
    (hτ : WeakEquivalence τ := by infer_instance) :
    IsHomotopyColimit c := by
  simpa using hc

section

variable {J' : Type*} [Category* J'] [HasHomotopyColimitsOfShape J' C]

open Localization MorphismProperty Functor HasHomotopyColimitsOfShape in
attribute [local instance] HasHomotopyCategory.standard in
lemma whisker [(weakEquivalences C).RespectsIso]
    (hc : IsHomotopyColimit c) (G : J' ⥤ J) [G.IsEquivalence] :
    IsHomotopyColimit (c.whisker G) := by
  let L₁ : C ⥤ _ := toHomotopyCategory
  let L₂ := (whiskeringLeft _ _ C).obj G ⋙ toHomotopyCategory
  let iso : L₂ ⋙ 𝟭 _ ≅ (whiskeringLeft J' J C).obj G ⋙ toHomotopyCategory :=
    L₂.rightUnitor.symm
  exact iff'.2 (((isomorphisms _).arrow_mk_iso_iff (whiskerArrowIso L₁ iso c)).2
    ((iff L₁ L₂).1 hc))

end

attribute [local instance] HasHomotopyCategory.standard in
lemma weakEquivalence [(weakEquivalences C).IsIsoIff]
    {F : J ⥤ C} {c : Cocone F} (hc : IsHomotopyColimit c)
    {c' : Cocone F} (hc' : IsHomotopyColimit c') (f : c ⟶ c') :
    WeakEquivalence f.hom := by
  simp only [IsHomotopyColimit.iff'] at hc hc'
  have fac : colimit.desc F c ≫ f.hom = colimit.desc F c' := by cat_disch
  rw [← fac, Functor.map_comp] at hc'
  rwa [weakEquivalence_iff_isIso_map toHomotopyCategory,
    ← isIso_comp_left_iff ((homotopyColimitFunctorCounit' J C).app F ≫
      toHomotopyCategory.map (colimit.desc F c)), Category.assoc]

lemma weakEquivalence' [(weakEquivalences C).IsIsoIff]
    {F F' : J ⥤ C} {c : Cocone F} (hc : IsHomotopyColimit c)
    {c' : Cocone F'} (hc' : IsHomotopyColimit c')
    (τ : F ⟶ F') (f : c.pt ⟶ c'.pt)
    (comm : τ ≫ c'.ι = c.ι ≫ (Functor.const J).map f := by cat_disch)
    (hτ : WeakEquivalence τ := by infer_instance) :
    WeakEquivalence f :=
  weakEquivalence hc (hc'.precompose τ) { hom := f }

end IsHomotopyColimit

end

section ModelCategory

variable [ModelCategory C]

attribute [local instance] FunctorCategory.projectiveModelStructure.modelCategory in
instance [HasColimitsOfShape J C]
    [FunctorCategory.HasProjectiveModelStructure J C] :
    HasHomotopyColimitsOfShape J C where

namespace IsHomotopyColimit

attribute [local instance] FunctorCategory.projectiveModelStructure.modelCategory
  HasHomotopyCategory.standard in
lemma of_isColimit [HasColimitsOfShape J C] [FunctorCategory.HasProjectiveModelStructure J C]
    {F : J ⥤ C} [IsCofibrant F] {c : Cocone F} (hf : IsColimit c) :
    IsHomotopyColimit c :=
  .mk' (by have := (colimit.isIso_desc_iff c).2 ⟨hf⟩; infer_instance )

end IsHomotopyColimit

end ModelCategory

end HomotopicalAlgebra
