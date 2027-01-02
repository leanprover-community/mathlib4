/-
Copyright (c) 2024 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.CategoryTheory.MorphismProperty.Comma
public import Mathlib.CategoryTheory.MorphismProperty.Limits

/-!
# Adjunction of pushforward and pullback in `P.Over Q X`

Under suitable assumptions on `P`, `Q` and `f`,
a morphism `f : X ⟶ Y` defines two functors:

* `Over.map`: post-composition with `f`
* `Over.pullback`: base-change along `f`

such that `Over.map` is the left adjoint to `Over.pullback`.
-/

@[expose] public section

namespace CategoryTheory.MorphismProperty

open Limits

variable {T : Type*} [Category* T] (P Q : MorphismProperty T) [Q.IsMultiplicative]
variable {X Y Z : T}

section Over

section Map

variable {P} [P.IsStableUnderComposition]

/-- If `P` is stable under composition and `f : X ⟶ Y` satisfies `P`,
this is the functor `P.Over Q X ⥤ P.Over Q Y` given by composing with `f`. -/
@[simps! obj_left obj_hom map_left, implicit_reducible]
def Over.map {f : X ⟶ Y} (hPf : P f) : P.Over Q X ⥤ P.Over Q Y :=
  Comma.mapRight _ (Discrete.natTrans fun _ ↦ f) <| fun X ↦ P.comp_mem _ _ X.prop hPf

lemma Over.map_comp {f : X ⟶ Y} (hf : P f) {g : Y ⟶ Z} (hg : P g) :
    map Q (P.comp_mem f g hf hg) = map Q hf ⋙ map Q hg := by
  fapply Functor.ext
  · simp [map, Comma.mapRight, CategoryTheory.Comma.mapRight, Comma.lift]
  · intro U V k
    ext
    simp

/-- Promote an equality to an isomorphism of `Over.map` functors. -/
@[simps!]
def Over.mapCongr [Q.RespectsIso] {X Y : T} {f g : X ⟶ Y} (hfg : f = g) (hf : P f) :
    Over.map Q hf ≅ Over.map (f := g) Q (by cat_disch) :=
  NatIso.ofComponents (fun Y ↦ Over.isoMk (Iso.refl _))

set_option linter.overlappingInstances false in
/-- `Over.map` preserves identities. -/
@[simps!]
def Over.mapId [P.IsMultiplicative] [Q.RespectsIso] (X : T) (f : X ⟶ X := 𝟙 X)
    (hf : f = 𝟙 X := by cat_disch) :
    Over.map (f := f) (P := P) Q (by subst hf; exact P.id_mem X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun Y ↦ Over.isoMk (Iso.refl _))

/-- `Over.map` commutes with composition. -/
@[simps! hom_app_left inv_app_left]
def Over.mapComp {f : X ⟶ Y} (hf : P f) {g : Y ⟶ Z} (hg : P g) [Q.RespectsIso]
    (fg : X ⟶ Z := f ≫ g) (hfg : fg = f ≫ g := by cat_disch) :
    map (f := fg) Q (by subst hfg; exact P.comp_mem f g hf hg) ≅ map Q hf ⋙ map Q hg :=
  NatIso.ofComponents (fun X ↦ Over.isoMk (Iso.refl _))

variable {Q} in
/-- An isomorphism `X ≅ Y` induces an equivalence between `P.Over Q X` and `P.Over Q Y`. -/
@[simps! functor_obj_left functor_obj_hom functor_map_left inverse_obj_left inverse_obj_hom
  inverse_map_left unitIso_hom_app_left unitIso_inv_app_left counitIso_hom_app_left
  counitIso_inv_app_left]
def Over.mapIso [P.RespectsIso] [Q.RespectsIso] (e : X ≅ Y) : P.Over Q X ≌ P.Over Q Y :=
  Comma.mapRightIso _ (Discrete.natIso fun _ ↦ e)

end Map

section Pullback

instance (f : X ⟶ Y) [P.HasPullbacksAlong f] (A : P.Over Q Y) : HasPullback A.hom f :=
  HasPullbacksAlong.hasPullback A.hom A.prop

instance {X Y Z} (f : X ⟶ Y) (g : Y ⟶ Z)
    [P.HasPullbacksAlong f] [P.HasPullbacksAlong g] [P.IsStableUnderBaseChangeAlong g]
    (A : P.Over Q Z) : HasPullback (pullback.snd A.hom g) f :=
  HasPullbacksAlong.hasPullback (pullback.snd A.hom g)
  (IsStableUnderBaseChangeAlong.of_isPullback (IsPullback.of_hasPullback A.hom g) A.prop)

/-- If `P` and `Q` are stable under base change and pullbacks along `f` exist for morphisms in `P`,
this is the functor `P.Over Q Y ⥤ P.Over Q X` given by base change along `f`. -/
@[simps! obj_left obj_hom map_left, implicit_reducible]
noncomputable def Over.pullback (f : X ⟶ Y) [P.HasPullbacksAlong f]
    [P.IsStableUnderBaseChangeAlong f] [Q.IsStableUnderBaseChange] :
    P.Over Q Y ⥤ P.Over Q X where
  obj A := Over.mk Q (Limits.pullback.snd A.hom f)
    (pullback_snd A.hom f A.prop)
  map {A B} g := Over.homMk (pullback.lift (pullback.fst A.hom f ≫ g.left)
    (pullback.snd A.hom f) (by simp [pullback.condition])) (by simp)
    (pullbackLift_fst_snd _ _ g.prop_hom_left)

variable {P} {Q}

/-- `Over.pullback` commutes with composition. -/
@[simps! hom_app_left inv_app_left]
noncomputable def Over.pullbackComp (f : X ⟶ Y) (g : Y ⟶ Z)
    [P.IsStableUnderBaseChangeAlong f] [P.IsStableUnderBaseChangeAlong g]
    [P.HasPullbacksAlong f] [P.HasPullbacksAlong g] [Q.RespectsIso] [Q.IsStableUnderBaseChange]
    (fg : X ⟶ Z := f ≫ g) (hfg : fg = f ≫ g := by cat_disch) :
    haveI : P.HasPullbacksAlong fg := by subst hfg; infer_instance
    haveI : P.IsStableUnderBaseChangeAlong fg := by subst hfg; infer_instance
    Over.pullback P Q fg ≅ Over.pullback P Q g ⋙ Over.pullback P Q f :=
  haveI : P.HasPullbacksAlong fg := by subst hfg; infer_instance
  NatIso.ofComponents fun X ↦
    haveI : HasPullback X.hom fg := HasPullbacksAlong.hasPullback _ X.prop
    Over.isoMk (pullback.congrHom rfl hfg ≪≫ (pullbackLeftPullbackSndIso X.hom g f).symm) (by simp)

lemma Over.pullbackComp_left_fst_fst (f : X ⟶ Y) (g : Y ⟶ Z) [P.IsStableUnderBaseChangeAlong f]
    [P.IsStableUnderBaseChangeAlong g] [P.HasPullbacksAlong f] [P.HasPullbacksAlong g]
    [Q.IsStableUnderBaseChange] (A : P.Over Q Z) :
    ((Over.pullbackComp f g).hom.app A).left ≫ pullback.fst (pullback.snd A.hom g) f ≫
    pullback.fst A.hom g = pullback.fst A.hom (f ≫ g) := by
  simp

/-- If `f = g`, then base change along `f` is naturally isomorphic to base change along `g`. -/
noncomputable def Over.pullbackCongr {f : X ⟶ Y} [P.HasPullbacksAlong f]
    [P.IsStableUnderBaseChangeAlong f] [Q.IsStableUnderBaseChange] {g : X ⟶ Y} (h : f = g) :
    haveI : P.HasPullbacksAlong g := by subst h; infer_instance
    haveI : P.IsStableUnderBaseChangeAlong g := by subst h; infer_instance
    Over.pullback P Q f ≅ Over.pullback P Q g :=
  haveI : P.HasPullbacksAlong g := by subst h; infer_instance
  NatIso.ofComponents fun X ↦
    haveI : HasPullback X.hom g := HasPullbacksAlong.hasPullback _ X.prop
    Over.isoMk (pullback.congrHom rfl h)

@[reassoc (attr := simp)]
lemma Over.pullbackCongr_hom_app_left_fst {f : X ⟶ Y} [P.HasPullbacksAlong f] {g : X ⟶ Y}
    [P.IsStableUnderBaseChangeAlong f] [Q.IsStableUnderBaseChange] (h : f = g) (A : P.Over Q Y) :
    haveI : P.HasPullbacksAlong g := by subst h; infer_instance
    ((Over.pullbackCongr h).hom.app A).left ≫ pullback.fst A.hom g = pullback.fst A.hom f := by
  subst h
  simp [pullbackCongr]

/-- The natural map between pullback functors induced by `pullback.map`. -/
@[simps]
noncomputable def Over.pullbackMapHomPullback [P.IsStableUnderComposition]
    {X Y Z : T} (f : X ⟶ Y) (hPf : P f) (hQf : Q f) (g : Y ⟶ Z)
    [P.IsStableUnderBaseChangeAlong f] [P.IsStableUnderBaseChangeAlong g]
    [Q.IsStableUnderBaseChange] [HasPullbacks T]
    (fg : X ⟶ Z := f ≫ g) (hfg : f ≫ g = fg := by cat_disch) :
    haveI : P.IsStableUnderBaseChangeAlong fg := by subst hfg; infer_instance
    Over.pullback P Q fg ⋙ Over.map (f := f) _ hPf ⟶
      Over.pullback P Q g where
  app A :=
    Over.homMk (pullback.map _ _ _ _ (𝟙 A.left) f (𝟙 Z) (by simp) (by cat_disch))
    (by simp) (Q.pullbackMap (Q.id_mem _) hQf (by simp) (by cat_disch))

/-- Base change along the identity is naturally isomorphic to the identity functor. -/
@[simps! hom_app_left inv_app_left]
noncomputable def Over.pullbackId [P.HasPullbacksAlong (𝟙 X)]
    [P.IsStableUnderBaseChangeAlong (𝟙 X)] [Q.IsStableUnderBaseChange] :
    Over.pullback P Q (𝟙 X) ≅ 𝟭 (P.Over Q X) :=
  NatIso.ofComponents
    fun A ↦ Over.isoMk (asIso (pullback.fst A.hom (𝟙 X))) (by simp [pullback.condition])

/-- Base change along an isomorphism is an equivalence of categories. -/
@[simps! functor inverse]
noncomputable def Over.pullbackEquivalence [P.IsStableUnderBaseChange] [P.HasPullbacks]
    [Q.IsStableUnderBaseChange] (e : X ≅ Y) : P.Over Q Y ≌ P.Over Q X :=
  .mk (Over.pullback P Q e.hom) (Over.pullback P Q e.inv)
    (Over.pullbackId.symm ≪≫ Over.pullbackComp e.inv e.hom (𝟙 Y) (by simp))
    ((Over.pullbackComp e.hom e.inv (𝟙 X) (by simp)).symm ≪≫ Over.pullbackId)

instance [P.IsStableUnderBaseChange] [P.HasPullbacks] [Q.IsStableUnderBaseChange] (f : X ⟶ Y)
    [IsIso f] : (Over.pullback P Q f).IsEquivalence :=
  (Over.pullbackEquivalence (asIso f)).isEquivalence_functor

/-- `MorphismProperty.Over.pullback` commutes with `MorphismProperty.Over.forget`. -/
@[simps!]
noncomputable
def Over.pullbackCompForgetIso {X Y : T} (f : X ⟶ Y) [HasPullbacksAlong f]
    [P.IsStableUnderBaseChangeAlong f] [Q.IsStableUnderBaseChange] :
    Over.pullback P Q f ⋙ Over.forget _ _ _ ≅
      Over.forget _ _ _ ⋙ CategoryTheory.Over.pullback f :=
  Iso.refl _

end Pullback

section Adjunction

variable [P.IsStableUnderComposition] [Q.IsStableUnderBaseChange]

/-- `P.Over.map` is left adjoint to `P.Over.pullback` if pullbacks of morphisms satisfying `P`
exist along `f` and are also in `P`, and `f` is in both `P` and `Q`. -/
@[simps! unit_app counit_app]
noncomputable def Over.mapPullbackAdj (f : X ⟶ Y) [P.HasPullbacksAlong f]
    [P.IsStableUnderBaseChangeAlong f] [Q.HasOfPostcompProperty Q] (hPf : P f) (hQf : Q f) :
    Over.map Q hPf ⊣ Over.pullback P Q f where
  unit.app A := Over.homMk (pullback.lift (𝟙 _) A.hom (by simp)) (by simp) <| by
    apply Q.of_postcomp (W' := Q)
    · exact Q.pullback_fst _ _ hQf
    · simpa using Q.of_isIso _
  unit.naturality A B g := by ext; apply pullback.hom_ext <;> simp
  counit.app A := Over.homMk (pullback.fst _ _) pullback.condition (Q.pullback_fst _ _ hQf)

instance (f : X ⟶ Y) [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f] (hPf : P f) :
    (MorphismProperty.Over.map ⊤ hPf).IsLeftAdjoint :=
  (Over.mapPullbackAdj P ⊤ f hPf trivial).isLeftAdjoint

lemma isRightAdjoint_pullback (f : X ⟶ Y) [P.HasPullbacksAlong f] [P.IsStableUnderBaseChangeAlong f]
    (hPf : P f) :
    (MorphismProperty.Over.pullback P ⊤ f).IsRightAdjoint :=
  (Over.mapPullbackAdj P ⊤ f hPf trivial).isRightAdjoint

end Adjunction

end Over

section Under

section Map

variable {P} [P.IsStableUnderComposition]

/-- If `P` is stable under composition and `f : X ⟶ Y` satisfies `P`,
this is the functor `P.Under Q Y ⥤ P.Under Q X` given by composing with `f`. -/
@[simps! obj_right obj_hom map_right, implicit_reducible]
def Under.map {f : X ⟶ Y} (hPf : P f) : P.Under Q Y ⥤ P.Under Q X :=
  Comma.mapLeft _ (Discrete.natTrans fun _ ↦ f) <| fun X ↦ P.comp_mem _ _ hPf X.prop

lemma Under.map_comp {f : X ⟶ Y} (hf : P f) {g : Y ⟶ Z} (hg : P g) :
    map Q (P.comp_mem f g hf hg) = map Q hg ⋙ map Q hf := by
  fapply Functor.ext
  · simp [map, Comma.mapLeft, CategoryTheory.Comma.mapLeft, Comma.lift]
  · intro U V k
    ext
    simp

/-- Promote an equality to an isomorphism of `Under.map` functors. -/
@[simps!]
def Under.mapCongr [Q.RespectsIso] {X Y : T} {f g : X ⟶ Y} (hfg : f = g) (hf : P f) :
    Under.map Q hf ≅ Under.map (f := g) Q (by cat_disch) :=
  NatIso.ofComponents (fun Y ↦ Under.isoMk (Iso.refl _))

set_option linter.overlappingInstances false in
/-- `Under.map` preserves identities. -/
@[simps!]
def Under.mapId [P.IsMultiplicative] [Q.RespectsIso] (X : T) (f : X ⟶ X := 𝟙 X)
    (hf : f = 𝟙 X := by cat_disch) :
    Under.map (f := f) (P := P) Q (by subst hf; exact P.id_mem X) ≅ 𝟭 _ :=
  NatIso.ofComponents (fun Y ↦ Under.isoMk (Iso.refl _))

/-- `Under.map` commutes with composition. -/
def Under.mapComp {f : X ⟶ Y} (hf : P f) {g : Y ⟶ Z} (hg : P g) [Q.RespectsIso]
    (fg : X ⟶ Z := f ≫ g) (hfg : fg = f ≫ g := by cat_disch) :
    map (f := fg) Q (by subst hfg; exact P.comp_mem f g hf hg) ≅ map Q hg ⋙ map Q hf :=
  NatIso.ofComponents (fun X ↦ Under.isoMk (Iso.refl _))

variable {Q} in
/-- An isomorphism `X ≅ Y` induces an equivalence between `P.Under Q Y` and `P.Under Q X`. -/
@[simps! functor_obj_right functor_obj_hom functor_map_right inverse_obj_right inverse_obj_hom
  inverse_map_right unitIso_hom_app_right unitIso_inv_app_right counitIso_hom_app_right
  counitIso_inv_app_right]
def Under.mapIso [P.RespectsIso] [Q.RespectsIso] (e : X ≅ Y) : P.Under Q Y ≌ P.Under Q X :=
  Comma.mapLeftIso _ (Discrete.natIso fun _ ↦ e.symm)

end Map

section Pushout

instance (f : X ⟶ Y) [P.HasPushoutsAlong f] (A : P.Under Q X) : HasPushout A.hom f :=
  HasPushoutsAlong.hasPushout A.hom A.prop

instance {X Y Z} (f : Y ⟶ X) (g : Z ⟶ Y)
    [P.HasPushoutsAlong f] [P.HasPushoutsAlong g] [P.IsStableUnderCobaseChangeAlong g]
    (A : P.Under Q Z) : HasPushout (pushout.inr A.hom g) f :=
  HasPushoutsAlong.hasPushout (pushout.inr A.hom g)
  (IsStableUnderCobaseChangeAlong.of_isPushout (IsPushout.of_hasPushout A.hom g).flip A.prop)

/-- If `P` and `Q` are stable under cobase change and pushouts along `f` exist for morphisms in `P`,
this is the functor `P.Under Q X ⥤ P.Under Q Y` given by cobase change along `f`. -/
@[simps! obj_right obj_hom map_right, implicit_reducible]
noncomputable def Under.pushout (f : X ⟶ Y) [P.HasPushoutsAlong f]
    [P.IsStableUnderCobaseChangeAlong f] [Q.IsStableUnderCobaseChange] :
    P.Under Q X ⥤ P.Under Q Y where
  obj A := Under.mk Q (Limits.pushout.inr A.hom f)
    (pushout_inr A.hom f A.prop)
  map {A B} g := Under.homMk (pushout.desc (g.right ≫ pushout.inl _ _)
    (pushout.inr _ _) (by simp [pushout.condition])) (by simp)
    (pushoutDesc_inl_inr _ (by simp) g.prop_hom_right)
  map_comp _ _ := by ext; apply pushout.hom_ext <;> simp

variable {P} {Q}

/-- `Under.pushout` commutes with composition. -/
@[simps! hom_app_right inv_app_right]
noncomputable def Under.pushoutComp (f : X ⟶ Y) (g : Y ⟶ Z)
    [P.IsStableUnderCobaseChangeAlong f] [P.IsStableUnderCobaseChangeAlong g]
    [P.HasPushoutsAlong f] [P.HasPushoutsAlong g] [Q.RespectsIso] [Q.IsStableUnderCobaseChange]
    (fg : X ⟶ Z := f ≫ g) (hfg : fg = f ≫ g := by cat_disch) :
    haveI : P.HasPushoutsAlong fg := by subst hfg; infer_instance
    haveI : P.IsStableUnderCobaseChangeAlong fg := by subst hfg; infer_instance
    Under.pushout P Q fg ≅ Under.pushout P Q f ⋙ Under.pushout P Q g :=
  haveI : P.HasPushoutsAlong fg := by subst hfg; infer_instance
  NatIso.ofComponents fun X ↦
    haveI : HasPushout X.hom fg := HasPushoutsAlong.hasPushout _ X.prop
    Under.isoMk (pushout.congrHom rfl hfg ≪≫ (pushoutLeftPushoutInrIso X.hom f g).symm) (by simp)

/-- If `f = g`, then cobase change along `f` is naturally isomorphic to cobase change along `g`. -/
noncomputable def Under.pushoutCongr {f : X ⟶ Y} [P.HasPushoutsAlong f]
    [P.IsStableUnderCobaseChangeAlong f] [Q.IsStableUnderCobaseChange] {g : X ⟶ Y} (h : f = g) :
    haveI : P.HasPushoutsAlong g := by subst h; infer_instance
    haveI : P.IsStableUnderCobaseChangeAlong g := by subst h; infer_instance
    Under.pushout P Q f ≅ Under.pushout P Q g :=
  haveI : P.HasPushoutsAlong g := by subst h; infer_instance
  NatIso.ofComponents fun X ↦
    haveI : HasPushout X.hom g := HasPushoutsAlong.hasPushout _ X.prop
    Under.isoMk (pushout.congrHom rfl h)

@[reassoc (attr := simp)]
lemma Under.pushoutCongr_hom_app_left_fst {f : X ⟶ Y} [P.HasPushoutsAlong f] {g : X ⟶ Y}
    [P.IsStableUnderCobaseChangeAlong f] [Q.IsStableUnderCobaseChange] (h : f = g)
    (A : P.Under Q X) :
    haveI : P.HasPushoutsAlong g := by subst h; infer_instance
    pushout.inl _ _ ≫ ((Under.pushoutCongr h).hom.app A).right = pushout.inl _ _ := by
  subst h
  simp [pushoutCongr]

/-- Cobase change along the identity is naturally isomorphic to the identity functor. -/
@[simps! hom_app_right inv_app_right]
noncomputable def Under.pushoutId [P.HasPushoutsAlong (𝟙 X)]
    [P.IsStableUnderCobaseChangeAlong (𝟙 X)] [Q.IsStableUnderCobaseChange] :
    Under.pushout P Q (𝟙 X) ≅ 𝟭 (P.Under Q X) :=
  NatIso.ofComponents
    fun A ↦
      have : IsIso (𝟙 X : (Functor.fromPUnit X).obj A.left ⟶ X) := inferInstanceAs (IsIso (𝟙 X))
      Under.isoMk (asIso (pushout.inl A.hom (𝟙 X))).symm (by simp)

/-- Cobase change along an isomorphism is an equivalence of categories. -/
@[simps! functor inverse]
noncomputable def Under.pushoutEquivalence [P.IsStableUnderCobaseChange] [P.HasPushouts]
    [Q.IsStableUnderCobaseChange] (e : X ≅ Y) : P.Under Q X ≌ P.Under Q Y :=
  .mk (Under.pushout P Q e.hom) (Under.pushout P Q e.inv)
    (Under.pushoutId.symm ≪≫ Under.pushoutComp e.hom e.inv (𝟙 X) (by simp))
    ((Under.pushoutComp e.inv e.hom (𝟙 Y) (by simp)).symm ≪≫ Under.pushoutId)

instance [P.IsStableUnderCobaseChange] [P.HasPushouts] [Q.IsStableUnderCobaseChange] (f : X ⟶ Y)
    [IsIso f] : (Under.pushout P Q f).IsEquivalence :=
  (Under.pushoutEquivalence (asIso f)).isEquivalence_functor

/-- `MorphismProperty.Under.pushout` commutes with `MorphismProperty.Under.forget`. -/
@[simps!]
noncomputable
def Under.pushoutCompForgetIso {X Y : T} (f : X ⟶ Y) [HasPushoutsAlong f]
    [P.IsStableUnderCobaseChangeAlong f] [Q.IsStableUnderCobaseChange] :
    Under.pushout P Q f ⋙ Under.forget _ _ _ ≅
      Under.forget _ _ _ ⋙ CategoryTheory.Under.pushout f :=
  Iso.refl _

end Pushout

section Adjunction

variable [P.IsStableUnderComposition] [Q.IsStableUnderCobaseChange]

attribute [local instance] hasPushout_symmetry in
/-- `P.Under.pushout` is left adjoint to `P.Under.map` if pushouts of morphisms satisfying `P`
exist along `f` and are also in `P`, and `f` is in both `P` and `Q`. -/
@[simps! unit_app counit_app]
noncomputable def Under.mapPushoutAdj (f : X ⟶ Y) [P.HasPushoutsAlong f]
    [P.IsStableUnderCobaseChangeAlong f] [Q.HasOfPrecompProperty Q] (hPf : P f) (hQf : Q f) :
    Under.pushout P Q f ⊣ Under.map Q hPf where
  unit.app A := Under.homMk (pushout.inl _ _) pushout.condition (Q.pushout_inl _ _ hQf)
  counit.app A := Under.homMk (pushout.desc (𝟙 _) A.hom (by simp)) (by simp) <| by
    apply Q.of_precomp (W' := Q)
    · exact Q.pushout_inl _ _ hQf
    · simpa using Q.of_isIso _
  counit.naturality A B g := by ext; apply pushout.hom_ext <;> simp

instance (f : X ⟶ Y) [P.HasPushoutsAlong f] [P.IsStableUnderCobaseChangeAlong f] (hPf : P f) :
    (MorphismProperty.Under.map ⊤ hPf).IsRightAdjoint :=
  (Under.mapPushoutAdj P ⊤ f hPf trivial).isRightAdjoint

lemma isLeftAdjoint_pushout (f : X ⟶ Y) [P.HasPushoutsAlong f] [P.IsStableUnderCobaseChangeAlong f]
    (hPf : P f) :
    (MorphismProperty.Under.pushout P ⊤ f).IsLeftAdjoint :=
  (Under.mapPushoutAdj P ⊤ f hPf trivial).isLeftAdjoint

end Adjunction

end Under

end CategoryTheory.MorphismProperty
