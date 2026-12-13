/-
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Category.ModuleCat.Presheaf.Pushforward
public import Mathlib.Algebra.Category.ModuleCat.Sheaf
public import Mathlib.CategoryTheory.Sites.Over

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Pushforward of sheaves of modules

Assume that categories `C` and `D` are equipped with Grothendieck topologies, and
that `F : C ⥤ D` is a continuous functor.
Then, if `φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R` is
a morphism of sheaves of rings, we construct the pushforward functor
`pushforward φ : SheafOfModules.{v} R ⥤ SheafOfModules.{v} S`, and
we show that they interact with the composition of morphisms similarly as pseudofunctors.
-/

@[expose] public section

universe w v' u' v v₁ v₂ v₃ v₄ u₁ u₂ u₃ u₄ u

open CategoryTheory Functor Limits

namespace SheafOfModules

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {D' : Type u₃} [Category.{v₃} D'] {D'' : Type u₄} [Category.{v₄} D'']
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)

/-- The pushforward of sheaves of modules that is induced by a continuous functor `F`
and a morphism of sheaves of rings `φ : S ⟶ (F.sheafPushforwardContinuous RingCat J K).obj R`. -/
@[simps map_val, simps -isSimp obj_val]
noncomputable def pushforward : SheafOfModules.{v} R ⥤ SheafOfModules.{v} S where
  obj M :=
    { val := (PresheafOfModules.pushforward φ.hom).obj M.val
      isSheaf := ((F.sheafPushforwardContinuous _ J K).obj ⟨_, M.isSheaf⟩).property }
  map f :=
    { val := (PresheafOfModules.pushforward φ.hom).map f.val }

lemma forget₂_map_pushforward_obj_val_map {U V : Cᵒᵖ} (f : U ⟶ V) (M) :
    (forget₂ _ Ab).map (((pushforward.{v} φ).obj M).val.map f) =
      M.val.presheaf.map (F.map f.unop).op :=
  rfl

variable (R) in
/-- The restriction functor from sheaves of `R`-modules to sheaves of `R.over X`-modules
for some `X : D`. -/
noncomputable def overFunctor (X : D) :
    SheafOfModules.{v} R ⥤ SheafOfModules.{v} (R.over X) :=
  pushforward (𝟙 _)

/-- Given `M : SheafOfModules R` and `X : D`, this is the restriction of `M`
over the sheaf of rings `R.over X` on the category `Over X`. -/
noncomputable abbrev over (M : SheafOfModules.{v} R) (X : D) : SheafOfModules.{v} (R.over X) :=
  (overFunctor R X).obj M

/-- Given a map `f : M ⟶ N` between sheaves of modules over `R`, this is the restriction
to the map `M.over X ⟶ N.over X` between sheaves of modules over `R.over X`. -/
noncomputable abbrev Hom.over {M N : SheafOfModules.{v} R} (f : M ⟶ N) (X : D) :
    M.over X ⟶ N.over X :=
  (overFunctor R X).map f

variable (R) in
/-- If `f : X ⟶ Y`, this is the pushforward of sheaves of modules along `Over.map f`. -/
noncomputable def overMap {X Y : D} (f : X ⟶ Y) :
    SheafOfModules.{v} (R.over Y) ⥤ SheafOfModules.{v} (R.over X) :=
  pushforward (F := Over.map f) (Sheaf.pushforwardOverMapIso R f).inv

variable (R) in
/-- First restricting to `Over Y` and then extending to `Over X` is the same as restricting to
`Over X`. -/
noncomputable def overFunctorMap {X Y : D} (f : X ⟶ Y) :
    overFunctor.{v} R Y ⋙ overMap.{v} R f ≅ overFunctor.{v} R X :=
  NatIso.ofComponents
    fun M ↦ (SheafOfModules.fullyFaithfulForget _).preimageIso <|
      PresheafOfModules.isoMk (fun U ↦ Iso.refl _)

/-- The pushforward of `R.over Y` along `Over.map f` is isomorphic to `R.over X`. -/
@[simps! +dsimpLhs]
noncomputable def overMapUnitIso {X Y : D} (f : X ⟶ Y) :
    (overMap.{u} R f).obj (.unit (R.over Y)) ≅ .unit (R.over X) :=
  Iso.refl _

variable (R) in
/-- If `f : X ⟶ Y`, this is the pushforward of sheaves of modules along `Over.pullback f`. -/
noncomputable def overPullback [Limits.HasPullbacks D] {X Y : D} (f : X ⟶ Y) :
    SheafOfModules.{v} (R.over X) ⥤ SheafOfModules.{v} (R.over Y) :=
  pushforward (F := Over.pullback f) (Sheaf.toPushforwardOverPullback R f)

section

variable (R) in
/-- The morphism of sheaves of rings `R ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat K K).obj R`
which is the identity on each object (see `PresheafOfModules.pushforwardIdHom`). It is the
datum along which the pushforward by the identity functor is taken. -/
def pushforwardIdHom : R ⟶ ((𝟭 D).sheafPushforwardContinuous RingCat.{u} K K).obj R :=
  ⟨PresheafOfModules.pushforwardIdHom R.obj⟩

@[simp]
lemma pushforwardIdHom_hom : (pushforwardIdHom R).hom = PresheafOfModules.pushforwardIdHom R.obj :=
  rfl

variable (R) in
/-- The pushforward functor by the identity morphism identifies to
the identity functor of the category of sheaves of modules. -/
noncomputable def pushforwardId : pushforward.{v} (pushforwardIdHom R) ≅ 𝟭 _ :=
  Iso.refl _

/-- Pushforwards along equal morphisms of sheaves of rings are isomorphic. -/
noncomputable
def pushforwardCongr {φ ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R} (e : φ = ψ) :
    pushforward.{v} φ ≅ pushforward.{v} ψ :=
  NatIso.ofComponents (fun X ↦ (SheafOfModules.fullyFaithfulForget _).preimageIso
    (PresheafOfModules.isoMk (fun U ↦ (ModuleCat.restrictScalarsCongr (by subst e; rfl)).app _)
      fun _ _ _ ↦ by subst e; rfl)) fun _ ↦ by subst e; rfl

@[simp] lemma pushforwardCongr_symm
    {φ ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R} (e : φ = ψ) :
  (pushforwardCongr e).symm = pushforwardCongr e.symm := rfl

@[simp] lemma pushforwardCongr_hom_app_val_app
    {φ ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R} (e : φ = ψ) (M U x) :
  ((pushforwardCongr e).hom.app M).val.app U x = x := rfl

@[simp] lemma pushforwardCongr_inv_app_val_app
    {φ ψ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R} (e : φ = ψ) (M U x) :
  ((pushforwardCongr e).inv.app M).val.app U x = x := rfl

section

variable {K' : GrothendieckTopology D'} {K'' : GrothendieckTopology D''}
  {G : D ⥤ D'} {R' : Sheaf K' RingCat.{u}}
  [Functor.IsContinuous G K K']
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{u} K K').obj R')

/-- The morphism of sheaves of rings `S ⟶ ((F ⋙ G).sheafPushforwardContinuous RingCat J K').obj R'`
obtained by composing `φ` and `ψ` (see `PresheafOfModules.pushforwardCompHom`). It is the datum
along which the pushforward by the composition `F ⋙ G` is taken. -/
def pushforwardCompHom [Functor.IsContinuous (F ⋙ G) J K'] :
    S ⟶ ((F ⋙ G).sheafPushforwardContinuous RingCat.{u} J K').obj R' :=
  ⟨PresheafOfModules.pushforwardCompHom φ.hom ψ.hom⟩

@[simp]
lemma pushforwardCompHom_hom [Functor.IsContinuous (F ⋙ G) J K'] :
    (pushforwardCompHom φ ψ).hom = PresheafOfModules.pushforwardCompHom φ.hom ψ.hom :=
  rfl

/-- The composition of two pushforward functors on categories of sheaves of modules
identify to the pushforward for the composition. -/
noncomputable def pushforwardComp :
    haveI : Functor.IsContinuous (F ⋙ G) J K' := Functor.isContinuous_comp _ _ _ K _
    pushforward.{v} ψ ⋙ pushforward.{v} φ ≅ pushforward.{v} (pushforwardCompHom φ ψ) :=
  Iso.refl _

-- Not a simp because the type of the LHS is dsimp-able
lemma pushforwardComp_hom_app_val_app (M U x) :
  ((pushforwardComp φ ψ).hom.app M).val.app U x = x := rfl

-- Not a simp because the type of the LHS is dsimp-able
lemma pushforwardComp_inv_app_val_app (M U x) :
  ((pushforwardComp φ ψ).inv.app M).val.app U x = x := rfl

end

end

section NatTrans

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D}
  {F G H : C ⥤ D} {T : Sheaf J RingCat.{u}} {S : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  [Functor.IsContinuous G J K]
  [Functor.IsContinuous H J K]
  (φ : T ⟶ (G.sheafPushforwardContinuous RingCat.{u} J K).obj S)

/-- A natural transformation gives a natural transformation between the pushforward functors. -/
noncomputable
def pushforwardNatTrans (α : F ⟶ G) :
    pushforward.{v} φ ⟶
      pushforward.{v} (φ ≫ (Functor.sheafPushforwardContinuousNatTrans α _ _ _).app S) where
  app X :=
  { val.app U := (ModuleCat.restrictScalars (φ.hom.app U).hom).map (X.val.map (α.app U.unop).op)
    val.naturality {U V} i := by
      ext x
      dsimp
      change (X.val.presheaf.map (G.map i.unop).op ≫ X.val.presheaf.map (α.app V.unop).op) _ =
        (X.val.presheaf.map (α.app U.unop).op ≫ X.val.presheaf.map (F.map i.unop).op) _
      simp only [← CategoryTheory.Functor.map_comp, ← op_comp, α.naturality] }
  naturality {X Y} f := by
    ext U x
    exact congr($(f.val.naturality (α.app U.unop).op) x).symm

@[simp] lemma pushforwardNatTrans_app_val_app (α : F ⟶ G) (M U x) :
    ((pushforwardNatTrans φ α).app M).val.app U x = M.val.map (α.app U.unop).op x := rfl

@[simp]
lemma pushforwardNatTrans_id :
    pushforwardNatTrans φ (𝟙 G) = (pushforwardCongr (by cat_disch)).hom := by cat_disch

@[simp]
lemma pushforwardNatTrans_comp (α : F ⟶ G) (β : G ⟶ H)
    (φ : T ⟶ (H.sheafPushforwardContinuous RingCat.{u} J K).obj S) :
    pushforwardNatTrans φ (α ≫ β) = pushforwardNatTrans φ β ≫ pushforwardNatTrans _ α ≫
      (pushforwardCongr (by cat_disch)).hom := by cat_disch

@[deprecated (since := "2026-10-07")]
alias pushforwardNatTrans_app_val_app_apply := pushforwardNatTrans_app_val_app

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
/-- A natural isomorphism gives a natural isomorphism between the pushforward functors. -/
@[simps]
noncomputable def pushforwardNatIso (α : F ≅ G) :
    pushforward.{v} φ ≅
      pushforward.{v} (φ ≫ (Functor.sheafPushforwardContinuousNatTrans α.hom _ _ _).app S) where
  hom := pushforwardNatTrans _ α.hom
  inv := pushforwardNatTrans _ α.inv ≫
    (pushforwardCongr (by ext : 3; simp [← Functor.map_comp, ← op_comp])).hom
  hom_inv_id := by
    ext X U x
    suffices X.val.presheaf.map (α.hom.app U.unop).op ≫
      X.val.presheaf.map (α.inv.app U.unop).op = 𝟙 _ from congr($this x)
    simp only [← Functor.map_comp, ← op_comp,
      Iso.inv_hom_id_app, op_id, CategoryTheory.Functor.map_id]
  inv_hom_id := by
    ext X U x
    suffices X.val.presheaf.map (α.inv.app U.unop).op ≫
      X.val.presheaf.map (α.hom.app U.unop).op = 𝟙 _ from congr($this x)
    simp only [← Functor.map_comp, ← op_comp,
      Iso.hom_inv_id_app, op_id, CategoryTheory.Functor.map_id]

/-- More flexible variant of `SheafOfModules.pushforwardNatIso`. -/
@[simps!]
noncomputable
def pushforwardCongr₂ {ψ : T ⟶ (F.sheafPushforwardContinuous RingCat J K).obj S} (e : F ≅ G)
    (he : φ ≫ (Functor.sheafPushforwardContinuousNatTrans e.hom _ _ _).app S = ψ) :
    pushforward.{v} φ ≅ pushforward.{v} ψ :=
  pushforwardNatIso _ e ≪≫ pushforwardCongr he

end NatTrans

section Coherence

variable {K' : GrothendieckTopology D'} {K'' : GrothendieckTopology D''}
  {G : D ⥤ D'} {R' : Sheaf K' RingCat.{u}}
  [Functor.IsContinuous G K K']
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{u} K K').obj R')
  {G' : D' ⥤ D''} {R'' : Sheaf K'' RingCat.{u}}
  [Functor.IsContinuous G' K' K'']
  (ψ' : R' ⟶ (G'.sheafPushforwardContinuous RingCat.{u} K' K'').obj R'')

lemma pushforwardCompHom_assoc [Functor.IsContinuous (F ⋙ G) J K']
    [Functor.IsContinuous (G ⋙ G') K K'']
    [Functor.IsContinuous ((F ⋙ G) ⋙ G') J K''] [Functor.IsContinuous (F ⋙ G ⋙ G') J K''] :
    pushforwardCompHom (pushforwardCompHom φ ψ) ψ' ≫
      (Functor.sheafPushforwardContinuousNatTrans (associator F G G').inv _ _ _).app R'' =
    pushforwardCompHom φ (pushforwardCompHom ψ ψ') := by
  ext1
  exact PresheafOfModules.pushforwardCompHom_assoc φ.hom ψ.hom ψ'.hom

lemma pushforward_assoc [Functor.IsContinuous (F ⋙ G) J K']
    [Functor.IsContinuous (G ⋙ G') K K'']
    [Functor.IsContinuous ((F ⋙ G) ⋙ G') J K''] [Functor.IsContinuous (F ⋙ G ⋙ G') J K''] :
    isoWhiskerLeft (pushforward ψ') (pushforwardComp φ ψ) ≪≫
      pushforwardComp (pushforwardCompHom φ ψ) ψ' ≪≫
        pushforwardCongr₂ _ (associator F G G').symm (pushforwardCompHom_assoc φ ψ ψ') =
    (associator (pushforward ψ') (pushforward ψ) (pushforward φ)).symm ≪≫
      isoWhiskerRight (pushforwardComp ψ ψ') (pushforward φ) ≪≫
        pushforwardComp φ (pushforwardCompHom ψ ψ') := by
  ext M U x
  exact (M.val.congr_map_apply
    (show ((associator F G G').inv.app U.unop).op = 𝟙 _ by simp) x).trans (M.val.map_id_apply _ x)

lemma pushforwardCompHom_pushforwardIdHom_left :
    pushforwardCompHom (F := 𝟭 C) (pushforwardIdHom S) φ ≫
      (Functor.sheafPushforwardContinuousNatTrans (leftUnitor F).inv _ _ _).app R = φ := by
  ext1
  exact PresheafOfModules.pushforwardCompHom_pushforwardIdHom_left φ.hom

lemma pushforwardCompHom_pushforwardIdHom_right :
    pushforwardCompHom (G := 𝟭 D) φ (pushforwardIdHom R) ≫
      (Functor.sheafPushforwardContinuousNatTrans (rightUnitor F).inv _ _ _).app R = φ := by
  ext1
  exact PresheafOfModules.pushforwardCompHom_pushforwardIdHom_right φ.hom

lemma pushforward_comp_id :
    pushforwardComp.{v} (F := 𝟭 C) (pushforwardIdHom S) φ ≪≫
      pushforwardCongr₂ _ (leftUnitor F).symm (pushforwardCompHom_pushforwardIdHom_left φ) =
    isoWhiskerLeft (pushforward.{v} φ) (pushforwardId S) ≪≫ rightUnitor _ := by
  ext M U x
  exact (M.val.congr_map_apply
    (show ((leftUnitor F).inv.app U.unop).op = 𝟙 _ by simp) x).trans (M.val.map_id_apply _ x)

lemma pushforward_id_comp :
    pushforwardComp.{v} (G := 𝟭 D) φ (pushforwardIdHom R) ≪≫
      pushforwardCongr₂ _ (rightUnitor F).symm (pushforwardCompHom_pushforwardIdHom_right φ) =
    isoWhiskerRight (pushforwardId R) (pushforward.{v} φ) ≪≫ leftUnitor _ := by
  ext M U x
  exact (M.val.congr_map_apply
    (show ((rightUnitor F).inv.app U.unop).op = 𝟙 _ by simp) x).trans (M.val.map_id_apply _ x)

end Coherence

section Adjunction

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} {F : C ⥤ D} {G : D ⥤ C}
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous F J K]
  [Functor.IsContinuous G K J]
  (adj : F ⊣ G)
  (φ : S ⟶ (F.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  (ψ : R ⟶ (G.sheafPushforwardContinuous RingCat.{u} K J).obj S)
  -- `H₁` and `H₂` say that `φ` and `ψ` are compatible with the counit and the unit of `adj`:
  -- pushing `ψ` forward along `F` and composing with `φ` recovers the counit, and
  -- pushing `φ` forward along `G` and composing with `ψ` recovers the unit.
  (H₁ : haveI := Functor.isContinuous_comp G F K J K
    pushforwardIdHom R ≫ (Functor.sheafPushforwardContinuousNatTrans adj.counit _ _ _).app R =
      pushforwardCompHom ψ φ)
  (H₂ : haveI := Functor.isContinuous_comp F G J K J
    pushforwardCompHom φ ψ ≫ (Functor.sheafPushforwardContinuousNatTrans adj.unit _ _ _).app S =
      pushforwardIdHom S)

set_option backward.isDefEq.respectTransparency false in
/-- If `F ⊣ G`, then the pushforwards along `F` and `G` are also adjoint. -/
noncomputable
def pushforwardPushforwardAdj : pushforward.{v} φ ⊣ pushforward.{v} ψ where
  unit :=
    letI := CategoryTheory.Functor.isContinuous_comp G F K J K
    (pushforwardId _).inv ≫ pushforwardNatTrans _ adj.counit ≫
      (pushforwardCongr H₁).hom ≫ (pushforwardComp _ _).inv
  counit :=
    letI := CategoryTheory.Functor.isContinuous_comp F G J K J
    (pushforwardComp _ _).hom ≫ pushforwardNatTrans _ adj.unit ≫
      (pushforwardCongr H₂).hom ≫ (pushforwardId _).hom
  left_triangle_components X := by
    ext U x
    change (X.val.presheaf.map (adj.counit.app (F.obj U.unop)).op ≫
      X.val.presheaf.map (F.map (adj.unit.app U.unop)).op) _ = _
    dsimp only [id_obj]
    rw [← Functor.map_comp, ← op_comp, adj.left_triangle_components]
    simp
  right_triangle_components X := by
    ext U x
    change (X.val.presheaf.map (G.map (adj.counit.app U.unop)).op ≫
      X.val.presheaf.map (adj.unit.app (G.obj U.unop)).op) _ = _
    rw [← Functor.map_comp, ← op_comp, adj.right_triangle_components]
    simp

-- Not a simp because the type of the LHS is dsimp-able
lemma pushforwardPushforwardAdj_unit_app_val_app (M U x) :
    ((pushforwardPushforwardAdj adj φ ψ H₁ H₂).unit.app M).val.app U x =
      M.val.map (adj.counit.app U.unop).op x := rfl

-- Not a simp because the type of the LHS is dsimp-able
lemma pushforwardPushforwardAdj_counit_app_val_app (M U x) :
    ((pushforwardPushforwardAdj adj φ ψ H₁ H₂).counit.app M).val.app U x =
      M.val.map (adj.unit.app U.unop).op x := rfl

set_option backward.isDefEq.respectTransparency.types false in
set_option backward.defeqAttrib.useBackward true in
instance isLeftAdjoint_pushforward_of_isIso [F.IsCocontinuous J K] [IsIso φ] [F.IsLeftAdjoint] :
    (pushforward.{u} φ).IsLeftAdjoint := by
  let adj := Adjunction.ofIsLeftAdjoint F
  let shAdj := adj.sheafPushforwardContinuous (E := RingCat.{u}) J K
  let ψ : R ⟶ (F.rightAdjoint.sheafPushforwardContinuous RingCat.{u} K J).obj S :=
    shAdj.unit.app R ≫ (F.rightAdjoint.sheafPushforwardContinuous _ _ _).map (inv φ)
  refine (SheafOfModules.pushforwardPushforwardAdj adj φ ψ ?_ ?_).isLeftAdjoint
  · ext U : 3
    simp [ψ, shAdj]
  · ext U : 3
    have := (inv φ).hom.naturality
    dsimp at this
    simp only [ObjectProperty.hom_inv, NatIso.isIso_inv_app, sheafPushforwardContinuous_obj_obj_obj,
      IsIso.eq_inv_comp] at this
    simp [ψ, shAdj, ← this, ← Functor.map_comp_assoc, ← op_comp]

noncomputable section

open CategoryTheory Limits

variable {C : Type u'} [Category.{v'} C] [HasBinaryProducts C] {J : GrothendieckTopology C}
  {R : Sheaf J RingCat.{u}}

set_option backward.defeqAttrib.useBackward true in
/-- The canonical morphism from `R` to the pushforward of its restriction to `Over x`. -/
def pushforwardOver (x : C) :
    R ⟶ ((Over.star x).sheafPushforwardContinuous RingCat J (J.over x)).obj (R.over x) :=
  ⟨{app U := R.obj.map Limits.prod.snd.op
    naturality U V f := by simp [← Functor.map_comp, ← op_comp]; rfl }⟩

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The adjunction between restriction to `Over x` and pushforward along `Over.star x`. -/
def overPushforwardOverAdj (x : C) :
    pushforward.{w} (𝟙 (R.over x)) ⊣ pushforward.{w} (pushforwardOver x) := by
  refine pushforwardPushforwardAdj (Over.forgetAdjStar x) (𝟙 (R.over x)) _ ?_ ?_
  · ext y : 3
    simp [pushforwardOver]
  · ext y : 3
    simp [pushforwardOver, ← Functor.map_comp, ← op_comp]

instance (x : C) : IsLeftAdjoint (pushforward.{w} (𝟙 (R.over x))) where
  exists_rightAdjoint := ⟨_, Nonempty.intro (overPushforwardOverAdj x)⟩

variable (R) in
set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The adjunction between pushforward along `Over.map` and pushforward along `Over.pullback`. -/
def overMapPushforwardAdj [HasPullbacks C] {X Y : C} (f : X ⟶ Y) :
    overMap R f ⊣ overPullback R f := by
  refine pushforwardPushforwardAdj (Over.mapPullbackAdj f) _ _ ?_ ?_
  · ext
    simp [Sheaf.pushforwardOverMapIso]
  · ext
    simp [← Functor.map_comp, ← op_comp, Sheaf.pushforwardOverMapIso]

instance [HasPullbacks C] {X Y : C} (f : X ⟶ Y) : (overMap R f).IsLeftAdjoint :=
  (overMapPushforwardAdj R f).isLeftAdjoint

end

end Adjunction

section Equivalence

variable {C : Type u₁} [Category.{v₁} C] {D : Type u₂} [Category.{v₂} D]
  {J : GrothendieckTopology C} {K : GrothendieckTopology D} (eqv : C ≌ D)
  {S : Sheaf J RingCat.{u}} {R : Sheaf K RingCat.{u}}
  [Functor.IsContinuous eqv.functor J K]
  [Functor.IsContinuous eqv.inverse K J]
  (φ : S ⟶ (eqv.functor.sheafPushforwardContinuous RingCat.{u} J K).obj R)
  (ψ : R ⟶ (eqv.inverse.sheafPushforwardContinuous RingCat.{u} K J).obj S)
  (H₁ : haveI := Functor.isContinuous_comp eqv.inverse eqv.functor K J K
    pushforwardIdHom R ≫
      (Functor.sheafPushforwardContinuousNatTrans eqv.counit _ _ _).app R =
        pushforwardCompHom ψ φ)
  (H₂ : haveI := Functor.isContinuous_comp eqv.functor eqv.inverse J K J
    pushforwardCompHom φ ψ ≫
      (Functor.sheafPushforwardContinuousNatTrans eqv.unit _ _ _).app S =
        pushforwardIdHom S)

/-- If `e : C ≌ D`, then the pushforwards along `e.functor` and `e.inverse` forms an equivalence. -/
noncomputable
def pushforwardPushforwardEquivalence : SheafOfModules R ≌ SheafOfModules S where
  functor := pushforward.{v} φ
  inverse := pushforward.{v} ψ
  unitIso :=
    letI := CategoryTheory.Functor.isContinuous_comp eqv.inverse eqv.functor K J K
    (pushforwardId _).symm ≪≫ pushforwardNatIso _ eqv.counitIso ≪≫
      pushforwardCongr H₁ ≪≫ (pushforwardComp _ _).symm
  counitIso :=
    letI := CategoryTheory.Functor.isContinuous_comp eqv.functor eqv.inverse J K J
    pushforwardComp _ _ ≪≫ pushforwardNatIso _ eqv.unitIso ≪≫
      pushforwardCongr H₂ ≪≫ pushforwardId _
  functor_unitIso_comp :=
    (pushforwardPushforwardAdj eqv.toAdjunction φ ψ H₁ H₂).left_triangle_components

-- Not a simp because the type of the LHS is dsimp-able
lemma pushforwardPushforwardEquivalence_unit_app_val_app (M U x) :
    ((pushforwardPushforwardEquivalence eqv φ ψ H₁ H₂).unit.app M).val.app U x =
      M.val.map (eqv.counit.app U.unop).op x := rfl

-- Not a simp because the type of the LHS is dsimp-able
lemma pushforwardPushforwardEquivalence_counit_app_val_app (M U x) :
    ((pushforwardPushforwardEquivalence eqv φ ψ H₁ H₂).counit.app M).val.app U x =
      M.val.map (eqv.unit.app U.unop).op x := rfl

end Equivalence

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- Pushforward commutes with `SheafOfModules.forgetToSheafModuleCat` -/
noncomputable def pushforwardCompForgetToSheafModuleCat
    (X : Cᵒᵖ) (hX : Limits.IsInitial X) (hX' : Limits.IsInitial (F.op.obj X)) :
    SheafOfModules.pushforward φ ⋙ SheafOfModules.forgetToSheafModuleCat _ X hX ≅
    SheafOfModules.forgetToSheafModuleCat _ _ hX' ⋙
      sheafCompose K (ModuleCat.restrictScalars (φ.hom.app _).hom) ⋙
        F.sheafPushforwardContinuous _ J K := by
  refine NatIso.ofComponents (fun M ↦ ObjectProperty.isoMk _ ?_) ?_
  · refine NatIso.ofComponents (fun U ↦ ?_) ?_
    · refine (ModuleCat.restrictScalarsComp'App _ _ _ ?_ _).symm ≪≫
        (ModuleCat.restrictScalarsComp _ _).app _
      rw [← RingCat.hom_comp, ← RingCat.hom_comp, φ.hom.naturality]
      dsimp
      rw [hX'.hom_ext (hX'.to (Opposite.op (F.obj (Opposite.unop U)))) _]
    · cat_disch
  · cat_disch

end SheafOfModules
