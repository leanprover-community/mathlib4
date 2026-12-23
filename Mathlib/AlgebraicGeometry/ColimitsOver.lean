/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.RelativeGluing
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# Colimits in `P.Over ⊤ S`

Let `P` be a morphism property in the category of schemes and `S` be a scheme. Let
`D : J ⥤ P.Over ⊤ S` be a diagram and `𝒰` a locally directed open cover of `S`
(e.g., the cover of all affine opens of `S`).
Suppose the restrictions of `D` to `Dᵢ : J ⥤ P.Over ⊤ (𝒰.X i)` have a colimit for every `i`,
then we show that also `D` has a colimit under the following assumptions:

* `P` is local at the target and stable under base change.
* For `i ⟶ j`, the base change functor `P.Over ⊤ (𝒰.X j) ⥤ P.Over ⊤ (𝒰.X i)` preserves
  colimits of shape `J`.

This can be used to reduce existence of certain colimits in `P.Over ⊤ S` to the case where
`S` is affine.
-/

@[expose] public section

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry.Scheme.Cover

variable {P : MorphismProperty Scheme.{u}} [P.IsStableUnderBaseChange]
  {S : Scheme.{u}} {J : Type*} [Category* J] (D : J ⥤ P.Over ⊤ S)
  (𝒰 : S.OpenCover)

variable {D} in
/-- Suppose `D` has a colimit that is preserved by base change to an open cover of `S`. Then a
cocone on `D` is colimiting if its base changes to the cover are. -/
noncomputable def isColimitOfOpenCover [HasColimit D]
    [∀ i, PreservesColimit D (Over.pullback P ⊤ (𝒰.f i))] (c : Cocone D)
    (hc : ∀ i, IsColimit ((Over.pullback P ⊤ (𝒰.f i)).mapCocone c)) : IsColimit c := by
  let F := Over.forget P ⊤ S ⋙ CategoryTheory.Over.forget S
  have h (i) : IsIso ((Over.pullback P ⊤ (𝒰.f i)).map (colimit.desc D c)) := by
    let h := isColimitOfPreserves (Over.pullback P ⊤ (𝒰.f i)) (colimit.isColimit D)
    have h2 : (Over.pullback P ⊤ (𝒰.f i)).map (colimit.desc D c) =
        (h.coconePointUniqueUpToIso (hc i)).hom := by
      refine h.hom_ext fun a ↦ ?_
      rw [IsColimit.comp_coconePointUniqueUpToIso_hom, Functor.mapCocone_ι_app,
        ← Functor.map_comp, colimit.cocone_ι, colimit.ι_desc]
      rfl
    rw [h2]
    infer_instance
  have : IsIso (F.map (colimit.desc D c)) :=
    (IsZariskiLocalAtTarget.left_iff_of_openCover (P := isomorphisms Scheme.{u})
      (f := (colimit.desc D c).hom) 𝒰).mpr fun i ↦ inferInstanceAs <| IsIso <|
        (Over.forget P ⊤ _ ⋙ CategoryTheory.Over.forget _).map
          ((Over.pullback P ⊤ (𝒰.f i)).map (colimit.desc D c))
  have : IsIso ((colimit.isColimit D).desc c) := isIso_of_reflects_iso (colimit.desc D c) F
  exact IsColimit.ofPointIso (colimit.isColimit D)

variable [Category* 𝒰.I₀] [𝒰.LocallyDirected]

/-- The data required for gluing the colimits of the `Dᵢ : J ⥤ P.Over ⊤ (𝒰.X i)`. -/
structure ColimitGluingData (D : J ⥤ P.Over ⊤ S) (𝒰 : S.OpenCover)
    [Category* 𝒰.I₀] [𝒰.LocallyDirected] where
  /-- The cocones on the `Dᵢ`. -/
  cocone (i : 𝒰.I₀) : Cocone (D ⋙ MorphismProperty.Over.pullback P ⊤ (𝒰.f i))
  /-- The cocones on the `Dᵢ` are colimiting. -/
  isColimit (i : 𝒰.I₀) : IsColimit (cocone i)

namespace ColimitGluingData

variable {D} {𝒰} (d : ColimitGluingData D 𝒰)

include d in
lemma hom_ext {i : 𝒰.I₀} {T : Scheme.{u}} {Y : P.Over ⊤ T} (t : 𝒰.X i ⟶ T)
    {g h : (d.cocone i).pt.left ⟶ Y.left} (hg : g ≫ Y.hom = (d.cocone i).pt.hom ≫ t)
    (hh : h ≫ Y.hom = (d.cocone i).pt.hom ≫ t)
    (H : ∀ a, ((d.cocone i).ι.app a).left ≫ g = ((d.cocone i).ι.app a).left ≫ h) : g = h := by
  have : Over.homMk (B := (Over.pullback P ⊤ t).obj Y) (pullback.lift g _ hg) (by simp) =
      Over.homMk (B := (Over.pullback P ⊤ t).obj Y) (pullback.lift h _ hh) (by simp) := by
    refine (d.isColimit i).hom_ext fun a ↦ ?_
    ext
    apply pullback.hom_ext <;> simp [H]
  simpa using congr($(this).left ≫ pullback.fst _ _)

variable [∀ {i j} (hij : i ⟶ j), PreservesColimitsOfShape J (Over.pullback P ⊤ (𝒰.trans hij))]

/-- (Implementation) The base change of `colim Dⱼ` to `𝒰.X i` is `colim Dᵢ`. -/
noncomputable def transitionIso {i j : 𝒰.I₀} (hij : i ⟶ j) :
    (d.cocone i).pt ≅ (Over.pullback P ⊤ (𝒰.trans hij)).obj (d.cocone j).pt :=
  (d.isColimit i).coconePointsIsoOfNatIso
    (isColimitOfPreserves (Over.pullback P ⊤ (𝒰.trans hij)) (d.isColimit j)) <|
      D.isoWhiskerLeft (Over.pullbackComp _ _ _) ≪≫ (Functor.associator _ _ _).symm

/-- (Implementation) Transition map for construction of
`AlgebraicGeometry.Scheme.Cover.ColimitGluingData.functor`. -/
noncomputable def transitionMap {i j : 𝒰.I₀} (hij : i ⟶ j) :
    (d.cocone i).pt.left ⟶ (d.cocone j).pt.left :=
  (d.transitionIso hij).hom.left ≫ pullback.fst _ _

@[reassoc (attr := simp)]
lemma transitionMap_hom {i j : 𝒰.I₀} (hij : i ⟶ j) :
    d.transitionMap hij ≫ (d.cocone j).pt.hom = (d.cocone i).pt.hom ≫ 𝒰.trans hij := by
  have : (d.transitionIso hij).hom.left ≫ pullback.snd _ _ = _ := Over.w (d.transitionIso hij).hom
  rw [transitionMap, Category.assoc, pullback.condition, reassoc_of% this]

@[reassoc]
lemma cocone_ι_transitionMap {i j : 𝒰.I₀} (hij : i ⟶ j) (a : J) :
    ((d.cocone i).ι.app a).left ≫ d.transitionMap hij =
      pullback.map _ _ _ _ (𝟙 _) (𝒰.trans hij) (𝟙 _) (by simp) (by simp) ≫
        ((d.cocone j).ι.app a).left := by
  have h : (d.cocone i).ι.app a ≫ (d.transitionIso hij).hom = _ :=
    (d.isColimit i).comp_coconePointsIsoOfNatIso_hom _ _ a
  replace h := congr($(h).left ≫ pullback.fst _ _)
  simp only [Comma.comp_hom, CategoryTheory.Comma.comp_left, Category.assoc] at h
  have h2 : ((Over.pullback P ⊤ (𝒰.trans hij)).map ((d.cocone j).ι.app a)).left ≫
      pullback.fst _ _ = pullback.fst _ _ ≫ ((d.cocone j).ι.app a).left := pullback.lift_fst _ _ _
  refine h.trans (congr(_ ≫ $h2).trans ((Category.assoc _ _ _).symm.trans congr($(?_) ≫ _)))
  apply pullback.hom_ext <;> simp

@[simp]
lemma transitionMap_id (i : 𝒰.I₀) : d.transitionMap (𝟙 i) = 𝟙 _ := by
  refine d.hom_ext (𝒰.trans (𝟙 i)) (d.transitionMap_hom _) (by simp) fun a ↦ ?_
  simp [cocone_ι_transitionMap]

@[simp]
lemma transitionMap_comp {i j k : 𝒰.I₀} (hij : i ⟶ j) (hjk : j ⟶ k) :
    d.transitionMap (hij ≫ hjk) = d.transitionMap hij ≫ d.transitionMap hjk := by
  refine d.hom_ext (𝒰.trans (hij ≫ hjk)) (d.transitionMap_hom _) ?_ fun a ↦ ?_
  · simp
  · simp [cocone_ι_transitionMap, cocone_ι_transitionMap_assoc, pullback.map_comp_assoc]

/-- (Implementation): Underlying functor of associated relative gluing datum. -/
@[simps]
noncomputable def functor : 𝒰.I₀ ⥤ Scheme where
  obj i := (d.cocone i).pt.left
  map hij := d.transitionMap hij

lemma isPullback {i j : 𝒰.I₀} (hij : i ⟶ j) :
    IsPullback (d.transitionMap hij) (d.cocone i).pt.hom (d.cocone j).pt.hom (𝒰.trans hij) :=
  .of_iso_pullback ⟨d.transitionMap_hom hij⟩
    ((MorphismProperty.Over.forget _ _ _ ⋙ Over.forget _).mapIso (d.transitionIso hij)) rfl
    (Over.w (d.transitionIso hij).hom)

set_option backward.isDefEq.respectTransparency false in
/-- The relative gluing datum associated to the family of the `colim Dᵢ`. -/
@[simps natTrans_app, simps -isSimp functor]
noncomputable
def relativeGluingData : 𝒰.RelativeGluingData where
  functor := d.functor
  natTrans.app i := (d.cocone i).pt.hom
  natTrans.naturality _ _ hij := d.transitionMap_hom hij
  equifibered _ _ hij := d.isPullback hij

variable [Quiver.IsThin 𝒰.I₀] [Small.{u} 𝒰.I₀] [IsZariskiLocalAtTarget P]

set_option backward.isDefEq.respectTransparency false in
/-- The result of gluing the `colim Dᵢ`. -/
noncomputable def glued : P.Over ⊤ S :=
  Over.mk _ d.relativeGluingData.toBase <| by
    rw [IsZariskiLocalAtTarget.iff_of_openCover (P := P) 𝒰]
    intro i
    rw [Scheme.Cover.pullbackHom,
      ← (d.relativeGluingData.isPullback_natTrans_ι_toBase i).flip.isoPullback_inv_snd,
      P.cancel_left_of_respectsIso]
    exact (d.cocone i).pt.prop

set_option backward.isDefEq.respectTransparency false in
/-- `colim Dᵢ` is the pullback of the glued object over `S` along the inclusion `𝒰ᵢ ⟶ S`. -/
noncomputable
def pullbackGluedIso (i : 𝒰.I₀) :
    (MorphismProperty.Over.pullback P ⊤ (𝒰.f i)).obj d.glued ≅ (d.cocone i).pt :=
  Over.isoMk (d.relativeGluingData.isPullback_natTrans_ι_toBase i).flip.isoPullback.symm

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackGluedIso_inv_fst (i : 𝒰.I₀) : (d.pullbackGluedIso i).inv.left ≫ pullback.fst _ _ =
    colimit.ι d.relativeGluingData.functor i := by
  simp [pullbackGluedIso, glued]

set_option backward.isDefEq.respectTransparency false in
@[reassoc (attr := simp)]
lemma pullbackGluedIso_inv_snd (i : 𝒰.I₀) :
    (d.pullbackGluedIso i).inv.left ≫ pullback.snd _ _ = (d.cocone i).pt.hom := by
  simp [pullbackGluedIso, glued]

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The cocone glued from the `colim Dᵢ`. -/
@[simps pt]
noncomputable def gluedCocone : Cocone D := by
  letI 𝒱 (a : J) : (D.obj a).left.OpenCover := 𝒰.pullback₁ (D.obj a).hom
  refine { pt := d.glued, ι.app a := ?_, ι.naturality {a b} f := ?_ }
  · refine ⟨(𝒱 a).glueMorphismsOverOfLocallyDirected ?_ ?_ ?_, trivial, trivial⟩
    · intro i
      exact ((d.cocone i).ι.app a).left ≫ colimit.ι d.relativeGluingData.functor i
    · intro i j hij
      conv_rhs => rw [← colimit.w d.relativeGluingData.functor hij]
      simp only [← Category.assoc]
      congr 1
      exact (d.cocone_ι_transitionMap hij a).symm
    · intro
      simp [𝒱, pullback.condition, glued]
  · ext
    apply (𝒱 a).hom_ext
    intro i
    have : (𝒱 a).f i ≫ (D.map f).left =
        ((D ⋙ Over.pullback _ _ (𝒰.f i)).map f).left ≫ (𝒱 b).f i := by
      simp [𝒱]
    dsimp
    rw [Category.comp_id, Scheme.OpenCover.map_glueMorphismsOverOfLocallyDirected_left,
      reassoc_of% this, Scheme.OpenCover.map_glueMorphismsOverOfLocallyDirected_left,
      ← Over.comp_left_assoc, ← Comma.comp_hom, ← Functor.comp_map, Cocone.w]

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma fst_gluedCocone_ι (a : J) (i : 𝒰.I₀) :
    pullback.fst (D.obj a).hom (𝒰.f i) ≫
      (d.gluedCocone.ι.app a).left =
      ((d.cocone i).ι.app a).left ≫ colimit.ι d.relativeGluingData.functor i := by
  simp only [gluedCocone]
  generalize_proofs _ _ _ _ _ _ _ _ _ _ _ _ h1 h2
  let 𝒱 : (D.obj a).left.OpenCover := 𝒰.pullback₁ (D.obj a).hom
  apply 𝒱.map_glueMorphismsOverOfLocallyDirected_left _ h1 h2

set_option backward.defeqAttrib.useBackward true in
set_option backward.isDefEq.respectTransparency false in
/-- The glued cocone is colimiting. -/
noncomputable
def isColimitGluedCocone : IsColimit d.gluedCocone := by
  letI 𝒱 : d.glued.left.OpenCover := d.relativeGluingData.cover
  refine { desc s := ?_, fac := ?_, uniq := ?_ }
  · refine ⟨𝒱.glueMorphismsOverOfLocallyDirected ?_ ?_ ?_, trivial, trivial⟩
    · intro i
      exact ((d.isColimit i).desc (Functor.mapCocone _ s)).left ≫ pullback.fst _ _
    · intro (i : 𝒰.I₀) (j : 𝒰.I₀) hij
      have h (k) : ((d.isColimit k).desc ((Over.pullback P ⊤ (𝒰.f k)).mapCocone s)).left ≫
          pullback.snd _ _ = _ := Over.w ((d.isColimit k).desc (Functor.mapCocone _ s))
      change d.transitionMap hij ≫ _ ≫ _ = _
      refine d.hom_ext (Y := s.pt) (𝒰.f i) ?_ ?_ fun a ↦ ?_
      · dsimp
        rw [Category.assoc, Category.assoc, pullback.condition, reassoc_of% h j,
          transitionMap_hom_assoc, 𝒰.trans_map]
      · dsimp
        rw [Category.assoc, pullback.condition, reassoc_of% h i]
      · have h2 (k) := congr($((d.isColimit k).fac
          ((Over.pullback P ⊤ (𝒰.f k)).mapCocone s) a).left ≫ pullback.fst _ _)
        simp only [Comma.comp_hom, CategoryTheory.Comma.comp_left, Category.assoc] at h2
        dsimp
        rw [cocone_ι_transitionMap_assoc, h2, h2]
        simp
    · intro i
      have : _ ≫ pullback.snd _ _ = _ := Over.w ((d.isColimit i).desc (Functor.mapCocone _ s))
      simp only [glued, Category.assoc, 𝒱, pullback.condition]
      rw [reassoc_of% this]
      simp
  · intro s a
    let 𝒲 (a : J) : (D.obj a).left.OpenCover := 𝒰.pullback₁ (D.obj a).hom
    ext
    refine (𝒲 a).hom_ext _ _ fun i ↦ ?_
    dsimp
    simp only [Precoverage.ZeroHypercover.pullback₁_toPreZeroHypercover,
      PreZeroHypercover.pullback₁_f, 𝒲, fst_gluedCocone_ι_assoc]
    change _ ≫ 𝒱.f _ ≫ _ = _
    rw [Scheme.OpenCover.map_glueMorphismsOverOfLocallyDirected_left, ← Over.comp_left_assoc,
      ← Comma.comp_hom]
    simp
  · intro s m hm
    ext
    refine 𝒱.hom_ext _ _ fun i ↦ ?_
    have : (d.pullbackGluedIso i).inv ≫ (Over.pullback P ⊤ (𝒰.f i)).map m =
        (d.isColimit i).desc ((Over.pullback P ⊤ (𝒰.f i)).mapCocone s) := by
      refine (d.isColimit i).hom_ext fun a ↦ ?_
      rw [IsColimit.fac]
      ext
      apply pullback.hom_ext
      · dsimp
        simp only [Category.assoc, limit.lift_π, PullbackCone.mk_π_app,
          pullbackGluedIso_inv_fst_assoc]
        rw [← congr($(hm a).left)]
        simp [fst_gluedCocone_ι_assoc]
      · simp
    rw [Scheme.OpenCover.map_glueMorphismsOverOfLocallyDirected_left]
    simp [𝒱, ← this]

/-- The base change of the glued cocone to `𝒰.X i` is the given cocone. -/
noncomputable def mapCoconePullbackIso (i : 𝒰.I₀) :
    (Over.pullback P ⊤ (𝒰.f i)).mapCocone d.gluedCocone ≅ d.cocone i := by
  refine Cocone.ext (d.pullbackGluedIso i) fun j ↦ (Iso.eq_comp_inv _).mp ?_
  ext : 1
  apply pullback.hom_ext
  · exact ((pullback.lift_fst ..).trans (d.fst_gluedCocone_ι j i)).trans
      (congr(_ ≫ $(d.pullbackGluedIso_inv_fst i)).symm.trans (Category.assoc ..).symm)
  · exact ((pullback.lift_snd ..).trans (MorphismProperty.Over.w ((d.cocone i).ι.app j)).symm).trans
      (congr(_ ≫ $(d.pullbackGluedIso_inv_snd i)).symm.trans (Category.assoc ..).symm)

end ColimitGluingData

lemma hasColimit_of_locallyDirected
    [∀ {i j : 𝒰.I₀} (hij : i ⟶ j), PreservesColimitsOfShape J (Over.pullback P ⊤ (𝒰.trans hij))]
    [∀ i, HasColimit (D ⋙ Over.pullback _ _ (𝒰.f i))]
    [Quiver.IsThin 𝒰.I₀] [Small.{u} 𝒰.I₀] [IsZariskiLocalAtTarget P] :
    HasColimit D :=
  let d : ColimitGluingData D 𝒰 :=
    { cocone _ := colimit.cocone _
      isColimit _ := colimit.isColimit _ }
  ⟨d.gluedCocone, d.isColimitGluedCocone⟩

lemma preservesColimit_pullback_of_locallyDirected
    [∀ {i j : 𝒰.I₀} (hij : i ⟶ j), PreservesColimitsOfShape J (Over.pullback P ⊤ (𝒰.trans hij))]
    [∀ i, HasColimit (D ⋙ Over.pullback _ _ (𝒰.f i))]
    [Quiver.IsThin 𝒰.I₀] [Small.{u} 𝒰.I₀] [IsZariskiLocalAtTarget P] (i : 𝒰.I₀) :
    PreservesColimit D (Over.pullback P ⊤ (𝒰.f i)) :=
  let d : ColimitGluingData D 𝒰 :=
    { cocone _ := colimit.cocone _
      isColimit _ := colimit.isColimit _ }
  preservesColimit_of_preserves_colimit_cocone d.isColimitGluedCocone <|
    (d.isColimit i).ofIsoColimit (d.mapCoconePullbackIso i).symm

end AlgebraicGeometry.Scheme.Cover
