/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Limits
public import Mathlib.AlgebraicGeometry.ColimitsOver
public import Mathlib.AlgebraicGeometry.Morphisms.Affine
public import Mathlib.AlgebraicGeometry.Morphisms.Flat
public import Mathlib.CategoryTheory.MorphismProperty.OverAdjunction

/-!
# The category of schemes affine over a base

Let `S` be a scheme. We define the category `AffineOver S` of schemes affine over `S`. If `S` is
affine, this category is equivalent to the opposite of the category of `Γ(S, ⊤)`-algebras.

## Main definitions and results

- `AlgebraicGeometry.AffineOver`: The category of schemes affine over `S`.
- `AlgebraicGeometry.AffineOver.Γ`: The global sections functor from `(AffineOver S)ᵒᵖ` to
  `Γ(S, ⊤)`-algebras. It is an equivalence if `S` is affine.
- `AlgebraicGeometry.AffineOver.pullbackΓIso`: For affine schemes, base change corresponds to
  the pushout of algebras.
- `AlgebraicGeometry.AffineOver.hasFiniteColimits`: `AffineOver S` has finite colimits for any
  scheme `S`. They commute with base change along open immersions from affine schemes.
-/

@[expose] public section

universe t u

noncomputable section

open CategoryTheory Limits Opposite

namespace AlgebraicGeometry

variable (S : Scheme.{u})

set_option backward.isDefEq.respectTransparency.types false in
/-- The category of schemes affine over `S`. -/
@[implicit_reducible]
def AffineOver : Type _ := MorphismProperty.Over @IsAffineHom ⊤ S
deriving Category

namespace AffineOver

variable {S} in
/-- Construct an object of `AffineOver S` from an affine morphism. -/
abbrev mk {X : Scheme.{u}} (f : X ⟶ S) [IsAffineHom f] : AffineOver S :=
  MorphismProperty.Over.mk ⊤ f inferInstance

instance (X : AffineOver S) : IsAffineHom X.hom := X.prop

/-- The global sections functor from schemes affine over `S` to `Γ(S, ⊤)`-algebras. -/
@[simps! obj_hom map_right]
def Γ : (AffineOver S)ᵒᵖ ⥤ Under Γ(S, ⊤) where
  obj X := Under.mk X.unop.hom.appTop
  map f := Under.homMk f.unop.left.appTop <| (Scheme.Hom.comp_appTop _ _).symm.trans
    congr(($(CategoryTheory.Over.w f.unop.hom)).appTop)
  map_id _ := by ext : 1; exact Scheme.Hom.id_appTop
  map_comp _ _ := by ext : 1; exact Scheme.Hom.comp_appTop _ _

section

variable {S} {T : Scheme.{u}} (f : T ⟶ S)

set_option backward.isDefEq.respectTransparency.types false in
/-- Base change along `f : T ⟶ S`. -/
@[simps! obj_left obj_hom map_left, implicit_reducible]
def pullback : AffineOver S ⥤ AffineOver T :=
  MorphismProperty.Over.pullback _ _ f

set_option backward.isDefEq.respectTransparency.types false in
/-- Composition with an affine morphism `f : T ⟶ S`. -/
@[simps! obj_left obj_hom map_left, implicit_reducible]
def map [IsAffineHom f] : AffineOver T ⥤ AffineOver S :=
  MorphismProperty.Over.map ⊤ ‹IsAffineHom f›

set_option backward.isDefEq.respectTransparency.types false in
/-- Composition with an affine morphism is left adjoint to base change. -/
def mapPullbackAdjunction [IsAffineHom f] : map f ⊣ pullback f :=
  MorphismProperty.Over.mapPullbackAdj _ _ f _ trivial

instance [IsAffineHom f] : (map f).IsLeftAdjoint :=
  ⟨pullback f, ⟨mapPullbackAdjunction f⟩⟩

instance [IsAffineHom f] : (pullback f).IsRightAdjoint :=
  ⟨map f, ⟨mapPullbackAdjunction f⟩⟩

end

section AffineBase

variable [IsAffine S]

instance (X : AffineOver S) : IsAffine ((Functor.fromPUnit S).obj X.right) := ‹IsAffine S›

instance (X : AffineOver S) : IsAffine X.left := isAffine_of_isAffineHom X.hom

instance (X : AffineOver S) : IsAffine ((𝟭 Scheme).obj X.left) := inferInstanceAs <| IsAffine X.left

/-- (Implementation): The functor underlying `toAffineEquiv`. -/
def toAffine : AffineOver S ⥤ Over (AffineScheme.mk S inferInstance) where
  obj X := Over.mk (AffineScheme.ofHom X.hom)
  map {X Y} f := Over.homMk (AffineScheme.ofHom f.left) <| by
    apply ObjectProperty.hom_ext
    exact CategoryTheory.Over.w f.toCommaMorphism

set_option backward.isDefEq.respectTransparency.types false in
/-- (Implementation): The inverse of the functor underlying `toAffineEquiv`. -/
def fromAffine : Over (AffineScheme.mk S inferInstance) ⥤ AffineOver S where
  obj X := mk X.hom.hom
  map {X Y} f := MorphismProperty.Over.homMk f.left.hom congr($((Over.w f)).hom)

/-- If `S` is affine, the category of affine morphisms with target `S` is equivalent
to the over category of `S` viewed as affine scheme. -/
def toAffineEquiv : AffineOver S ≌ Over (AffineScheme.mk S inferInstance) where
  functor := toAffine S
  inverse := fromAffine S
  unitIso := Iso.refl _
  counitIso := Iso.refl _

instance : (toAffine S).IsEquivalence := (toAffineEquiv S).isEquivalence_functor
instance : (fromAffine S).IsEquivalence := (toAffineEquiv S).isEquivalence_inverse

/-- (Implementation): The global sections functor on affine schemes over `S`. -/
def affineΓ : Over (AffineScheme.mk S inferInstance) ⥤ (Under Γ(S, ⊤))ᵒᵖ :=
  Over.post AffineScheme.Γ.rightOp ⋙ (Over.opEquivOpUnder _).functor

instance : (affineΓ S).IsEquivalence := inferInstanceAs <|
  (Over.post AffineScheme.Γ.rightOp ⋙ (Over.opEquivOpUnder _).functor).IsEquivalence

instance : (Γ S).IsEquivalence :=
  inferInstanceAs <| (toAffine S ⋙ affineΓ S).leftOp.IsEquivalence

section

variable {T : Scheme.{u}} (f : T ⟶ S) [IsAffine T]

variable {S}

/-- For affine schemes, the global sections of a base change are the pushout. -/
@[simps! hom_right]
def pullbackIsoPushout (X : (AffineOver S)ᵒᵖ) :
    (Γ T).obj (op ((pullback f).obj X.unop)) ≅
      Under.mk (pushout.inr ((Γ S).obj X).hom f.appTop) :=
  Under.isoMk (ΓpullbackIsoPushout X.unop.hom f) <| appTop_snd_ΓpullbackIsoPushout_hom _ _

/-- For affine schemes, base change corresponds to the pushout of algebras. -/
def pullbackΓIso : (pullback f).op ⋙ Γ T ≅ Γ S ⋙ Under.pushout f.appTop :=
  NatIso.ofComponents (pullbackIsoPushout f) fun {X Y} g ↦ by
    ext : 1
    simpa [pullback.map, pushout.map] using!
      ΓpullbackIsoPushout_hom_naturality g.unop.left (𝟙 T) (𝟙 S) (by simp) (by simp)

end

variable {J : Type t} [Category J] [UnivLE.{t, u}]

instance : HasLimitsOfShape J (AffineOver S)ᵒᵖ :=
  Adjunction.hasLimitsOfShape_of_equivalence (Γ S)

instance hasColimitsOfShape_of_isAffine : HasColimitsOfShape J (AffineOver S) :=
  Limits.hasColimitsOfShape_of_hasLimitsOfShape_op

set_option backward.isDefEq.respectTransparency.types false in
instance : HasColimitsOfShape J (MorphismProperty.Over @IsAffineHom ⊤ S) :=
  hasColimitsOfShape_of_isAffine _

variable (T : Scheme.{u}) [IsAffine T] (f : T ⟶ S)

instance [Flat f] : PreservesFiniteLimits (Under.pushout f.appTop) := by
  apply CommRingCat.Under.preservesFiniteLimits_of_flat f.appTop
  apply HasRingHomProperty.appTop (P := @Flat)
  infer_instance

instance preservesColimitsOfShapePullback [PreservesLimitsOfShape Jᵒᵖ (Under.pushout f.appTop)] :
    PreservesColimitsOfShape J (pullback f) :=
  have : PreservesLimitsOfShape Jᵒᵖ ((pullback f).op ⋙ Γ T) :=
    preservesLimitsOfShape_of_natIso (pullbackΓIso f).symm
  have : PreservesLimitsOfShape Jᵒᵖ (pullback f).op :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (Γ T)
  preservesColimitsOfShape_of_op _ (pullback f)

instance [Flat f] : PreservesFiniteColimits (pullback f) where
  preservesFiniteColimits _ := inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance [Flat f] :
    PreservesFiniteColimits (MorphismProperty.Over.pullback @IsAffineHom ⊤ f) :=
  inferInstanceAs <| PreservesFiniteColimits (pullback f)

end AffineBase

section Colimits

variable {S}

instance (i) : IsAffine (S.directedAffineCover.X i) := i.property

section

variable {J : Type t} [UnivLE.{t, u}] [SmallCategory J] [FinCategory J] (D : J ⥤ AffineOver S)

set_option backward.isDefEq.respectTransparency.types false in
/-- Finite colimits in `AffineOver S` are glued from the colimits over the affine opens of `S`. -/
def colimitGluingData : S.directedAffineCover.ColimitGluingData D where
  cocone _ := colimit.cocone _
  isColimit _ := colimit.isColimit _
  prop_trans := by infer_instance

instance {U V : S.affineOpens} (hUV : U.val ≤ V.val) :
    PreservesColimitsOfShape J (pullback (S.homOfLE hUV)) :=
  inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance : HasColimit D where
  exists_colimit := ⟨(colimitGluingData D).gluedCocone, (colimitGluingData D).isColimitGluedCocone⟩

end

instance hasFiniteColimits : HasFiniteColimits (AffineOver S) where
  out _ _ _ := { }

set_option backward.isDefEq.respectTransparency.types false in
lemma preservesFiniteColimits_pullback_ι (V : S.Opens) (hV : IsAffineOpen V) :
    PreservesFiniteColimits (pullback V.ι) where
  preservesFiniteColimits _ _ _ := ⟨fun {D} ↦
    preservesColimit_of_preserves_colimit_cocone (colimitGluingData D).isColimitGluedCocone <|
      ((colimitGluingData D).isColimit ⟨V, hV⟩).ofIsoColimit
        ((colimitGluingData D).mapCoconePullbackIso ⟨V, hV⟩).symm⟩

set_option backward.isDefEq.respectTransparency.types false in
instance {U : Scheme.{u}} (f : U ⟶ S) [IsOpenImmersion f] [IsAffine U] :
    PreservesFiniteColimits (pullback f) := by
  have := preservesFiniteColimits_pullback_ι f.opensRange (isAffineOpen_opensRange f)
  let iso : pullback f ≅ pullback f.opensRange.ι ⋙ pullback f.isoOpensRange.hom :=
    MorphismProperty.Over.pullbackComp (P := @IsAffineHom) (Q := ⊤) f.isoOpensRange.hom
      f.opensRange.ι f (by simp)
  have : (pullback f.isoOpensRange.hom).IsEquivalence :=
    inferInstanceAs (MorphismProperty.Over.pullback @IsAffineHom ⊤ _).IsEquivalence
  exact ⟨fun J _ _ ↦ preservesColimitsOfShape_of_natIso iso.symm⟩

end Colimits

end AffineOver

end AlgebraicGeometry
