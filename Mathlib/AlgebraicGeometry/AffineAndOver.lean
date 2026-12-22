/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.Algebra.Category.Ring.Under.Property
public import Mathlib.AlgebraicGeometry.ColimitsOver
public import Mathlib.AlgebraicGeometry.Morphisms.AffineAnd
public import Mathlib.AlgebraicGeometry.Morphisms.Flat

/-!
# Schemes over a base satisfying an affine property

Let `P` be a property of morphisms of schemes that is affine locally given by a property `Q` of
ring homomorphisms, i.e., `HasAffineProperty P (affineAnd Q)`. Examples are affine, finite and
finite étale morphisms. We study the category `P.Over ⊤ S` of schemes over `S` satisfying `P`.

## Main definitions and results

- `AlgebraicGeometry.AffineAnd.Γ`: The global sections functor from `(P.Over ⊤ S)ᵒᵖ` to the category
  of `Γ(S, ⊤)`-algebras satisfying `Q`, for affine `S`.
- `AlgebraicGeometry.AffineAnd.isEquivalence_Γ`: `AffineAnd.Γ` is an equivalence.
- `AlgebraicGeometry.AffineAnd.pullbackΓIso`: For affine schemes, base change corresponds to the
  pushout of algebras.
- `AlgebraicGeometry.AffineAnd.hasFiniteColimits`: If `Q` is stable under finite products and
  equalizers, `P.Over ⊤ S` has finite colimits for any scheme `S`.
- `AlgebraicGeometry.AffineAnd.preservesFiniteColimits_pullback`: If moreover equalizers of
  `Q`-algebras are stable under base change, these colimits commute with arbitrary base change.
-/

@[expose] public section

universe u

noncomputable section

open CategoryTheory Limits Opposite MorphismProperty

namespace AlgebraicGeometry.AffineAnd

variable {Q : ∀ {R S : Type u} [CommRing R] [CommRing S], (R →+* S) → Prop}
  (P : MorphismProperty Scheme.{u}) [HasAffineProperty P (affineAnd Q)]

lemma isStableUnderCobaseChange_toMorphismProperty [P.IsStableUnderBaseChange]
    (hQi : RingHom.RespectsIso Q) :
    (RingHom.toMorphismProperty Q).IsStableUnderCobaseChange where
  of_isPushout {_ _ _ _ _ _ _ _} h hf := by
    have hP : HasAffineProperty P (affineAnd Q) := inferInstance
    exact (hP.SpecMap_iff_of_affineAnd hQi _).mp
      (P.of_isPullback (isPullback_SpecMap_of_isPushout _ _ _ _ h).flip
        ((hP.SpecMap_iff_of_affineAnd hQi _).mpr hf))

section Affine

variable (S : Scheme.{u}) [IsAffine S]

variable {P S} in
lemma isAffine_and_appTop (X : P.Over ⊤ S) : IsAffine X.left ∧ Q X.hom.appTop.hom :=
  (HasAffineProperty.iff_of_isAffine (P := P) (Y := S)).mp X.prop

variable {P S} in
include Q in
lemma isAffine_left (X : P.Over ⊤ S) : IsAffine X.left :=
  (isAffine_and_appTop X).1

variable (Q) in
/-- The global sections functor from schemes over `S` satisfying `P` to `Γ(S, ⊤)`-algebras
satisfying `Q`. -/
@[simps! obj_hom map_right]
def Γ : (P.Over ⊤ S)ᵒᵖ ⥤ (RingHom.toMorphismProperty Q).Under ⊤ Γ(S, ⊤) where
  obj X := MorphismProperty.Under.mk _ X.unop.hom.appTop (isAffine_and_appTop X.unop).2
  map f := MorphismProperty.Under.homMk f.unop.left.appTop <|
    (Scheme.Hom.comp_appTop _ _).symm.trans
      congr(Scheme.Hom.appTop $(MorphismProperty.Over.w f.unop))
  map_id _ := by ext : 1; exact Scheme.Hom.id_appTop
  map_comp _ _ := by ext : 1; exact Scheme.Hom.comp_appTop _ _

instance : (Γ Q P S).Faithful where
  map_injective {X Y} f g h := by
    have := isAffine_left (Q := Q) X.unop
    refine Quiver.Hom.unop_inj (MorphismProperty.Over.Hom.ext ?_)
    exact Scheme.Hom.appTop_bijective_of_isAffine.injective congr($(h).right)

instance : (Γ Q P S).Full where
  map_surjective {X Y} f := by
    have := isAffine_left (Q := Q) X.unop
    obtain ⟨g, hg⟩ := (Scheme.Hom.appTop_bijective_of_isAffine (X := Y.unop.left)
      (Y := X.unop.left)).surjective f.right
    have h : g ≫ X.unop.hom = Y.unop.hom :=
      (Scheme.Hom.appTop_bijective_of_isAffine (X := Y.unop.left) (Y := S)).injective <|
        (Scheme.Hom.comp_appTop _ _).trans <|
          congr(X.unop.hom.appTop ≫ $hg).trans (MorphismProperty.Under.w f)
    exact ⟨(MorphismProperty.Over.homMk g h).op, MorphismProperty.Under.Hom.ext hg⟩

lemma essSurj_Γ (hQi : RingHom.RespectsIso Q) : (Γ Q P S).EssSurj where
  mem_essImage R := by
    obtain ⟨g, hg⟩ := Scheme.Hom.appTop_bijective_of_isAffine.surjective
      (R.hom ≫ (Scheme.ΓSpecIso R.right).inv)
    dsimp at hg
    have := RingHom.toMorphismProperty_respectsIso_iff.mp hQi
    refine ⟨op (.mk ⊤ g ((HasAffineProperty.iff_of_isAffine (P := P)).mpr
      ⟨isAffine_Spec _, ?_⟩)), ⟨MorphismProperty.Under.isoMk (Scheme.ΓSpecIso R.right) ?_⟩⟩
    · change RingHom.toMorphismProperty Q _
      rw [hg, (RingHom.toMorphismProperty Q).cancel_right_of_respectsIso]
      exact R.prop
    · exact congr($hg ≫ _).trans (by simp)

lemma isEquivalence_Γ (hQi : RingHom.RespectsIso Q) : (Γ Q P S).IsEquivalence where
  essSurj := essSurj_Γ P S hQi

variable {S} {T : Scheme.{u}} [IsAffine T] (f : T ⟶ S)

/-- For affine schemes, base change corresponds to the pushout of algebras satisfying `Q`. -/
def pullbackΓIso [P.IsStableUnderBaseChange]
    [(RingHom.toMorphismProperty Q).IsStableUnderCobaseChange] :
    (MorphismProperty.Over.pullback P ⊤ f).op ⋙ Γ Q P T ≅
      Γ Q P S ⋙ MorphismProperty.Under.pushout _ ⊤ f.appTop :=
  NatIso.ofComponents
    (fun X ↦
      haveI := isAffine_left (Q := Q) X.unop
      MorphismProperty.Under.isoMk
        (ΓpullbackIsoPushout (X := X.unop.left) (Y := T) (S := S) X.unop.hom f)
        (appTop_snd_ΓpullbackIsoPushout_hom (X := X.unop.left) (Y := T) (S := S) _ _))
    fun {X Y} g ↦ by
      have := isAffine_left (Q := Q) X.unop
      have := isAffine_left (Q := Q) Y.unop
      ext : 1
      simpa [pullback.map, pushout.map] using!
        ΓpullbackIsoPushout_hom_naturality (X := X.unop.left) (X' := Y.unop.left)
          (S := S) (S' := S) g.unop.left (𝟙 T) (𝟙 S) (by simp) (by simp)

lemma preservesColimitsOfShape_pullback_of_isAffine [P.IsStableUnderBaseChange]
    [(RingHom.toMorphismProperty Q).IsStableUnderCobaseChange] (hQi : RingHom.RespectsIso Q)
    {J : Type*} [Category* J]
    [PreservesLimitsOfShape Jᵒᵖ
      (MorphismProperty.Under.pushout (RingHom.toMorphismProperty Q) ⊤ f.appTop)] :
    PreservesColimitsOfShape J (MorphismProperty.Over.pullback P ⊤ f) :=
  have := isEquivalence_Γ P S hQi
  have := isEquivalence_Γ P T hQi
  have : PreservesLimitsOfShape Jᵒᵖ ((MorphismProperty.Over.pullback P ⊤ f).op ⋙ Γ Q P T) :=
    preservesLimitsOfShape_of_natIso (pullbackΓIso P f).symm
  have : PreservesLimitsOfShape Jᵒᵖ (MorphismProperty.Over.pullback P ⊤ f).op :=
    preservesLimitsOfShape_of_reflects_of_preserves _ (Γ Q P T)
  preservesColimitsOfShape_of_op _ _

end Affine

lemma preservesFiniteColimits_pullback_of_isAffine_of_flat [P.IsStableUnderBaseChange]
    (hQi : RingHom.RespectsIso Q) (hQp : RingHom.HasFiniteProducts Q)
    (hQe : RingHom.HasEqualizers Q) {S T : Scheme.{u}} [IsAffine S] [IsAffine T] (f : T ⟶ S)
    [Flat f] : PreservesFiniteColimits (MorphismProperty.Over.pullback P ⊤ f) where
  preservesFiniteColimits J _ _ := by
    have := isStableUnderCobaseChange_toMorphismProperty P hQi
    have := CommRingCat.Under.preservesFiniteLimits_pushout_of_flat hQi hQp hQe f.appTop
      (HasRingHomProperty.appTop @Flat _ inferInstance)
    exact preservesColimitsOfShape_pullback_of_isAffine P _ hQi

lemma hasFiniteColimits_of_isAffine (hQi : RingHom.RespectsIso Q)
    (hQp : RingHom.HasFiniteProducts Q) (hQe : RingHom.HasEqualizers Q) (S : Scheme.{u})
    [IsAffine S] : HasFiniteColimits (P.Over ⊤ S) where
  out J _ _ := by
    have := isEquivalence_Γ P S hQi
    have := CommRingCat.Under.hasFiniteLimits hQi hQp hQe Γ(S, ⊤)
    have : HasLimitsOfShape Jᵒᵖ (P.Over ⊤ S)ᵒᵖ :=
      Adjunction.hasLimitsOfShape_of_equivalence (Γ Q P S)
    exact hasColimitsOfShape_of_hasLimitsOfShape_op

variable [P.IsStableUnderBaseChange] (hQi : RingHom.RespectsIso Q)
  (hQp : RingHom.HasFiniteProducts Q) (hQe : RingHom.HasEqualizers Q)

include hQi hQp hQe

lemma preservesColimitsOfShape_pullback_trans {S : Scheme.{u}} {J : Type} [SmallCategory J]
    [FinCategory J] {U V : S.directedAffineCover.I₀} (hUV : U ⟶ V) :
    PreservesColimitsOfShape J
      (MorphismProperty.Over.pullback P ⊤ (Scheme.Cover.trans S.directedAffineCover hUV)) :=
  have := preservesFiniteColimits_pullback_of_isAffine_of_flat P hQi hQp hQe
    (Scheme.Cover.trans S.directedAffineCover hUV)
  inferInstance

lemma hasFiniteColimits (S : Scheme.{u}) : HasFiniteColimits (P.Over ⊤ S) where
  out J _ _ :=
    have (U : S.directedAffineCover.I₀) :=
      hasFiniteColimits_of_isAffine P hQi hQp hQe (S.directedAffineCover.X U)
    have {U V : S.directedAffineCover.I₀} (hUV : U ⟶ V) :=
      preservesColimitsOfShape_pullback_trans P hQi hQp hQe (J := J) hUV
    ⟨fun D ↦ Scheme.Cover.hasColimit_of_locallyDirected D S.directedAffineCover⟩

lemma preservesFiniteColimits_pullback_of_isOpenImmersion {S T : Scheme.{u}} [IsAffine T]
    (f : T ⟶ S) [IsOpenImmersion f] :
    PreservesFiniteColimits (MorphismProperty.Over.pullback P ⊤ f) where
  preservesFiniteColimits J _ _ := by
    have hf : IsAffine f.opensRange := isAffineOpen_opensRange f
    have (U : S.directedAffineCover.I₀) :=
      hasFiniteColimits_of_isAffine P hQi hQp hQe (S.directedAffineCover.X U)
    have {U V : S.directedAffineCover.I₀} (hUV : U ⟶ V) :=
      preservesColimitsOfShape_pullback_trans P hQi hQp hQe (J := J) hUV
    have : PreservesColimitsOfShape J (MorphismProperty.Over.pullback P ⊤ f.opensRange.ι) :=
      ⟨fun {D} ↦ Scheme.Cover.preservesColimit_pullback_of_locallyDirected D S.directedAffineCover
        ⟨f.opensRange, hf⟩⟩
    have := preservesFiniteColimits_pullback_of_isAffine_of_flat P hQi hQp hQe f.isoOpensRange.hom
    exact preservesColimitsOfShape_of_natIso
      (MorphismProperty.Over.pullbackComp f.isoOpensRange.hom f.opensRange.ι f (by simp)).symm

/-- If moreover equalizers of `Q`-algebras are stable under base change, base change along any
morphism preserves finite colimits. -/
theorem preservesFiniteColimits_pullback (hQse : RingHom.HasStableEqualizers Q) {S T : Scheme.{u}}
    (f : T ⟶ S) : PreservesFiniteColimits (MorphismProperty.Over.pullback P ⊤ f) where
  preservesFiniteColimits J _ _ := by
    let 𝒰 : T.OpenCover := (Scheme.OpenCover.affineRefinement (S.affineCover.pullback₁ f)).openCover
    have := hasFiniteColimits P hQi hQp hQe T
    have (i : 𝒰.I₀) : IsAffine (𝒰.X i) := isAffine_Spec _
    have (i : 𝒰.I₀) := preservesFiniteColimits_pullback_of_isOpenImmersion P hQi hQp hQe (𝒰.f i)
    refine ⟨fun {D} ↦ ⟨fun {c} hc ↦ ⟨Scheme.Cover.isColimitOfOpenCover 𝒰 _ fun i ↦ ?_⟩⟩⟩
    let g : 𝒰.X i ⟶ S.affineCover.X i.1 :=
      (Scheme.OpenCover.fromAffineRefinement (S.affineCover.pullback₁ f)).h₀ i ≫ pullback.snd _ _
    have h : 𝒰.f i ≫ f = g ≫ S.affineCover.f i.1 := by
      have h2 := (Scheme.OpenCover.fromAffineRefinement (S.affineCover.pullback₁ f)).w₀ i
      exact congr($h2.symm ≫ f).trans ((Category.assoc _ _ _).trans
        (congr(_ ≫ $pullback.condition).trans (Category.assoc _ _ _).symm))
    have : IsAffine (S.affineCover.X i.1) := isAffine_Spec _
    have : IsOpenImmersion (S.affineCover.f i.1) := S.affineCover.map_prop _
    have := preservesFiniteColimits_pullback_of_isOpenImmersion P hQi hQp hQe (S.affineCover.f i.1)
    have := isStableUnderCobaseChange_toMorphismProperty P hQi
    have := hQse.preservesFiniteLimits_pushout hQi hQp hQe g.appTop
    have : PreservesColimitsOfShape J (MorphismProperty.Over.pullback P ⊤ g) :=
      preservesColimitsOfShape_pullback_of_isAffine P g hQi
    have : PreservesColimitsOfShape J
        (MorphismProperty.Over.pullback P ⊤ f ⋙ MorphismProperty.Over.pullback P ⊤ (𝒰.f i)) :=
      preservesColimitsOfShape_of_natIso
        ((MorphismProperty.Over.pullbackComp g (S.affineCover.f i.1) (𝒰.f i ≫ f) h).symm ≪≫
          MorphismProperty.Over.pullbackComp (𝒰.f i) f)
    exact isColimitOfPreserves
      (MorphismProperty.Over.pullback P ⊤ f ⋙ MorphismProperty.Over.pullback P ⊤ (𝒰.f i)) hc

end AlgebraicGeometry.AffineAnd
