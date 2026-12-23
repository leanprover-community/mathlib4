/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.FiniteEtale.Field
public import Mathlib.AlgebraicGeometry.FiniteEtale.PreGalois
public import Mathlib.AlgebraicGeometry.ResidueField

import Mathlib.AlgebraicGeometry.Morphisms.FlatRank

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X Y : Scheme.{u}}

instance (g : Y ⟶ X) [Nonempty Y] [PreconnectedSpace X] : (pullback g).ReflectsIsomorphisms where
  reflects {A B} f hf := by
    let p : B.left ⟶ X := B.hom
    let q : A.left ⟶ X := A.hom
    let f' : Limits.pullback q g ⟶ Limits.pullback p g := ((pullback g).map f).left
    have : IsIso f' :=
      inferInstanceAs <| IsIso ((forget Y ⋙ Over.forget Y).map ((pullback g).map f))
    have hf' : f' ≫ pullback.snd p g = pullback.snd q g := pullback.lift_snd _ _ _
    have hfp : f.left ≫ p = q := MorphismProperty.Over.w f
    have h : IsPullback f' (pullback.fst q g) (pullback.fst p g) f.left :=
      .of_right (by rw [hf', hfp]; exact (IsPullback.of_hasPullback q g).flip)
        (pullback.lift_fst _ _ _) (IsPullback.of_hasPullback p g).flip
    have : IsIso ((forget X ⋙ Over.forget X).map f) :=
      isIso_of_isPullback_of_isIso (f := f.left) h.flip (.of_hasPullback p g)
        B.hom.isOpenMap B.hom.isClosedMap
    exact isIso_of_reflects_iso f (forget X ⋙ Over.forget X)

section Fiber

variable {Ω : Type u} [Field Ω] (ξ : Spec (.of Ω) ⟶ X)

/-- The fiber functor at a point `ξ : Spec Ω ⟶ X` sends a finite étale scheme `Y` over `X` to the
finite set of points of the base change of `Y` along `ξ`. -/
@[simps! obj map]
def fiber : X.FiniteEtale ⥤ FintypeCat.{u} :=
  pullback ξ ⋙ points Ω

open PreGaloisCategory

variable [IsSepClosed Ω]

instance : PreservesFiniteLimits (fiber ξ) :=
  comp_preservesFiniteLimits _ _

instance : PreservesFiniteColimits (fiber ξ) :=
  comp_preservesFiniteColimits _ _

instance fiberFunctor [ConnectedSpace X] : FiberFunctor (fiber ξ) where
  preservesQuotientsByFiniteGroups G _ _ := by
    obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
    exact preservesColimitsOfShape_of_equiv e.toSingleObjEquiv.symm _
  reflectsIsos := inferInstanceAs (pullback ξ ⋙ points Ω).ReflectsIsomorphisms

end Fiber

instance galoisCategory [ConnectedSpace X] : GaloisCategory X.FiniteEtale where
  hasFiberFunctor := by
    let x : X := Classical.arbitrary X
    exact ⟨fiber (Spec.map (CommRingCat.ofHom (algebraMap (X.residueField x)
      (AlgebraicClosure (X.residueField x)))) ≫ X.fromSpecResidueField x), inferInstance⟩

end AlgebraicGeometry.Scheme.FiniteEtale
