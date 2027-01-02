/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# Injective resolutions and the derived category

If `R` is an injective resolution of `X : C`, we introduce an isomorphism
`R.isoQ` in the derived category of `C` between the single complex given
by `X` in degree `0` and the cochain complex `R.cochainComplex`. We also
study a variant `R.isoPlusQ` in the bounded below derived category.

-/

public section

universe w v u

open CategoryTheory Limits CochainComplex HomComplex Abelian Localization

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {X Y : C} (R : InjectiveResolution X) (R' : InjectiveResolution Y) {f : X ⟶ Y}
  (φ : Hom R R' f)

/-- If `R` is an injective resolution of `X : C`, this is the isomorphism in the
derived category of `C` between the single complex given by `X` in degree `0`
and the cochain complex `R.cochainComplex`. -/
@[expose, simps! hom]
noncomputable def isoQ :
    (DerivedCategory.singleFunctor C 0).obj X ≅
    DerivedCategory.Q.obj R.cochainComplex :=
  asIso (DerivedCategory.Q.map R.ι')

/-- If `R` is an injective resolution of `X : C`, this is the isomorphism in the
bounded below derived category of `C` between the single complex given by `X`
in degree `0` and the cochain complex `R.cochainComplexPlus`. -/
@[expose, simps! -isSimp hom_hom inv_hom]
noncomputable def isoPlusQ :
    (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
      DerivedCategory.Plus.Q.obj R.cochainComplexPlus :=
  ObjectProperty.isoMk _
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app X ≪≫ R.isoQ)

@[reassoc]
lemma isoPlusQ_hom : R.isoPlusQ.hom =
  (DerivedCategory.Plus.singleFunctorIso C 0).inv.app _ ≫
    DerivedCategory.Plus.Q.map R.ιPlus := rfl

variable {R R'} in
@[reassoc]
lemma Hom.isoPlusQ_hom_naturality :
    (DerivedCategory.Plus.singleFunctor C 0).map f ≫ R'.isoPlusQ.hom =
      R.isoPlusQ.hom ≫ DerivedCategory.Plus.Q.map φ.homPlus := by
  ext
  dsimp
  simp only [isoPlusQ_hom_hom, Category.assoc,
    dsimp% (DerivedCategory.Plus.singleFunctorιIso C 0).hom.naturality_assoc f,
    DerivedCategory.Plus.Q_map_hom, ← Functor.map_comp]
  simp [← DerivedCategory.Q_map_single_map]

end CategoryTheory.InjectiveResolution
