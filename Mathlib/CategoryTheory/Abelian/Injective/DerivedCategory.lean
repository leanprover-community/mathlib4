/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.Plus
public import Mathlib.Algebra.Homology.HomotopyCategory.KInjective
public import Mathlib.CategoryTheory.Abelian.Injective.Extend

/-!
# ...

-/

public section

universe w v u

open CategoryTheory Limits CochainComplex HomComplex Abelian Localization

namespace CategoryTheory.InjectiveResolution

variable {C : Type u} [Category.{v} C] [Abelian C] [HasDerivedCategory.{w} C]
  {X : C} (R : InjectiveResolution X) {n : ℕ}

instance : R.cochainComplex.IsKInjective := isKInjective_of_injective _ 0

noncomputable abbrev cochainComplexPlus : CochainComplex.Plus C :=
  ⟨R.cochainComplex, ⟨0, inferInstance⟩⟩

@[expose, simps! hom]
noncomputable def isoQObjCochainComplex :
    DerivedCategory.Q.obj ((singleFunctor C 0).obj X) ≅
    DerivedCategory.Q.obj R.cochainComplex :=
  asIso (DerivedCategory.Q.map R.ι')

@[expose, simps!]
noncomputable def isoQObjCochainComplexPlus :
    (DerivedCategory.Plus.singleFunctor C 0).obj X ≅
      DerivedCategory.Plus.Q.obj R.cochainComplexPlus :=
  ObjectProperty.isoMk _
    ((DerivedCategory.Plus.singleFunctorιIso C 0).app X ≪≫
      (DerivedCategory.singleFunctorIsoCompQ C 0).app X ≪≫
      R.isoQObjCochainComplex)

end CategoryTheory.InjectiveResolution
