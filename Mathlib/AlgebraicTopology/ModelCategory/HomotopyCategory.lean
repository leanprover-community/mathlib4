/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.CategoryTheory.Localization.HasLocalization

/-!
# The homotopy category of a model category

If `L : C ⥤ D` is a functor from a category equipped with a notion
of weak equivalences, we introduce an abbreviation `L.IsHomotopyCategory`,
for the property (which is a typeclass) that `L` makes `D`
the localized category of `C` with respect to weak equivalences.
We introduce an abbreviation `HasHomotopyCategory.{w} C` for
`(weakEquivalences C).HasLocalization.{w}` which contains the data
of a choice of a homotopy category for `C`. This given homotopy category
can be accessed as `HomotopyCategory C`.


-/

public section

universe w v u

open HomotopicalAlgebra CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

namespace CategoryTheory.Functor

/-- If `C` is a category with weak equivalences and `L : C ⥤ D` is a functor,
this is the property that `L` makes `D` the localized cactegory of `C`
with respect to weak equivalences. -/
abbrev IsHomotopyCategory [CategoryWithWeakEquivalences C] (L : C ⥤ D) : Prop :=
  L.IsLocalization (weakEquivalences C)

lemma isHomotopyCategory_iff [CategoryWithWeakEquivalences C] (L : C ⥤ D) :
    L.IsHomotopyCategory ↔ L.IsLocalization (weakEquivalences C) := Iff.rfl

instance [CategoryWithWeakEquivalences C] (L : C ⥤ D) [L.IsHomotopyCategory]
    {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    IsIso (L.map f) :=
  Localization.inverts _ (weakEquivalences C) _ (by rwa [← weakEquivalence_iff])

end CategoryTheory.Functor

namespace HomotopicalAlgebra

variable (C) [CategoryWithWeakEquivalences C]

/-- The data of a homotopy category with a given universe
for the morphisms. -/
abbrev HasHomotopyCategory : Type _ :=
  (weakEquivalences C).HasLocalization.{w}

/-- If a category `C : Type u` (with `[Category.{v} C]`) has a notion of
weak equivalences, this is the homotopy category of `C` obtained as
the constructed localized category of `C` with respect to weak equivalences.
The morphisms in this localized category are in `Type (max u v)`. -/
noncomputable abbrev HasHomotopyCategory.standard : HasHomotopyCategory C :=
  MorphismProperty.HasLocalization.standard _

section

variable [HasHomotopyCategory.{w} C]

/-- If `C` is a category with weak equivalences and a `HasHomotopyCategory C` has
been set up, this is the homotopy category of `C` given by that instance.-/
abbrev HomotopyCategory := (weakEquivalences C).Localization'

variable {C} in
/-- The localization functor `C ⥤ HomotopyCategory C` when a category `C`
with weak equivalences is endowed with a `HasHomotopyCategory` instance. -/
abbrev toHomotopyCategory : C ⥤ HomotopyCategory C := (weakEquivalences C).Q'

end

end HomotopicalAlgebra
