/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.CategoryTheory.Localization.HasLocalization

/-!
# ...

-/

public section

universe w v u

open HomotopicalAlgebra CategoryTheory

variable {C D : Type*} [Category* C] [Category* D]

namespace CategoryTheory.Functor

abbrev IsHomotopyCategory [CategoryWithWeakEquivalences C] (L : C ⥤ D) : Prop :=
  L.IsLocalization (weakEquivalences C)

instance [CategoryWithWeakEquivalences C] (L : C ⥤ D) [L.IsHomotopyCategory]
    {X Y : C} (f : X ⟶ Y) [WeakEquivalence f] :
    IsIso (L.map f) :=
  Localization.inverts _ (weakEquivalences C) _ (by rwa [← weakEquivalence_iff])

end CategoryTheory.Functor

namespace HomotopicalAlgebra

variable (C) [CategoryWithWeakEquivalences C]

abbrev HasHomotopyCategory : Type _ :=
  (weakEquivalences C).HasLocalization.{w}

noncomputable abbrev HasHomotopyCategory.standard : HasHomotopyCategory C :=
  MorphismProperty.HasLocalization.standard _

section

variable [HasHomotopyCategory.{w} C]

abbrev HomotopyCategory := (weakEquivalences C).Localization'

variable {C} in
abbrev toHomotopyCategory : C ⥤ HomotopyCategory C := (weakEquivalences C).Q'

end

end HomotopicalAlgebra
