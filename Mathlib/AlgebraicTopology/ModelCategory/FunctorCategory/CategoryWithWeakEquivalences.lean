/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.CategoryWithCofibrations
public import Mathlib.AlgebraicTopology.ModelCategory.HomotopyCategory
public import Mathlib.CategoryTheory.Localization.FunctorCategory
public import Mathlib.CategoryTheory.MorphismProperty.Retract

/-!
# Weak equivalences in functor categories

If `C` is a category endowed with a notion of weak equivalences,
we define a notion of weak equivalence on functor categories `J ⥤ C`.

-/

public section

open CategoryTheory

namespace HomotopicalAlgebra

variable (J C : Type*) [Category* J] [Category* C]

namespace FunctorCategory

variable [CategoryWithWeakEquivalences C]

/-- If `C` has a notion of weak equivalences, weak equivalences in `J ⥤ C`
are defined to be the morphisms `f : F₁ ⟶ F₂` such that for any `j : J`,
the morphism `f.app j : F₁.obj j ⟶ F₂.obj j` is a weak equivalence. -/
instance categoryWithWeakEquivalences :
    CategoryWithWeakEquivalences (J ⥤ C) where
  weakEquivalences := (weakEquivalences C).functorCategory J

lemma weakEquivalences_eq :
    weakEquivalences (J ⥤ C) = (weakEquivalences C).functorCategory J := rfl

variable {J C} in
lemma weakEquivalence_iff {F₁ F₂ : J ⥤ C} (f : F₁ ⟶ F₂) :
    WeakEquivalence f ↔ ∀ j, WeakEquivalence (f.app j) := by
  simp [HomotopicalAlgebra.weakEquivalence_iff, weakEquivalences_eq]

instance {F₁ F₂ : J ⥤ C} (f : F₁ ⟶ F₂) [WeakEquivalence f] (j : J) :
    WeakEquivalence (f.app j) :=
  (weakEquivalence_iff f).1 inferInstance j

instance [(weakEquivalences C).ContainsIdentities] :
    (weakEquivalences (J ⥤ C)).ContainsIdentities := by
  rw [weakEquivalences_eq]
  infer_instance

instance [(weakEquivalences C).IsStableUnderComposition] :
    (weakEquivalences (J ⥤ C)).IsStableUnderComposition := by
  rw [weakEquivalences_eq]
  infer_instance

instance [(weakEquivalences C).IsMultiplicative] :
    (weakEquivalences (J ⥤ C)).IsMultiplicative := by
  rw [weakEquivalences_eq]
  infer_instance

instance [(weakEquivalences C).IsStableUnderRetracts] :
    (weakEquivalences (J ⥤ C)).IsStableUnderRetracts := by
  rw [weakEquivalences_eq]
  infer_instance

instance [(weakEquivalences C).HasTwoOutOfThreeProperty] :
    (weakEquivalences (J ⥤ C)).HasTwoOutOfThreeProperty:= by
  rw [weakEquivalences_eq]
  infer_instance

instance [(weakEquivalences C).RespectsIso]
    {J' D : Type*} [Category* J'] [Category* D] (F : J ⥤ J') [F.IsEquivalence]
    (L : (J ⥤ C) ⥤ D) [h : L.IsHomotopyCategory] :
    ((Functor.whiskeringLeft _ _ C).obj F ⋙ L).IsHomotopyCategory := by
  simp only [Functor.IsHomotopyCategory, weakEquivalences_eq] at h ⊢
  infer_instance

instance {D : Type*} [Category* D] (L : (J ⥤ C) ⥤ D) [L.IsHomotopyCategory] :
    L.IsLocalization ((weakEquivalences C).functorCategory _) := by
  simp only [← weakEquivalences_eq]
  infer_instance

end FunctorCategory

end HomotopicalAlgebra
