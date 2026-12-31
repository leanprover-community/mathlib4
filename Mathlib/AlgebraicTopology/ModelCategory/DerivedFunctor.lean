/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureCofibrant
public import Mathlib.AlgebraicTopology.ModelCategory.DerivabilityStructureFibrant
public import Mathlib.AlgebraicTopology.ModelCategory.HomotopyCategory
public import Mathlib.AlgebraicTopology.ModelCategory.PreservesWeakEquivalences
public import Mathlib.CategoryTheory.Localization.DerivabilityStructure.Derives

/-!
# Derived functors

In this file, we show that functors which preserves weak equivalences between
cofibrant objects have a left derived functor, and functors which preserves
weak equivalences between fibrant objects have a right derived functor.

-/

public section

open CategoryTheory HomotopicalAlgebra

namespace HomotopicalAlgebra

variable {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
  [ModelCategory C₁] [CategoryWithWeakEquivalences C₂]
  (F : C₁ ⥤ C₂) (L₁ : C₁ ⥤ D₁) [L₁.IsHomotopyCategory] (L₂ : C₂ ⥤ D₂) [L₂.IsHomotopyCategory]

namespace CofibrantObject.localizerMorphism

variable [F.PreservesWeakEquivalencesBetweenCofibrant]

lemma derives : (CofibrantObject.localizerMorphism C₁).Derives (F ⋙ L₂) :=
  fun _ _ _ hf ↦ Localization.inverts L₂ (weakEquivalences _) _ (by
    dsimp
    simp only [← weakEquivalence_iff] at hf ⊢
    infer_instance)

instance : (F ⋙ L₂).HasPointwiseLeftDerivedFunctor (weakEquivalences C₁) :=
  (CofibrantObject.localizerMorphism.derives F L₂).hasPointwiseLeftDerivedFunctor

instance {F' : D₁ ⥤ D₂} (α : L₁ ⋙ F' ⟶ F ⋙ L₂) [F'.IsLeftDerivedFunctor α (weakEquivalences C₁)]
    (X₁ : C₁) [IsCofibrant X₁] : IsIso (α.app X₁) :=
  (CofibrantObject.localizerMorphism.derives F L₂).isIso' α (.mk X₁)

end CofibrantObject.localizerMorphism

namespace FibrantObject.localizerMorphism

variable [F.PreservesWeakEquivalencesBetweenFibrant]

lemma derives : (FibrantObject.localizerMorphism C₁).Derives (F ⋙ L₂) :=
  fun _ _ _ hf ↦ Localization.inverts L₂ (weakEquivalences _) _ (by
    dsimp
    simp only [← weakEquivalence_iff] at hf ⊢
    infer_instance)

instance : (F ⋙ L₂).HasPointwiseRightDerivedFunctor (weakEquivalences C₁) :=
  (FibrantObject.localizerMorphism.derives F L₂).hasPointwiseRightDerivedFunctor

instance {F' : D₁ ⥤ D₂} (α : F ⋙ L₂ ⟶ L₁ ⋙ F') [F'.IsRightDerivedFunctor α (weakEquivalences C₁)]
    (X₁ : C₁) [IsFibrant X₁] : IsIso (α.app X₁) :=
  (FibrantObject.localizerMorphism.derives F L₂).isIso_of_isRightDerivedFunctor α (.mk X₁)

end FibrantObject.localizerMorphism

end HomotopicalAlgebra
