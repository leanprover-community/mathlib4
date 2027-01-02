/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.Basic
public import Mathlib.AlgebraicTopology.ModelCategory.FunctorCategory.CategoryWithWeakEquivalences
public import Mathlib.AlgebraicTopology.ModelCategory.JoyalTrick

import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# The projective model structure

If `C` is a model category and `J` a category, we introduce a typeclass
`FunctorCategory.HasProjectiveModelStructure J C` which allows to construct
a model category structure on `J ⥤ C` with projective fibrations and weak-equivalences
(defined objectwise), while cofibrations are defined by using the left lifting property
with respect to trivial fibrations. The assumptions in
`FunctorCategory.HasProjectiveModelStructure` only consist of the two factorization
axioms for this structure.

-/

public section

open CategoryTheory Limits

namespace HomotopicalAlgebra

namespace FunctorCategory

variable (J C : Type*) [Category* J] [Category* C]

namespace projectiveModelStructure

section

variable [CategoryWithFibrations C]

/-- For the projective model structure on `J ⥤ C`, a morphism `p : F₁ ⟶ F₂` is
a fibration (i.e. a projective fibration) iff for any `j : J`, the morphism
`p.app j : F₁.obj j ⟶ F₂.obj j` is a fibration in `C`.  -/
scoped instance categoryWithFibrations :
    CategoryWithFibrations (J ⥤ C) where
  fibrations := (fibrations C).functorCategory J

lemma fibrations_eq :
    fibrations (J ⥤ C) = (fibrations C).functorCategory J := rfl

variable {J C} in
lemma fibration_iff {F₁ F₂ : J ⥤ C} (f : F₁ ⟶ F₂) :
    Fibration f ↔ ∀ j, Fibration (f.app j) := by
  simp [HomotopicalAlgebra.fibration_iff, fibrations_eq]

instance [(fibrations C).ContainsIdentities] :
    (fibrations (J ⥤ C)).ContainsIdentities := by
  rw [fibrations_eq]
  infer_instance

instance [(fibrations C).IsStableUnderComposition] :
    (fibrations (J ⥤ C)).IsStableUnderComposition := by
  rw [fibrations_eq]
  infer_instance

instance [(fibrations C).IsMultiplicative] :
    (fibrations (J ⥤ C)).IsMultiplicative := by
  rw [fibrations_eq]
  infer_instance

instance [(fibrations C).IsStableUnderRetracts] :
    (fibrations (J ⥤ C)).IsStableUnderRetracts := by
  rw [fibrations_eq]
  infer_instance

instance [(fibrations C).IsStableUnderBaseChange] [HasPullbacks C] :
    (fibrations (J ⥤ C)).IsStableUnderBaseChange := by
  rw [fibrations_eq]
  infer_instance

lemma trivialFibrations_eq [CategoryWithWeakEquivalences C] :
    trivialFibrations (J ⥤ C) = (trivialFibrations C).functorCategory J := by
  simp only [HomotopicalAlgebra.trivialFibrations,
    fibrations_eq, weakEquivalences_eq, MorphismProperty.functorCategory_inf]

instance {F₁ F₂ : J ⥤ C} (f : F₁ ⟶ F₂) [Fibration f] (j : J) :
    Fibration (f.app j) :=
  (fibration_iff f).1 inferInstance j

end

section

variable [CategoryWithFibrations C] [CategoryWithWeakEquivalences C]

/-- For the projective model structure on `J ⥤ C`, a cofibration is a
morphism that has the left lifting property with respect to projective
trivial fibrations. -/
scoped instance : CategoryWithCofibrations (J ⥤ C) where
  cofibrations := (trivialFibrations (J ⥤ C)).llp

lemma cofibrations_eq :
    cofibrations (J ⥤ C) = (trivialFibrations (J ⥤ C)).llp := rfl

instance : (cofibrations (J ⥤ C)).IsStableUnderRetracts := by
  rw [cofibrations_eq]
  infer_instance

variable {J C} in
lemma cofibration_iff {F₁ F₂ : J ⥤ C} (i : F₁ ⟶ F₂) :
    Cofibration i ↔ ∀ ⦃G₁ G₂ : J ⥤ C⦄ (p : G₁ ⟶ G₂) [Fibration p] [WeakEquivalence p],
      HasLiftingProperty i p := by
  rw [HomotopicalAlgebra.cofibration_iff, cofibrations_eq]
  refine ⟨fun hi _ _ p _ _ ↦ hi _ (mem_trivialFibrations p), fun _ _ _ p ⟨hp₁, hp₂⟩ ↦ ?_⟩
  rw [← HomotopicalAlgebra.fibration_iff] at hp₁
  rw [← HomotopicalAlgebra.weakEquivalence_iff] at hp₂
  infer_instance

variable {J C} in
instance {F₁ F₂ G₁ G₂ : J ⥤ C} (i : F₁ ⟶ F₂) (p : G₁ ⟶ G₂) [hi : Cofibration i]
    [Fibration p] [WeakEquivalence p] :
    HasLiftingProperty i p := by
  rw [cofibration_iff] at hi
  infer_instance

end

variable {J C} in
instance [ModelCategory C] {F₁ F₂ G₁ G₂ : J ⥤ C} (i : F₁ ⟶ F₂) (p : G₁ ⟶ G₂) [hi : Cofibration i]
    [Fibration p] [WeakEquivalence p] :
    HasLiftingProperty i p := inferInstance

end projectiveModelStructure

open projectiveModelStructure

/-- If `C` is a model category and `J` a category, this typeclass asserts the factorization
axioms for the (candidate) projective model category structure on `J ⥤ C`. -/
class HasProjectiveModelStructure [ModelCategory C] : Prop where
  cm5a : (trivialCofibrations (J ⥤ C)).HasFactorization (fibrations (J ⥤ C)) := by infer_instance
  cm5b : (cofibrations (J ⥤ C)).HasFactorization (trivialFibrations (J ⥤ C)) := by infer_instance

namespace HasProjectiveModelStructure

attribute [instance] cm5a cm5b

variable {J C} in
lemma mk' [ModelCategory C] (cof trivCof : MorphismProperty (J ⥤ C))
    (h : trivCof ≤ cof ⊓ weakEquivalences _)
    (_ : cof.IsWeakFactorizationSystem (trivialFibrations _) := by infer_instance)
    (_ : trivCof.IsWeakFactorizationSystem (fibrations _) := by infer_instance) :
    HasProjectiveModelStructure J C where
  cm5a := by
    have : trivCof ≤ trivialCofibrations (J ⥤ C) := by
      grw [trivialCofibrations, cofibrations_eq,
        h, cof.llp_eq_of_wfs (trivialFibrations _)]
    exact MorphismProperty.HasFactorization.of_le this le_rfl
  cm5b := by
    rw [cofibrations_eq, cof.llp_eq_of_wfs (trivialFibrations _)]
    infer_instance

end HasProjectiveModelStructure

namespace projectiveModelStructure

/-- If `C` is a model category and `J` is a category such that `HasProjectiveModelStructure J C`,
this is the model category structure on `J ⥤ C` with projective fibrations and weak-equivalences
(defined objectwise), while cofibrations are defined by using the left lifting property
with respect to trivial fibrations. -/
scoped instance modelCategory [ModelCategory C] [HasProjectiveModelStructure J C] :
    ModelCategory (J ⥤ C) where
  cm4a _ _ _ _ _ :=
    ModelCategory.hasLiftingProperty_of_joyalTrickDual
      (fun _ _ _ _ _ ↦ inferInstance) _ _

end projectiveModelStructure

end FunctorCategory

end HomotopicalAlgebra
