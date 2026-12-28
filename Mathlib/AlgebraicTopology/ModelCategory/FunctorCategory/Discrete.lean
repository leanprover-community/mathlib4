/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.AlgebraicTopology.ModelCategory.FunctorCategory.Projective
public import Mathlib.CategoryTheory.LiftingProperties.Discrete

import Mathlib.CategoryTheory.Limits.FunctorCategory.Finite

/-!
# The (projective) model structure on `Discrete T ⥤ C`

If `C` is a model category and `T` a type, we show that
`HasProjectiveModelStructure (Discrete T) C` hold, i.e. we can
define a model category structure on `Discrete T ⥤ C` such
that cofibrations, fibrations and weak equivalences are defined
objectwise. This is mostly introduced so as to demonstrate the API
for `HasProjectiveModelStructure` as in this case, it would be
advisable to consider the model structure on the
Pi-category `T → C` (TODO) instead.

-/

public section

open CategoryTheory Limits

namespace HomotopicalAlgebra.FunctorCategory

variable (C : Type*) [Category* C] [ModelCategory C] (T : Type*)

variable {C T} in
lemma weakEquivalence_discrete_iff {F₁ F₂ : Discrete T ⥤ C} (f : F₁ ⟶ F₂) :
    WeakEquivalence f ↔ ∀ (t : T), WeakEquivalence (f.app (.mk t)) := by
  simp [weakEquivalence_iff]

namespace projectiveModelStructure

variable {C T} in
lemma fibration_discrete_iff {F₁ F₂ : Discrete T ⥤ C} (f : F₁ ⟶ F₂) :
    Fibration f ↔ ∀ (t : T), Fibration (f.app (.mk t)) := by
  simp [fibration_iff]

instance : ((cofibrations C).functorCategory (Discrete T)).HasFactorization
    (trivialFibrations (Discrete T ⥤ C)) := by
  rw [trivialFibrations_eq]
  infer_instance

instance : ((trivialCofibrations C).functorCategory (Discrete T)).HasFactorization
    (fibrations (Discrete T ⥤ C)) := by
  rw [fibrations_eq]
  infer_instance

instance : ((cofibrations C).functorCategory (Discrete T)).IsWeakFactorizationSystem
    (trivialFibrations _) :=
  .mk' _ _ (fun i p hi hp ↦ HasLiftingProperty.discrete (fun t ↦ by
    simp only [MorphismProperty.functorCategory_iff, Discrete.forall,
      ← HomotopicalAlgebra.cofibration_iff, mem_trivialFibrations_iff] at hi hp
    obtain ⟨_ ,_⟩ := hp
    infer_instance))

instance : ((trivialCofibrations C).functorCategory (Discrete T)).IsWeakFactorizationSystem
    (fibrations _) :=
  .mk' _ _ (fun i p hi hp ↦ HasLiftingProperty.discrete (fun t ↦ by
    simp only [MorphismProperty.functorCategory_iff, Discrete.forall,
      mem_trivialCofibrations_iff, ← HomotopicalAlgebra.fibration_iff] at hi hp
    have := (hi t).1
    have := (hi t).2
    infer_instance))

instance : HasProjectiveModelStructure (Discrete T) C :=
  .mk' ((cofibrations C).functorCategory _) ((trivialCofibrations C).functorCategory _)
    (by simp [weakEquivalences_eq, trivialCofibrations, MorphismProperty.functorCategory_inf])

example : ModelCategory (Discrete T ⥤ C) := inferInstance

lemma cofibrations_discrete_eq :
    cofibrations (Discrete T ⥤ C) = (cofibrations C).functorCategory _ :=
  ModelCategory.cofibrations_eq_of_wfs ..

lemma trivialCofibrations_discrete_eq :
    trivialCofibrations (Discrete T ⥤ C) = (trivialCofibrations C).functorCategory _ :=
  ModelCategory.trivialCofibrations_eq_of_wfs ..

variable {C T} in
lemma cofibration_discrete_iff {F₁ F₂ : Discrete T ⥤ C} (f : F₁ ⟶ F₂) :
    Cofibration f ↔ ∀ (t : T), Cofibration (f.app (.mk t)) := by
  simp [HomotopicalAlgebra.cofibration_iff, cofibrations_discrete_eq]

end projectiveModelStructure

end HomotopicalAlgebra.FunctorCategory
