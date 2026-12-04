module

import Mathlib.CategoryTheory.Limits.Constructions.Countable

open CategoryTheory CategoryTheory.Limits Opposite

universe u v w z

namespace MathlibTest.CountableLimits

variable {C : Type w} [Category.{z} C] (J : Type u) [Category.{v} J] [CountableCategory J]

-- Translating a proof that uses the limits theorem must use its registered colimit dual.
@[to_dual]
private theorem limitsFromProducts [HasCountableProducts C] [HasEqualizers C] :
    HasCountableLimits C :=
  hasCountableLimits_of_hasEqualizers_and_countable_products

example [HasCountableCoproducts C] [HasCoequalizers C] : HasCountableColimits C :=
  colimitsFromCoproducts

example [IsFiltered J] : ∃ F : ℕ ⥤ J, F.Final := IsFiltered.exists_final_functor_nat J

example [IsCofiltered J] : ∃ F : ℕᵒᵖ ⥤ J, F.Initial := IsCofiltered.exists_initial_functor_nat_op J

example [HasFiniteLimits C] [HasLimitsOfShape ℕᵒᵖ C] : HasLimitsOfShape J C := by
  have : HasCountableLimits C := hasCountableLimits_of_hasFiniteLimits_and_hasSequentialLimits
  infer_instance

example [HasFiniteColimits C] [HasColimitsOfShape ℕ C] : HasColimitsOfShape J C := by
  have : HasCountableColimits C :=
    hasCountableColimits_of_hasFiniteColimits_and_hasSequentialColimits
  infer_instance

end MathlibTest.CountableLimits
