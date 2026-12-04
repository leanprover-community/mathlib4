/-
Copyright (c) 2026 Vinicius de Padua. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vinicius de Padua
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Countable
public import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Presentable.Directed

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Constructing countable limits and colimits

We prove that:
* every filtered (resp. cofiltered) category admits a final (resp. initial) functor from a filtered
  (resp. cofiltered) preorder (`IsFiltered.preorder_of_filtered` and
  `IsCofiltered.preorder_of_cofiltered`), and if the category is countable then the preorder can be
  chosen to be countable (`IsFiltered.preorder_of_filtered_countable` and
  `IsCofiltered.preorder_of_cofiltered_countable`);
* a countable filtered category admits a final functor from `ℕ`
  (`IsFiltered.exists_final_functor_nat`), and dually a countable cofiltered category admits an
  initial functor from `ℕᵒᵖ` (`IsCofiltered.exists_initial_functor_nat_op`);
* all filtered colimits (resp. cofiltered limits) over countable categories exist whenever
  sequential colimits (resp. limits) exist (`hasFilteredCountableColimits_of_hasSequentialColimits`
  and `hasCofilteredCountableLimits_of_hasSequentialLimits`);
* a category has all countable limits (resp. colimits) if it has all finite limits (resp. colimits)
  and all sequential limits (resp. colimits), see
  `hasCountableLimits_of_hasFiniteLimits_and_hasSequentialLimits` and
  `hasCountableColimits_of_hasFiniteColimits_and_hasSequentialColimits`.
-/

@[expose] public section

open CategoryTheory Opposite CountableCategory

namespace CategoryTheory

universe v u

/-- If `J` is a filtered category with countably many objects and morphisms, then there exists
a countable nonempty directed partially ordered type `α` and a final functor `F : α ⥤ J`. -/
lemma IsFiltered.exists_directed_countable
    (J : Type u) [Category.{v} J] [IsFiltered J]
    [Countable J] [∀ i j : J, Countable (i ⟶ j)] :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Countable α)
      (_ : IsDirected α (· ≤ ·)) (_ : Nonempty α) (F : α ⥤ J), F.Final := by
  have : CountableCategory J := ⟨inferInstance, inferInstance⟩
  have : IsFiltered (HomAsType J) := IsFiltered.of_equivalence (homAsTypeEquiv J).symm
  obtain ⟨α, _, _, _, _, F, _⟩ := IsFiltered.exists_directed_countable_of_small (HomAsType J)
  exact ⟨α, _, inferInstance, inferInstance, inferInstance, F ⋙ (homAsTypeEquiv J).functor,
    inferInstance⟩

/-- If `J` is a cofiltered category with countably many objects and morphisms, then there exists
a countable nonempty codirected partially ordered type `α` and an initial functor `F : α ⥤ J`. -/
lemma IsCofiltered.exists_codirected_countable
    (J : Type u) [Category.{v} J] [IsCofiltered J]
    [Countable J] [∀ i j : J, Countable (i ⟶ j)] :
    ∃ (α : Type) (_ : PartialOrder α) (_ : Countable α)
      (_ : IsCodirectedOrder α) (_ : Nonempty α) (F : α ⥤ J), F.Initial := by
  have : CountableCategory J := ⟨inferInstance, inferInstance⟩
  obtain ⟨α, _, _, _, _, F, _⟩ := IsFiltered.exists_directed_countable Jᵒᵖ
  exact ⟨αᵒᵈ, _, inferInstanceAs (Countable α), inferInstance, inferInstance,
    (orderDualEquivalence α).functor ⋙ F.leftOp, inferInstance⟩

namespace Limits

namespace IsFiltered

/-- Any filtered category admits a final functor from a filtered preorder. -/
@[stacks 0032]
theorem preorder_of_filtered (J : Type u) [Category.{v} J] [IsFiltered J] :
    ∃ (I : Type max u v) (_ : Preorder I) (_ : IsFiltered I) (F : I ⥤ J), F.Final := by
  obtain ⟨I, _, _, _, F, _⟩ := CategoryTheory.IsFiltered.exists_directed (AsSmall.{max u v} J)
  exact ⟨I, inferInstance, inferInstance, F ⋙ AsSmall.equiv.inverse, inferInstance⟩

/-- Any countable filtered category admits a final functor from a countable filtered preorder. -/
theorem preorder_of_filtered_countable
    (J : Type u) [Category.{v} J] [IsFiltered J] [CountableCategory J] :
    ∃ (I : Type) (_ : Preorder I) (_ : Countable I) (_ : IsFiltered I) (F : I ⥤ J), F.Final := by
  obtain ⟨I, _, _, _, _, F, _⟩ := CategoryTheory.IsFiltered.exists_directed_countable J
  exact ⟨I, inferInstance, inferInstance, inferInstance, F, inferInstance⟩

/-- A countable filtered category admits a final functor from `ℕ`. -/
theorem exists_final_functor_nat
    (J : Type u) [Category.{v} J] [IsFiltered J] [CountableCategory J] :
    ∃ F : ℕ ⥤ J, F.Final := by
  obtain ⟨I, _, _, _, F, _⟩ := preorder_of_filtered_countable J
  exact ⟨sequentialFunctor I ⋙ F, inferInstance⟩

end IsFiltered

namespace IsCofiltered

/-- Any cofiltered category admits an initial functor from a cofiltered preorder. -/
@[stacks 0032]
theorem preorder_of_cofiltered (J : Type u) [Category.{v} J] [IsCofiltered J] :
    ∃ (I : Type max u v) (_ : Preorder I) (_ : IsCofiltered I) (F : I ⥤ J), F.Initial := by
  obtain ⟨I, _, _, _, F, _⟩ := CategoryTheory.IsCofiltered.exists_codirected (AsSmall.{max u v} J)
  exact ⟨I, inferInstance, inferInstance, F ⋙ AsSmall.equiv.inverse, inferInstance⟩

/-- Any countable cofiltered category admits an initial functor from a countable cofiltered
preorder. -/
theorem preorder_of_cofiltered_countable
    (J : Type u) [Category.{v} J] [IsCofiltered J] [CountableCategory J] :
    ∃ (I : Type) (_ : Preorder I) (_ : Countable I) (_ : IsCofiltered I) (F : I ⥤ J),
      F.Initial := by
  obtain ⟨I, _, _, _, _, F, _⟩ := CategoryTheory.IsCofiltered.exists_codirected_countable J
  exact ⟨I, inferInstance, inferInstance, inferInstance, F, inferInstance⟩

/-- A countable cofiltered category admits an initial functor from `ℕᵒᵖ`. -/
theorem exists_initial_functor_nat_op
    (J : Type u) [Category.{v} J] [IsCofiltered J] [CountableCategory J] :
    ∃ F : ℕᵒᵖ ⥤ J, F.Initial := by
  obtain ⟨I, _, _, _, F, _⟩ := preorder_of_cofiltered_countable J
  exact ⟨sequentialFunctor I ⋙ F, inferInstance⟩

end IsCofiltered

variable {C : Type*} [Category* C]

/-- A category with sequential colimits has all countable filtered colimits. -/
theorem hasFilteredCountableColimits_of_hasSequentialColimits [HasColimitsOfShape ℕ C]
    (J : Type*) [Category* J] [IsFiltered J] [CountableCategory J] :
    HasColimitsOfShape J C := by
  obtain ⟨F, _⟩ := IsFiltered.exists_final_functor_nat J
  exact Functor.Final.hasColimitsOfShape_of_final F

/-- A category with sequential limits has all countable cofiltered limits. -/
theorem hasCofilteredCountableLimits_of_hasSequentialLimits [HasLimitsOfShape ℕᵒᵖ C]
    (J : Type*) [Category* J] [IsCofiltered J] [CountableCategory J] :
    HasLimitsOfShape J C := by
  obtain ⟨F, _⟩ := IsCofiltered.exists_initial_functor_nat_op J
  exact Functor.Initial.hasLimitsOfShape_of_initial F

/-- A category with countable products and equalizers has all countable limits. -/
theorem hasCountableLimits_of_hasEqualizers_and_countable_products
    [HasCountableProducts C] [HasEqualizers C] : HasCountableLimits C where
  out _ _ _ :=
    { has_limit := fun F ↦ hasLimit_of_equalizer_and_product F }

/-- A category with countable coproducts and coequalizers has all countable colimits. -/
theorem hasCountableColimits_of_hasCoequalizers_and_countable_coproducts
    [HasCountableCoproducts C] [HasCoequalizers C] : HasCountableColimits C where
  out _ _ _ :=
    { has_colimit := fun F ↦ hasColimit_of_coequalizer_and_coproduct F }

attribute [to_dual existing] hasCountableLimits_of_hasEqualizers_and_countable_products

/-- A category with finite products and sequential limits has all countable products. -/
theorem hasCountableProducts_of_finite_and_sequential
    [HasFiniteProducts C] [HasLimitsOfShape ℕᵒᵖ C] : HasCountableProducts C where
  out α _ :=
    have : HasLimitsOfShape (Finset (Discrete α))ᵒᵖ C :=
      Functor.Initial.hasLimitsOfShape_of_initial
        (IsFiltered.sequentialFunctor (Finset (Discrete α))).op
    ⟨fun F ↦ HasLimit.mk (ProductsFromFiniteCofiltered.liftToFinsetLimitCone F)⟩

/-- A category with finite coproducts and sequential colimits has all countable coproducts. -/
theorem hasCountableCoproducts_of_finite_and_sequential
    [HasFiniteCoproducts C] [HasColimitsOfShape ℕ C] : HasCountableCoproducts C where
  out α _ :=
    have : HasColimitsOfShape (Finset (Discrete α)) C :=
      Functor.Final.hasColimitsOfShape_of_final (IsFiltered.sequentialFunctor (Finset (Discrete α)))
    ⟨fun F ↦ HasColimit.mk (CoproductsFromFiniteFiltered.liftToFinsetColimitCocone F)⟩

/-- A category with finite limits and sequential limits has all countable limits. -/
theorem hasCountableLimits_of_hasFiniteLimits_and_hasSequentialLimits
    [HasFiniteLimits C] [HasLimitsOfShape ℕᵒᵖ C] : HasCountableLimits C :=
  have : HasCountableProducts C := hasCountableProducts_of_finite_and_sequential
  hasCountableLimits_of_hasEqualizers_and_countable_products

/-- A category with finite colimits and sequential colimits has all countable colimits. -/
theorem hasCountableColimits_of_hasFiniteColimits_and_hasSequentialColimits
    [HasFiniteColimits C] [HasColimitsOfShape ℕ C] : HasCountableColimits C :=
  have : HasCountableCoproducts C := hasCountableCoproducts_of_finite_and_sequential
  hasCountableColimits_of_hasCoequalizers_and_countable_coproducts

end Limits

end CategoryTheory
