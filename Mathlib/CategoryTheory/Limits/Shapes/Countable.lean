/-
Copyright (c) 2023 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson
-/
module

public import Mathlib.CategoryTheory.Countable
public import Mathlib.CategoryTheory.Limits.Final
public import Mathlib.CategoryTheory.Limits.Shapes.FiniteProducts

import Mathlib.CategoryTheory.Limits.Constructions.Filtered
import Mathlib.CategoryTheory.Presentable.Directed

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Countable limits and colimits

A typeclass for categories with all countable (co)limits.

We also prove that:
* every filtered (resp. cofiltered) category admits a final (resp. initial) functor from a filtered
  (resp. cofiltered) preorder (`IsFiltered.preorder_of_filtered` and
  `IsCofiltered.preorder_of_cofiltered`), and if the category is countable then the preorder can be
  chosen to be countable (`IsFiltered.preorder_of_filtered_countable` and
  `IsCofiltered.preorder_of_cofiltered_countable`);
* all filtered colimits (resp. cofiltered limits) over countable categories are isomorphic to
  sequential colimits (resp. limits), see `IsFiltered.sequentialFunctor_final`,
  `IsCofiltered.sequentialFunctor_initial`,
  `hasFilteredCountableColimits_of_hasSequentialColimits`, and
  `hasCofilteredCountableLimits_of_hasSequentialLimits`;
* a category has all countable limits (resp. colimits) if it has all finite limits (resp. colimits)
  and all sequential limits (resp. colimits), see
  `hasCountableLimits_of_hasFiniteLimits_and_hasSequentialLimits` and
  `hasCountableColimits_of_hasFiniteColimits_and_hasSequentialColimits`.
-/

@[expose] public section

open CategoryTheory Opposite CountableCategory

variable (C : Type*) [Category* C] (J : Type*) [Countable J]

namespace CategoryTheory.Limits

/--
A category has all countable limits if every functor `J ⥤ C` with a `CountableCategory J`
instance and `J : Type` has a limit.
-/
class HasCountableLimits : Prop where
  /-- `C` has all limits over any type `J` whose objects and morphisms lie in the same universe
  and which has countably many objects and morphisms -/
  out (J : Type) [SmallCategory J] [CountableCategory J] : HasLimitsOfShape J C := by infer_instance

/--
A category has all countable colimits if every functor `J ⥤ C` with a `CountableCategory J`
instance and `J : Type` has a colimit.
-/
@[to_dual]
class HasCountableColimits : Prop where
  /-- `C` has all limits over any type `J` whose objects and morphisms lie in the same universe
  and which has countably many objects and morphisms -/
  out (J : Type) [SmallCategory J] [CountableCategory J] : HasColimitsOfShape J C

@[to_dual]
instance (priority := 100) hasFiniteLimits_of_hasCountableLimits [HasCountableLimits C] :
    HasFiniteLimits C where
  out J := HasCountableLimits.out J

@[to_dual]
instance (priority := 100) hasCountableLimits_of_hasLimits [HasLimits C] :
    HasCountableLimits C where
  out := inferInstance

universe v in
@[to_dual]
instance [HasCountableLimits C] [Category.{v} J] [CountableCategory J] : HasLimitsOfShape J C :=
  have : HasLimitsOfShape (HomAsType J) C := HasCountableLimits.out (HomAsType J)
  hasLimitsOfShape_of_equivalence (homAsTypeEquiv J)

/-- A category has countable products if it has all products indexed by countable types. -/
class HasCountableProducts where
  out (J : Type) [Countable J] : HasProductsOfShape J C

/-- A category has countable coproducts if it has all coproducts indexed by countable types. -/
@[to_dual]
class HasCountableCoproducts where
  out (J : Type) [Countable J] : HasCoproductsOfShape J C

@[to_dual]
instance [HasCountableProducts C] (J : Type*) [Countable J] : HasProductsOfShape J C :=
  have : Countable (Shrink.{0} J) := Countable.of_equiv _ (equivShrink.{0} J)
  have : HasLimitsOfShape (Discrete (Shrink.{0} J)) C := HasCountableProducts.out _
  hasLimitsOfShape_of_equivalence (Discrete.equivalence (equivShrink.{0} J)).symm

@[to_dual]
instance (priority := 100) hasCountableProducts_of_hasProducts [HasProducts C] :
    HasCountableProducts C where
  out _ :=
    have : HasProducts.{0} C := has_smallest_products_of_hasProducts
    inferInstance

@[to_dual]
instance (priority := 100) hasCountableProducts_of_hasCountableLimits [HasCountableLimits C] :
    HasCountableProducts C where
  out _ := inferInstance

@[to_dual]
instance (priority := 100) hasFiniteProducts_of_hasCountableProducts [HasCountableProducts C] :
    HasFiniteProducts C where
  out _ := inferInstance

section Preorder

namespace IsFiltered

attribute [local instance] IsFiltered.nonempty

variable {C} [Preorder J] [IsFiltered J]

/-- The object part of the final functor `ℕ ⥤ J` -/
noncomputable def sequentialFunctor_obj : ℕ → J := fun
  | .zero => (exists_surjective_nat _).choose 0
  | .succ n => (IsFilteredOrEmpty.cocone_objs ((exists_surjective_nat _).choose n)
      (sequentialFunctor_obj n)).choose

theorem sequentialFunctor_map : Monotone (sequentialFunctor_obj J) :=
  monotone_nat_of_le_succ fun n ↦
    leOfHom (IsFilteredOrEmpty.cocone_objs ((exists_surjective_nat _).choose n)
      (sequentialFunctor_obj J n)).choose_spec.choose_spec.choose

/--
The final functor `ℕ ⥤ J`, which allows us to turn filtered colimits over countable preorders
into sequential colimits.
-/
noncomputable def sequentialFunctor : ℕ ⥤ J where
  obj n := sequentialFunctor_obj J n
  map h := homOfLE (sequentialFunctor_map J (leOfHom h))

theorem sequentialFunctor_final_aux (j : J) : ∃ (n : ℕ), j ≤ sequentialFunctor_obj J n := by
  obtain ⟨m, h⟩ := (exists_surjective_nat _).choose_spec j
  refine ⟨m + 1, ?_⟩
  simpa only [h] using! leOfHom (IsFilteredOrEmpty.cocone_objs ((exists_surjective_nat _).choose m)
    (sequentialFunctor_obj J m)).choose_spec.choose

instance sequentialFunctor_final : (sequentialFunctor J).Final where
  out d := by
    obtain ⟨n, (g : d ≤ (sequentialFunctor J).obj n)⟩ := sequentialFunctor_final_aux J d
    have : Nonempty (StructuredArrow d (sequentialFunctor J)) :=
      ⟨StructuredArrow.mk (homOfLE g)⟩
    apply isConnected_of_zigzag
    refine fun i j ↦ ⟨[j], ?_⟩
    simp only [List.isChain_cons_cons, Zag, List.isChain_singleton, and_true, ne_eq,
      not_false_eq_true, List.getLast_cons, List.getLast_singleton', reduceCtorEq]
    clear! C
    wlog! h : j.right ≤ i.right
    · exact or_comm.1 (this J d n g inferInstance j i (le_of_lt h))
    · right
      exact ⟨StructuredArrow.homMk (homOfLE h) rfl⟩

end IsFiltered

namespace IsCofiltered

attribute [local instance] IsCofiltered.nonempty

variable {C} [Preorder J] [IsCofiltered J]

/-- The object part of the initial functor `ℕᵒᵖ ⥤ J` -/
noncomputable def sequentialFunctor_obj : ℕ → J := fun
  | .zero => (exists_surjective_nat _).choose 0
  | .succ n => (IsCofilteredOrEmpty.cone_objs ((exists_surjective_nat _).choose n)
      (sequentialFunctor_obj n)).choose

theorem sequentialFunctor_map : Antitone (sequentialFunctor_obj J) :=
  antitone_nat_of_succ_le fun n ↦
    leOfHom (IsCofilteredOrEmpty.cone_objs ((exists_surjective_nat _).choose n)
      (sequentialFunctor_obj J n)).choose_spec.choose_spec.choose

/--
The initial functor `ℕᵒᵖ ⥤ J`, which allows us to turn cofiltered limits over countable preorders
into sequential limits.

TODO: redefine this as `(IsFiltered.sequentialFunctor Jᵒᵖ).leftOp`. This would need API for initial/
final functors of the form `leftOp`/`rightOp`.
-/
noncomputable def sequentialFunctor : ℕᵒᵖ ⥤ J where
  obj n := sequentialFunctor_obj J (unop n)
  map h := homOfLE (sequentialFunctor_map J (leOfHom h.unop))

theorem sequentialFunctor_initial_aux (j : J) : ∃ (n : ℕ), sequentialFunctor_obj J n ≤ j := by
  obtain ⟨m, h⟩ := (exists_surjective_nat _).choose_spec j
  refine ⟨m + 1, ?_⟩
  simpa only [h] using! leOfHom (IsCofilteredOrEmpty.cone_objs ((exists_surjective_nat _).choose m)
    (sequentialFunctor_obj J m)).choose_spec.choose

instance sequentialFunctor_initial : (sequentialFunctor J).Initial where
  out d := by
    obtain ⟨n, (g : (sequentialFunctor J).obj ⟨n⟩ ≤ d)⟩ := sequentialFunctor_initial_aux J d
    have : Nonempty (CostructuredArrow (sequentialFunctor J) d) :=
      ⟨CostructuredArrow.mk (homOfLE g)⟩
    apply isConnected_of_zigzag
    refine fun i j ↦ ⟨[j], ?_⟩
    simp only [List.isChain_cons_cons, Zag, List.isChain_singleton, and_true, ne_eq,
      not_false_eq_true, List.getLast_cons, List.getLast_singleton', reduceCtorEq]
    clear! C
    wlog! h : (unop i.left) ≤ (unop j.left)
    · exact or_comm.1 (this J d n g inferInstance j i (le_of_lt h))
    · right
      exact ⟨CostructuredArrow.homMk (homOfLE h).op rfl⟩

end IsCofiltered

end Preorder

section Filtered

namespace IsFiltered

universe v u in
/-- Any filtered category admits a final functor from a filtered preorder. -/
@[stacks 0032]
theorem preorder_of_filtered (J : Type u) [Category.{v} J] [IsFiltered J] :
    ∃ (I : Type max u v) (_ : Preorder I) (_ : IsFiltered I) (F : I ⥤ J), F.Final := by
  obtain ⟨I, _, _, _, F, _⟩ := CategoryTheory.IsFiltered.exists_directed (AsSmall.{max u v} J)
  exact ⟨I, inferInstance, inferInstance, F ⋙ AsSmall.equiv.inverse, inferInstance⟩

universe v u in
/-- Any countable filtered category admits a final functor from a countable filtered preorder. -/
theorem preorder_of_filtered_countable
    (J : Type u) [Category.{v} J] [IsFiltered J] [CountableCategory J] :
    ∃ (I : Type) (_ : Preorder I) (_ : Countable I) (_ : IsFiltered I) (F : I ⥤ J), F.Final := by
  obtain ⟨I, _, _, _, _, F, _⟩ := CategoryTheory.IsFiltered.exists_directed_countable J
  exact ⟨I, inferInstance, inferInstance, inferInstance, F, inferInstance⟩

end IsFiltered

namespace IsCofiltered

universe v u in
/-- Any cofiltered category admits an initial functor from a cofiltered preorder. -/
@[stacks 0032]
theorem preorder_of_cofiltered (J : Type u) [Category.{v} J] [IsCofiltered J] :
    ∃ (I : Type max u v) (_ : Preorder I) (_ : IsCofiltered I) (F : I ⥤ J), F.Initial := by
  obtain ⟨I, _, _, _, F, _⟩ := CategoryTheory.IsCofiltered.exists_codirected (AsSmall.{max u v} J)
  exact ⟨I, inferInstance, inferInstance, F ⋙ AsSmall.equiv.inverse, inferInstance⟩

universe v u in
/-- Any countable cofiltered category admits an initial functor from a countable cofiltered
preorder. -/
theorem preorder_of_cofiltered_countable
    (J : Type u) [Category.{v} J] [IsCofiltered J] [CountableCategory J] :
    ∃ (I : Type) (_ : Preorder I) (_ : Countable I) (_ : IsCofiltered I) (F : I ⥤ J),
      F.Initial := by
  obtain ⟨I, _, _, _, _, F, _⟩ := CategoryTheory.IsCofiltered.exists_codirected_countable J
  exact ⟨I, inferInstance, inferInstance, inferInstance, F, inferInstance⟩

end IsCofiltered

variable {C}

/-- A category with sequential colimits has all countable filtered colimits. -/
theorem hasFilteredCountableColimits_of_hasSequentialColimits [HasColimitsOfShape ℕ C]
    (J : Type*) [Category* J] [IsFiltered J] [CountableCategory J] :
    HasColimitsOfShape J C := by
  obtain ⟨I, _, _, _, F, _⟩ := IsFiltered.preorder_of_filtered_countable J
  exact Functor.Final.hasColimitsOfShape_of_final (IsFiltered.sequentialFunctor I ⋙ F)

/-- A category with sequential limits has all countable cofiltered limits. -/
theorem hasCofilteredCountableLimits_of_hasSequentialLimits [HasLimitsOfShape ℕᵒᵖ C]
    (J : Type*) [Category* J] [IsCofiltered J] [CountableCategory J] :
    HasLimitsOfShape J C := by
  obtain ⟨I, _, _, _, F, _⟩ := IsCofiltered.preorder_of_cofiltered_countable J
  exact Functor.Initial.hasLimitsOfShape_of_initial (IsCofiltered.sequentialFunctor I ⋙ F)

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

/-- A category with finite products and sequential limits has all countable products. -/
theorem hasCountableProducts_of_finite_and_sequential
    [HasFiniteProducts C] [HasLimitsOfShape ℕᵒᵖ C] : HasCountableProducts C where
  out α _ :=
    have : HasLimitsOfShape (Finset (Discrete α))ᵒᵖ C :=
      hasCofilteredCountableLimits_of_hasSequentialLimits _
    ⟨fun F ↦ HasLimit.mk (ProductsFromFiniteCofiltered.liftToFinsetLimitCone F)⟩

/-- A category with finite coproducts and sequential colimits has all countable coproducts. -/
theorem hasCountableCoproducts_of_finite_and_sequential
    [HasFiniteCoproducts C] [HasColimitsOfShape ℕ C] : HasCountableCoproducts C where
  out α _ :=
    have : HasColimitsOfShape (Finset (Discrete α)) C :=
      hasFilteredCountableColimits_of_hasSequentialColimits _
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

end Filtered

end CategoryTheory.Limits
