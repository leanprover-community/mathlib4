/-
Copyright (c) 2023 Julia Himmel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Julia Himmel
-/
module

public import Mathlib.CategoryTheory.Filtered.Final

import Mathlib.CategoryTheory.Comma.StructuredArrow.Small
import Mathlib.Logic.Small.Set

/-!
# Finally small categories

A category given by `(J : Type u) [Category.{v} J]` is `w`-finally small if there exists a
`FinalModel J : Type w` equipped with `[SmallCategory (FinalModel J)]` and a final functor
`FinalModel J ⥤ J`.

This means that if a category `C` has colimits of size `w` and `J` is `w`-finally small, then
`C` has colimits of shape `J`. In this way, the notion of "finally small" can be seen as a
generalization of the notion of "essentially small" for indexing categories of colimits.

Dually, we have a notion of initially small category.

We show that a finally small category admits a small weakly terminal set, i.e., a small set `s` of
objects such that from every object there is a morphism to a member of `s`. We also show that the
converse holds if `J` is filtered.
-/

@[expose] public section

universe w w' v v₁ u u₁

open CategoryTheory Functor

namespace CategoryTheory

section FinallySmall

variable (J : Type u) [Category.{v} J]

/-- A category is `FinallySmall.{w}` if there is a final functor from a `w`-small category. -/
class FinallySmall : Prop where
  /-- There is a final functor from a small category. -/
  final_smallCategory : ∃ (S : Type w) (_ : SmallCategory S) (F : S ⥤ J), Final F

/-- Constructor for `FinallySmall C` from an explicit small category witness. -/
theorem FinallySmall.mk' {J : Type u} [Category.{v} J] {S : Type w} [SmallCategory S]
    (F : S ⥤ J) [Final F] : FinallySmall.{w} J :=
  ⟨S, _, F, inferInstance⟩

/-- An arbitrarily chosen small model for a finally small category. -/
def FinalModel [FinallySmall.{w} J] : Type w :=
  Classical.choose (@FinallySmall.final_smallCategory J _ _)

noncomputable instance smallCategoryFinalModel [FinallySmall.{w} J] :
    SmallCategory (FinalModel J) :=
  Classical.choose (Classical.choose_spec (@FinallySmall.final_smallCategory J _ _))

/-- An arbitrarily chosen final functor `FinalModel J ⥤ J`. -/
noncomputable def fromFinalModel [FinallySmall.{w} J] : FinalModel J ⥤ J :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (@FinallySmall.final_smallCategory J _ _)))

instance final_fromFinalModel [FinallySmall.{w} J] : Final (fromFinalModel J) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (@FinallySmall.final_smallCategory J _ _)))

theorem finallySmall_of_essentiallySmall [EssentiallySmall.{w} J] : FinallySmall.{w} J :=
  FinallySmall.mk' (equivSmallModel.{w} J).inverse

variable {J}
variable {K : Type u₁} [Category.{v₁} K]

theorem finallySmall_of_final_of_finallySmall [FinallySmall.{w} K] (F : K ⥤ J) [Final F] :
    FinallySmall.{w} J :=
  suffices Final ((fromFinalModel K) ⋙ F) from .mk' ((fromFinalModel K) ⋙ F)
  final_comp _ _

theorem finallySmall_of_final_of_essentiallySmall [EssentiallySmall.{w} K] (F : K ⥤ J) [Final F] :
    FinallySmall.{w} J :=
  have := finallySmall_of_essentiallySmall K
  finallySmall_of_final_of_finallySmall F

instance [Limits.HasTerminal J] : FinallySmall.{w} J :=
  have := Functor.final_const_terminal (C := PUnit.{w + 1}) (D := J)
  .mk' ((Functor.const PUnit.{w + 1}).obj (⊤_ J))

instance {J' : Type*} [Category* J'] [FinallySmall.{w} J] [FinallySmall.{w'} J'] :
    FinallySmall.{max w w'} (J × J') :=
  finallySmall_of_final_of_essentiallySmall
    ((fromFinalModel.{w} J).prod (fromFinalModel.{w'} J'))

end FinallySmall

section InitiallySmall

variable (J : Type u) [Category.{v} J]

/-- A category is `InitiallySmall.{w}` if there is an initial functor from a `w`-small category. -/
class InitiallySmall : Prop where
  /-- There is an initial functor from a small category. -/
  initial_smallCategory : ∃ (S : Type w) (_ : SmallCategory S) (F : S ⥤ J), Initial F

/-- Constructor for `InitialSmall C` from an explicit small category witness. -/
theorem InitiallySmall.mk' {J : Type u} [Category.{v} J] {S : Type w} [SmallCategory S]
    (F : S ⥤ J) [Initial F] : InitiallySmall.{w} J :=
  ⟨S, _, F, inferInstance⟩

/-- An arbitrarily chosen small model for an initially small category. -/
def InitialModel [InitiallySmall.{w} J] : Type w :=
  Classical.choose (@InitiallySmall.initial_smallCategory J _ _)

noncomputable instance smallCategoryInitialModel [InitiallySmall.{w} J] :
    SmallCategory (InitialModel J) :=
  Classical.choose (Classical.choose_spec (@InitiallySmall.initial_smallCategory J _ _))

/-- An arbitrarily chosen initial functor `InitialModel J ⥤ J`. -/
noncomputable def fromInitialModel [InitiallySmall.{w} J] : InitialModel J ⥤ J :=
  Classical.choose (Classical.choose_spec (Classical.choose_spec
    (@InitiallySmall.initial_smallCategory J _ _)))

instance initial_fromInitialModel [InitiallySmall.{w} J] : Initial (fromInitialModel J) :=
  Classical.choose_spec (Classical.choose_spec (Classical.choose_spec
    (@InitiallySmall.initial_smallCategory J _ _)))

theorem initiallySmall_of_essentiallySmall [EssentiallySmall.{w} J] : InitiallySmall.{w} J :=
  InitiallySmall.mk' (equivSmallModel.{w} J).inverse

@[simp]
lemma initiallySmall_op_iff : InitiallySmall.{w} Jᵒᵖ ↔ FinallySmall.{w} J :=
  ⟨fun _ ↦ .mk' (fromInitialModel.{w} Jᵒᵖ).leftOp, fun _ ↦ .mk' (fromFinalModel.{w} J).op⟩

@[simp]
lemma finallySmall_op_iff : FinallySmall.{w} Jᵒᵖ ↔ InitiallySmall.{w} J :=
  ⟨fun _ ↦ .mk' (fromFinalModel.{w} Jᵒᵖ).leftOp, fun _ ↦ .mk' (fromInitialModel.{w} J).op⟩

instance [FinallySmall.{w} J] : InitiallySmall.{w} Jᵒᵖ := by simpa

instance [InitiallySmall.{w} J] : FinallySmall.{w} Jᵒᵖ := by simpa

variable {J}
variable {K : Type u₁} [Category.{v₁} K]

theorem initiallySmall_of_initial_of_initiallySmall [InitiallySmall.{w} K]
    (F : K ⥤ J) [Initial F] : InitiallySmall.{w} J :=
  suffices Initial ((fromInitialModel K) ⋙ F) from .mk' ((fromInitialModel K) ⋙ F)
  initial_comp _ _

theorem initiallySmall_of_initial_of_essentiallySmall [EssentiallySmall.{w} K]
    (F : K ⥤ J) [Initial F] : InitiallySmall.{w} J :=
  have := initiallySmall_of_essentiallySmall K
  initiallySmall_of_initial_of_initiallySmall F

instance [Limits.HasInitial J] : InitiallySmall.{w} J :=
  have := Functor.initial_const_initial (C := PUnit.{w + 1}) (D := J)
  .mk' ((Functor.const PUnit.{w + 1}).obj (⊥_ J))

instance [LocallySmall.{w} J] [InitiallySmall.{w} J] (X : J) :
    InitiallySmall.{w} (Over X) := by
  have : InitiallySmall.{w} (CostructuredArrow (fromInitialModel.{w} J) X) :=
    initiallySmall_of_essentiallySmall _
  exact initiallySmall_of_initial_of_initiallySmall
    (CostructuredArrow.toOver (fromInitialModel.{w} J) X)

instance {J' : Type*} [Category* J'] [InitiallySmall.{w} J] [InitiallySmall.{w'} J'] :
    InitiallySmall.{max w w'} (J × J') :=
  initiallySmall_of_initial_of_essentiallySmall
    ((fromInitialModel.{w} J).prod (fromInitialModel.{w'} J'))

end InitiallySmall

instance {J : Type u} [Category.{v} J] [InitiallySmall.{w} J] : FinallySmall.{w} Jᵒᵖ where
  final_smallCategory := ⟨_, _, (fromInitialModel.{w} J).op, inferInstance⟩

instance {J : Type u} [Category.{v} J] [FinallySmall.{w} J] : InitiallySmall.{w} Jᵒᵖ where
  initial_smallCategory := ⟨_, _, (fromFinalModel.{w} J).op, inferInstance⟩

section WeaklyTerminal

variable (J : Type u) [Category.{v} J]

/-- The converse is true if `J` is filtered, see `finallySmall_of_small_weakly_terminal_set`. -/
theorem FinallySmall.exists_small_weakly_terminal_set [FinallySmall.{w} J] :
    ∃ (s : Set J) (_ : Small.{w} s), ∀ i, ∃ j ∈ s, Nonempty (i ⟶ j) := by
  refine ⟨Set.range (fromFinalModel J).obj, inferInstance, fun i => ?_⟩
  obtain ⟨f⟩ : Nonempty (StructuredArrow i (fromFinalModel J)) := IsConnected.is_nonempty
  exact ⟨(fromFinalModel J).obj f.right, Set.mem_range_self _, ⟨f.hom⟩⟩

variable {J} in
theorem finallySmall_of_small_weakly_terminal_set [IsFilteredOrEmpty J] (s : Set J) [Small.{v} s]
    (hs : ∀ i, ∃ j ∈ s, Nonempty (i ⟶ j)) : FinallySmall.{v} J := by
  suffices Functor.Final (ObjectProperty.ι (· ∈ s)) from
    finallySmall_of_final_of_essentiallySmall (ObjectProperty.ι (· ∈ s))
  refine Functor.final_of_exists_of_isFiltered_of_fullyFaithful _ (fun i => ?_)
  obtain ⟨j, hj₁, hj₂⟩ := hs i
  exact ⟨⟨j, hj₁⟩, hj₂⟩

theorem finallySmall_iff_exists_small_weakly_terminal_set [IsFilteredOrEmpty J] :
    FinallySmall.{v} J ↔ ∃ (s : Set J) (_ : Small.{v} s), ∀ i, ∃ j ∈ s, Nonempty (i ⟶ j) := by
  refine ⟨fun _ => FinallySmall.exists_small_weakly_terminal_set _, fun h => ?_⟩
  rcases h with ⟨s, hs, hs'⟩
  exact finallySmall_of_small_weakly_terminal_set s hs'

lemma finallySmall_iff_of_isFiltered [IsFilteredOrEmpty J] [LocallySmall.{w} J] :
    FinallySmall.{w} J ↔
      ∃ (P : ObjectProperty J), ObjectProperty.Small.{w} P ∧ P.ι.Final := by
  refine ⟨fun _ ↦ ?_, fun ⟨P, _, _⟩ ↦ finallySmall_of_final_of_essentiallySmall P.ι⟩
  let e := ShrinkHoms.equivalence.{w} J
  have := IsFilteredOrEmpty.of_equivalence e
  have := finallySmall_of_final_of_finallySmall.{w} e.functor
  obtain ⟨S, _, hS⟩ :=
    (finallySmall_iff_exists_small_weakly_terminal_set.{w} (ShrinkHoms J)).mp inferInstance
  refine ⟨ObjectProperty.strictMap (fun X ↦ X ∈ S) e.inverse, inferInstance, ?_⟩
  rw [ObjectProperty.final_ι_iff_of_isFilteredOrEmpty]
  intro X
  obtain ⟨Y, hY, ⟨f⟩⟩ := hS (e.functor.obj X)
  exact ⟨_, ObjectProperty.strictMap_obj _ _ hY, ⟨e.toAdjunction.homEquiv _ _ f⟩⟩

lemma initiallySmall_iff_of_isCofiltered [IsCofilteredOrEmpty J] [LocallySmall.{w} J] :
    InitiallySmall.{w} J ↔
      ∃ (P : ObjectProperty J), ObjectProperty.Small.{w} P ∧ P.ι.Initial := by
  rw [← finallySmall_op_iff, finallySmall_iff_of_isFiltered]
  exact ⟨fun ⟨P, _, _⟩ ↦ ⟨P.unop, inferInstance, by simpa⟩,
    fun ⟨P, _, _⟩ ↦ ⟨P.op, inferInstance, by simpa⟩⟩

end WeaklyTerminal

section WeaklyInitial

variable (J : Type u) [Category.{v} J]

/-- The converse is true if `J` is cofiltered, see `initiallySmall_of_small_weakly_initial_set`. -/
theorem InitiallySmall.exists_small_weakly_initial_set [InitiallySmall.{w} J] :
    ∃ (s : Set J) (_ : Small.{w} s), ∀ i, ∃ j ∈ s, Nonempty (j ⟶ i) := by
  refine ⟨Set.range (fromInitialModel J).obj, inferInstance, fun i => ?_⟩
  obtain ⟨f⟩ : Nonempty (CostructuredArrow (fromInitialModel J) i) := IsConnected.is_nonempty
  exact ⟨(fromInitialModel J).obj f.left, Set.mem_range_self _, ⟨f.hom⟩⟩

variable {J} in
theorem initiallySmall_of_small_weakly_initial_set [IsCofilteredOrEmpty J] (s : Set J) [Small.{v} s]
    (hs : ∀ i, ∃ j ∈ s, Nonempty (j ⟶ i)) : InitiallySmall.{v} J := by
  suffices Functor.Initial (ObjectProperty.ι (· ∈ s)) from
    initiallySmall_of_initial_of_essentiallySmall (ObjectProperty.ι (· ∈ s))
  refine Functor.initial_of_exists_of_isCofiltered_of_fullyFaithful _ (fun i => ?_)
  obtain ⟨j, hj₁, hj₂⟩ := hs i
  exact ⟨⟨j, hj₁⟩, hj₂⟩

variable {J} in
theorem initiallySmall_of_essentiallySmall_weakly_initial_objectProperty
    [IsCofilteredOrEmpty J] (P : ObjectProperty J) [ObjectProperty.EssentiallySmall.{v} P]
    (hP : ∀ i, ∃ j, P j ∧ Nonempty (j ⟶ i)) : InitiallySmall.{v} J := by
  obtain ⟨Q, H, hQ⟩ := ObjectProperty.EssentiallySmall.exists_small_le'.{v} P
  refine initiallySmall_of_small_weakly_initial_set {j | Q j} fun i ↦ ?_
  obtain ⟨j, hj, ⟨f⟩⟩ := hP i
  obtain ⟨k, hk, ⟨e⟩⟩ := hQ _ hj
  exact ⟨k, hk, ⟨e.inv ≫ f⟩⟩

theorem initiallySmall_iff_exists_small_weakly_initial_set [IsCofilteredOrEmpty J] :
    InitiallySmall.{v} J ↔ ∃ (s : Set J) (_ : Small.{v} s), ∀ i, ∃ j ∈ s, Nonempty (j ⟶ i) := by
  refine ⟨fun _ => InitiallySmall.exists_small_weakly_initial_set _, fun h => ?_⟩
  rcases h with ⟨s, hs, hs'⟩
  exact initiallySmall_of_small_weakly_initial_set s hs'

variable {J} in
theorem initiallySmall_of_forall_exists_hom
    {ι : Type*} [Small.{w} ι] [IsCofilteredOrEmpty J] [LocallySmall.{w} J]
    {K : ι → Type*} [∀ i, Category* (K i)]
    [∀ i, InitiallySmall.{w} (K i)] (F : ∀ i, K i ⥤ J)
    (hF : ∀ j, ∃ i k, Nonempty ((F i).obj k ⟶ j)) :
    InitiallySmall.{w} J := by
  rw [initiallySmall_iff_of_isCofiltered]
  refine ⟨.ofObj fun x : Σ i, InitialModel.{w} (K i) ↦
    (F x.1).obj ((fromInitialModel.{w} (K x.1)).obj x.2), inferInstance, ?_⟩
  rw [ObjectProperty.initial_ι_iff_of_isCofilteredOrEmpty]
  intro j
  obtain ⟨i, k, ⟨f⟩⟩ := hF j
  obtain ⟨g⟩ : Nonempty (CostructuredArrow (fromInitialModel.{w} (K i)) k) :=
    IsConnected.is_nonempty
  exact ⟨_, ObjectProperty.ofObj_apply _ ⟨i, g.left⟩, ⟨(F i).map g.hom ≫ f⟩⟩

variable {J} in
theorem finallySmall_of_forall_exists_hom
    {ι : Type*} [Small.{w} ι] [IsFilteredOrEmpty J] [LocallySmall.{w} J]
    {K : ι → Type*} [∀ i, Category* (K i)]
    [∀ i, FinallySmall.{w} (K i)] (F : ∀ i, K i ⥤ J)
    (hF : ∀ j, ∃ i k, Nonempty (j ⟶ (F i).obj k)) :
    FinallySmall.{w} J := by
  rw [← initiallySmall_op_iff J]
  refine initiallySmall_of_forall_exists_hom (fun i ↦ (F i).op) (fun ⟨j⟩ ↦ ?_)
  obtain ⟨i, k, ⟨f⟩⟩ := hF j
  exact ⟨i, _, ⟨f.op⟩⟩

end WeaklyInitial

namespace Limits

theorem hasColimitsOfShape_of_finallySmall (J : Type u) [Category.{v} J] [FinallySmall.{w} J]
    (C : Type u₁) [Category.{v₁} C] [HasColimitsOfSize.{w, w} C] : HasColimitsOfShape J C :=
  Final.hasColimitsOfShape_of_final (fromFinalModel J)

theorem hasLimitsOfShape_of_initiallySmall (J : Type u) [Category.{v} J] [InitiallySmall.{w} J]
    (C : Type u₁) [Category.{v₁} C] [HasLimitsOfSize.{w, w} C] : HasLimitsOfShape J C :=
  Initial.hasLimitsOfShape_of_initial (fromInitialModel J)

end Limits

end CategoryTheory
