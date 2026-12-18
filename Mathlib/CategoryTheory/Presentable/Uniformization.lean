/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable
public import Mathlib.CategoryTheory.Presentable.SharplyLT.Lemmas

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The uniformization theorem

The main result in this file is `IsCardinalAccessibleCategory.uniformization`
which says that if `F : C ⥤ D` is an accessible functor between accessible
categories, there exists a regular cardinal `κ` such that `C` and `D`
are `κ`-accessible categories, and `F` is a `κ`-accessible functor
which preserves `κ`-presentable objects.

## References

* {cite "Adamek_Rosicky_1994"}[J. Adámek, J. Rosický,
  _Locally presentable and accessible categories_]
-/

@[expose] public section

universe w

open CategoryTheory Limits

open Cardinal.SharplyLT.IsCardinalFilteredAndHasCardinalLT in
lemma Cardinal.SharplyLT.exists_retract_of_isCardinalPresentable
    {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]
    (hκ : κ₁.SharplyLT κ₂) {C : Type*} [Category* C]
    [IsCardinalAccessibleCategory C κ₁] (X : C) [IsCardinalPresentable X κ₂] :
    ∃ (Y : C) (_ : Retract X Y) (J : Type w) (_ : PartialOrder J),
      IsCardinalFiltered J κ₁ ∧ HasCardinalLT J κ₂ ∧
        Nonempty ((isCardinalPresentable C κ₁).ColimitOfShape J Y) := by
  have hκ₁ := isCardinalFilteredGenerator_isCardinalPresentable C κ₁
  obtain ⟨J, _, _, ⟨p⟩⟩ :
      ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ₁),
    Nonempty ((isCardinalPresentable C κ₁).ColimitOfShape J X) := by
      obtain ⟨J₀, _, _, ⟨p₀⟩⟩ := hκ₁.exists_colimitsOfShape X
      obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ₁
      exact ⟨_, _, inferInstance, ⟨p₀.reindex F⟩⟩
  have : IsCardinalFiltered (Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) κ₂ :=
    isCardinalFiltered_subtype hκ.exists_isCardinalFiltered_set
  obtain ⟨K, i, hi⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ₂
    (isColimit κ₁ κ₂ p) (𝟙 X)
  exact ⟨colimit κ₁ κ₂ p K,
    { i := i, r := colimit.π κ₁ κ₂ p K }, K.val,
    inferInstance, K.prop.1, K.prop.2, ⟨.colimit (K.val.subtypeVal_monotone.functor ⋙ p.diag)
      (fun _ ↦ p.prop_diag_obj _)⟩⟩

namespace CategoryTheory

namespace IsCardinalAccessibleCategory

variable {C : Type*} [Category* C] {D : Type*} [Category* D]

lemma uniformization_aux
    (F : C ⥤ D) {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]
    [IsCardinalAccessibleCategory C κ₁] [IsCardinalAccessibleCategory D κ₁]
    [F.IsCardinalAccessible κ₁] (hκ : κ₁.SharplyLT κ₂)
    (hF : isCardinalPresentable C κ₁ ≤ (isCardinalPresentable D κ₂).inverseImage F) :
    F.PreservesCardinalPresentable κ₂ where
  le_inverseImage_isCardinalPresentable X hX := by
    simp only [isCardinalPresentable_iff] at hX
    obtain ⟨Y, r, J, _, _, hJ, ⟨p⟩⟩ := hκ.exists_retract_of_isCardinalPresentable X
    refine (isCardinalPresentable D κ₂).prop_of_retract (r.map F) ?_
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ₁
    have (j : J) : IsCardinalPresentable ((p.diag ⋙ F).obj j) κ₂ := hF _ (p.prop_diag_obj j)
    exact isCardinalPresentable_of_isColimit _ (isColimitOfPreserves F p.isColimit) _
      ((hasCardinalLT_arrow_iff_of_isThin _ _ (Cardinal.IsRegular.aleph0_le Fact.out)).2 hJ)

/-- Uniformization theorem for accessible categories: if `F i : C ⥤ D` for `i : ι`
is a small family of accessible functors between accessible categories, there exists
a regular cardinal `κ` such that `C` and `D` are `κ`-accessible, and the
functors `F i` are `κ`-accessible functors which preserve `κ`-presentable objects. -/
lemma uniformization_of_small
    [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    {ι : Type*} [Small.{w} ι] (F : ι → C ⥤ D) [∀ i, Functor.IsAccessible.{w} (F i)] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalAccessibleCategory C κ ∧ IsCardinalAccessibleCategory D κ ∧
      (∀ i, (F i).IsCardinalAccessible κ) ∧
        ∀ i, (F i).PreservesCardinalPresentable κ := by
  obtain ⟨κ, _, _, _, _⟩ :
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        IsCardinalAccessibleCategory C κ ∧ IsCardinalAccessibleCategory D κ ∧
          ∀ (i : ι), (F i).IsCardinalAccessible κ := by
    obtain ⟨κ₁, _, _⟩  := IsAccessibleCategory.exists_cardinal C
    obtain ⟨κ₂, _, _⟩  := IsAccessibleCategory.exists_cardinal D
    choose κ₃ _ hκ₃ using fun i ↦ Functor.IsAccessible.exists_cardinal (F i)
    obtain ⟨κ₃', hκ₃' , hκ₃''⟩ :=
      HasCardinalLT.exists_regular_cardinal_forall (fun i ↦ (κ₃ i).ord.ToType)
    have : Fact κ₃'.IsRegular := ⟨hκ₃'⟩
    obtain ⟨κ, _, hκ₁, hκ₂, hκ₃⟩ := Cardinal.SharplyLT.exists_of_triple κ₁ κ₂ κ₃'
    refine ⟨κ, inferInstance, hκ₁.isCardinalAccessibleCategory C,
      hκ₂.isCardinalAccessibleCategory D,
      fun i ↦ Functor.isCardinalAccessible_of_le _ (show κ₃ i ≤ κ from ?_)⟩
    have := (hκ₃'' i)
    simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] at this
    exact this.le.trans hκ₃.le
  obtain ⟨κ₀, _, hκ₀⟩ : ∃ (κ₀ : Cardinal.{w}) (_ : Fact κ₀.IsRegular),
      ∀ (i : ι), (isCardinalPresentable C κ).map (F i) ≤ isCardinalPresentable D κ₀ := by
    choose κ' hκ' hκ'' using
      fun i ↦ ObjectProperty.le_isCardinalPresentable.{w} ((isCardinalPresentable C κ).map (F i))
    obtain ⟨κ'', h₁, h₂⟩ :=
      HasCardinalLT.exists_regular_cardinal_forall (fun i ↦ (κ' i).ord.ToType)
    have : Fact κ''.IsRegular := ⟨h₁⟩
    refine ⟨κ'', inferInstance, fun i ↦ (hκ'' i).trans ?_⟩
    have := h₂ i
    simp only [hasCardinalLT_iff_cardinal_mk_lt, Cardinal.mk_toType, Cardinal.card_ord] at this
    exact isCardinalPresentable_monotone _ this.le
  obtain ⟨κ', _, h₁, h₂⟩ := Cardinal.SharplyLT.exists_of_pair κ κ₀
  exact ⟨κ', inferInstance, h₁.isCardinalAccessibleCategory C,
    h₁.isCardinalAccessibleCategory D,
    fun i ↦ Functor.isCardinalAccessible_of_le _ h₁.le,
    fun i ↦ uniformization_aux _ h₁
      (fun X hX ↦ isCardinalPresentable_monotone _ h₂.le _
        (hκ₀ i _ (ObjectProperty.prop_map_obj _ _ hX)))⟩

/-- Uniformization theorem for accessible categories: if `F` is an accessible
functor between accessible categories, there exists a regular cardinal `κ`
such that `C` and `D` are `κ`-accessible, the functor `F` is `κ`-accessible
and preserves `κ`-presentable objects. -/
lemma uniformization [IsAccessibleCategory.{w} C] [IsAccessibleCategory.{w} D]
    (F : C ⥤ D) [Functor.IsAccessible.{w} F] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalAccessibleCategory C κ ∧ IsCardinalAccessibleCategory D κ ∧
      F.IsCardinalAccessible κ ∧ F.PreservesCardinalPresentable κ := by
  obtain ⟨κ, _, h₁, h₂, h₃, h₄⟩ := uniformization_of_small (fun (_ : Fin 1) ↦ F)
  exact ⟨κ, inferInstance, h₁, h₂, h₃ 0, h₄ 0⟩

/-- If `F₁ : C₁ ⥤ D₁` and `F₂ : C₂ ⥤ D₂` are accessible functors between
accessible categories, there exists a regular cardinal `κ` such that
`F₁` and `F₂` are `κ`-accessible functors between `κ`-accessible categories
and they preserve `κ`-presentable objects. -/
lemma uniformization_pair
    {C₁ C₂ D₁ D₂ : Type*} [Category* C₁] [Category* C₂] [Category* D₁] [Category* D₂]
    [IsAccessibleCategory.{w} C₁] [IsAccessibleCategory.{w} C₂]
    [IsAccessibleCategory.{w} D₁] [IsAccessibleCategory.{w} D₂]
    (F₁ : C₁ ⥤ D₁) (F₂ : C₂ ⥤ D₂)
    [Functor.IsAccessible.{w} F₁] [Functor.IsAccessible.{w} F₂] :
    ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
      IsCardinalAccessibleCategory C₁ κ ∧ IsCardinalAccessibleCategory D₁ κ ∧
      IsCardinalAccessibleCategory C₂ κ ∧ IsCardinalAccessibleCategory D₂ κ ∧
      F₁.IsCardinalAccessible κ ∧ F₂.IsCardinalAccessible κ ∧
        F₁.PreservesCardinalPresentable κ ∧ F₂.PreservesCardinalPresentable κ := by
  obtain ⟨κ, _, _, _, _, _, _, _⟩ :
      ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
        IsCardinalAccessibleCategory C₁ κ ∧ IsCardinalAccessibleCategory D₁ κ ∧
        IsCardinalAccessibleCategory C₂ κ ∧ IsCardinalAccessibleCategory D₂ κ ∧
        F₁.IsCardinalAccessible κ ∧ F₂.IsCardinalAccessible κ := by
    obtain ⟨κ₁, _, _⟩ := IsAccessibleCategory.exists_cardinal C₁
    obtain ⟨κ₁', _, _⟩ := IsAccessibleCategory.exists_cardinal D₁
    obtain ⟨κ₁'', _, _⟩ := Functor.IsAccessible.exists_cardinal F₁
    obtain ⟨κ₂, _, _⟩ := IsAccessibleCategory.exists_cardinal C₂
    obtain ⟨κ₂', _, _⟩ := IsAccessibleCategory.exists_cardinal D₂
    obtain ⟨κ₂'', _, _⟩ := Functor.IsAccessible.exists_cardinal F₂
    obtain ⟨α₁, _, h₁, h₁', h₁''⟩ := Cardinal.SharplyLT.exists_of_triple κ₁ κ₁' κ₁''
    obtain ⟨α₂, _, h₂, h₂', h₂''⟩ := Cardinal.SharplyLT.exists_of_triple κ₂ κ₂' κ₂''
    obtain ⟨κ, _, hκ₁, hκ₂⟩ := Cardinal.SharplyLT.exists_of_pair α₁ α₂
    exact ⟨κ, inferInstance,
      (h₁.trans hκ₁).isCardinalAccessibleCategory C₁,
      (h₁'.trans hκ₁).isCardinalAccessibleCategory D₁,
      (h₂.trans hκ₂).isCardinalAccessibleCategory C₂,
      (h₂'.trans hκ₂).isCardinalAccessibleCategory D₂,
      Functor.isCardinalAccessible_of_le _ (h₁''.trans hκ₁).le,
      Functor.isCardinalAccessible_of_le _ (h₂''.trans hκ₂).le⟩
  obtain ⟨κ₁, _, hκ₁⟩ := ((isCardinalPresentable C₁ κ).map F₁).le_isCardinalPresentable
  obtain ⟨κ₂, _, hκ₂⟩ := ((isCardinalPresentable C₂ κ).map F₂).le_isCardinalPresentable
  obtain ⟨κ', _, hκ, hκ₁', hκ₂'⟩ := Cardinal.SharplyLT.exists_of_triple κ κ₁ κ₂
  refine ⟨κ', inferInstance, hκ.isCardinalAccessibleCategory _,
    hκ.isCardinalAccessibleCategory _, hκ.isCardinalAccessibleCategory _,
    hκ.isCardinalAccessibleCategory _,
    Functor.isCardinalAccessible_of_le _ hκ.le,
    Functor.isCardinalAccessible_of_le _ hκ.le,
    uniformization_aux _ hκ (fun X₁ hX₁ ↦ ?_),
    uniformization_aux _ hκ (fun X₂ hX₂ ↦ ?_)⟩
  · have := hκ₁ _ (ObjectProperty.prop_map_obj _ F₁ hX₁)
    exact isCardinalPresentable_of_le _ hκ₁'.le
  · have := hκ₂ _ (ObjectProperty.prop_map_obj _ F₂ hX₂)
    exact isCardinalPresentable_of_le _ hκ₂'.le

end IsCardinalAccessibleCategory

end CategoryTheory

lemma Cardinal.SharplyLT.preservesCardinalPresentable
    {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]
    (h : κ₁.SharplyLT κ₂)
    {C D : Type*} [Category* C] [Category* D]
    [IsCardinalAccessibleCategory C κ₁] [IsCardinalAccessibleCategory D κ₁]
    (F : C ⥤ D) [F.IsCardinalAccessible κ₁] [F.PreservesCardinalPresentable κ₁] :
    F.PreservesCardinalPresentable κ₂ :=
  IsCardinalAccessibleCategory.uniformization_aux _ h
    ((Functor.PreservesCardinalPresentable.le_inverseImage_isCardinalPresentable F κ₁).trans
      (ObjectProperty.inverseImage_monotone (isCardinalPresentable_monotone D h.le) _))
