/-
Copyright (c) 2026 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson, Christian Merten
-/
module

public import Mathlib.CategoryTheory.Functor.KanExtension.Dense
public import Mathlib.CategoryTheory.Functor.KanExtension.Preserves
public import Mathlib.CategoryTheory.Functor.KanExtension.PreservesColimits
public import Mathlib.CategoryTheory.Limits.Indization.Category

/-!
# Universal property of `Ind C`

Let `C` be a category and `D` a category with filtered colimits. Then
any functor `C ⥤ D` left Kan extends to a filtered-colimit preserving functor `Ind C ⥤ D`.
This extension is unique in the sense that it induces an equivalence of categories between `C ⥤ D`
and the full subcategory of filtered-colimit preserving functors `Ind C ⥤ D`.

## Main results

- `Ind.yoneda : C ⥤ Ind C` is dense.
- `CategoryTheory.Ind.lanEquiv`: The left Kan extension functor `(C ⥤ D) ⥤ Ind C ⥤ D` along
  `Ind.yoneda` induces an equivalence of categories onto the full subcategory of functors
  preserving filtered colimits.
-/

@[expose] public section

universe v₁ v₂ u₁ u₂

noncomputable section

namespace CategoryTheory

open Limits

variable {C : Type u₁} {D : Type u₂} [Category.{v₁} C] [Category.{v₂} D]

namespace Ind

instance : (Ind.yoneda (C := C)).IsDense :=
  have : (Ind.yoneda ⋙ Ind.inclusion C).IsDense := .of_iso Ind.yonedaCompInclusion.symm
  .of_comp _ (Ind.inclusion C)

instance (F : C ⥤ D) [Ind.yoneda.HasPointwiseLeftKanExtension F] :
    PreservesFilteredColimitsOfSize.{v₁, v₁} (Ind.yoneda.leftKanExtension F) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

variable [HasFilteredColimitsOfSize.{v₁, v₁} D]

/-- The left Kan extension functor along `Ind.yoneda : C ⥤ Ind C`. -/
abbrev lan : (C ⥤ D) ⥤ Ind C ⥤ D :=
  Ind.yoneda.lan

/-- Left Kan extension along `Ind.yoneda : C ⥤ Ind C` is left-adjoint to the restriction. -/
abbrev lanAdjunction : Ind.lan ⊣ (Functor.whiskeringLeft C _ D).obj Ind.yoneda :=
  Ind.yoneda.lanAdjunction D

instance (F : C ⥤ D) : PreservesFilteredColimitsOfSize.{v₁, v₁} (Ind.lan.obj F) :=
  ⟨fun _ _ _ ↦ inferInstance⟩

instance (F : Ind C ⥤ D) [PreservesFilteredColimitsOfSize.{v₁, v₁} F] :
    IsIso (Ind.lanAdjunction.counit.app F) :=
  (Functor.isIso_lanAdjunction_counit_app_iff _ _).mpr (Functor.IsDense.isLeftKanExtension_id _ F)

/-- If `D` has filtered colimits, left Kan extension along `Ind.yoneda : C ⥤ Ind C` induces
an equivalence of categories between `C ⥤ D` and the full subcategory of `Ind C ⥤ D` consisting
of filtered-colimit preserving functors. -/
@[simps! functor inverse unitIso_hom]
def lanEquiv :
    C ⥤ D ≌ ObjectProperty.FullSubcategory
      (fun (G : Ind C ⥤ D) ↦ PreservesFilteredColimitsOfSize.{v₁, v₁} G) where
  functor := ObjectProperty.lift _ lan fun F ↦ inferInstance
  inverse := ObjectProperty.ι _ ⋙ (Functor.whiskeringLeft _ _ _).obj Ind.yoneda
  unitIso := asIso Ind.lanAdjunction.unit
  counitIso :=
    NatIso.ofComponents
      (fun F ↦
        have := F.property
        ObjectProperty.isoMk _ (asIso (Ind.lanAdjunction.counit.app F.obj)))
      fun f ↦ by ext : 1; simp [← Adjunction.counit_naturality]
  functor_unitIso_comp F := by ext : 1; simp [-Functor.lanAdjunction_unit]

variable (C D) in
lemma essImage_lan_eq_preservesFilteredColimitsOfSize : (Ind.lan (C := C) (D := D)).essImage =
    (PreservesFilteredColimitsOfSize.{v₁, v₁} ·) := by
  ext F
  exact ⟨fun ⟨G, ⟨e⟩⟩ ↦ preservesFilteredColimitsOfSize_of_natIso e,
    fun _ ↦ Ind.lanAdjunction.mem_essImage_of_counit_isIso F⟩

end Ind

end CategoryTheory
