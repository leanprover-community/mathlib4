/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsOfShape
public import Mathlib.CategoryTheory.Presentable.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Accessibly embedded full subcategories

Given `P : ObjectProperty C` and a regular cardinal `κ`, we introduce a
typeclass `P.IsClosedUnderCardinalFilteredColimits κ` saying that
`P` is stable under colimits of shape `J` when `J` is any small
`κ`-filtered category. If this holds and `C` has `κ`-filtered colimits,
the full subcategory `P.FullSubcategory` also has `κ`-filtered colimits,
and the inclusion functor `P.ι` commutes with them (i.e. `P.ι` is
a `κ`-accessible functor).

Following the terminology in the book by Adámek and Rosický,
we say that `P` is accessibly embedded (typeclass `P.IsAccessiblyEmbedded`)
when that there exists a regular cardinal `κ` such that
`P.IsClosedUnderCardinalFilteredColimits κ` holds.

## References

* {cite "Adamek_Rosicky_1994"}[J. Adámek, J. Rosický,
  _Locally presentable and accessible categories_]
-/

@[expose] public section

universe w

namespace CategoryTheory.ObjectProperty

open Limits Opposite

variable {C : Type*} [Category* C]

/-- For a property of object `P : ObjectProperty C` and a regular cardinal `κ`,
the typeclass `P.IsClosedUnderCardinalFilteredColimits κ` means that
`P` is stable under colimits of shape `J` for any `κ`-filtered category `J`. -/
class IsClosedUnderCardinalFilteredColimits
    (P : ObjectProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular] : Prop where
  isCardinalClosedUnderColimitsOfShape'
      (P) (κ) (J : Type w) [SmallCategory J] [IsCardinalFiltered J κ] :
    P.IsClosedUnderColimitsOfShape J := by intros; infer_instance

namespace IsClosedUnderCardinalFilteredColimits

variable (P : ObjectProperty C) (κ : Cardinal.{w}) [Fact κ.IsRegular]
  [P.IsClosedUnderCardinalFilteredColimits κ]

lemma isCardinalClosedUnderColimitsOfShape
    (J : Type*) [Category* J] [EssentiallySmall.{w} J] [IsCardinalFiltered J κ] :
    P.IsClosedUnderColimitsOfShape J := by
  rw [P.isClosedUnderColimitsOfShape_iff_of_equivalence (equivSmallModel.{w} J)]
  have := IsCardinalFiltered.of_equivalence κ (equivSmallModel.{w} J)
  exact isCardinalClosedUnderColimitsOfShape' P κ _

variable {P κ}
lemma of_le {κ' : Cardinal.{w}} [Fact κ'.IsRegular] (h : κ ≤ κ') :
    P.IsClosedUnderCardinalFilteredColimits κ' where
  isCardinalClosedUnderColimitsOfShape' J _ _ :=
    have := IsCardinalFiltered.of_le J h
    isCardinalClosedUnderColimitsOfShape P κ J

instance [HasCardinalFilteredColimits C κ] :
    HasCardinalFilteredColimits P.FullSubcategory κ where
  hasColimitsOfShape' J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have := isCardinalClosedUnderColimitsOfShape P κ J
    infer_instance

instance [HasCardinalFilteredColimits C κ] :
    P.ι.IsCardinalAccessible κ where
  preservesColimitOfShape J _ _ := by
    have := HasCardinalFilteredColimits.hasColimitsOfShape C κ J
    have := isCardinalClosedUnderColimitsOfShape P κ J
    infer_instance

include κ in
lemma isClosedUnderIsomorphisms : P.IsClosedUnderIsomorphisms where
  of_iso {X Y} e hX :=
    have := isCardinalClosedUnderColimitsOfShape P κ PUnit
    have p : P.ColimitOfShape PUnit.{w + 1} Y :=
      { diag := (Functor.const _).obj X
        ι.app _ := e.hom
        isColimit.desc s := e.inv ≫ s.ι.app .unit
        isColimit.uniq s m hm := by simp [← hm .unit]
        prop_diag_obj _ := hX }
    p.prop

instance {D : Type*} [Category* D] (F : D ⥤ C) [F.IsCardinalAccessible κ] :
    (P.inverseImage F).IsClosedUnderCardinalFilteredColimits κ where
  isCardinalClosedUnderColimitsOfShape' J _ _ := by
    have := isCardinalClosedUnderColimitsOfShape P κ J
    have := F.preservesColimitsOfShape_of_isCardinalAccessible κ J
    infer_instance

end IsClosedUnderCardinalFilteredColimits

lemma isCardinalPresentable_of_fullSubcategory
    {P : ObjectProperty C} (X : P.FullSubcategory)
    (κ : Cardinal.{w}) [Fact κ.IsRegular] [HasCardinalFilteredColimits C κ]
    [P.IsClosedUnderCardinalFilteredColimits κ]
    (hX : IsCardinalPresentable X.obj κ := by infer_instance) :
    IsCardinalPresentable X κ :=
  let e : coyoneda.obj (op X) ≅ P.ι ⋙ coyoneda.obj (op X.obj) :=
    NatIso.ofComponents (fun _ ↦ P.fullyFaithfulι.homEquiv.toIso)
  Functor.isCardinalAccessible_of_natIso e.symm _

/-- If `P : ObjectProperty C`, we say that `P` is an accessibly embedded
full subcategory when `P` is closed under `κ`-filtered colimits
for some regular cardinal `κ`. -/
class IsAccessiblyEmbedded (P : ObjectProperty C) where
  exists_cardinal (P) : ∃ (κ : Cardinal.{w}) (_ : Fact κ.IsRegular),
    P.IsClosedUnderCardinalFilteredColimits κ

end CategoryTheory.ObjectProperty
