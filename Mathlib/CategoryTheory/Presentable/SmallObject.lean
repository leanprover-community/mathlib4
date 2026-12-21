/-
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.SmallObject.Basic

/-!
# The small object argument in locally presentable categories

-/

public section

universe w

namespace CategoryTheory

open Limits

namespace IsLocallyPresentable

instance {C : Type*} [Category* C] [IsLocallyPresentable.{w} C]
    (W : MorphismProperty C) [MorphismProperty.IsSmall.{w} W] :
    MorphismProperty.HasSmallObjectArgument.{w} W where
  exists_cardinal := by
    choose κ' _ hκ' using fun (w : W.toSet) ↦ IsPresentable.exists_cardinal.{w} w.val.left
    obtain ⟨κ, _, hκ⟩ :=
      HasCardinalLT.exists_regular_cardinal_forall (fun w ↦ (κ' w).ord.ToType)
    have : Fact κ.IsRegular := ⟨by assumption⟩
    replace hκ (w : W.toSet) : IsCardinalPresentable w.val.left κ :=
      isCardinalPresentable_of_le _ (by simpa using (hκ w).le)
    have : Nonempty κ.ord.ToType :=
      Cardinal.nonempty_ord_toType (Cardinal.IsRegular.ne_zero Fact.out)
    have : OrderBot κ.ord.ToType := WellFoundedLT.toOrderBot _
    exact ⟨κ, inferInstance, inferInstance,
      { preservesColimit {A _ _ _} i hi _ _ := by
          have : IsCardinalPresentable A κ := hκ ⟨i, hi⟩
          have := preservesColimitsOfShape_of_isCardinalPresentable A κ κ.ord.ToType
          infer_instance }⟩

end IsLocallyPresentable

end CategoryTheory
