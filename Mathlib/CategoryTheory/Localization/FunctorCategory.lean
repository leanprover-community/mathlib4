/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Localization.LocalizerMorphism

/-!
# Left whiskering functors as a localizer morphisms

-/

public section

namespace CategoryTheory

variable {J J' C D : Type*} [Category* J] [Category* J'] [Category* C] [Category* D]
  (W : MorphismProperty C) (F : J ⥤ J')

/-- If `W : MorphismProperty C` and `F : J ⥤ J'`, this is the
left whiskering functor `(J' ⥤ C) ⥤ J ⥤ C` as a localizer morphism. -/
@[expose, simps, implicit_reducible]
def LocalizerMorphism.whiskeringLeft :
    LocalizerMorphism (W.functorCategory J') (W.functorCategory J) where
  functor := (Functor.whiskeringLeft _ _ C).obj F
  map _ _ _ hf _ := hf _

instance [F.IsEquivalence] :
    (LocalizerMorphism.whiskeringLeft W F).functor.IsEquivalence := by
  dsimp
  infer_instance

open MorphismProperty in
instance [F.IsEquivalence] [W.RespectsIso] :
    (LocalizerMorphism.whiskeringLeft W F).IsLocalizedEquivalence :=
  .of_equivalence _ (by
    dsimp
    rw [← dsimp% inverseImage_equivalence_inverse_eq_map_functor _ F.asEquivalence.congrLeft]
    intro _ _ _ hf _
    apply hf)

instance (L : (J ⥤ C) ⥤ D) [L.IsLocalization (W.functorCategory _)]
    [W.RespectsIso] [F.IsEquivalence] :
    ((Functor.whiskeringLeft _ _ C).obj F ⋙ L).IsLocalization (W.functorCategory _) := by
  rw [← LocalizerMorphism.whiskeringLeft_functor W]
  infer_instance

end CategoryTheory
