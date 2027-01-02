/-
Copyright (c) 2027 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Localization.Predicate

/-! Properties of morphisms that exactly the inverted morphisms in the localized category

If `W : MorphismProperty C`, we introduce a typeclass `W.IsIsoIff` expressing
that `W` is precisely the class of morphisms which become isomorphisms
in the localized category.

-/

public section

namespace CategoryTheory

variable {C D : Type*} [Category* C] [Category* D] (W : MorphismProperty C) (L : C ⥤ D)
  [L.IsLocalization W]

open MorphismProperty

namespace Localization

lemma congr_inverseImage_isomorphisms {D' : Type*} [Category* D'] (L' : C ⥤ D')
    [L'.IsLocalization W] :
    (isomorphisms _).inverseImage L = (isomorphisms _).inverseImage L' := by
  ext _ _ f
  simp only [inverseImage_iff, isomorphisms.iff,
    ← isIso_iff_of_reflects_iso _ (uniq L L' W).functor]
  exact (isomorphisms _).arrow_mk_iso_iff
    (Arrow.isoMk ((compUniqFunctor L L' W).app _) ((compUniqFunctor L L' W).app _)
      (by simp [((compUniqFunctor L L' W).hom.naturality f).symm]))

end Localization

namespace MorphismProperty

/-- If `W : MorphismProperty C`, we say it satisfies to property `W.IsIsoIff`
if a morphism `f : X ⟶ Y` satisfies `W` iff `f` becomes an isomorphism
in the localized category. -/
class IsIsoIff : Prop where private mk' ::
  private mem_of_isIso_map {X Y : C} (f : X ⟶ Y) : IsIso (W.Q.map f) → W f

lemma isIsoIff_iff :
    W.IsIsoIff ↔ (isomorphisms _).inverseImage L ≤ W := by
  rw [Localization.congr_inverseImage_isomorphisms W L W.Q]
  exact ⟨fun h _ _ _ hf ↦ h.mem_of_isIso_map _ hf, fun h ↦ ⟨fun _ hf ↦ h _ hf⟩⟩

lemma isIsoIff_iff_inverseImage_eq :
    W.IsIsoIff ↔ (isomorphisms _).inverseImage L = W := by
  have : (isomorphisms _).inverseImage L = W ↔ (isomorphisms _).inverseImage L ≤ W :=
    ⟨fun h ↦ by rw [h], fun h ↦ le_antisymm h (fun _ _ _ hf ↦ Localization.inverts L W _ hf)⟩
  rw [W.isIsoIff_iff L, this]

lemma inverseImage_isomorphisms_le [W.IsIsoIff] :
    (isomorphisms _).inverseImage L ≤ W := by
  rwa [← W.isIsoIff_iff L]

lemma inverseImage_isomorphisms_eq [W.IsIsoIff] :
    (isomorphisms _).inverseImage L = W := by
  rwa [← W.isIsoIff_iff_inverseImage_eq L]

lemma isIso_map_iff [W.IsIsoIff] {X Y : C} (f : X ⟶ Y) :
    IsIso (L.map f) ↔ W f := by
  simp [← W.inverseImage_isomorphisms_eq L]

instance (priority := low) [W.IsIsoIff] : W.IsMultiplicative := by
  rw [← W.inverseImage_isomorphisms_eq (W.Q)]
  infer_instance

end MorphismProperty

end CategoryTheory
