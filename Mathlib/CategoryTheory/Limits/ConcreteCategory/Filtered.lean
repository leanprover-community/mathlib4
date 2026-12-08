/-
Copyright (c) 2026 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.Limits.Types.Filtered

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Filtered colimits in concrete categories

In this file, we provide analogues to some of the API in the
`CategoryTheory.Limits.Types.FilteredColimit` namespace, for concrete categories for which the
forgetful functor preserves filtered colimits.
-/

public section

namespace CategoryTheory.Limits

section

variable {J C : Type*} [Category* J] [Category* C]
  {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [PreservesColimitsOfShape J (forget C)]
  (F : J ⥤ C) [IsFilteredOrEmpty J]

lemma IsColimit.eq_iff {t : Cocone F} (ht : IsColimit t) {i j : J} {xi : ToType <| F.obj i}
    {xj : ToType <| F.obj j} : t.ι.app i xi = t.ι.app j xj ↔ ∃ (k : _) (f : i ⟶ k) (g : j ⟶ k),
    F.map f xi = F.map g xj :=
  Types.FilteredColimit.isColimit_eq_iff _ (isColimitOfPreserves (forget C) ht)

variable {F} in
lemma IsColimit.eq_iff' {t : Cocone F} (ht : IsColimit t) {i : J} (x y : ToType <| F.obj i) :
    t.ι.app i x = t.ι.app i y ↔ ∃ (j : _) (f : i ⟶ j), F.map f x = F.map f y :=
  Types.FilteredColimit.isColimit_eq_iff' (isColimitOfPreserves (forget C) ht) x y

lemma colimit_eq_iff [HasColimit F] {i j : J} {xi : ToType <| F.obj i} {xj : ToType <| F.obj j} :
    colimit.ι F i xi = colimit.ι F j xj ↔
      ∃ (k : _) (f : i ⟶ k) (g : j ⟶ k), F.map f xi = F.map g xj :=
  (colimit.isColimit F).eq_iff _

end

section

universe u v

variable {J : Type v} {C : Type u} [Category.{v} J] [Category C]
  {FC : C → C → Type*} {CC : C → Type*}
  [∀ X Y, FunLike (FC X Y) (CC X) (CC Y)]
  [ConcreteCategory C FC] [PreservesColimitsOfShape J (forget C)]
  (F : J ⥤ C) [IsFiltered J]

variable {F} in
lemma IsColimit.eq_pairwise_of_finset {t : Cocone F} (ht : IsColimit t) {α : Type v}
    (jf : α → J) (xf : (a : α) → ToType (F.obj (jf a)))
    (hx : ∀ a b, t.ι.app (jf a) (xf a) = t.ι.app (jf b) (xf b)) (s : Finset α) :
    ∃ (k : J) (ff : (a : α) → a ∈ s → (jf a ⟶ k)), ∀ a (ha : a ∈ s) b (hb : b ∈ s),
    F.map (ff a ha) (xf a) = F.map (ff b hb) (xf b) :=
  Types.FilteredColimit.isColimit_eq_pairwise_of_finset (isColimitOfPreserves (forget C) ht)
  jf xf hx s
end


end CategoryTheory.Limits
