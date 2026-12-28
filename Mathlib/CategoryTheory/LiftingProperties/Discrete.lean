/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.Discrete.Basic
public import Mathlib.CategoryTheory.LiftingProperties.Basic

/-!
# Lifting properties in functor from a discrete category


-/

public section

namespace CategoryTheory

lemma HasLiftingProperty.discrete {C T : Type*} [Category* C]
    {F₁ F₂ G₁ G₂ : Discrete T ⥤ C} {i : F₁ ⟶ F₂} {p : G₁ ⟶ G₂}
    (h : ∀ t, HasLiftingProperty (i.app (.mk t)) (p.app (.mk t))) :
    HasLiftingProperty i p := sorry

end CategoryTheory
