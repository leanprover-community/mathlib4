/-
Copyright (c) 2026 Dagur Asgeirsson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Dagur Asgeirsson, Robert Maxton
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Forget
public import Mathlib.CategoryTheory.HomOfElement
public import Mathlib.CategoryTheory.Yoneda

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Representable functors in concrete categories

This file provides some API for the situation `(F ⋙ forget D).RepresentableBy Y`, and in particular
the case of `(forget D).RepresentableBy Y` itself.
-/

@[expose] public section

namespace CategoryTheory.Functor.RepresentableBy

open Opposite

variable {C D : Type*} [Category* C] [Category* D] {F : Cᵒᵖ ⥤ D}
    {CD : D → Type*} {FD : D → D → Type*} [∀ X Y, FunLike (FD X Y) (CD X) (CD Y)]
    [ConcreteCategory D FD] {Y : C} (α : (F ⋙ forget D).RepresentableBy Y)

/-- The natural bijection `(X ⟶ Y) ≃ F.obj (op X)`. -/
def homEquiv' {X : C} : (X ⟶ Y) ≃ ToType (F.obj (op X)) := α.homEquiv

lemma homEquiv'_comp {X X' : C} (f : X ⟶ X') (g : X' ⟶ Y) :
    α.homEquiv' (f ≫ g) = F.map f.op (α.homEquiv' g) := α.homEquiv_comp _ _

end CategoryTheory.Functor.RepresentableBy

/-!
For now, we just repeat everything derived from `CorepresentableBy` for the special case
when the functor is the forgetful functor, because the `simp` discrimination tree will generally
not recognize `CC` and `FC` as the same as `(forget C).obj` and `.map`.

In particular, that includes `CorepresentableBy` itself, of which we make a specialized `abbrev`
so that we can have both dot-projection notation and directly specify the types of its API lemmata.
-/


universe w v u

namespace CategoryTheory.ConcreteCategory

variable {C : Type u} [Category.{v} C] {FC : C → C → Type*} {CC : C → Type w}
  [∀ X Y : C, FunLike (FC X Y) (CC X) (CC Y)] [ConcreteCategory C FC] (U : C)
  (fcorep : (forget C).CorepresentableBy U)
  -- [c : (forget C).ChosenCorepresentation]
  {Z Y : C}


/-- A specialized abbrev for `(forget C).CorepresentableBy U`.  -/
abbrev ForgetCorepresentableBy := (forget C).CorepresentableBy U

/-- The chosen universal element, that co-represents `𝟙 (forget C).coreprObj`. -/
abbrev couniv : CC U := fcorep.couniv

/-- The unique morphism `(forget C).coreprObj ⟶ Z` corresponding to an element `z : ↥Z`. This
generalizes the function `fun ⟨⟩ ↦ z` from `PUnit` in `TypeCat`. -/
abbrev homOfElement (z : CC Z) : U ⟶ Z := fcorep.homOfElement z

@[simp] lemma homOfElement_apply (z : CC Z) : fcorep.homOfElement z fcorep.couniv = z :=
  fcorep.map_homOfElement_apply ..

@[simp] lemma homOfElement_apply' [Unique (CC U)]
    (z : CC Z) (u : CC U) : fcorep.homOfElement z u = z :=
  fcorep.map_homOfElement_apply' z u

@[simp, reassoc, elementwise nosimp (attr := simp)]
lemma homOfElement_comp (x : CC Z) (g : Z ⟶ Y) :
    fcorep.homOfElement x ≫ g = fcorep.homOfElement (g x) :=
  fcorep.homEquiv_symm_comp ..

lemma homOfElement_injective :
    Function.Injective (fcorep.homOfElement : CC Z → (U ⟶ Z)) :=
  fcorep.homEquiv.symm.injective

lemma homOfElement_inj {x y : CC Z} : fcorep.homOfElement x = fcorep.homOfElement y ↔ x = y := by
  rw [← fcorep.homEquiv.symm.injective.eq_iff]; rfl

@[simp] lemma homOfElement_couniv : fcorep.homOfElement fcorep.couniv = 𝟙 _ := by
  simp

lemma homOfElement_ext_iff {f g : U ⟶ Z} :  f = g ↔ f fcorep.couniv = g fcorep.couniv where
  mp := by rintro rfl; rfl
  mpr h := by
    replace h := congrArg fcorep.homOfElement h
    simpa [← homOfElement_comp, homOfElement_couniv] using h

alias ⟨_, homOfElement_ext⟩ := homOfElement_ext_iff

/-- When the forgetful functor of a concrete category is corepresentable, pointwise equality of
morphisms can be tested by composition with `homOfElement`. -/
lemma hom_ext_iff' {X Y : C} (f g : X ⟶ Y) :
    f = g ↔ ∀ x : CC X, fcorep.homOfElement x ≫ f = fcorep.homOfElement x ≫ g where
  mp h := by simp [h]
  mpr h := by
    simp_rw [homOfElement_comp, homOfElement_inj] at h
    rwa [ConcreteCategory.hom_ext_iff]

/-- When the forgetful functor of a concrete category is corepresentable, equality of morphisms at
a point can be tested via `homOfElement`. -/
lemma hom_apply_eq_iff {X Y : C} (f g : X ⟶ Y) (x : CC X) :
    f x = g x ↔ fcorep.homOfElement x ≫ f = fcorep.homOfElement x ≫ g where
  mp h := by simp [h]
  mpr h := by simp_rw [homOfElement_comp, homOfElement_inj] at h; exact h

alias ⟨_, hom_ext'⟩ := hom_ext_iff'

lemma apply_eq_iff_homOfElement_comp {X Z : C} (f : X ⟶ Z) (g : Y ⟶ Z)
    (x : CC X) (y : CC Y) : f x = g y ↔
      fcorep.homOfElement x ≫ f = fcorep.homOfElement y ≫ g := by
  simp [fcorep.homOfElement_comp, fcorep.homOfElement_inj]

end CategoryTheory.ConcreteCategory
