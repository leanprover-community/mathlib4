/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public import Mathlib.CategoryTheory.Yoneda

/-!
# Chosen (co)representations of functors to `Type`

This file defines typeclasses for chosen (co)representations of functors to `Type*`.

In **Type**, every element `x : X` of every type `X` can be uniquely represented as a morphism
`homOfElement x : PUnit ⟶ X`. This can be thought of as a canonical choice of corepresenting object
for the forgetful functor, which in the case of `Type*` is just the identity. Generalizing, we can
define such a `homOfElement` any time we have `F.CorepresentableBy U` for some `F : C ⥤ Type*`, and
dually, we can define a `homFromElement` any time we have  `F.RepresentableBy W` for some
`F : Cᵒᵖ ⥤ Type*`.

This file provides typeclasses and convenience API for working with chosen (co)representations of
arbitrary functors. See `Mathlib.CategoryTheory.ConcreteCategory.Representable` for a
specialization to the important case where the category is concrete and the functor is the
canonical forgetful functor to `Type*`.

### Main definitions:
* `F.homFromElement` and `F.homOfElement` : the canonical morphisms induced by elements via the
chosen (co)representation.

### Future work
* Reimplement `CategoryTheory.homOfElement` using `(𝟭 TypeCat).homOfElement`.
  * Provide instances for common categories/functors, such as `Type*`, `TopCat`, `Cat.objects`.
* Once the upstream `CategoryTheory` files have been `to_dual`-ified, we can refactor this file
  to use `to_dual` as well.

-/

@[expose] public section

universe w v u

variable {C : Type*} [Category* C] {U W : C}
open Opposite

namespace CategoryTheory.Functor.RepresentableBy

variable {F : Cᵒᵖ ⥤ Type*} (rep : F.RepresentableBy W) {Z : C} (z z₁ z₂ : F.obj (op Z))

/-- The universal element of a representation `F.RepresentableBy W`, that represents `𝟙 U`. -/
def univ : F.obj (op W) := rep.homEquiv (𝟙 W)

/-- The unique morphism `F.obj (op Z) ⟶ W` induced by an element `z : F.obj (op Z)`. -/
def homFromElement {Z : C} (z : F.obj (op Z)) : Z ⟶ W :=
  rep.homEquiv.symm z

@[reassoc (attr := simp), elementwise (attr := simp)]
lemma homFromElement_comp {X Y : C} (y : F.obj (op Y)) (f : X ⟶ Y) :
    f ≫ rep.homFromElement y = rep.homFromElement (F.map (op f) y) :=
  rep.comp_homEquiv_symm ..

lemma homFromElement_injective :
    Function.Injective (rep.homFromElement : F.obj (op Z) → (Z ⟶ W)) :=
  rep.homEquiv.symm.injective

lemma homFromElement_inj : rep.homFromElement z₁ = rep.homFromElement z₂ ↔ z₁ = z₂ :=
  rep.homEquiv.symm.injective.eq_iff

@[simp] lemma homFromElement_univ : rep.homFromElement rep.univ = 𝟙 _ := by
  unfold homFromElement; rw [Equiv.symm_apply_eq]; rfl

@[simp]
lemma map_homFromElement_apply : F.map (op (rep.homFromElement z)) rep.univ = z := by
  apply homFromElement_injective
  rw [← homFromElement_comp, homFromElement_univ, Category.comp_id]

/-- Convenience version of `map_homFromElement_apply` in the case when the representing object `U`
maps to a unique type. -/
@[simp]
lemma map_homFromElement_apply' [Unique (F.obj (op W))]
    (a : F.obj (op W)) : F.map (op (rep.homFromElement z)) a = z := by
  nth_rw 2 [← rep.map_homFromElement_apply z]; congr; subsingleton

end RepresentableBy

namespace CorepresentableBy
variable {F : C ⥤ Type*} (corep : F.CorepresentableBy U) {Z : C} (z z₁ z₂ : F.obj Z)

/-- The chosen universal element, that co-represents `𝟙 F.coreprObj`. -/
def couniv : F.obj U := corep.homEquiv (𝟙 _)

/-- The unique morphism `W ⟶ Z` induced by an element `z : F.obj Z`. -/
def homOfElement {Z : C} (z : F.obj Z) : U ⟶ Z :=
  corep.homEquiv.symm z

@[simp, reassoc, elementwise (attr := simp)]
lemma homOfElement_comp {X Y : C} (x : F.obj X) (f : X ⟶ Y) :
    corep.homOfElement x ≫ f = corep.homOfElement (F.map f x) :=
  corep.homEquiv_symm_comp ..

lemma homOfElement_injective :
    Function.Injective (corep.homOfElement : F.obj Z → (U ⟶ Z)) :=
  corep.homEquiv.symm.injective

lemma homOfElement_inj : corep.homOfElement z₁ = corep.homOfElement z₂ ↔ z₁ = z₂ :=
  corep.homEquiv.symm.injective.eq_iff

@[simp] lemma homOfElement_couniv : corep.homOfElement corep.couniv = 𝟙 _ := by
  unfold homOfElement; rw [Equiv.symm_apply_eq]; rfl

@[simp]
lemma map_homOfElement_apply : F.map (corep.homOfElement z) corep.couniv = z := by
  apply homOfElement_injective
  rw [← homOfElement_comp, homOfElement_couniv, Category.id_comp]

/-- Convenience version of `map_homOfElement_apply` in the common case when the representing object
`U` maps to a unique type. In particular, this is true of `forget C` for many concrete categories
`C`, including `Type` itself. -/
@[simp]
lemma map_homOfElement_apply' [Unique (F.obj U)]
    (a : F.obj U) : F.map (corep.homOfElement z) a = z := by
  nth_rw 2 [← corep.map_homOfElement_apply z]; congr; subsingleton

end CategoryTheory.Functor.CorepresentableBy
