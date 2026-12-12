/-
Copyright (c) 2025 Emily Riehl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Carlier, Emily Riehl
-/
module

public import Mathlib.CategoryTheory.Limits.Shapes.Terminal

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Terminal categories

We prove that a category is terminal if its underlying type has a `Unique` structure and the
category has an `IsDiscrete` instance. Conversely, a terminal category has a unique object and
is discrete.

We then use this to provide various examples of terminal categories.

TODO: Provide an analogous characterization of terminal categories as codiscrete categories
with a unique object.
-/

@[expose] public section

universe v u v' u'

open CategoryTheory Limits Functor

namespace CategoryTheory.Cat

/-- A discrete category with a unique object is terminal. -/
def isTerminalOfUniqueOfIsDiscrete {T : Type u} [Category.{v} T] [Unique T] [IsDiscrete T] :
    IsTerminal (Cat.of T) :=
  IsTerminal.ofUniqueHom (fun X ↦ ((const X).obj (default : T)).toCatHom)
    (fun _ _ ↦ Cat.Hom.ext <| Functor.ext (by simp [eq_iff_true_of_subsingleton]))

instance : HasTerminal Cat.{v, u} := by
  have : IsDiscrete (ShrinkHoms.{u} PUnit.{u + 1}) := {
    subsingleton _ _ := { allEq _ _ := eq_of_comp_right_eq (congrFun rfl) }
    eq_of_hom _ := rfl
  }
  exact IsTerminal.hasTerminal (X := ↧(ShrinkHoms PUnit)) isTerminalOfUniqueOfIsDiscrete

/-- Any `T : Cat.{u, u}` with a unique object and discrete homs is isomorphic to `⊤_ Cat.{u, u}.` -/
noncomputable def terminalIsoOfUniqueOfIsDiscrete
    {T : Type u} [Category.{v} T] [Unique T] [IsDiscrete T] : ⊤_ Cat.{v, u} ≅ ↧T :=
  terminalIsoIsTerminal isTerminalOfUniqueOfIsDiscrete

/-- The discrete category on `PUnit` is terminal. -/
def isTerminalDiscretePUnit : IsTerminal (Cat.of (Discrete PUnit)) :=
  isTerminalOfUniqueOfIsDiscrete

/-- Any terminal object `T : Cat.{u, u}` is isomorphic to `Cat.of (Discrete PUnit)`. -/
def isoDiscretePUnitOfIsTerminal {T : Type u} [Category.{u} T] (hT : IsTerminal (Cat.of T)) :
    Cat.of T ≅ Cat.of (Discrete PUnit) :=
  IsTerminal.uniqueUpToIso hT isTerminalDiscretePUnit

/-- A terminal category has at most one object. -/
lemma subsingleton_of_isTerminal {T : Type u} [Category.{v} T] (hT : IsTerminal (Cat.of T)) :
    Subsingleton T where
  allEq X Y := by
    have h := hT.hom_ext ((const T).obj X).toCatHom ((const T).obj Y).toCatHom
    exact congrArg (fun F : Cat.of T ⟶ Cat.of T ↦ F.toFunctor.obj X) h

/-- A terminal category has a unique object. -/
@[instance_reducible]
noncomputable def uniqueOfIsTerminal {T : Type u} [Category.{v} T] (hT : IsTerminal (Cat.of T)) :
    Unique T :=
  have := subsingleton_of_isTerminal hT
  have : Nonempty T :=
    ⟨(hT.from (Cat.of (ShrinkHoms.{u} PUnit.{u + 1}))).toFunctor.obj (ShrinkHoms.toShrinkHoms ⟨⟩)⟩
  uniqueOfSubsingleton (Classical.arbitrary T)

/-- A terminal category is discrete. -/
lemma isDiscrete_of_isTerminal {T : Type u} [Category.{v} T] (hT : IsTerminal (Cat.of T)) :
    IsDiscrete T := by
  have := subsingleton_of_isTerminal hT
  refine { subsingleton X Y := ⟨fun f g ↦ ?_⟩, eq_of_hom _ := Subsingleton.elim _ _ }
  obtain rfl := Subsingleton.elim X Y
  have h := hT.hom_ext (𝟭 T).toCatHom ((const T).obj X).toCatHom
  have key (k : X ⟶ X) : k = 𝟙 X := by
    simpa using Functor.congr_hom (congrArg Cat.Hom.toFunctor h) k
  rw [key f, key g]

end CategoryTheory.Cat
