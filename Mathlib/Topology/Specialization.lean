/-
Copyright (c) 2023 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Order.Category.Preord
public import Mathlib.Topology.Category.TopCat.Basic
public import Mathlib.Topology.Order.UpperLowerSetTopology

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Specialization order

This file defines a type synonym for a topological space considered with its specialisation order.
-/

@[expose] public section

open CategoryTheory Topology

/-- Type synonym for a topological space considered with its specialisation order. -/
def Specialization (α : Type*) := α

namespace Specialization
variable {X Y Z : Type*}

/-- `toEquiv` is the "identity" function to the `Specialization` of a type. -/
@[match_pattern] def toEquiv : X ≃ Specialization X := Equiv.refl _

/-- `ofEquiv` is the identity function from the `Specialization` of a type. -/
@[match_pattern] def ofEquiv : Specialization X ≃ X := Equiv.refl _

@[simp] lemma toEquiv_symm : (@toEquiv X).symm = ofEquiv := rfl
@[simp] lemma ofEquiv_symm : (@ofEquiv X).symm = toEquiv := rfl
@[simp] lemma toEquiv_ofEquiv (a : Specialization X) : toEquiv (ofEquiv a) = a := rfl
@[simp] lemma ofEquiv_toEquiv (a : X) : ofEquiv (toEquiv a) = a := rfl

-- In Lean 3, `dsimp` would use theorems proved by `Iff.rfl`.
-- If that were still the case, this would useful as a `@[simp]` lemma,
-- despite the fact that it is provable by `simp` (but not `dsimp`).
@[simp, nolint simpNF] -- See https://github.com/leanprover-community/mathlib4/issues/10675
lemma toEquiv_inj {a b : X} : toEquiv a = toEquiv b ↔ a = b := Iff.rfl

-- In Lean 3, `dsimp` would use theorems proved by `Iff.rfl`.
-- If that were still the case, this would useful as a `@[simp]` lemma,
-- despite the fact that it is provable by `simp` (but not `dsimp`).
@[simp, nolint simpNF] -- See https://github.com/leanprover-community/mathlib4/issues/10675
lemma ofEquiv_inj {a b : Specialization X} : ofEquiv a = ofEquiv b ↔ a = b :=
  Iff.rfl

/-- A recursor for `Specialization`. Use as `induction x`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {β : Specialization X → Sort*} (h : ∀ a, β (toEquiv a)) (a : Specialization X) :
    β a :=
  h (ofEquiv a)

variable [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

instance instPreorder : Preorder (Specialization X) :=
  fast_instance% specializationPreorder X

instance instPartialOrder [T0Space X] : PartialOrder (Specialization X) :=
  fast_instance% specializationOrder X

@[simp] lemma toEquiv_le_toEquiv {a b : X} : toEquiv a ≤ toEquiv b ↔ b ⤳ a := Iff.rfl
@[simp] lemma ofEquiv_specializes_ofEquiv {a b : Specialization X} :
    ofEquiv a ⤳ ofEquiv b ↔ b ≤ a := Iff.rfl

@[simp] lemma isOpen_toEquiv_preimage [AlexandrovDiscrete X] {s : Set (Specialization X)} :
    IsOpen (toEquiv ⁻¹' s) ↔ IsUpperSet s := isOpen_iff_forall_specializes.trans forall_comm

@[simp] lemma isUpperSet_ofEquiv_preimage [AlexandrovDiscrete X] {s : Set X} :
    IsUpperSet (ofEquiv ⁻¹' s) ↔ IsOpen s := isOpen_toEquiv_preimage.symm

/-- A continuous map between topological spaces induces a monotone map between their specialization
orders. -/
def map (f : C(X, Y)) : Specialization X →o Specialization Y where
  toFun := toEquiv ∘ f ∘ ofEquiv
  monotone' := (map_continuous f).specialization_monotone

@[simp] lemma map_id : map (ContinuousMap.id X) = OrderHom.id := rfl
@[simp] lemma map_comp (g : C(Y, Z)) (f : C(X, Y)) : map (g.comp f) = (map g).comp (map f) := rfl

end Specialization

open Set Specialization WithUpperSet

/-- A preorder is isomorphic to the specialisation order of its upper set topology. -/
def orderIsoSpecializationWithUpperSetTopology (α : Type*) [Preorder α] :
    α ≃o Specialization (WithUpperSet α) where
  toEquiv := toUpperSet.trans toEquiv
  map_rel_iff' := by simp

/-- An Alexandrov-discrete space is isomorphic to the upper set topology of its specialisation
order. -/
def homeoWithUpperSetTopologyorderIso (X : Type*) [TopologicalSpace X] [AlexandrovDiscrete X] :
    X ≃ₜ WithUpperSet (Specialization X) :=
  (toEquiv.trans toUpperSet).toHomeomorph fun s ↦ by simp [Set.preimage_comp]

/-- Sends a topological space to its specialisation order. -/
@[simps]
def topToPreord : TopCat ⥤ Preord where
  obj X := .of <| Specialization X
  map f := Preord.ofHom <| Specialization.map f.hom
