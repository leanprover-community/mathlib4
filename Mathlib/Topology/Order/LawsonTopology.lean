/-
Copyright (c) 2023 Christopher Hoskin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Hoskin
-/
module

public import Mathlib.Topology.Order.ScottTopology

/-!
# Lawson topology

This file introduces the Lawson topology on a preorder.

## Main definitions

* `Topology.lawson` - the Lawson topology is defined as the meet of the lower topology and the
  Scott topology.
* `Topology.IsLawson.lawsonBasis` - The complements of the upper closures of finite sets
  intersected with Scott open sets.

## Main statements

* `Topology.IsLawson.isTopologicalBasis` - `Topology.IsLawson.lawsonBasis` is a basis for
  `Topology.IsLawson`
* `Topology.lawsonOpen_iff_scottOpen_of_isUpperSet'` - An upper set is Lawson open if and only if it
  is Scott open
* `Topology.lawsonClosed_iff_dirSupClosed_of_isLowerSet` - A lower set is Lawson closed if and only
  if it is closed under sups of directed sets
* `Topology.IsLawson.t0Space` - The Lawson topology is T₀

## Implementation notes

A type synonym `Topology.WithLawson` is introduced and for a preorder `α`, `Topology.WithLawson α`
is made an instance of `TopologicalSpace` by `Topology.lawson`.

We define a mixin class `Topology.IsLawson` for the class of types which are both a preorder and a
topology and where the topology is `Topology.lawson`.
It is shown that `Topology.WithLawson α` is an instance of `Topology.IsLawson`.

## References

* {cite "GierzEtAl1980"}[G. Gierz, K. H. Hofmann, K. Keimel, J. D. Lawson, M. W. Mislove,
  D. S. Scott, _A Compendium of Continuous Lattices_]

## Tags

Lawson topology, preorder
-/

@[expose] public section

open Set TopologicalSpace

variable {X : Type*}

namespace Topology

/-! ### Lawson topology -/

section Lawson
section Preorder

/--
The Lawson topology is defined as the meet of `Topology.lower` and the `Topology.scott`.
-/
@[instance_reducible]
def lawson (α : Type*) [Preorder α] : TopologicalSpace α := lower α ⊓ scott α univ

variable (X) [Preorder X] [TopologicalSpace X]

/--
Predicate for an ordered topological space to be equipped with its Lawson topology.

The Lawson topology is defined as the meet of `Topology.lower` and the `Topology.scott`.
-/
class IsLawson : Prop where
  topology_eq_lawson : ‹TopologicalSpace X› = lawson X

end Preorder

namespace IsLawson
section Preorder
variable (X) [Preorder X] [TopologicalSpace X] [IsLawson X]

/-- The complements of the upper closures of finite sets intersected with Scott open sets form
a basis for the lawson topology. -/
def lawsonBasis := { s : Set X | ∃ t : Set X, t.Finite ∧ ∃ u : Set X, IsOpen[scott X univ] u ∧
      u \ upperClosure t = s }

protected theorem isTopologicalBasis : TopologicalSpace.IsTopologicalBasis (lawsonBasis X) := by
  have lawsonBasis_image2 : lawsonBasis X =
      (image2 (fun x x_1 ↦ ⇑WithLower.toLower ⁻¹' x ∩ ⇑WithScott.toScott ⁻¹' x_1)
        (IsLower.lowerBasis (WithLower X)) {U | IsOpen[scott X univ] U}) := by
    rw [lawsonBasis, image2, IsLower.lowerBasis]
    simp_rw [sdiff_eq_compl_inter]
    aesop
  rw [lawsonBasis_image2]
  convert!
    IsTopologicalBasis.inf_induced IsLower.isTopologicalBasis
      (isTopologicalBasis_opens (X := WithScott X)) WithLower.toLower WithScott.toScott
  rw [@topology_eq_lawson X _ _ _, lawson]
  apply (congrArg₂ min _) _
  · let _ := lower X
    exact (@IsLower.withLowerHomeomorph X ‹_› (lower X) ⟨rfl⟩).isInducing.eq_induced
  · let _ := scott X univ
    exact (@IsScott.withScottHomeomorph X _ (scott X univ) ⟨rfl⟩).isInducing.eq_induced

end Preorder
end IsLawson

/--
Type synonym for a preorder equipped with the Lawson topology.
-/
def WithLawson (α : Type*) := α

namespace WithLawson

/-- `toLawson` is the identity function to the `WithLawson` of a type. -/
@[match_pattern] def toLawson : X ≃ WithLawson X := Equiv.refl _

/-- `ofLawson` is the identity function from the `WithLawson` of a type. -/
@[match_pattern] def ofLawson : WithLawson X ≃ X := Equiv.refl _

@[simp] lemma to_Lawson_symm_eq : (@toLawson X).symm = ofLawson := rfl
@[simp] lemma of_Lawson_symm_eq : (@ofLawson X).symm = toLawson := rfl
@[simp] lemma toLawson_ofLawson (a : WithLawson X) : toLawson (ofLawson a) = a := rfl
@[simp] lemma ofLawson_toLawson (a : X) : ofLawson (toLawson a) = a := rfl

lemma toLawson_inj {a b : X} : toLawson a = toLawson b ↔ a = b := Iff.rfl

lemma ofLawson_inj {a b : WithLawson X} : ofLawson a = ofLawson b ↔ a = b := Iff.rfl

/-- A recursor for `WithLawson`. Use as `induction x`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {β : WithLawson X → Sort*}
    (h : ∀ a, β (toLawson a)) : ∀ a, β a := fun a => h (ofLawson a)

instance [Nonempty X] : Nonempty (WithLawson X) := ‹Nonempty X›
instance [Inhabited X] : Inhabited (WithLawson X) := ‹Inhabited X›

variable [Preorder X]

instance instPreorder : Preorder (WithLawson X) := ‹Preorder X›

instance instTopologicalSpace : TopologicalSpace (WithLawson X) :=
  -- fast_instance% lawson X fails
  letI : TopologicalSpace X := lawson X
  inferInstanceAs <| TopologicalSpace X

instance instIsLawson : IsLawson (WithLawson X) := ⟨rfl⟩

/-- If `X` is equipped with the Lawson topology, then it is homeomorphic to `WithLawson X`.
-/
def homeomorph [TopologicalSpace X] [IsLawson X] : WithLawson X ≃ₜ X :=
  ofLawson.toHomeomorphOfIsInducing ⟨IsLawson.topology_eq_lawson (X := X) ▸ induced_id.symm⟩

theorem isOpen_preimage_ofLawson {S : Set X} :
    IsOpen (ofLawson ⁻¹' S) ↔ (lawson X).IsOpen S := Iff.rfl

theorem isClosed_preimage_ofLawson {S : Set X} :
    IsClosed (ofLawson ⁻¹' S) ↔ IsClosed[lawson X] S := Iff.rfl

theorem isOpen_def {T : Set (WithLawson X)} :
    IsOpen T ↔ (lawson X).IsOpen (toLawson ⁻¹' T) := Iff.rfl

end WithLawson
end Lawson

section Preorder

variable [Preorder X]

lemma lawson_le_scott : lawson X ≤ scott X univ := inf_le_right

lemma lawson_le_lower : lawson X ≤ lower X := inf_le_left

lemma scottHausdorff_le_lawson : scottHausdorff X univ ≤ lawson X :=
  le_inf scottHausdorff_le_lower scottHausdorff_le_scott

lemma lawsonClosed_of_scottClosed (s : Set X) (h : IsClosed (WithScott.ofScott ⁻¹' s)) :
    IsClosed (WithLawson.ofLawson ⁻¹' s) := h.mono lawson_le_scott

lemma lawsonClosed_of_lowerClosed (s : Set X) (h : IsClosed (WithLower.ofLower ⁻¹' s)) :
    IsClosed (WithLawson.ofLawson ⁻¹' s) := h.mono lawson_le_lower

/-- An upper set is Lawson open if and only if it is Scott open -/
lemma lawsonOpen_iff_scottOpen_of_isUpperSet {s : Set X} (h : IsUpperSet s) :
    IsOpen (WithLawson.ofLawson ⁻¹' s) ↔ IsOpen (WithScott.ofScott ⁻¹' s) :=
  ⟨fun hs => IsScott.isOpen_iff_isUpperSet_and_scottHausdorff_open (D := univ).mpr
    ⟨h, (scottHausdorff_le_lawson s) hs⟩, lawson_le_scott _⟩

variable (L : TopologicalSpace X) (S : TopologicalSpace X)
variable [@IsLawson X _ L] [@IsScott X univ _ S]

lemma isLawson_le_isScott : L ≤ S := by
  rw [@IsScott.topology_eq X univ _ S _, @IsLawson.topology_eq_lawson X _ L _]
  exact inf_le_right

lemma scottHausdorff_le_isLawson : scottHausdorff X univ ≤ L := by
  rw [@IsLawson.topology_eq_lawson X _ L _]
  exact scottHausdorff_le_lawson

/-- An upper set is Lawson open if and only if it is Scott open -/
lemma lawsonOpen_iff_scottOpen_of_isUpperSet' (s : Set X) (h : IsUpperSet s) :
    IsOpen[L] s ↔ IsOpen[S] s := by
  rw [@IsLawson.topology_eq_lawson X _ L _, @IsScott.topology_eq X univ _ S _]
  exact lawsonOpen_iff_scottOpen_of_isUpperSet h

lemma lawsonClosed_iff_scottClosed_of_isLowerSet (s : Set X) (h : IsLowerSet s) :
    IsClosed[L] s ↔ IsClosed[S] s := by
  rw [← @isOpen_compl_iff, ← isOpen_compl_iff,
    (lawsonOpen_iff_scottOpen_of_isUpperSet' L S _ (isUpperSet_compl.mpr h))]

include S in
/-- A lower set is Lawson closed if and only if it is closed under sups of directed sets -/
lemma lawsonClosed_iff_dirSupClosed_of_isLowerSet (s : Set X) (h : IsLowerSet s) :
    IsClosed[L] s ↔ DirSupClosed s := by
  rw [lawsonClosed_iff_scottClosed_of_isLowerSet L S _ h,
    @IsScott.isClosed_iff_isLowerSet_and_dirSupClosed]
  simp_all

end Preorder

namespace IsLawson
variable [PartialOrder X] [TopologicalSpace X] [IsLawson X]

set_option backward.isDefEq.respectTransparency false in
/-- The Lawson topology on a partial order is T₁. -/
-- see Note [lower instance priority]
instance (priority := 90) toT1Space : T1Space X where
  t1 a := by
    simp +instances only [IsLawson.topology_eq_lawson]
    rw [← (Set.OrdConnected.upperClosure_inter_lowerClosure ordConnected_singleton),
      ← WithLawson.isClosed_preimage_ofLawson, preimage_inter]
    have h₁ : IsClosed (WithLower.ofLower ⁻¹' (↑(upperClosure {a}) : Set X)) :=
      IsLower.isClosed_upperClosure (α := WithLower X) (finite_singleton a)
    apply IsClosed.inter (lawsonClosed_of_lowerClosed _ h₁)
    rw [lowerClosure_singleton, LowerSet.coe_Iic, ← WithLawson.isClosed_preimage_ofLawson]
    exact lawsonClosed_of_scottClosed _ isClosed_Iic

end IsLawson

end Topology
