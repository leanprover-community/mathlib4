/-
Copyright (c) 2023 Christopher Hoskin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Hoskin
-/
module

public import Mathlib.Topology.AlexandrovDiscrete
public import Mathlib.Topology.ContinuousMap.Basic
public import Mathlib.Topology.Order.LowerUpperTopology

import Mathlib.Basic.Logic.Lemmas

/-!
# Upper and lower sets topologies

This file introduces the upper set topology on a preorder as the topology where the open sets are
the upper sets and the lower set topology on a preorder as the topology where the open sets are
the lower sets.

In general the upper set topology does not coincide with the upper topology and the lower set
topology does not coincide with the lower topology.

## Main statements

* `Topology.IsUpperSet.toAlexandrovDiscrete`: The upper set topology is Alexandrov-discrete.
* `Topology.IsUpperSet.isClosed_iff_isLowerSet` - a set is closed if and only if it is a Lower set
* `Topology.IsUpperSet.closure_eq_lowerClosure` - topological closure coincides with lower closure
* `Topology.IsUpperSet.monotone_iff_continuous` - the continuous functions are the monotone
  functions
* `IsUpperSet.monotone_to_upperTopology_continuous`: A monotone map from a preorder with the upper
  set topology to a preorder with the upper topology is continuous.

We provide the upper set topology in three ways (and similarly for the lower set topology):

* `Topology.upperSet`: The upper set topology as a `TopologicalSpace α`
* `Topology.IsUpperSet`: Prop-valued mixin typeclass stating that an existing topology is the upper
  set topology.
* `Topology.WithUpperSet`: Type synonym equipping a preorder with its upper set topology.

## Motivation

An Alexandrov topology is a topology where the intersection of any collection of open sets is open.
The upper set topology is an Alexandrov topology and, given any Alexandrov topological space, we can
equip it with a preorder (namely the specialization preorder) whose upper set topology coincides
with the original topology. See `Topology.Specialization`.

## Tags

upper set topology, lower set topology, preorder, Alexandrov
-/

@[expose] public section

open Set TopologicalSpace Filter

variable {X Y γ : Type*}

namespace Topology

/--
Topology whose open sets are upper sets.

Note: In general the upper set topology does not coincide with the upper topology.
-/
@[instance_reducible]
def upperSet (α : Type*) [Preorder α] : TopologicalSpace α where
  IsOpen := IsUpperSet
  isOpen_univ := isUpperSet_univ
  isOpen_inter _ _ := IsUpperSet.inter
  isOpen_sUnion _ := isUpperSet_sUnion

/--
Topology whose open sets are lower sets.

Note: In general the lower set topology does not coincide with the lower topology.
-/
@[instance_reducible]
def lowerSet (α : Type*) [Preorder α] : TopologicalSpace α where
  IsOpen := IsLowerSet
  isOpen_univ := isLowerSet_univ
  isOpen_inter _ _ := IsLowerSet.inter
  isOpen_sUnion _ := isLowerSet_sUnion

/-- Type synonym for a preorder equipped with the upper set topology. -/
def WithUpperSet (α : Type*) := α

namespace WithUpperSet

/-- `toUpperSet` is the identity function to the `WithUpperSet` of a type. -/
@[match_pattern] def toUpperSet : X ≃ WithUpperSet X := Equiv.refl _

/-- `ofUpperSet` is the identity function from the `WithUpperSet` of a type. -/
@[match_pattern] def ofUpperSet : WithUpperSet X ≃ X := Equiv.refl _

@[simp] lemma toUpperSet_symm : (@toUpperSet X).symm = ofUpperSet := rfl
@[simp] lemma ofUpperSet_symm : (@ofUpperSet X).symm = toUpperSet := rfl
@[simp] lemma toUpperSet_ofUpperSet (a : WithUpperSet X) : toUpperSet (ofUpperSet a) = a := rfl
@[simp] lemma ofUpperSet_toUpperSet (a : X) : ofUpperSet (toUpperSet a) = a := rfl
lemma toUpperSet_inj {a b : X} : toUpperSet a = toUpperSet b ↔ a = b := Iff.rfl
lemma ofUpperSet_inj {a b : WithUpperSet X} : ofUpperSet a = ofUpperSet b ↔ a = b := Iff.rfl

/-- A recursor for `WithUpperSet`. Use as `induction x`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {motive : WithUpperSet X → Sort*} (toUpperSet : ∀ a, motive (toUpperSet a)) :
    ∀ a, motive a :=
  fun a => toUpperSet (ofUpperSet a)

instance [Nonempty X] : Nonempty (WithUpperSet X) := ‹Nonempty X›
instance [Inhabited X] : Inhabited (WithUpperSet X) := ‹Inhabited X›

variable [Preorder X] [Preorder Y]

instance : Preorder (WithUpperSet X) := ‹Preorder X›

instance : TopologicalSpace (WithUpperSet X) :=
  fast_instance% upperSet X

lemma ofUpperSet_le_iff {a b : WithUpperSet X} : ofUpperSet a ≤ ofUpperSet b ↔ a ≤ b := Iff.rfl
lemma toUpperSet_le_iff {a b : X} : toUpperSet a ≤ toUpperSet b ↔ a ≤ b := Iff.rfl

/-- `ofUpperSet` as an `OrderIso` -/
def ofUpperSetOrderIso : WithUpperSet X ≃o X where
  toEquiv := ofUpperSet
  map_rel_iff' := ofUpperSet_le_iff

/-- `toUpperSet` as an `OrderIso` -/
def toUpperSetOrderIso : X ≃o WithUpperSet X where
  toEquiv := toUpperSet
  map_rel_iff' := toUpperSet_le_iff

end WithUpperSet

/-- Type synonym for a preorder equipped with the lower set topology. -/
def WithLowerSet (α : Type*) := α

namespace WithLowerSet

/-- `toLowerSet` is the identity function to the `WithLowerSet` of a type. -/
@[match_pattern] def toLowerSet : X ≃ WithLowerSet X := Equiv.refl _

/-- `ofLowerSet` is the identity function from the `WithLowerSet` of a type. -/
@[match_pattern] def ofLowerSet : WithLowerSet X ≃ X := Equiv.refl _

@[simp] lemma toLowerSet_symm : (@toLowerSet X).symm = ofLowerSet := rfl
@[simp] lemma ofLowerSet_symm : (@ofLowerSet X).symm = toLowerSet := rfl
@[simp] lemma toLowerSet_ofLowerSet (a : WithLowerSet X) : toLowerSet (ofLowerSet a) = a := rfl
@[simp] lemma ofLowerSet_toLowerSet (a : X) : ofLowerSet (toLowerSet a) = a := rfl
lemma toLowerSet_inj {a b : X} : toLowerSet a = toLowerSet b ↔ a = b := Iff.rfl
lemma ofLowerSet_inj {a b : WithLowerSet X} : ofLowerSet a = ofLowerSet b ↔ a = b := Iff.rfl

/-- A recursor for `WithLowerSet`. Use as `induction x`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {motive : WithLowerSet X → Sort*} (toLowerSet : ∀ a, motive (toLowerSet a)) :
    ∀ a, motive a :=
  fun a => toLowerSet (ofLowerSet a)

instance [Nonempty X] : Nonempty (WithLowerSet X) := ‹Nonempty X›
instance [Inhabited X] : Inhabited (WithLowerSet X) := ‹Inhabited X›

variable [Preorder X]

instance : Preorder (WithLowerSet X) := ‹Preorder X›

instance : TopologicalSpace (WithLowerSet X) :=
  fast_instance% lowerSet X

lemma ofLowerSet_le_iff {a b : WithLowerSet X} : ofLowerSet a ≤ ofLowerSet b ↔ a ≤ b := Iff.rfl
lemma toLowerSet_le_iff {a b : X} : toLowerSet a ≤ toLowerSet b ↔ a ≤ b := Iff.rfl

/-- `ofLowerSet` as an `OrderIso` -/
def ofLowerSetOrderIso : WithLowerSet X ≃o X where
  toEquiv := ofLowerSet
  map_rel_iff' := ofLowerSet_le_iff

/-- `toLowerSet` as an `OrderIso` -/
def toLowerSetOrderIso : X ≃o WithLowerSet X where
  toEquiv := toLowerSet
  map_rel_iff' := toLowerSet_le_iff

end WithLowerSet

/--
The Upper Set topology is homeomorphic to the Lower Set topology on the dual order
-/
def WithUpperSet.toDualHomeomorph [Preorder X] : WithUpperSet X ≃ₜ WithLowerSet Xᵒᵈ where
  toFun := OrderDual.toDual
  invFun := OrderDual.ofDual
  left_inv := OrderDual.toDual_ofDual
  right_inv := OrderDual.ofDual_toDual
  continuous_toFun := continuous_coinduced_rng
  continuous_invFun := continuous_coinduced_rng

/-- Prop-valued mixin for an ordered topological space to be
The upper set topology is the topology where the open sets are the upper sets. In general the upper
set topology does not coincide with the upper topology.
-/
protected class IsUpperSet (X : Type*) [t : TopologicalSpace X] [Preorder X] : Prop where
  topology_eq_upperSetTopology : t = upperSet X

attribute [nolint docBlame] IsUpperSet.topology_eq_upperSetTopology

instance [Preorder X] : Topology.IsUpperSet (WithUpperSet X) := ⟨rfl⟩

instance [Preorder X] : @Topology.IsUpperSet X (upperSet X) _ := by
  let := upperSet X
  exact ⟨rfl⟩

/--
The lower set topology is the topology where the open sets are the lower sets. In general the lower
set topology does not coincide with the lower topology.
-/
protected class IsLowerSet (X : Type*) [t : TopologicalSpace X] [Preorder X] : Prop where
  topology_eq_lowerSetTopology : t = lowerSet X

attribute [nolint docBlame] IsLowerSet.topology_eq_lowerSetTopology

instance [Preorder X] : Topology.IsLowerSet (WithLowerSet X) := ⟨rfl⟩

instance [Preorder X] : @Topology.IsLowerSet X (lowerSet X) _ := by
  let := lowerSet X
  exact ⟨rfl⟩

namespace IsUpperSet

section Preorder

variable (X)
variable [Preorder X] [TopologicalSpace X] [Topology.IsUpperSet X] {s : Set X}

lemma topology_eq : ‹_› = upperSet X := topology_eq_upperSetTopology

variable {X}

set_option backward.isDefEq.respectTransparency false in
instance _root_.OrderDual.instIsLowerSet : Topology.IsLowerSet Xᵒᵈ where
  topology_eq_lowerSetTopology := by ext; rw [IsUpperSet.topology_eq X]

/-- If `X` is equipped with the upper set topology, then it is homeomorphic to
`WithUpperSet X`. -/
def WithUpperSetHomeomorph : WithUpperSet X ≃ₜ X :=
  WithUpperSet.ofUpperSet.toHomeomorphOfIsInducing ⟨topology_eq X ▸ induced_id.symm⟩

lemma isOpen_iff_isUpperSet : IsOpen s ↔ IsUpperSet s := by
  rw [topology_eq X]
  rfl

instance toAlexandrovDiscrete : AlexandrovDiscrete X where
  isOpen_sInter S := by simpa only [isOpen_iff_isUpperSet] using isUpperSet_sInter (α := X)

-- c.f. isClosed_iff_lower_and_subset_implies_LUB_mem
lemma isClosed_iff_isLowerSet : IsClosed s ↔ IsLowerSet s := by
  rw [← isOpen_compl_iff, isOpen_iff_isUpperSet, isLowerSet_compl.symm, compl_compl]

@[deprecated (since := "2026-10-17")]
alias isClosed_iff_isLower := isClosed_iff_isLowerSet

lemma closure_eq_lowerClosure {s : Set X} : closure s = lowerClosure s := by
  rw [subset_antisymm_iff]
  refine ⟨?_, lowerClosure_min subset_closure (isClosed_iff_isLowerSet.1 isClosed_closure)⟩
  apply closure_minimal subset_lowerClosure _
  rw [isClosed_iff_isLowerSet]
  exact LowerSet.lower (lowerClosure s)

/--
The closure of a singleton `{a}` in the upper set topology is the right-closed left-infinite
interval `(-∞,a]`.
-/
@[simp] lemma closure_singleton {a : X} : closure {a} = Iic a := by
  rw [closure_eq_lowerClosure, lowerClosure_singleton]
  rfl

lemma specializes_iff_le {a b : X} : a ⤳ b ↔ b ≤ a := by
  simp only [specializes_iff_closure_subset, closure_singleton, Iic_subset_Iic]

lemma nhdsKer_eq_upperClosure (s : Set X) : nhdsKer s = ↑(upperClosure s) := by
  ext; simp [mem_nhdsKer_iff_specializes, specializes_iff_le]

@[simp] lemma nhdsKer_singleton (a : X) : nhdsKer {a} = Ici a := by
  rw [nhdsKer_eq_upperClosure, upperClosure_singleton, UpperSet.coe_Ici]

lemma nhds_eq_principal_Ici (a : X) : 𝓝 a = 𝓟 (Ici a) := by
  rw [← principal_nhdsKer_singleton, nhdsKer_singleton]

lemma nhdsSet_eq_principal_upperClosure (s : Set X) : 𝓝ˢ s = 𝓟 ↑(upperClosure s) := by
  rw [← principal_nhdsKer, nhdsKer_eq_upperClosure]

protected theorem IsOpen.Ioi (a : X) : IsOpen (Ioi a) :=
  isOpen_iff_isUpperSet.mpr <| .Ioi a

protected theorem IsOpen.Ici (a : X) : IsOpen (Ici a) :=
  isOpen_iff_isUpperSet.mpr <| .Ici a

protected theorem IsClosed.Iio (a : X) : IsClosed (Iio a) :=
  isClosed_iff_isLowerSet.mpr <| .Iio a

protected theorem IsClosed.Iic (a : X) : IsClosed (Iic a) :=
  isClosed_iff_isLowerSet.mpr <| .Iic a

end Preorder

protected lemma _root_.Topology.isUpperSet_iff_nhds {X : Type*} [TopologicalSpace X] [Preorder X] :
    Topology.IsUpperSet X ↔ (∀ a : X, 𝓝 a = 𝓟 (Ici a)) where
  mp _ a := nhds_eq_principal_Ici a
  mpr hα := ⟨by simp [TopologicalSpace.ext_iff_nhds, hα, nhds_eq_principal_Ici]⟩

instance : Topology.IsUpperSet Prop := by
  simp [Topology.isUpperSet_iff_nhds, Prop.forall]

section maps

variable [Preorder X] [Preorder Y]

open Topology

protected lemma monotone_iff_continuous [TopologicalSpace X] [TopologicalSpace Y]
    [Topology.IsUpperSet X] [Topology.IsUpperSet Y] {f : X → Y} : Monotone f ↔ Continuous f := by
  constructor
  · intro hf
    simp_rw [continuous_def, isOpen_iff_isUpperSet]
    exact fun _ hs ↦ IsUpperSet.preimage hs hf
  · intro hf a b hab
    rw [← mem_Iic, ← closure_singleton] at hab ⊢
    apply Continuous.closure_preimage_subset hf {f b}
    apply mem_of_mem_of_subset hab
    apply closure_mono
    rw [singleton_subset_iff, mem_preimage, mem_singleton_iff]

lemma monotone_to_upperTopology_continuous [TopologicalSpace X] [TopologicalSpace Y]
    [Topology.IsUpperSet X] [IsUpper Y] {f : X → Y} (hf : Monotone f) : Continuous f := by
  simp_rw [continuous_def, isOpen_iff_isUpperSet]
  intro s hs
  exact (IsUpper.isUpperSet_of_isOpen hs).preimage hf

lemma upperSet_le_upper {t₁ t₂ : TopologicalSpace X} [@Topology.IsUpperSet X t₁ _]
    [@Topology.IsUpper X t₂ _] : t₁ ≤ t₂ := fun s hs => by
  rw [@isOpen_iff_isUpperSet X _ t₁]
  exact IsUpper.isUpperSet_of_isOpen hs

end maps

end IsUpperSet

namespace IsLowerSet

section Preorder

variable (X)
variable [Preorder X] [TopologicalSpace X] [Topology.IsLowerSet X] {s : Set X}

lemma topology_eq : ‹_› = lowerSet X := topology_eq_lowerSetTopology

variable {X}

set_option backward.isDefEq.respectTransparency false in
instance _root_.OrderDual.instIsUpperSet : Topology.IsUpperSet Xᵒᵈ where
  topology_eq_upperSetTopology := by ext; rw [IsLowerSet.topology_eq X]

/-- If `X` is equipped with the lower set topology, then it is homeomorphic to `WithLowerSet X`. -/
def WithLowerSetHomeomorph : WithLowerSet X ≃ₜ X :=
  WithLowerSet.ofLowerSet.toHomeomorphOfIsInducing ⟨topology_eq X ▸ induced_id.symm⟩

lemma isOpen_iff_isLowerSet : IsOpen s ↔ IsLowerSet s := by rw [topology_eq X]; rfl

instance toAlexandrovDiscrete : AlexandrovDiscrete X := IsUpperSet.toAlexandrovDiscrete (X := Xᵒᵈ)

lemma isClosed_iff_isUpperSet : IsClosed s ↔ IsUpperSet s := by
  rw [← isOpen_compl_iff, isOpen_iff_isLowerSet, isUpperSet_compl.symm, compl_compl]

@[deprecated (since := "2026-10-17")]
alias isClosed_iff_isUpper := isClosed_iff_isUpperSet

lemma closure_eq_upperClosure {s : Set X} : closure s = upperClosure s :=
  IsUpperSet.closure_eq_lowerClosure (X := Xᵒᵈ)

/--
The closure of a singleton `{a}` in the lower set topology is the right-closed left-infinite
interval `(-∞,a]`.
-/
@[simp] lemma closure_singleton {a : X} : closure {a} = Ici a := by
  rw [closure_eq_upperClosure, upperClosure_singleton]
  rfl

lemma specializes_iff_le {a b : X} : a ⤳ b ↔ a ≤ b := by
  simp only [specializes_iff_closure_subset, closure_singleton, Ici_subset_Ici]

lemma nhdsKer_eq_lowerClosure (s : Set X) : nhdsKer s = ↑(lowerClosure s) := by
  ext; simp [mem_nhdsKer_iff_specializes, specializes_iff_le]

@[simp] lemma nhdsKer_singleton (a : X) : nhdsKer {a} = Iic a := by
  rw [nhdsKer_eq_lowerClosure, lowerClosure_singleton, LowerSet.coe_Iic]

lemma nhds_eq_principal_Iic (a : X) : 𝓝 a = 𝓟 (Iic a) := by
  rw [← principal_nhdsKer_singleton, nhdsKer_singleton]

lemma nhdsSet_eq_principal_lowerClosure (s : Set X) : 𝓝ˢ s = 𝓟 ↑(lowerClosure s) := by
  rw [← principal_nhdsKer, nhdsKer_eq_lowerClosure]

protected theorem IsOpen.Iio (a : X) : IsOpen (Iio a) :=
  isOpen_iff_isLowerSet.mpr <| .Iio a

protected theorem IsOpen.Iic (a : X) : IsOpen (Iic a) :=
  isOpen_iff_isLowerSet.mpr <| .Iic a

protected theorem IsClosed.Ioi (a : X) : IsClosed (Ioi a) :=
  isClosed_iff_isUpperSet.mpr <| .Ioi a

protected theorem IsClosed.Ici (a : X) : IsClosed (Ici a) :=
  isClosed_iff_isUpperSet.mpr <| .Ici a

end Preorder

protected lemma _root_.Topology.isLowerSet_iff_nhds {X : Type*} [TopologicalSpace X] [Preorder X] :
    Topology.IsLowerSet X ↔ (∀ a : X, 𝓝 a = 𝓟 (Iic a)) where
  mp _ a := nhds_eq_principal_Iic a
  mpr hα := ⟨by simp [TopologicalSpace.ext_iff_nhds, hα, nhds_eq_principal_Iic]⟩

section maps

variable [Preorder X] [Preorder Y]

open Topology
open OrderDual

protected lemma monotone_iff_continuous [TopologicalSpace X] [TopologicalSpace Y]
    [Topology.IsLowerSet X] [Topology.IsLowerSet Y] {f : X → Y} : Monotone f ↔ Continuous f := by
  rw [← monotone_dual_iff]
  exact IsUpperSet.monotone_iff_continuous (X := Xᵒᵈ) (Y := Yᵒᵈ)
    (f := (toDual ∘ f ∘ ofDual : Xᵒᵈ → Yᵒᵈ))

lemma monotone_to_lowerTopology_continuous [TopologicalSpace X] [TopologicalSpace Y]
    [Topology.IsLowerSet X] [IsLower Y] {f : X → Y} (hf : Monotone f) : Continuous f :=
  IsUpperSet.monotone_to_upperTopology_continuous (X := Xᵒᵈ) (Y := Yᵒᵈ) hf.dual

lemma lowerSet_le_lower {t₁ t₂ : TopologicalSpace X} [@Topology.IsLowerSet X t₁ _]
    [@IsLower X t₂ _] : t₁ ≤ t₂ := fun s hs => by
  rw [@isOpen_iff_isLowerSet X _ t₁]
  exact IsLower.isLowerSet_of_isOpen hs

end maps

end IsLowerSet

lemma isUpperSet_orderDual [Preorder X] [TopologicalSpace X] :
    Topology.IsUpperSet Xᵒᵈ ↔ Topology.IsLowerSet X := by
  constructor
  · apply OrderDual.instIsLowerSet
  · apply OrderDual.instIsUpperSet

lemma isLowerSet_orderDual [Preorder X] [TopologicalSpace X] :
    Topology.IsLowerSet Xᵒᵈ ↔ Topology.IsUpperSet X := isUpperSet_orderDual.symm

namespace WithUpperSet
variable [Preorder X] [Preorder Y] [Preorder γ]

/-- A monotone map between preorders spaces induces a continuous map between themselves considered
with the upper set topology. -/
def map (f : X →o Y) : C(WithUpperSet X, WithUpperSet Y) where
  toFun := toUpperSet ∘ f ∘ ofUpperSet
  continuous_toFun := continuous_def.2 fun _s hs ↦ IsUpperSet.preimage hs f.monotone

@[simp] lemma map_id : map (OrderHom.id : X →o X) = ContinuousMap.id _ := rfl
@[simp] lemma map_comp (g : Y →o γ) (f : X →o Y) : map (g.comp f) = (map g).comp (map f) := rfl

@[simp] lemma toUpperSet_specializes_toUpperSet {a b : X} :
    toUpperSet a ⤳ toUpperSet b ↔ b ≤ a := by
  simp_rw [specializes_iff_closure_subset, IsUpperSet.closure_singleton, Iic_subset_Iic,
    toUpperSet_le_iff]

@[simp] lemma ofUpperSet_le_ofUpperSet {a b : WithUpperSet X} :
    ofUpperSet a ≤ ofUpperSet b ↔ b ⤳ a := toUpperSet_specializes_toUpperSet.symm

@[simp] lemma isUpperSet_toUpperSet_preimage {s : Set (WithUpperSet X)} :
    IsUpperSet (toUpperSet ⁻¹' s) ↔ IsOpen s := Iff.rfl

@[simp] lemma isOpen_ofUpperSet_preimage {s : Set X} :
    IsOpen (ofUpperSet ⁻¹' s) ↔ IsUpperSet s := isUpperSet_toUpperSet_preimage.symm

end WithUpperSet

namespace WithLowerSet
variable [Preorder X] [Preorder Y] [Preorder γ]

/-- A monotone map between preorders spaces induces a continuous map between themselves considered
with the lower set topology. -/
def map (f : X →o Y) : C(WithLowerSet X, WithLowerSet Y) where
  toFun := toLowerSet ∘ f ∘ ofLowerSet
  continuous_toFun := continuous_def.2 fun _s hs ↦ IsLowerSet.preimage hs f.monotone

@[simp] lemma map_id : map (OrderHom.id : X →o X) = ContinuousMap.id _ := rfl
@[simp] lemma map_comp (g : Y →o γ) (f : X →o Y) : map (g.comp f) = (map g).comp (map f) := rfl

@[simp] lemma toLowerSet_specializes_toLowerSet {a b : X} :
    toLowerSet a ⤳ toLowerSet b ↔ a ≤ b := by
  simp_rw [specializes_iff_closure_subset, IsLowerSet.closure_singleton, Ici_subset_Ici,
    toLowerSet_le_iff]

@[simp] lemma ofLowerSet_le_ofLowerSet {a b : WithLowerSet X} :
    ofLowerSet a ≤ ofLowerSet b ↔ a ⤳ b := toLowerSet_specializes_toLowerSet.symm

@[simp] lemma isLowerSet_toLowerSet_preimage {s : Set (WithLowerSet X)} :
    IsLowerSet (toLowerSet ⁻¹' s) ↔ IsOpen s := Iff.rfl

@[simp] lemma isOpen_ofLowerSet_preimage {s : Set X} :
    IsOpen (ofLowerSet ⁻¹' s) ↔ IsLowerSet s := isLowerSet_toLowerSet_preimage.symm

end WithLowerSet
end Topology
