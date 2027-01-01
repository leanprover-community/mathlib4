/-
Copyright (c) 2022 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Wrenna Robson, Violeta Hernández Palacios
-/
module

public import Mathlib.Data.Set.Lattice.Bounded
public import Mathlib.Order.Closure

/-!
# Formal concept analysis

This file defines concept lattices. A concept of a relation `r : α → β → Prop` is a pair of sets
`s : Set α` and `t : Set β` such that `s` is the set of all `a : α` that are related to all elements
of `t`, and `t` is the set of all `b : β` that are related to all elements of `s`.

Ordering the concepts of a relation `r` by inclusion on the first component gives rise to a
_concept lattice_. Every concept lattice is complete and in fact every complete lattice arises as
the concept lattice of its `≤`.

## Implementation notes

Concept lattices are usually defined from a _context_, that is the triple `(α, β, r)`, but the type
of `r` determines `α` and `β` already, so we do not define contexts as a separate object.

## References

* {cite "davey_priestley"}[B. A. Davey, H. A. Priestley, _Introduction to Lattices and Order_]
* {cite "birkhoff1940"}[G. Birkhoff, _Lattice Theory_]

## Tags

concept, formal concept analysis, intent, extent, object, attribute
-/

@[expose] public section

open Function OrderDual Order Set

variable {ι : Sort*} {α β : Type*} {κ : ι → Sort*} (r : α → β → Prop) {s : Set α} {t : Set β}

/-! ### Lower and upper polars -/

/-- The upper polar of `s : Set α` along a relation `r : α → β → Prop` is the set of all elements
which `r` relates to all elements of `s`. -/
def upperPolar (s : Set α) : Set β :=
  { b | ∀ ⦃a⦄, a ∈ s → r a b }

/-- The lower polar of `t : Set β` along a relation `r : α → β → Prop` is the set of all elements
which `r` relates to all elements of `t`. -/
def lowerPolar (t : Set β) : Set α :=
  { a | ∀ ⦃b⦄, b ∈ t → r a b }

@[simp] theorem upperPolar_le [LE α] : upperPolar (· ≤ ·) s = upperBounds s := rfl
@[simp] theorem lowerPolar_le [LE β] : lowerPolar (· ≤ ·) t = lowerBounds t := rfl

variable {r} {a : α} {b : β}

theorem mem_upperPolar_iff : b ∈ upperPolar r s ↔ ∀ ⦃a⦄, a ∈ s → r a b := .rfl
theorem mem_lowerPolar_iff : a ∈ lowerPolar r t ↔ ∀ ⦃b⦄, b ∈ t → r a b := .rfl

theorem subset_upperPolar_iff_subset_lowerPolar :
    t ⊆ upperPolar r s ↔ s ⊆ lowerPolar r t :=
  ⟨fun h _ ha _ hb => h hb ha, fun h _ hb _ ha => h ha hb⟩

variable (r)

theorem gc_upperPolar_lowerPolar :
    GaloisConnection (toDual ∘ upperPolar r) (lowerPolar r ∘ ofDual) := fun _ _ =>
  subset_upperPolar_iff_subset_lowerPolar

theorem gc_lowerPolar_upperPolar :
    GaloisConnection (toDual ∘ lowerPolar r) (upperPolar r ∘ ofDual) := fun _ _ =>
  subset_upperPolar_iff_subset_lowerPolar

theorem upperPolar_dflip (t : Set β) : upperPolar (dflip r) t = lowerPolar r t :=
  rfl

@[deprecated (since := "2026-10-14")] alias upperPolar_swap := upperPolar_dflip

theorem lowerPolar_dflip (s : Set α) : lowerPolar (dflip r) s = upperPolar r s :=
  rfl

@[deprecated (since := "2026-10-14")] alias lowerPolar_swap := lowerPolar_dflip

@[simp]
theorem upperPolar_empty : upperPolar r ∅ = univ :=
  eq_univ_of_forall fun _ _ => False.elim

@[simp]
theorem lowerPolar_empty : lowerPolar r ∅ = univ :=
  upperPolar_empty _

@[simp]
theorem mem_upperPolar_singleton : b ∈ upperPolar r {a} ↔ r a b := by
  simp_rw [mem_upperPolar_iff, mem_singleton_iff, forall_eq]

@[simp]
theorem mem_lowerPolar_singleton : a ∈ lowerPolar r {b} ↔ r a b := by
  simp_rw [mem_lowerPolar_iff, mem_singleton_iff, forall_eq]

@[simp]
theorem upperPolar_union (s₁ s₂ : Set α) :
    upperPolar r (s₁ ∪ s₂) = upperPolar r s₁ ∩ upperPolar r s₂ :=
  ext fun _ => forall₂_or_left

@[simp]
theorem lowerPolar_union (t₁ t₂ : Set β) :
    lowerPolar r (t₁ ∪ t₂) = lowerPolar r t₁ ∩ lowerPolar r t₂ :=
  upperPolar_union ..

@[simp]
theorem upperPolar_iUnion (f : ι → Set α) :
    upperPolar r (⋃ i, f i) = ⋂ i, upperPolar r (f i) :=
  (gc_upperPolar_lowerPolar r).l_iSup

@[simp]
theorem lowerPolar_iUnion (f : ι → Set β) :
    lowerPolar r (⋃ i, f i) = ⋂ i, lowerPolar r (f i) :=
  upperPolar_iUnion ..

theorem upperPolar_iUnion₂ (f : ∀ i, κ i → Set α) :
    upperPolar r (⋃ (i) (j), f i j) = ⋂ (i) (j), upperPolar r (f i j) :=
  (gc_upperPolar_lowerPolar r).l_iSup₂

theorem lowerPolar_iUnion₂ (f : ∀ i, κ i → Set β) :
    lowerPolar r (⋃ (i) (j), f i j) = ⋂ (i) (j), lowerPolar r (f i j) :=
  upperPolar_iUnion₂ ..

theorem subset_lowerPolar_upperPolar (s : Set α) :
    s ⊆ lowerPolar r (upperPolar r s) :=
  (gc_upperPolar_lowerPolar r).le_u_l _

theorem subset_upperPolar_lowerPolar (t : Set β) :
    t ⊆ upperPolar r (lowerPolar r t) :=
  subset_lowerPolar_upperPolar _ t

@[simp]
theorem upperPolar_lowerPolar_upperPolar (s : Set α) :
    upperPolar r (lowerPolar r <| upperPolar r s) = upperPolar r s :=
  (gc_upperPolar_lowerPolar r).l_u_l_eq_l _

@[simp]
theorem lowerPolar_upperPolar_lowerPolar (t : Set β) :
    lowerPolar r (upperPolar r <| lowerPolar r t) = lowerPolar r t :=
  upperPolar_lowerPolar_upperPolar _ t

theorem upperPolar_anti : Antitone (upperPolar r) :=
  (gc_upperPolar_lowerPolar r).monotone_l

theorem lowerPolar_anti : Antitone (lowerPolar r) :=
  upperPolar_anti _

theorem lowerPolar_upperPolar_monotone : Monotone (lowerPolar r ∘ upperPolar r) :=
  (gc_upperPolar_lowerPolar r).monotone_u_comp_l

theorem upperPolar_lowerPolar_monotone : Monotone (upperPolar r ∘ lowerPolar r) :=
  (gc_lowerPolar_upperPolar r).monotone_u_comp_l

/-- The `extentClosure` of a set is the smallest extent containing it. See
`IsExtent.lowerPolar_upperPolar_subset` for this proof. -/
@[simps!]
def extentClosure (r : α → β → Prop) : ClosureOperator (Set α) :=
  (gc_upperPolar_lowerPolar r).closureOperator

/-- The `intentClosure` of a set is the smallest intent containing it. See
`IsIntent.upperPolar_lowerPolar_subset` for this proof. -/
@[simps!]
def intentClosure (r : α → β → Prop) : ClosureOperator (Set β) :=
  (gc_lowerPolar_upperPolar r).closureOperator

/-! ### Intent and extent -/

namespace Order

variable {r}

/--
A set is an extent when either of the following equivalent definitions holds:

* The `lowerPolar` of its `upperPolar` is itself.
* The set is the `lowerPolar` of some other set.

The latter is used as a definition, but one can rewrite using the former via `IsExtent.eq`.
-/
def IsExtent (r : α → β → Prop) (s : Set α) := s ∈ range (lowerPolar r)

@[simp] theorem isExtent_lowerPolar : IsExtent r (lowerPolar r t) := ⟨_, rfl⟩

theorem isExtent_iff : IsExtent r s ↔ lowerPolar r (upperPolar r s) = s :=
  ⟨fun ⟨t, h⟩ ↦ h ▸ lowerPolar_upperPolar_lowerPolar r t, fun h ↦ ⟨_, h⟩⟩

alias ⟨IsExtent.eq, _⟩ := isExtent_iff

@[simp]
protected theorem IsExtent.univ : IsExtent r univ :=
  isExtent_iff.2 (gc_upperPolar_lowerPolar r).u_l_top

protected theorem IsExtent.inter {s' : Set α} :
    IsExtent r s → IsExtent r s' → IsExtent r (s ∩ s') := by
  simp_rw [IsExtent, mem_range, forall_exists_index]
  rintro t rfl t' rfl
  exact ⟨_, lowerPolar_union r t t'⟩

protected theorem IsExtent.iInter (f : ι → Set α) (hf : ∀ i, IsExtent r (f i)) :
    IsExtent r (⋂ i, f i) :=
  ⟨_, (lowerPolar_iUnion ..).trans (iInter_congr fun i ↦ (hf i).eq)⟩

protected theorem IsExtent.iInter₂ (f : ∀ i, κ i → Set α) (hf : ∀ i j, IsExtent r (f i j)) :
    IsExtent r (⋂ (i) (j), f i j) :=
  ⟨_, (lowerPolar_iUnion₂ ..).trans (iInter₂_congr fun i j ↦ (hf i j).eq)⟩

theorem IsExtent.lowerPolar_upperPolar_subset {s' : Set α} (h : IsExtent r s) (hs' : s' ⊆ s) :
    lowerPolar r (upperPolar r s') ⊆ s := by
  rw [← h.eq]
  exact lowerPolar_upperPolar_monotone r hs'

/--
A set is an intent when either of the following equivalent definitions holds:

* The `upperPolar` of its `lowerPolar` is itself.
* The set is the `upperPolar` of some other set.

The latter is used as a definition, but one can rewrite using the former via `IsIntent.eq`.
-/
def IsIntent (r : α → β → Prop) (t : Set β) := t ∈ range (upperPolar r)

@[simp] theorem isIntent_upperPolar : IsIntent r (upperPolar r s) := ⟨_, rfl⟩

theorem isIntent_iff : IsIntent r t ↔ upperPolar r (lowerPolar r t) = t := isExtent_iff

alias ⟨IsIntent.eq, _⟩ := isIntent_iff

@[simp] protected theorem IsIntent.univ : IsIntent r univ := IsExtent.univ

protected theorem IsIntent.inter {t' : Set β} :
    IsIntent r t → IsIntent r t' → IsIntent r (t ∩ t') :=
  IsExtent.inter

protected theorem IsIntent.iInter (f : ι → Set β) (hf : ∀ i, IsIntent r (f i)) :
    IsIntent r (⋂ i, f i) :=
  IsExtent.iInter _ hf

protected theorem IsIntent.iInter₂ (f : ∀ i, κ i → Set β) (hf : ∀ i j, IsIntent r (f i j)) :
    IsIntent r (⋂ (i) (j), f i j) :=
  IsExtent.iInter₂ _ hf

theorem IsIntent.upperPolar_lowerPolar_subset {t' : Set β} (h : IsIntent r t) (ht' : t' ⊆ t) :
    upperPolar r (lowerPolar r t') ⊆ t := by
  rw [← h.eq]
  exact upperPolar_lowerPolar_monotone r ht'

end Order

/-! ### Concepts -/

variable (α β)

/-- The formal concepts of a relation. A concept of `r : α → β → Prop` is a pair of sets `s`, `t`
such that `s` is the set of all elements that are `r`-related to all of `t` and `t` is the set of
all elements that are `r`-related to all of `s`. -/
structure Concept where
  /-- The extent of a concept. -/
  extent : Set α
  /-- The intent of a concept. -/
  intent : Set β
  /-- The intent consists of all elements related to all elements of the extent. -/
  upperPolar_extent : upperPolar r extent = intent
  /-- The extent consists of all elements related to all elements of the intent. -/
  lowerPolar_intent : lowerPolar r intent = extent

initialize_simps_projections Concept (as_prefix extent, as_prefix intent)

namespace Concept

variable {r r' α β}
variable {c d : Concept α β r} {c' : Concept α α r'}

attribute [simp] upperPolar_extent lowerPolar_intent

/-- See `Concept.ext'` for a version using the intent. -/
@[ext]
theorem ext (h : c.extent = d.extent) : c = d := by
  obtain ⟨s₁, t₁, rfl, _⟩ := c
  obtain ⟨s₂, t₂, rfl, _⟩ := d
  subst h
  rfl

/-- See `Concept.ext` for a version using the extent. -/
theorem ext' (h : c.intent = d.intent) : c = d := by
  obtain ⟨s₁, t₁, _, rfl⟩ := c
  obtain ⟨s₂, t₂, _, rfl⟩ := d
  subst h
  rfl

theorem extent_injective : Injective (@extent α β r) := fun _ _ => ext

theorem intent_injective : Injective (@intent α β r) := fun _ _ => ext'

/-- Copy a concept, adjusting definitional equalities. -/
@[simps]
def copy (c : Concept α β r) (e : Set α) (i : Set β) (he : e = c.extent) (hi : i = c.intent) :
    Concept α β r where
  extent := e
  intent := i
  upperPolar_extent := he ▸ hi ▸ c.upperPolar_extent
  lowerPolar_intent := he ▸ hi ▸ c.lowerPolar_intent

theorem copy_eq (c : Concept α β r) (e : Set α) (i : Set β) (he hi) : c.copy e i he hi = c := by
  ext; simp_all

variable (r s) in
/-- Define a concept from an extent, by setting the intent to its upper polar. -/
@[simps]
def ofIsExtent (hs : IsExtent r s) : Concept α β r where
  extent := s
  intent := upperPolar r s
  upperPolar_extent := rfl
  lowerPolar_intent := hs.eq

@[simp]
theorem isExtent_extent (c : Concept α β r) : IsExtent r c.extent :=
  lowerPolar_intent c ▸ isExtent_lowerPolar

theorem isExtent_iff_exists_concept : IsExtent r s ↔ ∃ c : Concept α β r, c.extent = s :=
  ⟨fun h ↦ ⟨ofIsExtent _ _ h, rfl⟩, fun ⟨c, h⟩ ↦ h ▸ c.isExtent_extent⟩

variable (r t) in
/-- Define a concept from an intent, by setting the extent to its lower polar. -/
@[simps]
def ofIsIntent (ht : IsIntent r t) : Concept α β r where
  extent := lowerPolar r t
  intent := t
  upperPolar_extent := ht.eq
  lowerPolar_intent := rfl

@[simp]
theorem isIntent_intent (c : Concept α β r) : IsIntent r c.intent :=
  upperPolar_extent c ▸ isIntent_upperPolar

theorem isIntent_iff_exists_concept : IsIntent r t ↔ ∃ c : Concept α β r, c.intent = t :=
  ⟨fun h ↦ ⟨ofIsIntent _ _ h, rfl⟩, fun ⟨c, h⟩ ↦ h ▸ c.isIntent_intent⟩

/-- The concept generated from the upper polar of a set, i.e. the smallest concept containing the
set of objects `s`. -/
@[simps!]
def ofObjects (r : α → β → Prop) (s : Set α) : Concept α β r :=
  ofIsIntent r _ (isIntent_upperPolar (s := s))

/-- The concept generated by a single object. -/
abbrev ofObject (r : α → β → Prop) (a : α) : Concept α β r := ofObjects r {a}

@[simp]
theorem ofObjects_extent : ofObjects r c.extent = c :=
  intent_injective c.upperPolar_extent

theorem extent_ofObjects_of_isExtent (hs : IsExtent r s) : (ofObjects r s).extent = s :=
  hs.eq

theorem leftInverse_ofObjects_extent : LeftInverse (ofObjects r) extent :=
  fun _ ↦ ofObjects_extent

theorem leftInvOn_extent_ofObjects : Set.LeftInvOn extent (ofObjects r) {s | IsExtent r s} :=
  fun _ ↦ IsExtent.eq

theorem surjective_ofObjects : Surjective (ofObjects r) :=
  leftInverse_ofObjects_extent.surjective

/-- The concept generated from the lower polar of a set, i.e. the smallest concept whose set of
attributes is contained in `t`. -/
@[simps!]
def ofAttributes (r : α → β → Prop) (t : Set β) : Concept α β r :=
  ofIsExtent r _ (isExtent_lowerPolar (t := t))

/-- The concept generated by a single attribute. -/
abbrev ofAttribute (r : α → β → Prop) (b : β) : Concept α β r := ofAttributes r {b}

@[simp]
theorem ofAttributes_intent : ofAttributes r c.intent = c :=
  extent_injective c.lowerPolar_intent

theorem intent_ofAttributes_of_isIntent (hs : IsIntent r t) : (ofAttributes r t).intent = t :=
  hs.eq

theorem leftInverse_ofAttributes_extent : LeftInverse (ofAttributes r) intent :=
  fun c ↦ extent_injective c.lowerPolar_intent

theorem leftInvOn_ofObjects_intent : Set.LeftInvOn intent (ofAttributes r) {s | IsIntent r s} :=
  fun _ ↦ IsIntent.eq

theorem surjective_ofAttributes : Surjective (ofAttributes r) :=
  leftInverse_ofAttributes_extent.surjective

theorem rel_extent_intent {x y} (hx : x ∈ c.extent) (hy : y ∈ c.intent) : r x y := by
  rw [← c.upperPolar_extent] at hy
  exact hy hx

/-- Note that if `r'` is the `≤` relation, this theorem will often not be true! -/
theorem disjoint_extent_intent [Std.Irrefl r'] : Disjoint c'.extent c'.intent := by
  rw [disjoint_iff_forall_ne]
  rintro x hx _ hx' rfl
  exact irrefl x (rel_extent_intent hx hx')

theorem mem_extent_of_rel_extent [IsTrans α r'] {x y} (hy : r' y x) (hx : x ∈ c'.extent) :
    y ∈ c'.extent := by
  rw [← lowerPolar_intent]
  exact fun z hz ↦ _root_.trans hy (rel_extent_intent hx hz)

theorem mem_intent_of_intent_rel [IsTrans α r'] {x y} (hy : r' x y) (hx : x ∈ c'.intent) :
    y ∈ c'.intent := by
  rw [← upperPolar_extent]
  exact fun z hz ↦ _root_.trans (rel_extent_intent hz hx) hy

theorem codisjoint_extent_intent [Std.Trichotomous r'] [IsTrans α r'] :
    Codisjoint c'.extent c'.intent := by
  rw [codisjoint_iff_le_sup]
  refine fun x _ ↦ or_iff_not_imp_left.2 fun hx ↦ ?_
  rw [← upperPolar_extent]
  intro y hy
  apply Not.imp_symm <| Std.Trichotomous.trichotomous x y (hx <| mem_extent_of_rel_extent · hy)
  exact (hx <| · ▸ hy)

instance : PartialOrder (Concept α β r) := .lift _ extent_injective

theorem isCompl_extent_intent [IsStrictTotalOrder α r'] (c' : Concept α α r') :
    IsCompl c'.extent c'.intent :=
  ⟨c'.disjoint_extent_intent, c'.codisjoint_extent_intent⟩

@[simp]
theorem compl_extent [IsStrictTotalOrder α r'] (c' : Concept α α r') : c'.extentᶜ = c'.intent :=
  c'.isCompl_extent_intent.compl_eq

@[simp]
theorem compl_intent [IsStrictTotalOrder α r'] (c' : Concept α α r') : c'.intentᶜ = c'.extent :=
  c'.isCompl_extent_intent.symm.compl_eq

@[simp]
theorem extent_subset_extent_iff : c.extent ⊆ d.extent ↔ c ≤ d :=
  Iff.rfl

@[simp]
theorem extent_ssubset_extent_iff : c.extent ⊂ d.extent ↔ c < d :=
  Iff.rfl

@[simp]
theorem intent_subset_intent_iff : c.intent ⊆ d.intent ↔ d ≤ c := by
  refine ⟨fun h => ?_, fun h => ?_⟩
  · rw [← extent_subset_extent_iff, ← c.lowerPolar_intent, ← d.lowerPolar_intent]
    exact lowerPolar_anti _ h
  · rw [← c.upperPolar_extent, ← d.upperPolar_extent]
    exact upperPolar_anti _ h

@[simp]
theorem intent_ssubset_intent_iff : c.intent ⊂ d.intent ↔ d < c := by
  rw [ssubset_iff_subset_not_subset, lt_iff_le_not_ge,
    intent_subset_intent_iff, intent_subset_intent_iff]

theorem strictMono_extent : StrictMono (@extent α β r) := fun _ _ =>
  extent_ssubset_extent_iff.2

theorem strictAnti_intent : StrictAnti (@intent α β r) := fun _ _ =>
  intent_ssubset_intent_iff.2

@[simp]
theorem isLowerSet_extent_le {α : Type*} [Preorder α] (c : Concept α α (· ≤ ·)) :
    IsLowerSet c.extent :=
  @mem_extent_of_rel_extent _ _ _ _

@[simp]
theorem isUpperSet_intent_le {α : Type*} [Preorder α] (c : Concept α α (· ≤ ·)) :
    IsUpperSet c.intent :=
  @mem_intent_of_intent_rel _ _ _ _

@[simp]
theorem isLowerSet_extent_lt {α : Type*} [PartialOrder α] (c : Concept α α (· < ·)) :
    IsLowerSet c.extent := by
  intro a b hb ha
  obtain rfl | hb := hb.eq_or_lt
  · assumption
  · exact mem_extent_of_rel_extent hb ha

@[simp]
theorem isUpperSet_intent_lt {α : Type*} [PartialOrder α] (c : Concept α α (· < ·)) :
    IsUpperSet c.intent := by
  intro a b hb ha
  obtain rfl | hb := hb.eq_or_lt
  · assumption
  · exact mem_intent_of_intent_rel hb ha

@[simps!]
instance : Max (Concept α β r) where
  max c d := ofIsIntent _ _ (c.isIntent_intent.inter d.isIntent_intent)

alias extent_sup := extent_max
alias intent_sup := intent_max

@[simps!]
instance : Min (Concept α β r) where
  min c d := ofIsExtent _ _ (c.isExtent_extent.inter d.isExtent_extent)

alias extent_inf := extent_min
alias intent_inf := intent_min

instance : SemilatticeInf (Concept α β r) :=
  extent_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

instance : SemilatticeSup (Concept α β r) :=
  (toDual.injective.comp intent_injective).semilatticeSup _ (by simp) (by simp) fun _ _ ↦ rfl

instance : Lattice (Concept α β r) where

@[simp]
theorem ofObjects_le_iff : ofObjects r s ≤ c ↔ s ⊆ c.extent := by
  rw [← extent_subset_extent_iff]
  exact ⟨((subset_lowerPolar_upperPolar r s).trans ·),
    (isExtent_extent c).lowerPolar_upperPolar_subset⟩

theorem le_ofObjects_of_extent_subset (h : c.extent ⊆ s) : c ≤ ofObjects r s := by
  simpa using! (lowerPolar_anti r).comp (upperPolar_anti r) h

@[simp]
theorem le_ofAttributes_iff : c ≤ ofAttributes r t ↔ t ⊆ c.intent := by
  rw [← intent_subset_intent_iff]
  exact ⟨((subset_upperPolar_lowerPolar r t).trans ·),
    (isIntent_intent c).upperPolar_lowerPolar_subset⟩

theorem ofAttributes_le_of_intent_subset (h : c.intent ⊆ t) : ofAttributes r t ≤ c := by
  rw [← intent_subset_intent_iff]
  simpa using (upperPolar_anti r).comp (lowerPolar_anti r) h

theorem ofObject_le_ofAttribute_iff {a b} : ofObject r a ≤ ofAttribute r b ↔ r a b := by
  simp

@[simps!]
instance instBoundedOrderConcept : BoundedOrder (Concept α β r) where
  top := ofIsExtent _ _ .univ
  le_top _ := subset_univ _
  bot := ofIsIntent _ _ .univ
  bot_le _ := intent_subset_intent_iff.1 <| subset_univ _

@[simps!]
instance : InfSet (Concept α β r) where
  sInf S := ofIsExtent _ _ (.iInter₂ _ fun c (_ : c ∈ S) ↦ c.isExtent_extent)

@[simps!]
instance : SupSet (Concept α β r) where
  sSup S := ofIsIntent _ _ (.iInter₂ _ fun c (_ : c ∈ S) ↦ c.isIntent_intent)

/-- One half of the *fundamental theorem of concept lattices*: every concept lattice is a complete
lattice.

See `DedekindCut.principalIso` for the second half. -/
instance : CompleteLattice (Concept α β r) where
  isLUB_sSup s := by
    refine ⟨fun _ hc ↦ ?_, fun _ hc ↦ ?_⟩
    · exact intent_subset_intent_iff.1 <| biInter_subset_of_mem hc
    · exact intent_subset_intent_iff.1 <|
        subset_iInter₂ fun a ha ↦ intent_subset_intent_iff.2 (hc ha)
  isGLB_sInf s := ⟨fun _ ↦ biInter_subset_of_mem, fun _ ↦ subset_iInter₂⟩

@[simp]
theorem extent_iSup (f : ι → Concept α β r) :
    (⨆ i, f i).extent = lowerPolar r (⋂ i, (f i).intent) := by
  simp_rw [iSup, extent_sSup, ← Set.iInf_eq_iInter, iInf_range]

@[simp]
theorem intent_iSup (f : ι → Concept α β r) : (⨆ i, f i).intent = ⋂ i, (f i).intent := by
  simp_rw [iSup, intent_sSup, ← Set.iInf_eq_iInter, iInf_range]

@[simp]
theorem extent_iInf (f : ι → Concept α β r) : (⨅ i, f i).extent = ⋂ i, (f i).extent := by
  simp_rw [iInf, extent_sInf, ← Set.iInf_eq_iInter, iInf_range]

@[simp]
theorem intent_iInf (f : ι → Concept α β r) :
    (⨅ i, f i).intent = upperPolar r (⋂ i, (f i).extent) := by
  simp_rw [iInf, intent_sInf, ← Set.iInf_eq_iInter, iInf_range]

instance : Inhabited (Concept α β r) :=
  ⟨⊥⟩

/-- Swap the sets of a concept to make it a concept of the dual context. -/
@[simps]
def dflip (c : Concept α β r) : Concept β α (dflip r) :=
  ⟨c.intent, c.extent, c.lowerPolar_intent, c.upperPolar_extent⟩

@[deprecated (since := "2026-10-14")] alias swap := dflip
@[deprecated (since := "2026-10-14")] alias extent_swap := extent_dflip
@[deprecated (since := "2026-10-14")] alias intent_swap := intent_dflip

@[simp]
theorem dflip_dflip (c : Concept α β r) : c.dflip.dflip = c :=
  ext rfl

@[deprecated (since := "2026-10-14")] alias swap_swap := dflip_dflip

@[simp]
theorem dflip_le_dflip_iff : c.dflip ≤ d.dflip ↔ d ≤ c :=
  intent_subset_intent_iff

@[deprecated (since := "2026-10-14")] alias swap_le_swap_iff := dflip_le_dflip_iff

@[simp]
theorem dflip_lt_dflip_iff : c.dflip < d.dflip ↔ d < c :=
  intent_ssubset_intent_iff

@[deprecated (since := "2026-10-14")] alias swap_lt_swap_iff := dflip_lt_dflip_iff

/-- The dual of a concept lattice is isomorphic to the concept lattice of the dual context. -/
@[simps]
def dflipEquiv : (Concept α β r)ᵒᵈ ≃o Concept β α (Function.dflip r) where
  toFun := dflip ∘ ofDual
  invFun := toDual ∘ dflip
  left_inv := dflip_dflip
  right_inv := dflip_dflip
  map_rel_iff' := dflip_le_dflip_iff

@[deprecated (since := "2026-10-14")] alias swapEquiv := dflipEquiv
@[deprecated (since := "2026-10-14")] alias swapEquiv_apply := dflipEquiv_apply
@[deprecated (since := "2026-10-14")] alias swapEquiv_symm_apply := dflipEquiv_symm_apply

end Concept
