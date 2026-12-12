/-
Copyright (c) 2022 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Data.Finset.Pairwise
public import Mathlib.Data.Finset.Preimage
public import Mathlib.Data.Fintype.Powerset
public import Mathlib.Order.Atoms
public import Mathlib.Order.Partition.Basic
public import Mathlib.Order.Setoid.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Finite partitions

In this file, we define finite partitions. A finpartition of `a : α` is a finite set of pairwise
disjoint parts `parts : Finset α` which does not contain `⊥` and whose supremum is `a`.

Finpartitions of a finset are at the heart of Szemerédi's regularity lemma. They are also studied
purely order theoretically in Sperner theory.

## Constructions

We provide many ways to build finpartitions:

* `Finpartition.ofErase`: Builds a finpartition by erasing `⊥` for you.
* `Finpartition.ofSubset`: Builds a finpartition from a subset of the parts of a previous
  finpartition.
* `Finpartition.empty`: The empty finpartition of `⊥`.
* `Finpartition.indiscrete`: The indiscrete, aka trivial, aka pure, finpartition made of a single
  part.
* `Finpartition.discrete`: The discrete finpartition of `s : Finset α` made of singletons.
* `Finpartition.toSubtype`: Turns a finpartition of a type to one of a subtype.
* `Finpartition.bind`: Puts together the finpartitions of the parts of a finpartition into a new
  finpartition.
* `Finpartition.extend`: Extends a finpartition of `a` to a finpartition of `a ⊔ b` by adding `b`
  as a new part.
* `Finpartition.extendOfLE`: Extends a finpartition of `a` to a finpartition of `b` when `a ≤ b`,
  by adding `b \ a` as a new part (if nonempty).
* `Finpartition.restrict`: Restricts a finpartition of `a` to `b` where `b ≤ a` by intersecting
  each part with `b`.
* `Finpartition.ofPairwiseDisjoint`: Builds a finpartition from a finset `parts` of pairwise
  disjoint elements.
* `Finpartition.combine`: Combines a family of partitions of pairwise disjoint elements into a
  partition of their sup.
* `Finpartition.ofExistsUnique`: Builds a finpartition from a collection of parts such that each
  element is in exactly one part.
* `Finpartition.ofSetoid`: With `Fintype α`, constructs the finpartition of `univ : Finset α`
  induced by the equivalence classes of `s : Setoid α`.
* `Finpartition.atomise`: Makes a finpartition of `s : Finset α` by breaking `s` along all finsets
  in `F : Finset (Finset α)`. Two elements of `s` belong to the same part iff they belong to the
  same elements of `F`.

`Finpartition.indiscrete` and `Finpartition.bind` together form the monadic structure of
`Finpartition`.

## Implementation notes

Forbidding `⊥` as a part follows mathematical tradition and is a pragmatic choice concerning
operations on `Finpartition`. Not caring about `⊥` being a part or not breaks extensionality (it's
not because the parts of `P` and the parts of `Q` have the same elements that `P = Q`). Enforcing
`⊥` to be a part makes `Finpartition.bind` uglier and doesn't rid us of the need of
`Finpartition.ofErase`.

## TODO

The order is the wrong way around to make `Finpartition a` a graded order. Is it bad to depart from
the literature and turn the order around?

The specialisation to `Finset α` could be generalised to atomistic orders.
-/

@[expose] public section

open Finset Function

variable {α : Type*}

/-- A finite partition of `a : α` is a pairwise disjoint finite set of elements whose supremum is
`a`. We forbid `⊥` as a part. -/
@[ext]
structure Finpartition [Lattice α] [OrderBot α] (a : α) where
  /-- The elements of the finite partition of `a` -/
  parts : Finset α
  /-- The partition is supremum-independent -/
  protected supIndep : parts.SupIndep id
  /-- The supremum of the partition is `a` -/
  sup_parts : parts.sup id = a
  /-- No element of the partition is bottom -/
  bot_notMem : ⊥ ∉ parts
  deriving DecidableEq

namespace Finpartition

section Lattice

variable [Lattice α] [OrderBot α]

/-- A `Finpartition` constructor which does not insist on `⊥` not being a part. -/
@[simps]
def ofErase [DecidableEq α] {a : α} (parts : Finset α) (sup_indep : parts.SupIndep id)
    (sup_parts : parts.sup id = a) : Finpartition a where
  parts := parts.erase ⊥
  supIndep := sup_indep.subset (erase_subset _ _)
  sup_parts := (sup_erase_bot _).trans sup_parts
  bot_notMem := notMem_erase _ _

/-- A `Finpartition` constructor from a bigger existing finpartition. -/
@[simps]
def ofSubset {a b : α} (P : Finpartition a) {parts : Finset α} (subset : parts ⊆ P.parts)
    (sup_parts : parts.sup id = b) : Finpartition b :=
  { parts := parts
    supIndep := P.supIndep.subset subset
    sup_parts := sup_parts
    bot_notMem := fun h ↦ P.bot_notMem (subset h) }

lemma sum_ofSubset_eq_sum {a b : α} (P : Finpartition a) {parts : Finset α}
    (subset : parts ⊆ P.parts) (sup_parts : parts.sup id = b)
    {X : Type*} [AddCommMonoid X] (f : α → X) (hf : ∀ p ∈ P.parts, p ∉ parts → f p = 0) :
    ∑ p ∈ (P.ofSubset subset sup_parts).parts, f p = ∑ p ∈ P.parts, f p :=
  Finset.sum_subset subset hf

/-- Changes the type of a finpartition to an equal one. -/
@[simps]
def copy {a b : α} (P : Finpartition a) (h : a = b) : Finpartition b where
  parts := P.parts
  supIndep := P.supIndep
  sup_parts := h ▸ P.sup_parts
  bot_notMem := P.bot_notMem

/-- Transfer a finpartition over an order isomorphism. -/
def map {β : Type*} [Lattice β] [OrderBot β] {a : α} (e : α ≃o β) (P : Finpartition a) :
    Finpartition (e a) where
  parts := P.parts.map e
  supIndep u hu _ hb hbu _ hx hxu := by
    rw [← map_symm_subset] at hu
    simp only [mem_map_equiv] at hb
    have := P.supIndep hu hb (by simp [hbu]) (map_rel e.symm hx) ?_
    · rw [← e.symm.map_bot] at this
      exact e.symm.map_rel_iff.mp this
    · convert e.symm.map_rel_iff.mpr hxu
      rw [map_finset_sup, sup_map]
      rfl
  sup_parts := by simp [← P.sup_parts]
  bot_notMem := by
    rw [mem_map_equiv]
    convert P.bot_notMem
    exact e.symm.map_bot

@[simp]
theorem parts_map {β : Type*} [Lattice β] [OrderBot β] {a : α} {e : α ≃o β} {P : Finpartition a} :
    (P.map e).parts = P.parts.map e := rfl

variable (α)

/-- The empty finpartition. -/
@[simps]
protected def empty : Finpartition (⊥ : α) where
  parts := ∅
  supIndep := supIndep_empty _
  sup_parts := Finset.sup_empty
  bot_notMem := notMem_empty ⊥

instance : Inhabited (Finpartition (⊥ : α)) :=
  ⟨Finpartition.empty α⟩

@[simp]
theorem default_eq_empty : (default : Finpartition (⊥ : α)) = Finpartition.empty α :=
  rfl

variable {α} {a : α}

/-- The finpartition in one part, aka indiscrete finpartition. -/
@[simps]
def indiscrete (ha : a ≠ ⊥) : Finpartition a where
  parts := {a}
  supIndep := supIndep_singleton _ _
  sup_parts := Finset.sup_singleton
  bot_notMem h := ha (mem_singleton.1 h).symm

variable (P : Finpartition a)

protected theorem le {b : α} (hb : b ∈ P.parts) : b ≤ a :=
  (le_sup hb).trans P.sup_parts.le

theorem ne_bot {b : α} (hb : b ∈ P.parts) : b ≠ ⊥ := by
  intro h
  refine P.bot_notMem (?_)
  rw [h] at hb
  exact hb

protected theorem disjoint : (P.parts : Set α).PairwiseDisjoint id :=
  P.supIndep.pairwiseDisjoint

theorem ext_of_subset {a : α} {P Q : Finpartition a} (h : P.parts ⊆ Q.parts) : P = Q := by
  ext x
  refine ⟨fun hxP ↦ h hxP, fun hxQ ↦ of_not_not fun hxP ↦ Q.ne_bot hxQ ?_⟩
  rw [← (Q.supIndep h hxQ hxP).eq_bot, id, P.sup_parts, eq_comm, inf_eq_left]
  exact Q.le hxQ

theorem ext_of_subset_iff {a : α} {P Q : Finpartition a} : P = Q ↔ P.parts ⊆ Q.parts where
  mp h := h ▸ subset_rfl
  mpr := ext_of_subset

section Apply

variable {β : Type*} {f : α → β}

/-- The `sup` of a sup-bot-preserving map `f` over the parts of a `Finpartition` equals `f a`. -/
theorem sup_parts_apply [SemilatticeSup β] [OrderBot β] (hf : ∀ x y, f (x ⊔ y) = f x ⊔ f y)
    (hbot : f ⊥ = ⊥) : P.parts.sup f = f a :=
  (apply_sup_eq_sup_comp f hf hbot).symm.trans (congrArg f P.sup_parts)

/-- Parts of a `Finpartition` are pairwise disjoint under an inf-bot-preserving map. -/
theorem pairwiseDisjoint_apply [SemilatticeInf β] [OrderBot β] (hf : ∀ x y, f (x ⊓ y) = f x ⊓ f y)
    (hbot : f ⊥ = ⊥) : (P.parts : Set α).PairwiseDisjoint f := by
  intro _ hx _ hy hxy
  have := (P.disjoint hx hy hxy).eq_bot
  simp_all [disjoint_iff, ← hf]

end Apply

variable {P}

@[simp]
theorem parts_eq_empty_iff : P.parts = ∅ ↔ a = ⊥ := by
  simp_rw [← P.sup_parts]
  refine ⟨fun h ↦ ?_, fun h ↦ eq_empty_iff_forall_notMem.2 fun b hb ↦ P.bot_notMem ?_⟩
  · rw [h]
    exact Finset.sup_empty
  · rwa [← le_bot_iff.1 ((le_sup hb).trans h.le)]

@[simp]
theorem parts_nonempty_iff : P.parts.Nonempty ↔ a ≠ ⊥ := by
  contrapose!; exact parts_eq_empty_iff

theorem parts_nonempty (P : Finpartition a) (ha : a ≠ ⊥) : P.parts.Nonempty :=
  parts_nonempty_iff.2 ha

instance : Unique (Finpartition (⊥ : α)) :=
  { (inferInstance : Inhabited (Finpartition (⊥ : α))) with
    uniq := fun P ↦ by
      ext a
      exact iff_of_false (fun h ↦ P.ne_bot h <| le_bot_iff.1 <| P.le h) (notMem_empty a) }

instance instNonempty : Nonempty (Finpartition a) := by
  by_cases h : a = ⊥
  · rw [h]; exact ⟨Finpartition.empty α⟩
  · exact ⟨Finpartition.indiscrete h⟩

-- See note [reducible non-instances]
/-- There's a unique partition of an atom. -/
abbrev _root_.IsAtom.uniqueFinpartition (ha : IsAtom a) : Unique (Finpartition a) where
  default := indiscrete ha.1
  uniq P := by
    have h : ∀ b ∈ P.parts, b = a := fun _ hb ↦
      (ha.le_iff.mp <| P.le hb).resolve_left (P.ne_bot hb)
    ext b
    refine Iff.trans ⟨h b, ?_⟩ mem_singleton.symm
    rintro rfl
    obtain ⟨c, hc⟩ := P.parts_nonempty ha.1
    simp_rw [← h c hc]
    exact hc

instance [Fintype α] [DecidableEq α] (a : α) : Fintype (Finpartition a) :=
  @Fintype.ofSurjective { p : Finset α // p.SupIndep id ∧ p.sup id = a ∧ ⊥ ∉ p } (Finpartition a) _
    (Subtype.fintype _) (fun i ↦ ⟨i.val, i.property.1, i.property.2.1, i.property.2.2⟩)
    fun ⟨_, y, z, w⟩ ↦ ⟨⟨_, y, z, w⟩, rfl⟩

/-! ### Refinement order -/

section Order

/-- We say that `P ≤ Q` if `P` refines `Q`: each part of `P` is less than some part of `Q`. -/
instance : LE (Finpartition a) :=
  ⟨fun P Q ↦ ∀ ⦃b⦄, b ∈ P.parts → ∃ c ∈ Q.parts, b ≤ c⟩

instance : PartialOrder (Finpartition a) :=
  { (inferInstance : LE (Finpartition a)) with
    le_refl := fun _ b hb ↦ ⟨b, hb, le_rfl⟩
    le_trans := fun _ Q R hPQ hQR b hb ↦ by
      obtain ⟨c, hc, hbc⟩ := hPQ hb
      obtain ⟨d, hd, hcd⟩ := hQR hc
      exact ⟨d, hd, hbc.trans hcd⟩
    le_antisymm := fun P Q hPQ hQP ↦ by
      ext b
      refine ⟨fun hb ↦ ?_, fun hb ↦ ?_⟩
      · obtain ⟨c, hc, hbc⟩ := hPQ hb
        obtain ⟨d, hd, hcd⟩ := hQP hc
        rwa [hbc.antisymm]
        rwa [P.disjoint.eq_of_le hb hd (P.ne_bot hb) (hbc.trans hcd)]
      · obtain ⟨c, hc, hbc⟩ := hQP hb
        obtain ⟨d, hd, hcd⟩ := hPQ hc
        rwa [hbc.antisymm]
        rwa [Q.disjoint.eq_of_le hb hd (Q.ne_bot hb) (hbc.trans hcd)] }

instance [Decidable (a = ⊥)] : OrderTop (Finpartition a) where
  top := if ha : a = ⊥ then (Finpartition.empty α).copy ha.symm else indiscrete ha
  le_top P := by
    split_ifs with h
    · intro x hx
      simpa [h, P.ne_bot hx] using P.le hx
    · exact fun b hb ↦ ⟨a, mem_singleton_self _, P.le hb⟩

@[simp]
theorem mem_parts_top {b : α} [Decidable (a = ⊥)] :
    b ∈ (⊤ : Finpartition a).parts ↔ b = a ∧ b ≠ ⊥ := by
  simp only [Top.top]
  split_ifs <;> simp +contextual [*]

theorem parts_top_subset (a : α) [Decidable (a = ⊥)] : (⊤ : Finpartition a).parts ⊆ {a} := by
  intro b hb
  have hb : b ∈ Finpartition.parts (dite _ _ _) := hb
  split_ifs at hb
  · simp only [copy_parts, empty_parts, notMem_empty] at hb
  · exact hb

theorem parts_top_subsingleton (a : α) [Decidable (a = ⊥)] :
    ((⊤ : Finpartition a).parts : Set α).Subsingleton :=
  Set.subsingleton_of_subset_singleton fun _ hb ↦ mem_singleton.1 <| parts_top_subset _ hb

-- TODO: this instance takes double-exponential time to generate all partitions, find a faster way
instance [DecidableEq α] {s : Finset α} : Fintype (Finpartition s) where
  elems := s.powerset.powerset.image
    fun ps ↦ if h : ps.sup id = s ∧ ⊥ ∉ ps ∧ ps.SupIndep id then ⟨ps, h.2.2, h.1, h.2.1⟩ else ⊤
  complete P := by
    refine mem_image.mpr ⟨P.parts, ?_, ?_⟩
    · rw [mem_powerset]; intro p hp; rw [mem_powerset]; exact P.le hp
    · simp [P.supIndep, P.sup_parts, P.bot_notMem, -bot_eq_empty]

theorem exists_le_of_le {a b : α} {P Q : Finpartition a} (h : P ≤ Q) (hb : b ∈ Q.parts) :
    ∃ c ∈ P.parts, c ≤ b := by
  classical
  by_contra H
  refine Q.ne_bot hb (disjoint_self.1 <| Disjoint.mono_right (Q.le hb) ?_)
  have : ∀ p ∈ P.parts, ∃ q ∈ Q.parts.erase b, p ≤ q := by grind [h _]
  have : P.parts.sup id ≤ (Q.parts.erase b).sup id := by grind [Finset.le_sup, Finset.sup_le_iff]
  grw [← P.sup_parts, this]
  exact Q.supIndep (erase_subset _ _) hb (notMem_erase _ _)

theorem card_mono {a : α} {P Q : Finpartition a} (h : P ≤ Q) : #Q.parts ≤ #P.parts := by
  have : ∀ b ∈ Q.parts, ∃ c ∈ P.parts, c ≤ b := fun b ↦ exists_le_of_le h
  choose f hP hf using this
  rw [← card_attach]
  refine card_le_card_of_injOn (fun b ↦ f _ b.property) (fun b _ ↦ hP _ b.property)
    fun b _ c _ h ↦ ?_
  exact
    Subtype.coe_injective
      (Q.disjoint.elim b.property c.property fun H ↦
        P.ne_bot (hP _ b.property) <| disjoint_self.1 <|
          H.mono (hf _ b.property) <| h.le.trans <| hf _ c.property)

end Order

section ToSubtype

variable {s : α} (P : Finpartition s) {Pr : α → Prop}
  (Prsup : ∀ ⦃s t : α⦄, Pr s → Pr t → Pr (s ⊔ t)) (Prinf : ∀ ⦃s t : α⦄, Pr s → Pr t → Pr (s ⊓ t))
  (Prbot : Pr (⊥ : α)) (hs : Pr s) (hP : ∀ p ∈ P.parts, Pr p)

/-- A `Finpartition` constructor in `Subtype Pr` for `Pr : Set X → Prop` such that `Pr` is closed
under intersection and union and `Pr ⊥` holds from a `P : Finpartition s` with explicit assumptions
that `Pr s` and `Pr p` for each part `p`. -/
noncomputable def toSubtype :
    letI : Lattice (Subtype Pr) := Subtype.lattice Prsup Prinf
    letI : OrderBot (Subtype Pr) := Subtype.orderBot Prbot
    Finpartition (⟨s, hs⟩ : Subtype Pr) :=
  letI : Lattice (Subtype Pr) := Subtype.lattice Prsup Prinf
  letI : OrderBot (Subtype Pr) := Subtype.orderBot Prbot
  { parts := preimage P.parts Subtype.val Subtype.val_injective.injOn
    supIndep t ht i hi hi' := by
      classical
      have : (fun (i : Subtype Pr) => (id i).val) = id ∘ Subtype.val := rfl
      rw [disjoint_subtype_iff Prinf Prbot, sup_coe, this, ← sup_image t Subtype.val id]
      · apply P.supIndep
        · simpa [image_subset_iff_subset_preimage] using ht
        · simpa using hi
        · simpa [i.property] using hi'
      exact Prsup
    sup_parts := by
      simpa [Finset.sup_preimage_val_id Prsup Prbot hP] using P.sup_parts
    bot_notMem := by simpa [mem_preimage, Subtype.coe_bot Prbot] using P.bot_notMem }

@[simp]
lemma mem_toSubtype_iff (p : Subtype Pr) :
    letI : Lattice (Subtype Pr) := Subtype.lattice Prsup Prinf
    letI : OrderBot (Subtype Pr) := Subtype.orderBot Prbot
    p ∈ (toSubtype P Prsup Prinf Prbot hs hP).parts ↔ p.val ∈ P.parts := by simp [toSubtype]

lemma sum_eq_sum_finpartition_subtype {X : Type*} [AddCommMonoid X] (f : α → X) :
    letI : Lattice (Subtype Pr) := Subtype.lattice Prsup Prinf
    letI : OrderBot (Subtype Pr) := Subtype.orderBot Prbot
    ∑ p ∈ P.parts, f p = ∑ p ∈ (Finpartition.toSubtype P Prsup Prinf Prbot hs hP).parts, f p := by
  apply Finset.sum_bij (fun p hpP => ⟨p, hP p hpP⟩) <;> simp

end ToSubtype

end Lattice

section IsModularLattice

variable [Lattice α] [OrderBot α] [IsModularLattice α] [DecidableEq α] {a b c : α}

/-- Combine a family of partitions of pairwise disjoint elements into a partition of their sup. -/
@[simps]
def combine {ι : Type*} {I : Finset ι} {a : ι → α} (P : ∀ i, Finpartition (a i))
    (ha : I.SupIndep a) : Finpartition (I.sup a) where
  parts := I.biUnion fun i => (P i).parts
  supIndep :=
    .biUnion (by simpa only [sup_parts]) (fun i _ ↦ (P i).supIndep)
  sup_parts := by
    rw [sup_biUnion]
    exact sup_congr rfl fun i _ => (P i).sup_parts
  bot_notMem := by
    rw [mem_biUnion]; push Not; exact fun i _ => (P i).bot_notMem

/-- The sum of a set-valued function over a combined partition equals the sum of sums over component
partitions. -/
lemma sum_combine {ι : Type*} {I : Finset ι} {s : ι → α} (P : ∀ i, Finpartition (s i))
    (ha : I.SupIndep s) {M : Type*} [AddCommMonoid M] (f : α → M) :
    ∑ p ∈ (Finpartition.combine P ha).parts, f p = ∑ i ∈ I, ∑ p ∈ (P i).parts, f p := by
  simp_rw [combine]
  refine Finset.sum_biUnion fun i hi j hj hij => ?_
  rw [Function.onFun, Finset.disjoint_left]
  intro p hpi hpj
  have hp_disj : Disjoint p p := (ha.pairwiseDisjoint hi hj hij).mono ((P i).le hpi) ((P j).le hpj)
  exact (P i).ne_bot hpi (disjoint_self.mp hp_disj)

section Bind

variable {P : Finpartition a} {Q : ∀ i ∈ P.parts, Finpartition i}

/-- Given a finpartition `P` of `a` and finpartitions of each part of `P`, this yields the
finpartition of `a` obtained by juxtaposing all the subpartitions. -/
@[simps! parts]
def bind (P : Finpartition a) (Q : ∀ i ∈ P.parts, Finpartition i) : Finpartition a :=
  (combine (fun i : P.parts => Q i.val i.property) P.supIndep.attach).copy <| by
    rw [Finset.sup_attach (f := fun x => x), ← Function.id_def, P.sup_parts]

theorem mem_bind : b ∈ (P.bind Q).parts ↔ ∃ A hA, b ∈ (Q A hA).parts := by
  rw [bind_parts, mem_biUnion]
  constructor
  · rintro ⟨⟨A, hA⟩, -, h⟩
    exact ⟨A, hA, h⟩
  · rintro ⟨A, hA, h⟩
    exact ⟨⟨A, hA⟩, mem_attach _ ⟨A, hA⟩, h⟩

theorem card_bind (Q : ∀ i ∈ P.parts, Finpartition i) :
    #(P.bind Q).parts = ∑ A ∈ P.parts.attach, #(Q _ A.property).parts := by
  apply card_biUnion
  rintro ⟨b, hb⟩ - ⟨c, hc⟩ - hbc
  rw [Function.onFun, Finset.disjoint_left]
  rintro d hdb hdc
  rw [Ne, Subtype.mk_eq_mk] at hbc
  exact
    (Q b hb).ne_bot hdb
      (eq_bot_iff.2 <|
        (le_inf ((Q b hb).le hdb) <| (Q c hc).le hdc).trans (P.disjoint hb hc hbc).le_bot)

end Bind

/-- Adds `b` to a finpartition of `a` to make a finpartition of `a ⊔ b`. -/
@[simps]
def extend (P : Finpartition a) (hb : b ≠ ⊥) (hab : Disjoint a b) (hc : a ⊔ b = c) :
    Finpartition c where
  parts := insert b P.parts
  supIndep := by
    refine P.supIndep.insert ?_
    rwa [sup_parts, disjoint_comm]
  sup_parts := by rwa [sup_insert, P.sup_parts, id, _root_.sup_comm]
  bot_notMem h := (mem_insert.1 h).elim hb.symm P.bot_notMem

theorem card_extend (P : Finpartition a) (b c : α) {hb : b ≠ ⊥} {hab : Disjoint a b}
    {hc : a ⊔ b = c} : #(P.extend hb hab hc).parts = #P.parts + 1 :=
  card_insert_of_notMem fun h ↦ hb <| hab.symm.eq_bot_of_le <| P.le h

section mergeAlong

-- We make this a local instance so that `mergeAlong` has only `DecidableEq` as an assumption.
attribute [local instance] SemilatticeSup.decidableLEOfDecidableEq

/-- Given `P : Finpartition a` and `x ≤ a`, replaces a minimal subset of elements of `P` with their
supremum such that this supremum is at least `x`. When the condition `x ≤ a` does not hold, returns
the junk value `⊤`. -/
def mergeAlong (P : Finpartition a) (x : α) : Finpartition a :=
  .ofErase
    (let Px := {y ∈ P.parts | ¬ x ≤ (P.parts.erase y).sup id};
      insert (Px.sup id) (P.parts \ Px))
    ((P.supIndep.subset sdiff_subset).insert <|
      P.supIndep.disjoint_sup_sup (filter_subset ..) (sdiff_subset) disjoint_sdiff)
    (by rw [sup_insert, id, ← sup_union, union_sdiff_of_subset (filter_subset ..), P.sup_parts])

theorem le_mergeAlong (P : Finpartition a) (x : α) : P ≤ P.mergeAlong x := by
  intro y hy
  unfold mergeAlong
  extract_lets Px
  by_cases hy' : y ∈ Px
  · refine ⟨Px.sup id, mem_erase_of_ne_of_mem (fun h ↦ ?_) (mem_insert_self ..),
      le_sup (f := id) hy'⟩
    rw [Finset.sup_eq_bot_iff] at h
    exact P.ne_bot hy (h y hy')
  · exact ⟨y, mem_erase_of_ne_of_mem (P.ne_bot hy) <| mem_insert_of_mem <| mem_sdiff.mpr ⟨hy, hy'⟩,
      le_rfl⟩

@[simp]
theorem mergeAlong_bot (P : Finpartition a) : P.mergeAlong ⊥ = P := by
  ext; simp +contextual [mergeAlong, P.ne_bot]

@[simp]
theorem mergeAlong_top (x : α) : mergeAlong (⊤ : Finpartition a) x = ⊤ :=
  top_le_iff.mp <| le_mergeAlong ..

theorem mergeAlong_eq_top_of_not_le (P : Finpartition a) {x : α} (hx : ¬ x ≤ a) :
    P.mergeAlong x = ⊤ := by
  by_cases! ha : a = ⊥
  · subst a; exact Subsingleton.elim _ _
  grw [eq_comm, ext_of_subset_iff, parts_top_subset, singleton_subset_iff]
  refine mem_erase.mpr ⟨ha, mem_insert.mpr (.inl ?_)⟩
  rw [filter_eq_self.mpr ?_, P.sup_parts]
  grw [erase_subset, P.sup_parts]
  exact fun _ _ ↦ hx

@[gcongr]
theorem mergeAlong_mono {P Q : Finpartition a} (hPQ : P ≤ Q) {x y : α} (hxy : x ≤ y) :
    P.mergeAlong x ≤ Q.mergeAlong y := by
  intro z hz
  unfold mergeAlong at hz
  extract_lets Px at hz
  simp_rw [ofErase_parts, mem_erase, mem_insert] at hz
  rcases hz with ⟨hz₁, rfl | hz₂⟩
  on_goal 2 => exact hPQ.trans (Q.le_mergeAlong y) (sdiff_subset hz₂)
  unfold mergeAlong
  extract_lets Qy
  exists Qy.sup id
  suffices Px.sup id ≤ Qy.sup id by grind [ofErase_parts]
  simp_rw [Finset.sup_le_iff, id, Px, mem_filter]
  intro p ⟨hp, h⟩
  obtain ⟨q, hq, hpq⟩ := hPQ hp
  refine Finset.le_sup_of_le (mem_filter.mpr ⟨hq, ?_⟩) hpq
  contrapose h
  grw [hxy, h]
  calc (Q.parts.erase q).sup id
    _ = (Q.parts.erase q).sup id ⊓ a := by grind [inf_eq_left, Q.sup_parts]
    _ ≤ (Q.parts.erase q).sup id ⊓ (q ⊔ {p' ∈ P.parts | ¬ p' ≤ q}.sup id) := by
      gcongr
      grind [P.sup_parts, Finset.sup_le_iff, le_sup_left, le_sup_right]
    _ = ((Q.parts.erase q).sup id ⊓ q) ⊔ {p' ∈ P.parts | ¬ p' ≤ q}.sup id := by
      rw [inf_sup_assoc_of_le _ ?_]
      refine Finset.sup_le fun p' hp' ↦ ?_
      obtain ⟨q', hq', hp'q'⟩ := hPQ (mem_of_mem_filter p' hp')
      exact Finset.le_sup_of_le (by grind) hp'q'
    _ = {p' ∈ P.parts | ¬ p' ≤ q}.sup id := by
      have : Disjoint q ((Q.parts.erase q).sup id) :=
        Q.supIndep (erase_subset _ _) hq (notMem_erase _ _)
      rw [this.symm.eq_bot, bot_sup_eq]
    _ ≤ (P.parts.erase p).sup id := by grind

theorem exists_mem_mergeAlong_ge (P : Finpartition a) {x : α} (ha : a ≠ ⊥) (hx : x ≤ a) :
    ∃ y ∈ (P.mergeAlong x).parts, x ≤ y := by
  by_cases! hx' : x = ⊥
  · grind [bot_le, parts_nonempty]
  unfold mergeAlong
  extract_lets Px
  exists Px.sup id
  suffices x ≤ Px.sup id by grind [ofErase_parts]
  by_cases h : P.parts ⊆ Px
  · grw [← h, P.sup_parts, hx]
  · rw [← sdiff_nonempty] at h
    have : (P.parts \ Px).inf' h P.parts.erase = Px := by grind [mem_inf']
    grind [P.supIndep.sup_inf', le_inf']

theorem mergeAlong_eq_self (P : Finpartition a) (x : α) (h : ∃ y ∈ P.parts, x ≤ y) :
    P.mergeAlong x = P := by
  apply ext_of_subset
  unfold mergeAlong
  extract_lets Px
  intro y hy
  rw [ofErase_parts, mem_erase, mem_insert] at hy
  rcases hy with ⟨h', rfl | _⟩
  on_goal 2 => grind
  obtain ⟨y, hy, hxy⟩ := h
  suffices Px ⊆ {y} by grind [subset_singleton_iff, sup_empty, sup_singleton]
  rw [subset_singleton_iff']
  intro z hz
  rw [mem_filter] at hz
  obtain ⟨hz, h⟩ := hz
  contrapose! h
  exact le_sup_of_le (mem_erase_of_ne_of_mem h.symm hy) hxy

instance : RightCommutative (mergeAlong (a := a)) where
  right_comm P := by
    suffices ∀ x y, (P.mergeAlong x).mergeAlong y ≤ (P.mergeAlong y).mergeAlong x by grind
    intro x y
    by_cases! ha : a = ⊥
    · subst a; exact Subsingleton.le _ _
    by_cases! hya : ¬ y ≤ a
    · simp [mergeAlong_eq_top_of_not_le _ hya]
    suffices ∃ z ∈ ((P.mergeAlong y).mergeAlong x).parts, y ≤ z by
      grw [← mergeAlong_eq_self _ _ this, P.le_mergeAlong y]
    obtain ⟨u, hu, hyu⟩ := P.exists_mem_mergeAlong_ge ha hya
    grw [hyu]
    exact le_mergeAlong _ x hu

end mergeAlong

instance : SemilatticeSup (Finpartition a) where
  sup P Q := P.parts.val.foldr (fun x R ↦ mergeAlong R x) Q
  le_sup_left P Q x hx := by
    obtain ⟨P', hP'⟩ := Multiset.exists_cons_of_mem hx
    rw [hP', Multiset.foldr_cons]
    exact exists_mem_mergeAlong_ge _ (P.parts_nonempty_iff.mp ⟨x, hx⟩) (P.le hx)
  le_sup_right P Q :=
    Multiset.foldr_induction' _ _ (fun _ ↦ True) _ _
      (fun _ _ _ h ↦ h.trans (le_mergeAlong _ _)) le_rfl (fun _ _ ↦ trivial)
  sup_le P Q R hPR hQR := by
    change ∀ x ∈ P.parts.val, ∃ y ∈ R.parts, x ≤ y at hPR
    generalize P.parts.val = P at *
    induction P using Multiset.induction with
    | empty => simpa
    | cons x P ih =>
      rw [Multiset.forall_mem_cons] at hPR
      grw [Multiset.foldr_cons, ih hPR.2, mergeAlong_eq_self _ _ hPR.1]

end IsModularLattice

section DistribLattice

variable [DistribLattice α] [OrderBot α] [DecidableEq α] {a b c : α}

instance : Min (Finpartition a) :=
  ⟨fun P Q ↦
    ofErase ((P.parts ×ˢ Q.parts).image fun bc ↦ bc.1 ⊓ bc.2)
      (by
        rw [supIndep_iff_disjoint_erase]
        simp only [mem_image, and_imp, forall_exists_index, id, Prod.exists,
          mem_product, Finset.disjoint_sup_right, mem_erase, Ne]
        rintro _ x₁ y₁ hx₁ hy₁ rfl _ h x₂ y₂ hx₂ hy₂ rfl
        rcases eq_or_ne x₁ x₂ with (rfl | xdiff)
        · refine Disjoint.mono inf_le_right inf_le_right (Q.disjoint hy₁ hy₂ ?_)
          intro t
          simp [t] at h
        exact Disjoint.mono inf_le_left inf_le_left (P.disjoint hx₁ hx₂ xdiff))
      (by
        rw [sup_image, id_comp, sup_product_left]
        trans P.parts.sup id ⊓ Q.parts.sup id
        · simp_rw [Finset.sup_inf_distrib_right, Finset.sup_inf_distrib_left]
          rfl
        · rw [P.sup_parts, Q.sup_parts, inf_idem])⟩

@[simp]
theorem parts_inf (P Q : Finpartition a) :
    (P ⊓ Q).parts = ((P.parts ×ˢ Q.parts).image fun bc : α × α ↦ bc.1 ⊓ bc.2).erase ⊥ :=
  rfl

instance : Lattice (Finpartition a) :=
  { inf := Min.min
    inf_le_left := fun P Q b hb ↦ by
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_of_mem_erase hb)
      rw [mem_product] at hc
      exact ⟨c.1, hc.1, inf_le_left⟩
    inf_le_right := fun P Q b hb ↦ by
      obtain ⟨c, hc, rfl⟩ := mem_image.1 (mem_of_mem_erase hb)
      rw [mem_product] at hc
      exact ⟨c.2, hc.2, inf_le_right⟩
    le_inf := fun P Q R hPQ hPR b hb ↦ by
      obtain ⟨c, hc, hbc⟩ := hPQ hb
      obtain ⟨d, hd, hbd⟩ := hPR hb
      have h := _root_.le_inf hbc hbd
      refine
        ⟨c ⊓ d,
          mem_erase_of_ne_of_mem (ne_bot_of_le_ne_bot (P.ne_bot hb) h)
            (mem_image.2 ⟨(c, d), mem_product.2 ⟨hc, hd⟩, rfl⟩),
          h⟩ }

/-- Restrict a partition of `a` to `b` where `b ≤ a` by intersecting each part with `b`. -/
def restrict (P : Finpartition a) (hb : b ≤ a) : Finpartition b where
  parts := (P.parts.image (· ⊓ b)).erase ⊥
  supIndep := supIndep_iff_pairwiseDisjoint.mpr fun x hx y hy hxy => by
    simp only [coe_erase, coe_image, Set.mem_sdiff, Set.mem_image, Set.mem_singleton_iff] at hx hy
    obtain ⟨⟨px, hpx, rfl⟩, _⟩ := hx
    obtain ⟨⟨py, hpy, rfl⟩, _⟩ := hy
    simpa [Function.onFun, id_eq]
      using (P.disjoint hpx hpy fun h => hxy (h ▸ rfl)).mono inf_le_left inf_le_left
  sup_parts := by
    simp only [sup_erase_bot, sup_image, Function.id_comp, (sup_inf_distrib_right ..).symm]
    have : P.parts.sup (fun x => x) = a := P.sup_parts
    rw [this, inf_eq_right.mpr hb]
  bot_notMem := notMem_erase _ _

@[simp]
theorem parts_restrict (P : Finpartition a) (hb : b ≤ a) :
    (P.restrict hb).parts = (P.parts.image (· ⊓ b)).erase ⊥ :=
  rfl

@[gcongr]
theorem restrict_mono {P Q : Finpartition a} (hb : b ≤ a) (hPQ : P ≤ Q) :
    P.restrict hb ≤ Q.restrict hb := by
  intro x hx
  simp_rw [parts_restrict, mem_erase, mem_image] at hx ⊢
  obtain ⟨h, x, hx, rfl⟩ := hx
  obtain ⟨y, hy, hxy⟩ := hPQ hx
  exact ⟨y ⊓ b, ⟨ne_bot_of_le_ne_bot h (by gcongr), y, hy, rfl⟩, by gcongr⟩

@[simp]
theorem restrict_top (hb : b ≤ a) : restrict ⊤ hb = ⊤ := by
  simp_rw [Top.top]
  rcases eq_or_ne b ⊥ with rfl | hb'
  · exact Subsingleton.elim ..
  rw [dite_eq_right (ne_bot_of_le_ne_bot hb' hb), dite_eq_right hb']
  ext1
  simp_rw [parts_restrict, indiscrete_parts, image_singleton, inf_eq_right.mpr hb,
    erase_eq_of_notMem (mem_singleton.not.mpr hb'.symm)]

theorem restrict_inf (P Q : Finpartition a) (hb : b ≤ a) :
    (P ⊓ Q).restrict hb = P.restrict hb ⊓ Q.restrict hb := by
  refine le_antisymm (Monotone.map_inf_le (fun _ _ => restrict_mono hb) _ _) (fun x => ?_)
  simp only [parts_inf, parts_restrict, mem_erase, mem_image, mem_product, Prod.exists]
  rintro ⟨h, -, -, ⟨⟨-, y, hy, rfl⟩, ⟨-, z, hz, rfl⟩⟩, rfl⟩
  exact ⟨y ⊓ z ⊓ b, ⟨by ac_nf at h ⊢, y ⊓ z,
    ⟨ne_bot_of_le_ne_bot h <| inf_le_inf inf_le_left inf_le_left, y, z, ⟨hy, hz⟩, rfl⟩, rfl⟩,
    by ac_nf⟩

/-- The sum of a set-valued function over restricted partition parts equals the sum over original
parts with `f (· ⊓ b)`, provided `f ⊥ = 0` (so bottom terms don't contribute). -/
lemma sum_restrict (P : Finpartition a) (hb : b ≤ a) {M : Type*} [AddCommMonoid M]
    (f : α → M) (hf : f ⊥ = 0) :
    ∑ p ∈ (P.restrict hb).parts, f p = ∑ q ∈ P.parts, f (q ⊓ b) := by
  have hinj : ∀ x ∈ P.parts.filter (· ⊓ b ≠ ⊥), ∀ y ∈ P.parts.filter (· ⊓ b ≠ ⊥),
      x ⊓ b = y ⊓ b → x = y := fun x hx y hy hxy => by
    by_contra hne
    simp only [Finset.mem_filter] at hx hy
    have : Disjoint (x ⊓ b) (y ⊓ b) := (P.disjoint hx.1 hy.1 hne).mono inf_le_left inf_le_left
    grind
  have heq : (P.parts.image (· ⊓ b)).erase ⊥ = (P.parts.filter (· ⊓ b ≠ ⊥)).image (· ⊓ b) := by
    grind
  have hz : ∑ x ∈ P.parts.filter (¬ · ⊓ b ≠ ⊥), f (x ⊓ b) = 0 := Finset.sum_eq_zero fun x hx => by
    simp only [ne_eq, Decidable.not_not, Finset.mem_filter] at hx
    rw [hx.2, hf]
  simp only [parts_restrict, heq, ← Finset.sum_filter_add_sum_filter_not P.parts (· ⊓ b ≠ ⊥), hz,
    Finset.sum_image hinj, add_zero]

/-- A `Finpartition` constructor of `parts.sup id` from a finset `parts` of pairwise disjoint
elements. Any `⊥` elements in `parts` are erased. -/
@[deprecated ofErase +typeChanged (since := "2026-10-01"), simps! parts]
def ofPairwiseDisjoint (parts : Finset α) (hdisjoint : (parts : Set α).PairwiseDisjoint id) :
    Finpartition (parts.sup id) :=
  ofErase parts hdisjoint.supIndep rfl

@[deprecated Finset.sum_erase +typeChanged (since := "2026-10-01")]
lemma sum_ofPairwiseDisjoint_eq_sum {parts : Finset α}
    (hdisjoint : (parts : Set α).PairwiseDisjoint id)
    {X : Type*} [AddCommMonoid X] {f : α → X} (hf : f ⊥ = 0) :
    ∑ p ∈ (ofPairwiseDisjoint parts hdisjoint).parts, f p = ∑ p ∈ parts, f p :=
  parts.sum_erase hf

end DistribLattice

section GeneralizedBooleanAlgebra

variable [GeneralizedBooleanAlgebra α] [DecidableEq α] {a b c : α} (P : Finpartition a)

/-- Restricts a finpartition to avoid a given element. -/
@[simps!]
def avoid (b : α) : Finpartition (a \ b) :=
  ofErase
    (P.parts.image (· \ b))
    (P.disjoint.image_finset_of_le fun _ ↦ sdiff_le).supIndep
    (by rw [sup_image, id_comp, Finset.sup_sdiff_right, ← Function.id_def, P.sup_parts])

@[simp]
theorem mem_avoid : c ∈ (P.avoid b).parts ↔ ∃ d ∈ P.parts, ¬d ≤ b ∧ d \ b = c := by
  simp only [avoid, ofErase, mem_erase, Ne, mem_image, ← exists_and_left,
    @and_left_comm (c ≠ ⊥)]
  refine exists_congr fun d ↦ and_congr_right' <| and_congr_left ?_
  rintro rfl
  rw [sdiff_eq_bot_iff]

/-- Extend a partition of `a` to a partition of `b` when `a ≤ b`, by adding `b \ a` as a `part`. -/
def extendOfLE (hab : a ≤ b) : Finpartition b :=
  if hr : b \ a = ⊥ then (le_antisymm (sdiff_eq_bot_iff.mp hr) hab) ▸ P
    else P.extend hr disjoint_sdiff_self_right (sup_sdiff_cancel_right hab)

lemma parts_extendOfLE_of_eq (hab : a = b) : (P.extendOfLE hab.le).parts = P.parts := by
  subst hab; simp [extendOfLE]

lemma parts_extendOfLE_of_lt (hab : a < b) :
    (P.extendOfLE (le_of_lt hab)).parts = insert (b \ a) P.parts := by
  simp [extendOfLE, sdiff_eq_bot_iff.not.mpr (not_le_of_gt hab)]

lemma parts_subset_extendOfLE (hab : a ≤ b) : P.parts ⊆ (P.extendOfLE hab).parts := by
  unfold extendOfLE
  split_ifs with hr
  · cases le_antisymm (sdiff_eq_bot_iff.mp hr) hab; rfl
  · exact Finset.subset_insert _ _

lemma mem_parts_or_eq_sdiff_of_mem_extendOfLE (hab : a ≤ b) {p : α}
    (hp : p ∈ (P.extendOfLE hab).parts) : p ∈ P.parts ∨ p = b \ a := by
  by_cases h : a < b
  · simp_all [parts_extendOfLE_of_lt _ h, mem_insert, Or.comm]
  · left
    simpa [parts_extendOfLE_of_eq _ (LE.le.eq_of_not_lt hab h)] using hp

end GeneralizedBooleanAlgebra

section CompleteLattice

variable [CompleteLattice α] {a : α}

/-- Converts a `Finpartition` into a `Partition`. -/
def toPartition (P : Finpartition a) : Partition a where
  parts := P.parts
  sSupIndep' := P.supIndep.sSupIndep
  bot_notMem' := P.bot_notMem
  sSup_eq' := by rw [← Finset.sup_id_eq_sSup, P.sup_parts]

@[simp]
theorem coe_toPartition (P : Finpartition a) : (P.toPartition : Set α) = P.parts :=
  rfl

@[simp]
theorem mem_toPartition (P : Finpartition a) {y : α} : y ∈ P.toPartition ↔ y ∈ P.parts :=
  .rfl

@[simp]
theorem toPartition_le_toPartition {P Q : Finpartition a} : P.toPartition ≤ Q.toPartition ↔ P ≤ Q :=
  .rfl

theorem toPartition_injective : Function.Injective (toPartition (a := a)) :=
  .of_eq_imp_le fun h ↦ toPartition_le_toPartition.mpr h.le

@[gcongr]
theorem strictMono_toPartition : StrictMono (toPartition (a := a)) :=
  strictMono_of_le_iff_le fun _ _ ↦ toPartition_le_toPartition.symm

instance : CanLift (Partition a) (Finpartition a) toPartition (fun P ↦ (P : Set α).Finite) where
  prf := by
    rintro ⟨s, hs₁, hs₂, rfl⟩ h
    lift s to Finset α using h
    exact ⟨⟨s, hs₁.supIndep, s.sup_id_eq_sSup, hs₂⟩, rfl⟩

@[simp]
theorem toPartition_top [Decidable (a = ⊥)] : (⊤ : Finpartition a).toPartition = ⊤ := by
  ext
  rw [mem_toPartition, mem_parts_top, Partition.mem_top_iff]

end CompleteLattice

@[simp]
theorem toPartition_inf [Order.Frame α] [DecidableEq α] {x : α} (P Q : Finpartition x) :
    (P ⊓ Q).toPartition = P.toPartition ⊓ Q.toPartition := by
  ext b
  simp_rw [Partition.mem_inf_iff, mem_toPartition, parts_inf, Finset.mem_erase, Finset.mem_image,
    Finset.mem_product, Prod.exists]
  grind only

end Finpartition

/-! ### Finite partitions of finsets -/

namespace Finpartition

variable [DecidableEq α] {s t u : Finset α} (P : Finpartition s) {a : α}

lemma subset {a : Finset α} (ha : a ∈ P.parts) : a ⊆ s := P.le ha

theorem nonempty_of_mem_parts {a : Finset α} (ha : a ∈ P.parts) : a.Nonempty :=
  ne_empty_iff_nonempty.1 <| P.ne_bot ha

@[simp]
theorem empty_notMem_parts : ∅ ∉ P.parts := P.bot_notMem

theorem ne_empty (h : t ∈ P.parts) : t ≠ ∅ := P.ne_bot h

lemma eq_of_mem_parts (ht : t ∈ P.parts) (hu : u ∈ P.parts) (hat : a ∈ t) (hau : a ∈ u) : t = u :=
  P.disjoint.elim ht hu <| not_disjoint_iff.2 ⟨a, hat, hau⟩

theorem exists_mem (ha : a ∈ s) : ∃ t ∈ P.parts, a ∈ t := by
  simp_rw [← P.sup_parts] at ha
  exact mem_sup.1 ha

theorem biUnion_parts : P.parts.biUnion id = s :=
  (sup_eq_biUnion _ _).symm.trans P.sup_parts

theorem existsUnique_mem (ha : a ∈ s) : ∃! t, t ∈ P.parts ∧ a ∈ t := by
  obtain ⟨t, ht, ht'⟩ := P.exists_mem ha
  refine ⟨t, ⟨ht, ht'⟩, ?_⟩
  rintro u ⟨hu, hu'⟩
  exact P.eq_of_mem_parts hu ht hu' ht'

/--
Construct a `Finpartition s` from a finset of finsets `parts` such that each element of `s` is in
exactly one member of `parts`. This provides a converse to `Finpartition.subset`,
`Finpartition.not_empty_mem_parts` and `Finpartition.existsUnique_mem`.
-/
@[simps]
def ofExistsUnique (parts : Finset (Finset α)) (h : ∀ p ∈ parts, p ⊆ s)
    (h' : ∀ a ∈ s, ∃! t ∈ parts, a ∈ t) (h'' : ∅ ∉ parts) :
    Finpartition s where
  parts := parts
  supIndep := by
    simp only [supIndep_iff_pairwiseDisjoint]
    intro a ha b hb hab
    rw [Function.onFun, Finset.disjoint_left]
    intro x hx hx'
    exact hab ((h' x (h _ ha hx)).unique ⟨ha, hx⟩ ⟨hb, hx'⟩)
  sup_parts := by
    ext i
    simp only [mem_sup, id_eq]
    constructor
    · rintro ⟨j, hj, hj'⟩
      exact h j hj hj'
    · rintro hi
      exact (h' i hi).exists
  bot_notMem := h''

/-- The part of the finpartition that `a` lies in. -/
def part (a : α) : Finset α := if ha : a ∈ s then choose (hp := P.existsUnique_mem ha) else ∅

@[simp]
lemma part_mem : P.part a ∈ P.parts ↔ a ∈ s := by
  by_cases ha : a ∈ s <;> simp [part, ha, choose_mem]

@[simp]
lemma part_eq_empty : P.part a = ∅ ↔ a ∉ s :=
  ⟨fun h has ↦ P.ne_empty (P.part_mem.2 has) h, fun h ↦ by simp [part, h]⟩

@[simp]
lemma part_nonempty : (P.part a).Nonempty ↔ a ∈ s := by
  contrapose!; exact part_eq_empty P

@[simp]
lemma part_subset (a : α) : P.part a ⊆ s := by
  by_cases ha : a ∈ s
  · exact P.le <| P.part_mem.2 ha
  · simp [P.part_eq_empty.2 ha]

@[simp]
lemma mem_part_self : a ∈ P.part a ↔ a ∈ s := by
  by_cases ha : a ∈ s
  · simp [part, ha, choose_property (p := fun s => a ∈ s) P.parts (P.existsUnique_mem ha)]
  · simp [P.part_eq_empty.2, ha]

alias ⟨_, mem_part⟩ := mem_part_self

lemma part_eq_iff_mem (ht : t ∈ P.parts) : P.part a = t ↔ a ∈ t := by
  constructor
  · rintro rfl
    simp_all
  · intro hat
    apply P.eq_of_mem_parts (a := a) <;> simp [*, P.le ht hat]

lemma part_eq_of_mem (ht : t ∈ P.parts) (hat : a ∈ t) : P.part a = t :=
  (P.part_eq_iff_mem ht).2 hat

lemma mem_part_iff_part_eq_part {b : α} (ha : a ∈ s) (hb : b ∈ s) :
    a ∈ P.part b ↔ P.part a = P.part b :=
  ⟨fun c ↦ (P.part_eq_of_mem (P.part_mem.2 hb) c), fun c ↦ c ▸ P.mem_part ha⟩

theorem part_surjOn : Set.SurjOn P.part s P.parts := fun p hp ↦ by
  obtain ⟨x, hx⟩ := P.nonempty_of_mem_parts hp
  have hx' := mem_of_subset (P.le hp) hx
  use x, hx', (P.existsUnique_mem hx').unique ⟨P.part_mem.2 hx', P.mem_part hx'⟩ ⟨hp, hx⟩

theorem exists_subset_part_bijOn : ∃ r ⊆ s, Set.BijOn P.part r P.parts := by
  obtain ⟨r, hrs, hr⟩ := P.part_surjOn.exists_bijOn_subset
  lift r to Finset α using s.finite_toSet.subset hrs
  exact ⟨r, mod_cast hrs, hr⟩

theorem mem_part_iff_exists {b} : a ∈ P.part b ↔ ∃ p ∈ P.parts, a ∈ p ∧ b ∈ p := by
  constructor
  · intro h
    have : b ∈ s := P.part_nonempty.1 ⟨a, h⟩
    refine ⟨_, ?_, h, ?_⟩ <;> simp [this]
  · rintro ⟨p, hp, hap, hbp⟩
    obtain rfl : P.part b = p := P.part_eq_of_mem hp hbp
    exact hap

/-- Equivalence between a finpartition's parts as a dependent sum and the partitioned set. -/
def equivSigmaParts : s ≃ Σ t : P.parts, t.val where
  toFun x := ⟨⟨P.part x.val, P.part_mem.2 x.property⟩, ⟨x, P.mem_part x.property⟩⟩
  invFun x := ⟨x.2, mem_of_subset (P.le x.1.property) x.2.property⟩
  left_inv x := by simp
  right_inv x := by
    ext e
    · obtain ⟨⟨p, mp⟩, ⟨f, mf⟩⟩ := x
      dsimp only at mf ⊢
      rw [P.part_eq_of_mem mp mf]
    · simp

lemma exists_enumeration : ∃ f : s ≃ Σ t : P.parts, Fin #t.val,
    ∀ a b : s, P.part a = P.part b ↔ (f a).1 = (f b).1 := by
  use P.equivSigmaParts.trans ((Equiv.refl _).sigmaCongr (fun t ↦ t.val.equivFin))
  simp [equivSigmaParts, Equiv.sigmaCongr, Equiv.sigmaCongrLeft]

theorem sum_card_parts : ∑ i ∈ P.parts, #i = #s := by
  convert! congr($(P.biUnion_parts).card)
  rw [card_biUnion P.supIndep.pairwiseDisjoint]
  rfl

/-- `⊥` is the partition in singletons, aka discrete partition. -/
instance (s : Finset α) : Bot (Finpartition s) :=
  ⟨{  parts := s.map ⟨singleton, singleton_injective⟩
      supIndep := Set.PairwiseDisjoint.supIndep <| by
        rw [Finset.coe_map]
        exact Finset.pairwiseDisjoint_range_singleton.subset (Set.image_subset_range _ _)
      sup_parts := by rw [sup_map, id_comp, Embedding.coeFn_mk, Finset.sup_singleton_eq_self]
      bot_notMem := by simp }⟩

@[simp]
theorem parts_bot (s : Finset α) :
    (⊥ : Finpartition s).parts = s.map ⟨singleton, singleton_injective⟩ :=
  rfl

theorem card_bot (s : Finset α) : #(⊥ : Finpartition s).parts = #s := Finset.card_map _

theorem mem_bot_iff : t ∈ (⊥ : Finpartition s).parts ↔ ∃ a ∈ s, {a} = t :=
  mem_map

instance (s : Finset α) : OrderBot (Finpartition s) :=
  { (inferInstance : Bot (Finpartition s)) with
    bot_le := fun P t ht ↦ by
      rw [mem_bot_iff] at ht
      obtain ⟨a, ha, rfl⟩ := ht
      obtain ⟨t, ht, hat⟩ := P.exists_mem ha
      exact ⟨t, ht, singleton_subset_iff.2 hat⟩ }

theorem card_parts_le_card : #P.parts ≤ #s := by
  rw [← card_bot s]
  exact card_mono bot_le

lemma card_mod_card_parts_le : #s % #P.parts ≤ #P.parts := by
  obtain h | h := (#P.parts).eq_zero_or_pos
  · rw [h]
    rw [Finset.card_eq_zero, parts_eq_empty_iff, bot_eq_empty, ← Finset.card_eq_zero] at h
    rw [h]
  · exact (Nat.mod_lt _ h).le

section SetSetoid

/-- A setoid over a finite type induces a finpartition of the type's elements,
where the parts are the setoid's equivalence classes. -/
@[simps -isSimp]
def ofSetSetoid (s : Setoid α) (x : Finset α) [DecidableRel s.r] : Finpartition x where
  parts := x.image fun a ↦ {b ∈ x | s.r a b}
  supIndep := by
    suffices ∀ (a b c d : α), s a d → s b d → (s a c ↔ s b c) by
      simp only [supIndep_iff_pairwiseDisjoint, Set.PairwiseDisjoint, Set.Pairwise, coe_image,
        Set.mem_image, mem_coe, ne_eq, onFun, id_eq, disjoint_iff_ne, forall_mem_not_eq,
        forall_exists_index, and_imp, forall_apply_eq_imp_iff₂, mem_filter, not_and, filter_inj',
        not_forall, @not_imp_comm (_ ↔ _), Decidable.not_not]
      intro _ _ _ _ _ _ _ _ ha _ hb
      exact ⟨(s.trans' hb <| s.trans' (s.symm' ha) ·), (s.trans' ha <| s.trans' (s.symm' hb) ·)⟩
    simp +contextual [← Quotient.eq]
  sup_parts := by
    ext a
    simp_rw [sup_image, id_comp, mem_sup, mem_filter]
    refine ⟨(·.choose_spec.2.1), fun _ ↦ by use a⟩
  bot_notMem := by
    suffices ∀ x₁ ∈ x, ∃ x₂ ∈ x, s x₁ x₂ by simpa [filter_eq_empty_iff]
    intro x _
    use x

theorem mem_part_ofSetSetoid_iff_rel {s : Setoid α} (x : Finset α) [DecidableRel s.r] {b : α} :
    b ∈ (ofSetSetoid s x).part a ↔ a ∈ x ∧ b ∈ x ∧ s a b := by
  suffices (∃ a₁ ∈ x, (b ∈ x ∧ s a₁ b) ∧ a ∈ x ∧ s a₁ a) ↔ a ∈ x ∧ b ∈ x ∧ s a b by
    simpa [mem_part_iff_exists, ofSetSetoid_parts]
  exact ⟨
    fun ⟨c, _, ⟨hb, hcb⟩, ⟨ha, hca⟩⟩ ↦ ⟨ha, hb, s.trans' (s.symm' hca) hcb⟩,
    fun h ↦ ⟨a, ⟨h.1, ⟨⟨h.2.1, h.2.2⟩, ⟨h.1, s.refl _⟩⟩⟩⟩
  ⟩

end SetSetoid

section Setoid

variable [Fintype α]

/-- A setoid over a finite type induces a finpartition of the type's elements,
where the parts are the setoid's equivalence classes. -/
@[simps! -isSimp]
def ofSetoid (s : Setoid α) [DecidableRel s.r] : Finpartition (univ : Finset α) :=
  ofSetSetoid s univ

theorem mem_part_ofSetoid_iff_rel {s : Setoid α} [DecidableRel s.r] {b : α} :
    b ∈ (ofSetoid s).part a ↔ s a b := by
  suffices b ∈ (ofSetSetoid s univ).part a ↔ a ∈ univ ∧ b ∈ univ ∧ s a b by simpa
  exact mem_part_ofSetSetoid_iff_rel univ

end Setoid

section Atomise

/-- Cuts `s` along the finsets in `F`: Two elements of `s` will be in the same part if they are
in the same finsets of `F`. -/
def atomise (s : Finset α) (F : Finset (Finset α)) : Finpartition s :=
  ofErase (F.powerset.image fun Q ↦ {i ∈ s | ∀ t ∈ F, t ∈ Q ↔ i ∈ t})
    (Set.PairwiseDisjoint.supIndep fun x hx y hy h ↦
      disjoint_left.mpr fun z hz1 hz2 ↦
        h (by
            rw [mem_coe, mem_image] at hx hy
            obtain ⟨Q, hQ, rfl⟩ := hx
            obtain ⟨R, hR, rfl⟩ := hy
            suffices h' : Q = R by
              subst h'
              exact of_eq_true (eq_self {i ∈ s | ∀ t ∈ F, t ∈ Q ↔ i ∈ t})
            rw [id, mem_filter] at hz1 hz2
            rw [mem_powerset] at hQ hR
            ext i
            refine ⟨fun hi ↦ ?_, fun hi ↦ ?_⟩
            · rwa [hz2.2 _ (hQ hi), ← hz1.2 _ (hQ hi)]
            · rwa [hz1.2 _ (hR hi), ← hz2.2 _ (hR hi)]))
    (by
      refine (Finset.sup_le fun t ht ↦ ?_).antisymm fun a ha ↦ ?_
      · rw [mem_image] at ht
        obtain ⟨A, _, rfl⟩ := ht
        exact s.filter_subset _
      · rw [mem_sup]
        refine
          ⟨{i ∈ s | ∀ t ∈ F, t ∈ {u ∈ F | a ∈ u} ↔ i ∈ t},
            mem_image_of_mem _ (mem_powerset.2 <| filter_subset _ _),
            mem_filter.2 ⟨ha, fun t ht ↦ ?_⟩⟩
        rw [mem_filter]
        exact and_iff_right ht)

variable {F : Finset (Finset α)}

theorem mem_atomise :
    t ∈ (atomise s F).parts ↔
      t.Nonempty ∧ ∃ Q ⊆ F, {i ∈ s | ∀ u ∈ F, u ∈ Q ↔ i ∈ u} = t := by
  simp only [atomise, ofErase, bot_eq_empty, mem_erase, mem_image, ← ne_empty_iff_nonempty,
    mem_powerset]

theorem atomise_empty (hs : s.Nonempty) : (atomise s ∅).parts = {s} := by
  simp only [atomise, powerset_empty, image_singleton, notMem_empty, IsEmpty.forall_iff,
    imp_true_iff, filter_true]
  exact erase_eq_of_notMem (notMem_singleton.2 hs.ne_empty.symm)

theorem card_atomise_le : #(atomise s F).parts ≤ 2 ^ #F :=
  (card_le_card <| erase_subset _ _).trans <| Finset.card_image_le.trans (card_powerset _).le

theorem biUnion_filter_atomise (ht : t ∈ F) (hts : t ⊆ s) :
    {u ∈ (atomise s F).parts | u ⊆ t ∧ u.Nonempty}.biUnion id = t := by
  ext a
  refine mem_biUnion.trans ⟨fun ⟨u, hu, ha⟩ ↦ (mem_filter.1 hu).2.1 ha, fun ha ↦ ?_⟩
  obtain ⟨u, hu, hau⟩ := (atomise s F).exists_mem (hts ha)
  refine ⟨u, mem_filter.2 ⟨hu, fun b hb ↦ ?_, _, hau⟩, hau⟩
  obtain ⟨Q, _hQ, rfl⟩ := (mem_atomise.1 hu).2
  rw [mem_filter] at hau hb
  rwa [← hb.2 _ ht, hau.2 _ ht]

theorem card_filter_atomise_le_two_pow (ht : t ∈ F) :
    #{u ∈ (atomise s F).parts | u ⊆ t ∧ u.Nonempty} ≤ 2 ^ (#F - 1) := by
  suffices h :
    {u ∈ (atomise s F).parts | u ⊆ t ∧ u.Nonempty} ⊆
      (F.erase t).powerset.image fun P ↦ {i ∈ s | ∀ x ∈ F, x ∈ insert t P ↔ i ∈ x} by
    refine (card_le_card h).trans (card_image_le.trans ?_)
    rw [card_powerset, card_erase_of_mem ht]
  rw [subset_iff]
  simp_rw [mem_image, mem_powerset, mem_filter, and_imp, Finset.Nonempty, exists_imp, mem_atomise,
    and_imp, Finset.Nonempty, exists_imp, and_imp]
  rintro P' i hi P PQ rfl hy₂ j _hj
  refine ⟨P.erase t, erase_subset_erase _ PQ, ?_⟩
  simp only [insert_erase (((mem_filter.1 hi).2 _ ht).2 <| hy₂ hi)]

end Atomise

end Finpartition
