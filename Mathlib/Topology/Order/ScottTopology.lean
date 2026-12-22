/-
Copyright (c) 2023 Christopher Hoskin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Hoskin
-/
module

public import Mathlib.Order.DirSupClosed
public import Mathlib.Order.ScottContinuity
public import Mathlib.Topology.Order.UpperLowerSetTopology

/-!
# Scott topology

This file introduces the Scott topology on a preorder.

## Main definitions

* `Topology.scottHausdorff`: the Scott-Hausdorff topology is the topology whose closed sets are
  `DirSupClosed`, i.e. closed under directed suprema.
* `Topology.scott` - the Scott topology is defined as the join of the topology of upper sets and the
  Scott-Hausdorff topology (the topological space where a set `u` is open if, when the least upper
  bound of a directed set `d` lies in `u` then there is a tail of `d` which is a subset of `u`).

## Main statements

* `Topology.IsScott.isUpperSet_of_isOpen`: Scott open sets are upper.
* `Topology.IsScott.isLowerSet_of_isClosed`: Scott closed sets are lower.
* `Topology.IsScott.monotone_of_continuous`: Functions continuous w.r.t. the Scott topology are
  monotone.
* `Topology.IsScott.scottContinuousOn_iff_continuous` - a function is Scott continuous (preserves
  least upper bounds of directed sets) if and only if it is continuous w.r.t. the Scott topology.

## Implementation notes

A type synonym `WithScott` is introduced and for a preorder `α`, `WithScott α` is made an instance
of `TopologicalSpace` by the `scott` topology.

We define a mixin class `IsScott` for the class of types which are both a preorder and a
topology and where the topology is the `scott` topology. It is shown that `WithScott α` is an
instance of `IsScott`.

A class `Scott` is defined in `Topology/OmegaCompletePartialOrder` and made an instance of a
topological space by defining the open sets to be those which have characteristic functions which
are monotone and preserve limits of countable chains (`OmegaCompletePartialOrder.Continuous'`).
A Scott continuous function between `OmegaCompletePartialOrder`s is always
`OmegaCompletePartialOrder.Continuous'` (`OmegaCompletePartialOrder.ScottContinuous.continuous'`).
The converse is true in some special cases, but not in general
({cite "abramsky_gabbay_maibaum_1994"}[Domain Theory, 2.2.4]).

## References

* {cite "abramsky_gabbay_maibaum_1994"}[Abramsky and Jung, _Domain Theory_]
* {cite "GierzEtAl1980"}[Gierz et al, _A Compendium of Continuous Lattices_]
* {cite "Karner2004"}[Karner, _Continuous monoids and semirings_]

## Tags

Scott topology, preorder, d-topology
-/

@[expose] public section

open Set

variable {X Y : Type*}

namespace Topology

/-! ### Scott-Hausdorff topology -/

/-- The Scott-Hausdorff topology, sometimes called the d-topology.

A set `u` is open in the Scott-Hausdorff topology iff when the least upper bound of a directed set
`d` lies in `u` then there is a tail of `d` which is a subset of `u`.

For mild conditions on `D`, this is equivalent to saying that open sets are `DirSupInaccOn D`,
and closed sets are `DirSupClosedOn D`. -/
@[instance_reducible]
def scottHausdorff (α : Type*) (D : Set (Set α)) [Preorder α] : TopologicalSpace α where
  IsOpen u := ∀ ⦃d : Set α⦄, d ∈ D → d.Nonempty → DirectedOn (· ≤ ·) d → ∀ ⦃a : α⦄, IsLUB d a →
    a ∈ u → ∃ b ∈ d, Ici b ∩ d ⊆ u
  isOpen_univ := fun d _ ⟨b, hb⟩ _ _ _ _ ↦ ⟨b, hb, (Ici b ∩ d).subset_univ⟩
  isOpen_inter s t hs ht d hd₀ hd₁ hd₂ a hd₃ ha := by
    obtain ⟨b₁, hb₁d, hb₁ds⟩ := hs hd₀ hd₁ hd₂ hd₃ ha.1
    obtain ⟨b₂, hb₂d, hb₂dt⟩ := ht hd₀ hd₁ hd₂ hd₃ ha.2
    obtain ⟨c, hcd, hc⟩ := hd₂ b₁ hb₁d b₂ hb₂d
    exact ⟨c, hcd, fun e ⟨hce, hed⟩ ↦ ⟨hb₁ds ⟨hc.1.trans hce, hed⟩, hb₂dt ⟨hc.2.trans hce, hed⟩⟩⟩
  isOpen_sUnion := fun s h d hd₀ hd₁ hd₂ a hd₃ ⟨s₀, hs₀s, has₀⟩ ↦ by
    obtain ⟨b, hbd, hbds₀⟩ := h s₀ hs₀s hd₀ hd₁ hd₂ hd₃ has₀
    exact ⟨b, hbd, Set.subset_sUnion_of_subset s s₀ hbds₀ hs₀s⟩

/--
Predicate for an ordered topological space to be equipped with its Scott-Hausdorff topology.
See `scottHausdorff`.

A set `u` is open in the Scott-Hausdorff topology iff when the least upper bound of a directed set
`d` lies in `u` then there is a tail of `d` which is a subset of `u`.

For mild conditions on `D`, this is equivalent to saying that open sets are `DirSupInaccOn D`,
and closed sets are `DirSupClosedOn D`.
-/
class IsScottHausdorff (X) (D : Set (Set X)) [Preorder X] [TopologicalSpace X] : Prop where
  topology_eq_scottHausdorff : ‹TopologicalSpace X› = scottHausdorff X D

instance (X) (D : Set (Set X)) [Preorder X] : @IsScottHausdorff X D _ (scottHausdorff X D) :=
  @IsScottHausdorff.mk _ _ _ (scottHausdorff X D) rfl

namespace IsScottHausdorff
variable {s : Set X} {D : Set (Set X)} [t : TopologicalSpace X]

section Preorder
variable [Preorder X]

section General
variable [IsScottHausdorff X D]

variable (X D) in
lemma topology_eq : ‹_› = scottHausdorff X D := topology_eq_scottHausdorff

lemma isOpen_iff :
    IsOpen s ↔ ∀ ⦃d : Set X⦄, d ∈ D → d.Nonempty → DirectedOn (· ≤ ·) d → ∀ ⦃a : X⦄, IsLUB d a →
      a ∈ s → ∃ b ∈ d, Ici b ∩ d ⊆ s := by
  simp +instances [topology_eq_scottHausdorff (X := X) (D := D), IsOpen, scottHausdorff]

lemma dirSupInaccOn_of_isOpen (h : IsOpen s) : DirSupInaccOn D s :=
  .of_inter_subset (isOpen_iff.1 h)

lemma dirSupClosedOn_of_isClosed (h : IsClosed s) : DirSupClosedOn D s :=
  .of_compl (dirSupInaccOn_of_isOpen h.isOpen_compl)

theorem dirSupInaccOn_interior : DirSupInaccOn D (interior s) :=
  dirSupInaccOn_of_isOpen isOpen_interior

theorem dirSupClosedOn_closure : DirSupClosedOn D (closure s) :=
  dirSupClosedOn_of_isClosed isClosed_closure

theorem mem_closure_of_isLUB {d : Set X} (hD : d ∈ D) (hd : d ⊆ s)
    (hd₀ : d.Nonempty) (hd₁ : DirectedOn (· ≤ ·) d) {x : X} (hx : IsLUB d x) : x ∈ closure s :=
  dirSupClosedOn_closure hD (hd.trans subset_closure) hd₀ hd₁ hx

theorem isOpen_iff_dirSupInaccOn (hDL : IsLowerSet D) : IsOpen s ↔ DirSupInaccOn D s := by
  rw [isOpen_iff (D := D), dirSupInaccOn_iff_inter_subset hDL]

theorem isClosed_iff_dirSupClosedOn (hDL : IsLowerSet D) : IsClosed s ↔ DirSupClosedOn D s := by
  rw [← isOpen_compl_iff, isOpen_iff_dirSupInaccOn hDL, dirSupInaccOn_compl]

theorem isOpen_of_isLowerSet (hDL : IsLowerSet D) (h : IsLowerSet s) : IsOpen s :=
  (isOpen_iff_dirSupInaccOn hDL).2 h.dirSupInaccOn

theorem isClosed_of_isUpperSet (hDL : IsLowerSet D) (h : IsUpperSet s) : IsClosed s :=
  (isClosed_iff_dirSupClosedOn hDL).2 h.dirSupClosedOn

theorem IsOpen.Iio_of_isLowerSet (h : IsLowerSet D) (a : X) : IsOpen (Iio a) :=
  isOpen_iff_dirSupInaccOn h |>.mpr <| .Iio a

theorem IsOpen.Iic_of_isLowerSet (h : IsLowerSet D) (a : X) : IsOpen (Iic a) :=
  isOpen_iff_dirSupInaccOn h |>.mpr <| .Iic a

theorem IsOpen.Ioi_of_isLowerSet {X : Type*} [LinearOrder X] [TopologicalSpace X] {D : Set (Set X)}
    [IsScottHausdorff X D] (h : IsLowerSet D) (a : X) : IsOpen (Ioi a) :=
  isOpen_iff_dirSupInaccOn h |>.mpr <| .Ioi a

theorem IsOpen.Ioo_of_isLowerSet {X : Type*} [LinearOrder X] [TopologicalSpace X] {D : Set (Set X)}
    [IsScottHausdorff X D] (h : IsLowerSet D) (a b : X) : IsOpen (Ioo a b) :=
  isOpen_iff_dirSupInaccOn h |>.mpr <| .Ioo a b

theorem IsOpen.Ioc_of_isLowerSet {X : Type*} [LinearOrder X] [TopologicalSpace X] {D : Set (Set X)}
    [IsScottHausdorff X D] (h : IsLowerSet D) (a b : X) : IsOpen (Ioc a b) :=
  isOpen_iff_dirSupInaccOn h |>.mpr <| .Ioc a b

theorem IsClosed.Iic_of_isLowerSet (h : IsLowerSet D) (a : X) : IsClosed (Iic a) :=
  isClosed_iff_dirSupClosedOn h |>.mpr <| .Iic a

theorem IsClosed.Ici_of_isLowerSet (h : IsLowerSet D) (a : X) : IsClosed (Ici a) :=
  isClosed_iff_dirSupClosedOn h |>.mpr <| .Ici a

theorem IsClosed.Ioi_of_isLowerSet (h : IsLowerSet D) (a : X) : IsClosed (Ioi a) :=
  isClosed_iff_dirSupClosedOn h |>.mpr <| .Ioi a

theorem IsClosed.Ioc_of_isLowerSet (h : IsLowerSet D) (a b : X) : IsClosed (Ioc a b) :=
  isClosed_iff_dirSupClosedOn h |>.mpr <| .Ioc a b

theorem IsClosed.Icc_of_isLowerSet (h : IsLowerSet D) (a b : X) : IsClosed (Icc a b) :=
  isClosed_iff_dirSupClosedOn h |>.mpr <| .Icc a b

theorem ClosedIicTopology.of_isLowerSet (h : IsLowerSet D) : ClosedIicTopology X where
  isClosed_Iic := IsClosed.Iic_of_isLowerSet h

theorem ClosedIciTopology.of_isLowerSet (h : IsLowerSet D) : ClosedIciTopology X where
  isClosed_Ici := IsClosed.Ici_of_isLowerSet h

theorem IsClopen.Iic_of_isLowerSet (h : IsLowerSet D) (a : X) : IsClopen (Iic a) :=
  ⟨IsClosed.Iic_of_isLowerSet h a, IsOpen.Iic_of_isLowerSet h a⟩

theorem IsClopen.Ioi_of_isLowerSet {X : Type*} [LinearOrder X] [TopologicalSpace X]
    {D : Set (Set X)} [IsScottHausdorff X D] (h : IsLowerSet D) (a : X) : IsClopen (Ioi a) :=
  ⟨IsClosed.Ioi_of_isLowerSet h a, IsOpen.Ioi_of_isLowerSet h a⟩

theorem IsClopen.Ioc_of_isLowerSet {X : Type*} [LinearOrder X] [TopologicalSpace X]
    {D : Set (Set X)} [IsScottHausdorff X D] (h : IsLowerSet D) (a b : X) : IsClopen (Ioc a b) :=
  ⟨IsClosed.Ioc_of_isLowerSet h a b, IsOpen.Ioc_of_isLowerSet h a b⟩

end General

section univ
variable [IsScottHausdorff X univ]

theorem isOpen_iff_dirSupInacc : IsOpen s ↔ DirSupInacc s := by
  rw [isOpen_iff_dirSupInaccOn isLowerSet_univ, dirSupInaccOn_univ]

theorem isClosed_iff_dirSupClosed : IsClosed s ↔ DirSupClosed s := by
  rw [isClosed_iff_dirSupClosedOn isLowerSet_univ, dirSupClosedOn_univ]

theorem dirSupInacc_interior : DirSupInacc (interior s) := by
  rw [← isOpen_iff_dirSupInacc]
  exact isOpen_interior

theorem dirSupClosed_closure : DirSupClosed (closure s) := by
  rw [← isClosed_iff_dirSupClosed]
  exact isClosed_closure

protected theorem IsOpen.Iio (a : X) : IsOpen (Iio a) :=
  isOpen_iff_dirSupInacc.mpr <| .Iio a

protected theorem IsOpen.Iic (a : X) : IsOpen (Iic a) :=
  isOpen_iff_dirSupInacc.mpr <| .Iic a

protected theorem IsOpen.Ioi {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [IsScottHausdorff X univ] (a : X) : IsOpen (Ioi a) :=
  isOpen_iff_dirSupInacc.mpr <| .Ioi a

protected theorem IsOpen.Ioo {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [IsScottHausdorff X univ] (a b : X) : IsOpen (Ioo a b) :=
  isOpen_iff_dirSupInacc.mpr <| .Ioo a b

protected theorem IsOpen.Ioc {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [IsScottHausdorff X univ] (a b : X) : IsOpen (Ioc a b) :=
  isOpen_iff_dirSupInacc.mpr <| .Ioc a b

protected theorem IsClosed.Iic (a : X) : IsClosed (Iic a) :=
  isClosed_iff_dirSupClosed.mpr <| .Iic a

protected theorem IsClosed.Ici (a : X) : IsClosed (Ici a) :=
  isClosed_iff_dirSupClosed.mpr <| .Ici a

protected theorem IsClosed.Ioi (a : X) : IsClosed (Ioi a) :=
  isClosed_iff_dirSupClosed.mpr <| .Ioi a

protected theorem IsClosed.Ioc (a b : X) : IsClosed (Ioc a b) :=
  isClosed_iff_dirSupClosed.mpr <| .Ioc a b

protected theorem IsClosed.Icc (a b : X) : IsClosed (Icc a b) :=
  isClosed_iff_dirSupClosed.mpr <| .Icc a b

instance : ClosedIicTopology X where
  isClosed_Iic := IsClosed.Iic

instance : ClosedIciTopology X where
  isClosed_Ici := IsClosed.Ici

protected theorem IsClopen.Iic (a : X) : IsClopen (Iic a) :=
  ⟨IsClosed.Iic a, IsOpen.Iic a⟩

protected theorem IsClopen.Ioi {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [IsScottHausdorff X univ] (a : X) : IsClopen (Ioi a) :=
  ⟨IsClosed.Ioi a, IsOpen.Ioi a⟩

protected theorem IsClopen.Ioc {X : Type*} [LinearOrder X] [TopologicalSpace X]
    [IsScottHausdorff X univ] (a b : X) : IsClopen (Ioc a b) :=
  ⟨IsClosed.Ioc a b, IsOpen.Ioc a b⟩

/-- This theorem can fail in partial orders if the assumption that `d` is directed is added. -/
theorem closure_subset_setOfPred_isLUB (s : Set X) :
    closure s ⊆ {x | ∃ d ⊆ s, d.Nonempty ∧ IsLUB d x} := by
  rw [IsClosed.closure_subset_iff]
  · exact fun x hx ↦ ⟨{x}, singleton_subset_iff.2 hx, singleton_nonempty x, isLUB_singleton⟩
  · rw [isClosed_iff_dirSupClosed]
    intro d hd hd₀ _ x hx
    choose f hfs hf₀ hf using hd
    refine ⟨⋃ y : d, f y.property, ?_, ?_, fun y hy ↦ ?_, fun y hy ↦ ?_⟩
    · simpa
    · aesop
    · obtain ⟨⟨i, hi⟩, hy⟩ := mem_iUnion.1 hy
      exact ((hf hi).1 hy).trans (hx.1 hi)
    · exact hx.2 fun z hz ↦ (hf hz).2 (upperBounds_mono_set (subset_iUnion _ ⟨z, hz⟩) hy)

/-- This theorem can fail in partial orders if the assumption that `d` is directed is added. -/
theorem exists_isLUB_of_mem_closure {s : Set X} {x : X} (hx : x ∈ closure s) :
    ∃ d ⊆ s, d.Nonempty ∧ IsLUB d x :=
  closure_subset_setOfPred_isLUB s hx

private theorem continuous_of_image [Preorder Y] [TopologicalSpace Y] [IsScottHausdorff Y univ]
    {f : X → Y} (hf : LeftOrdContinuous f) (H : ∀ s, DirectedOn (· ≤ ·) (f '' s)) :
    Continuous f := by
  rw [continuous_iff_image_closure_subset_closure_image]
  rintro s _ ⟨y, hy, rfl⟩
  obtain ⟨d, hd, hd₀, hx⟩ := exists_isLUB_of_mem_closure hy
  exact mem_closure_of_isLUB (mem_univ _) (image_mono hd) (hd₀.image _) (H d) (hf hd₀ hx)

end univ
end Preorder

section LinearOrder
variable [LinearOrder X] [IsScottHausdorff X univ]

theorem closure_eq_setOfPred_isLUB (s : Set X) :
    closure s = {x | ∃ d ⊆ s, d.Nonempty ∧ IsLUB d x} := by
  apply (closure_subset_setOfPred_isLUB s).antisymm
  rintro x ⟨d, hd, hd₀, hx⟩
  exact mem_closure_of_isLUB (mem_univ _) hd hd₀ (.of_linearOrder _) hx

theorem mem_closure_iff_isLUB {s : Set X} {x : X} :
    x ∈ closure s ↔ ∃ d ⊆ s, d.Nonempty ∧ IsLUB d x :=
  Set.ext_iff.1 (closure_eq_setOfPred_isLUB s) x

/-- See `continuous_of_leftOrdContinuous'` for a version that instead requires the codomain to be
linearly ordered. -/
theorem continuous_of_leftOrdContinuous [Preorder Y] [TopologicalSpace Y] [IsScottHausdorff Y univ]
    {f : X → Y} (hf : LeftOrdContinuous f) : Continuous f :=
  continuous_of_image hf hf.mono.directedOn_le_image

/-- See `LeftOrdContinuous.continuous'` for a version that instead requires the codomain to be
linearly ordered. -/
alias _root_.LeftOrdContinuous.continuous := continuous_of_leftOrdContinuous

/-- See `continuous_of_leftOrdContinuous` for a version that instead requires the domain to be
linearly ordered. -/
theorem continuous_of_leftOrdContinuous' [Preorder Y] [TopologicalSpace Y] [IsScottHausdorff Y univ]
    {f : Y → X} (hf : LeftOrdContinuous f) : Continuous f :=
  continuous_of_image hf fun _ ↦ .of_linearOrder _

/-- See `LeftOrdContinuous.continuous` for a version that instead requires the domain to be
linearly ordered. -/
alias _root_.LeftOrdContinuous.continuous' := continuous_of_leftOrdContinuous'

end LinearOrder
end IsScottHausdorff

/-! ### Scott topology -/

section Scott
section Preorder

/-- The Scott topology.

It is defined as the join of the topology of upper sets and the Scott-Hausdorff topology. -/
@[instance_reducible]
def scott (α : Type*) (D : Set (Set α)) [Preorder α] : TopologicalSpace α :=
  upperSet α ⊔ scottHausdorff α D

lemma upperSet_le_scott [Preorder X] : upperSet X ≤ scott X univ := le_sup_left

lemma scottHausdorff_le_scott [Preorder X] : scottHausdorff X univ ≤ scott X univ := le_sup_right

variable (X) (D) [Preorder X] [TopologicalSpace X]

/--
Predicate for an ordered topological space to be equipped with its Scott topology.

The Scott topology is defined as the join of the topology of upper sets and the Scott Hausdorff
topology.
-/
class IsScott : Prop where
  topology_eq_scott : ‹TopologicalSpace X› = scott X D

end Preorder

namespace IsScott
section Preorder
variable (X) (D) [Preorder X] [TopologicalSpace X]

lemma topology_eq [IsScott X D] : ‹_› = scott X D := topology_eq_scott

variable {X} {D} {s : Set X} {a : X}

lemma isOpen_iff_isUpperSet_and_scottHausdorff_open [IsScott X D] :
    IsOpen s ↔ IsUpperSet s ∧ IsOpen[scottHausdorff X D] s := by rw [topology_eq X D]; rfl

lemma isOpen_iff_isUpperSet_and_dirSupInaccOn [IsScott X D] :
    IsOpen s ↔ IsUpperSet s ∧ DirSupInaccOn D s := by
  rw [isOpen_iff_isUpperSet_and_scottHausdorff_open (D := D)]
  refine and_congr_right fun h ↦
    ⟨IsScottHausdorff.dirSupInaccOn_of_isOpen (t := scottHausdorff X D),
      fun h' d d₀ d₁ d₂ _ d₃ ha ↦ ?_⟩
  obtain ⟨b, hbd, hbu⟩ := h' d₀ d₁ d₂ d₃ ha
  exact ⟨b, hbd, Subset.trans inter_subset_left (h.Ici_subset hbu)⟩

lemma isClosed_iff_isLowerSet_and_dirSupClosed [IsScott X univ] :
    IsClosed s ↔ IsLowerSet s ∧ DirSupClosed s := by
  rw [← isOpen_compl_iff, isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ), isUpperSet_compl,
    dirSupInaccOn_univ, dirSupInacc_compl]

lemma isUpperSet_of_isOpen [IsScott X D] : IsOpen s → IsUpperSet s := fun h ↦
  (isOpen_iff_isUpperSet_and_scottHausdorff_open (D := D).mp h).left

lemma isLowerSet_of_isClosed [IsScott X univ] : IsClosed s → IsLowerSet s := fun h ↦
  (isClosed_iff_isLowerSet_and_dirSupClosed.mp h).left

lemma dirSupClosed_of_isClosed [IsScott X univ] : IsClosed s → DirSupClosed s := fun h ↦
  (isClosed_iff_isLowerSet_and_dirSupClosed.mp h).right

lemma lowerClosure_subset_closure [IsScott X univ] : ↑(lowerClosure s) ⊆ closure s := by
  convert closure.mono (@upperSet_le_scott X _)
  · rw [@IsUpperSet.closure_eq_lowerClosure X _ (upperSet X) ?_ s]
    infer_instance
  · exact topology_eq X univ

instance [IsScott X univ] : ClosedIicTopology X where
  isClosed_Iic _ := isClosed_iff_isLowerSet_and_dirSupClosed.2 ⟨.Iic _, .Iic _⟩

/--
The closure of a singleton `{a}` in the Scott topology is the right-closed left-infinite interval
`(-∞,a]`.
-/
@[simp] lemma closure_singleton [IsScott X univ] : closure {a} = Iic a := le_antisymm
  (closure_minimal (by rw [singleton_subset_iff, mem_Iic]) isClosed_Iic) <| by
    rw [← LowerSet.coe_Iic, ← lowerClosure_singleton]
    apply lowerClosure_subset_closure

variable [Preorder Y] [TopologicalSpace Y] [IsScott Y univ] {f : X → Y}

lemma monotone_of_continuous [IsScott X D] (hf : Continuous f) : Monotone f := fun _ b hab ↦ by
  by_contra h
  simpa only [mem_compl_iff, mem_preimage, mem_Iic, le_refl, not_true]
    using isUpperSet_of_isOpen (D := D) ((isOpen_compl_iff.2 isClosed_Iic).preimage hf) hab h

@[simp] lemma upperScottContinuousOn_iff_continuous {D : Set (Set X)} [Topology.IsScott X D]
    (hD : ∀ a b : X, a ≤ b → {a, b} ∈ D) : UpperScottContinuousOn D f ↔ Continuous f := by
  refine ⟨fun h ↦ continuous_def.2 fun u hu ↦ ?_, ?_⟩
  · rw [isOpen_iff_isUpperSet_and_dirSupInaccOn (D := D)]
    exact ⟨(isUpperSet_of_isOpen (D := univ) hu).preimage (h.monotone D hD),
      fun t h₀ hd₁ hd₂ a hd₃ ha ↦ image_inter_nonempty_iff.mp <|
        (isOpen_iff_isUpperSet_and_dirSupInaccOn (D := univ).mp hu).2 trivial (Nonempty.image f hd₁)
        (directedOn_image.mpr (hd₂.mono @(h.monotone D hD))) (h h₀ hd₁ hd₂ hd₃) ha⟩
  · refine fun hf t h₀ d₁ d₂ a d₃ ↦
      ⟨(monotone_of_continuous (D := D) hf).mem_upperBounds_image d₃.1,
      fun b hb ↦ ?_⟩
    by_contra h
    let u := (Iic b)ᶜ
    have hu : IsOpen (f ⁻¹' u) := isClosed_Iic.isOpen_compl.preimage hf
    rw [isOpen_iff_isUpperSet_and_dirSupInaccOn (D := D)] at hu
    obtain ⟨c, hcd, hfcb⟩ := hu.2 h₀ d₁ d₂ d₃ h
    simp only [upperBounds, mem_image, forall_exists_index, and_imp, forall_apply_eq_imp_iff₂,
      mem_ofPred] at hb
    exact hfcb <| hb _ hcd

@[deprecated (since := "2026-11-08")]
alias scottContinuousOn_iff_continuous := upperScottContinuousOn_iff_continuous

end Preorder

section CompleteLinearOrder

variable [CompleteLinearOrder X]

lemma isOpen_iff_Iic_compl_or_univ [TopologicalSpace X] [Topology.IsScott X univ] (U : Set X) :
    IsOpen U ↔ U = univ ∨ ∃ a, (Iic a)ᶜ = U := by
  constructor
  · intro hU
    rcases eq_empty_or_nonempty Uᶜ with eUc | neUc
    · exact Or.inl (compl_empty_iff.mp eUc)
    · apply Or.inr
      use sSup Uᶜ
      rw [compl_eq_comm, le_antisymm_iff]
      refine ⟨fun _ ha ↦ le_sSup ha, (isLowerSet_of_isClosed hU.isClosed_compl).Iic_subset ?_⟩
      exact dirSupClosed_iff_forall_sSup.mp (dirSupClosed_of_isClosed hU.isClosed_compl) le_rfl neUc
        (isChain_of_trichotomous Uᶜ).directedOn
  · rintro (rfl | ⟨a, rfl⟩)
    · exact isOpen_univ
    · exact isClosed_Iic.isOpen_compl

-- N.B. A number of conditions equivalent to `scott X = upper X` are given in Gierz _et al_,
-- Chapter III, Exercise 3.23.
lemma scott_eq_upper_of_completeLinearOrder : scott X univ = upper X := by
  let := upper X
  ext U
  rw [@Topology.IsUpper.isTopologicalSpace_basis _ _ (upper X)
    ({ topology_eq_upperTopology := rfl }) U]
  let := scott X univ
  rw [@isOpen_iff_Iic_compl_or_univ _ _ (scott X univ) ({ topology_eq_scott := rfl }) U]

/-- The upper topology on a complete linear order is the Scott topology -/
instance [TopologicalSpace X] [IsUpper X] : IsScott X univ where
  topology_eq_scott := by
    rw [scott_eq_upper_of_completeLinearOrder]
    exact IsUpper.topology_eq X

instance : IsScott Prop univ :=
  let := Prop.completeLinearOrder
  inferInstance

end CompleteLinearOrder

lemma isOpen_iff_upperScottContinuous_mem [Preorder X] {s : Set X} [TopologicalSpace X]
    [IsScott X univ] : IsOpen s ↔ UpperScottContinuous fun x ↦ x ∈ s := by
  rw [← upperScottContinuousOn_univ, upperScottContinuousOn_iff_continuous (fun _ _ _ ↦ by trivial)]
  exact isOpen_iff_continuous_mem

@[deprecated (since := "2026-11-08")]
alias isOpen_iff_scottContinuous_mem := isOpen_iff_upperScottContinuous_mem

end IsScott

/--
Type synonym for a preorder equipped with the Scott topology
-/
def WithScott (α : Type*) := α

namespace WithScott

/-- `toScott` is the identity function to the `WithScott` of a type. -/
@[match_pattern] def toScott : X ≃ WithScott X := Equiv.refl _

/-- `ofScott` is the identity function from the `WithScott` of a type. -/
@[match_pattern] def ofScott : WithScott X ≃ X := Equiv.refl _

@[simp] lemma toScott_symm_eq : (@toScott X).symm = ofScott := rfl
@[simp] lemma ofScott_symm_eq : (@ofScott X).symm = toScott := rfl
@[simp] lemma toScott_ofScott (a : WithScott X) : toScott (ofScott a) = a := rfl
@[simp] lemma ofScott_toScott (a : X) : ofScott (toScott a) = a := rfl

lemma toScott_inj {a b : X} : toScott a = toScott b ↔ a = b := Iff.rfl

lemma ofScott_inj {a b : WithScott X} : ofScott a = ofScott b ↔ a = b := Iff.rfl
/-- A recursor for `WithScott`. Use as `induction x`. -/
@[elab_as_elim, cases_eliminator, induction_eliminator]
protected def rec {β : WithScott X → Sort _}
    (h : ∀ a, β (toScott a)) : ∀ a, β a := fun a ↦ h (ofScott a)

instance [Nonempty X] : Nonempty (WithScott X) := ‹Nonempty X›
instance [Inhabited X] : Inhabited (WithScott X) := ‹Inhabited X›

variable [Preorder X]

instance : Preorder (WithScott X) := ‹Preorder X›

instance : TopologicalSpace (WithScott X) :=
  -- fast_instance% scott X univ fails
  letI : TopologicalSpace X := scott X univ
  inferInstanceAs <| TopologicalSpace X

instance : IsScott (WithScott X) univ := ⟨rfl⟩

lemma isOpen_iff_isUpperSet_and_scottHausdorff_open' {u : Set X} :
    IsOpen (WithScott.ofScott ⁻¹' u) ↔ IsUpperSet u ∧ (scottHausdorff X univ).IsOpen u := Iff.rfl

end WithScott
end Scott

variable [Preorder X]

lemma scottHausdorff_le_lower : scottHausdorff X univ ≤ lower X :=
  let : TopologicalSpace X := scottHausdorff X univ
  fun s h ↦ IsScottHausdorff.isOpen_of_isLowerSet isLowerSet_univ <|
    @IsLower.isLowerSet_of_isOpen (Topology.WithLower X) _ _ _ s h

variable [TopologicalSpace X]

/-- If `X` is equipped with the Scott topology, then it is homeomorphic to `WithScott X`.
-/
def IsScott.withScottHomeomorph [IsScott X univ] : WithScott X ≃ₜ X :=
  WithScott.ofScott.toHomeomorphOfIsInducing ⟨IsScott.topology_eq X univ ▸ induced_id.symm⟩

lemma IsScott.scottHausdorff_le [IsScott X univ] :
    scottHausdorff X univ ≤ ‹TopologicalSpace X› := by
  rw [IsScott.topology_eq X univ, scott]; exact le_sup_right

lemma IsLower.scottHausdorff_le [IsLower X] : scottHausdorff X univ ≤ ‹TopologicalSpace X› := by
  rw [IsLower.topology_eq X]
  exact scottHausdorff_le_lower

end Topology
