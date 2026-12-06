/-
Copyright (c) 2022 Heather Macbeth. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Heather Macbeth
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Order.Interval.Set.OrdConnected
public import Mathlib.Order.LatticeIntervals

/-! # Subtypes of conditionally complete linear orders

In this file we give conditions on a subset of a conditionally complete linear order, to ensure that
the subtype is itself conditionally complete.

We check that an `OrdConnected` set satisfies these conditions.

## TODO

Add appropriate instances for all `Set.Ixx`.
-/

@[expose] public section

assert_not_exists Multiset

open Set

variable {ι : Sort*} {α : Type*} (s : Set α)

section SupSet

variable [Preorder α] [SupSet α]

open scoped Classical in
/-- `SupSet` structure on a nonempty subset `s` of a preorder with `SupSet`. This definition is
non-canonical (it uses `default s`); it should be used only as here, as an auxiliary instance in the
construction of the `ConditionallyCompleteLinearOrder` structure. -/
@[instance_reducible, deprecated "deprecated without replacement" (since := "2026-10-26")]
noncomputable def subsetSupSet [Inhabited s] : SupSet s where
  sSup t :=
    if ht : t.Nonempty ∧ BddAbove t ∧ sSup ((↑) '' t : Set α) ∈ s
    then ⟨sSup ((↑) '' t : Set α), ht.2.2⟩
    else default

attribute [local instance] subsetSupSet in
open scoped Classical in
@[simp, deprecated "deprecated without replacement" (since := "2026-10-26")]
theorem subset_sSup_def [Inhabited s] :
    @sSup s _ = fun t =>
      if ht : t.Nonempty ∧ BddAbove t ∧ sSup ((↑) '' t : Set α) ∈ s
      then ⟨sSup ((↑) '' t : Set α), ht.2.2⟩
      else default :=
  rfl

set_option linter.deprecated false in -- will be deprecated later
attribute [local instance] subsetSupSet in
theorem subset_sSup_of_within [Inhabited s] {t : Set s}
    (h' : t.Nonempty) (h'' : BddAbove t) (h : sSup ((↑) '' t : Set α) ∈ s) :
    sSup ((↑) '' t : Set α) = (@sSup s _ t : α) := by simp [h, h', h'']

set_option linter.deprecated false in -- will be deprecated later
attribute [local instance] subsetSupSet in
theorem subset_sSup_emptyset [Inhabited s] :
    sSup (∅ : Set s) = default := by
  simp [sSup]

set_option linter.deprecated false in -- will be deprecated later
attribute [local instance] subsetSupSet in
theorem subset_sSup_of_not_bddAbove [Inhabited s] {t : Set s} (ht : ¬BddAbove t) :
    sSup t = default := by
  simp [sSup, ht]

end SupSet

section InfSet

variable [Preorder α] [InfSet α]

open scoped Classical in
/-- `InfSet` structure on a nonempty subset `s` of a preorder with `InfSet`. This definition is
non-canonical (it uses `default s`); it should be used only as here, as an auxiliary instance in the
construction of the `ConditionallyCompleteLinearOrder` structure. -/
@[instance_reducible, deprecated "deprecated without replacement" (since := "2026-10-26")]
noncomputable def subsetInfSet [Inhabited s] : InfSet s where
  sInf t :=
    if ht : t.Nonempty ∧ BddBelow t ∧ sInf ((↑) '' t : Set α) ∈ s
    then ⟨sInf ((↑) '' t : Set α), ht.2.2⟩
    else default

attribute [local instance] subsetInfSet in
open scoped Classical in
@[simp, deprecated "deprecated without replacement" (since := "2026-10-26")]
theorem subset_sInf_def [Inhabited s] :
    @sInf s _ = fun t =>
      if ht : t.Nonempty ∧ BddBelow t ∧ sInf ((↑) '' t : Set α) ∈ s
      then ⟨sInf ((↑) '' t : Set α), ht.2.2⟩ else
      default :=
  rfl

set_option linter.deprecated false in -- will be deprecated later
attribute [local instance] subsetInfSet in
theorem subset_sInf_of_within [Inhabited s] {t : Set s}
    (h' : t.Nonempty) (h'' : BddBelow t) (h : sInf ((↑) '' t : Set α) ∈ s) :
    sInf ((↑) '' t : Set α) = (@sInf s _ t : α) := by simp [h, h', h'']

set_option linter.deprecated false in -- will be deprecated later
attribute [local instance] subsetInfSet in
theorem subset_sInf_emptyset [Inhabited s] :
    sInf (∅ : Set s) = default := by
  simp [sInf]

set_option linter.deprecated false in -- will be deprecated later
attribute [local instance] subsetInfSet in
theorem subset_sInf_of_not_bddBelow [Inhabited s] {t : Set s} (ht : ¬BddBelow t) :
    sInf t = default := by
  simp [sInf, ht]

end InfSet

@[to_dual]
theorem Subtype.isLUB_of_csSup_image_mem [ConditionallyCompleteLattice α] {s : Set α} {t : Set s}
    (ht : t.Nonempty) (h_bdd : BddAbove t) (h : sSup ((↑) '' t : Set α) ∈ s) :
    IsLUB t ⟨sSup ((↑) '' t : Set α), h⟩ :=
  .of_image Subtype.coe_le_coe (isLUB_csSup (ht.image _) ((val_monotone _).map_bddAbove h_bdd))

section OrdConnected

variable [ConditionallyCompleteLinearOrder α]

/-- For a nonempty subset of a conditionally complete linear order to be a conditionally complete
linear order, it suffices that it contain the `sSup` of all its nonempty bounded-above subsets, and
the `sInf` of all its nonempty bounded-below subsets.
See note [reducible non-instances]. -/
noncomputable abbrev subsetConditionallyCompleteLinearOrder [Inhabited s]
    (h_Sup : ∀ {t : Set s} (_ : t.Nonempty) (_h_bdd : BddAbove t), sSup ((↑) '' t : Set α) ∈ s)
    (h_Inf : ∀ {t : Set s} (_ : t.Nonempty) (_h_bdd : BddBelow t), sInf ((↑) '' t : Set α) ∈ s) :
    ConditionallyCompleteLinearOrder s :=
  { DistribLattice.toLattice, (inferInstance : LinearOrder s),
      OrderSupSet.chooseBot (default : s), OrderInfSet.chooseTop (default : s) with
    exists_isLUB_of_nonempty_bddAbove _ ht h_bdd :=
      ⟨_, Subtype.isLUB_of_csSup_image_mem ht h_bdd (h_Sup ht h_bdd)⟩
    exists_isGLB_of_nonempty_bddBelow _ ht h_bdd :=
      ⟨_, Subtype.isGLB_of_csInf_image_mem ht h_bdd (h_Inf ht h_bdd)⟩
    csSup_of_not_bddAbove _ ht :=
      OrderSupSet.chooseBot_sSup_of_not_exists (ht ·.choose_spec.bddAbove)
    csInf_of_not_bddBelow _ ht :=
      OrderInfSet.chooseTop_sInf_of_not_exists (ht ·.choose_spec.bddBelow) }

/-- The `sSup` function on a nonempty `OrdConnected` set `s` in a conditionally complete linear
order takes values within `s`, for all nonempty bounded-above subsets of `s`. -/
theorem Set.OrdConnected.csSup_image_mem {s : Set α} [hs : OrdConnected s] ⦃t : Set s⦄
    (ht : t.Nonempty) (h_bdd : BddAbove t) : sSup ((↑) '' t : Set α) ∈ s := by
  obtain ⟨c, hct⟩ : ∃ c, c ∈ t := ht
  obtain ⟨B, hB⟩ : ∃ B, B ∈ upperBounds t := h_bdd
  refine hs.out c.property B.property ⟨?_, ?_⟩
  · exact (Subtype.val_monotone (· ∈ s)).le_csSup_image hct ⟨B, hB⟩
  · exact (Subtype.val_monotone (· ∈ s)).csSup_image_le ⟨c, hct⟩ hB

/-- The `sInf` function on a nonempty `OrdConnected` set `s` in a conditionally complete linear
order takes values within `s`, for all nonempty bounded-below subsets of `s`. -/
theorem Set.OrdConnected.csInf_image_mem {s : Set α} [hs : OrdConnected s] ⦃t : Set s⦄
    (ht : t.Nonempty) (h_bdd : BddBelow t) : sInf ((↑) '' t : Set α) ∈ s := by
  obtain ⟨c, hct⟩ : ∃ c, c ∈ t := ht
  obtain ⟨B, hB⟩ : ∃ B, B ∈ lowerBounds t := h_bdd
  refine hs.out B.property c.property ⟨?_, ?_⟩
  · exact (Subtype.val_monotone (· ∈ s)).le_csInf_image ⟨c, hct⟩ hB
  · exact (Subtype.val_monotone (· ∈ s)).csInf_image_le hct ⟨B, hB⟩

/-- A nonempty `OrdConnected` set in a conditionally complete linear order is naturally a
conditionally complete linear order. -/
noncomputable instance Set.OrdConnected.conditionallyCompleteLinearOrder [Inhabited s]
    [OrdConnected s] : ConditionallyCompleteLinearOrder s :=
  subsetConditionallyCompleteLinearOrder s
    (fun h => OrdConnected.csSup_image_mem h)
    (fun h => OrdConnected.csInf_image_mem h)

variable [Inhabited s] [OrdConnected s]

theorem Set.OrdConnected.coe_sSup {t : Set s} (ht : t.Nonempty) (h_bdd : BddAbove t) :
    ((sSup t : s) : α) = sSup ((↑) '' t : Set α) :=
  congrArg Subtype.val <|
    (Subtype.isLUB_of_csSup_image_mem ht h_bdd (csSup_image_mem ht h_bdd)).sSup_eq

theorem Set.OrdConnected.coe_sInf {t : Set s} (ht : t.Nonempty) (h_bdd : BddBelow t) :
    ((sInf t : s) : α) = sInf ((↑) '' t : Set α) :=
  congrArg Subtype.val <|
    (Subtype.isGLB_of_csInf_image_mem ht h_bdd (csInf_image_mem ht h_bdd)).sInf_eq

theorem Set.OrdConnected.sSup_empty_of_noBotOrder [NoBotOrder s] : sSup (∅ : Set s) = default :=
  OrderSupSet.chooseBot_sSup_empty_of_noBotOrder

theorem Set.OrdConnected.sInf_empty_of_noTopOrder [NoTopOrder s] : sInf (∅ : Set s) = default :=
  OrderInfSet.chooseTop_sInf_empty_of_noTopOrder

end OrdConnected

section Iio

open Classical in
/-- Complete linear order structure on `Set.Iio` -/
noncomputable instance Set.Iio.conditionallyCompleteLinearOrderBot
    [ConditionallyCompleteLinearOrderBot α] {a : α} [Fact (¬ IsMin a)] :
    ConditionallyCompleteLinearOrderBot (Iio a) where
  __ := (inferInstance : LinearOrder (Iio a))
  __ := orderBot
  __ := (inferInstance : Lattice (Iio a))
  sSup S := if hS : BddAbove S then ⟨sSup ((↑) '' S), by
    rcases hS with ⟨b, hb⟩
    rw [mem_Iio]
    apply b.2.trans_le'
    apply csSup_le'
    simpa [mem_upperBounds] using hb⟩ else ⊥
  isLUB_csSup S hS hS' := by
    simp only [hS', ↓reduceDIte]
    refine IsLUB.of_image (f := Subtype.val) (by simp) (isLUB_csSup' ?_)
    exact (Subtype.mono_coe _).map_bddAbove hS'
  csSup_of_not_bddAbove S hS := by simp [hS]
  csSup_empty := by simp
  sInf S := if hS : S.Nonempty then ⟨sInf ((↑) '' S), by
    rcases hS with ⟨b, hb⟩
    rw [mem_Iio]
    apply b.2.trans_le'
    apply csInf_le'
    simpa using ⟨b.2, hb⟩⟩ else ⊥
  isGLB_csInf S hS hS' := by
    simp only [hS, ↓reduceDIte]
    refine IsGLB.of_image (f := Subtype.val) (by simp) (isGLB_csInf ?_)
    simpa
  csInf_of_not_bddBelow := by simp

lemma Set.Iio.coe_sSup [ConditionallyCompleteLinearOrderBot α] {a : α} [Fact (¬ IsMin a)]
    {S : Set (Iio a)} (hS : BddAbove S) : ↑(sSup S) = sSup ((↑) '' S : Set α) :=
  congrArg Subtype.val (dif_pos hS)

lemma Set.Iio.coe_sInf [ConditionallyCompleteLinearOrderBot α] {a : α} [Fact (¬ IsMin a)]
    {S : Set (Iio a)} (hS : S.Nonempty) : ↑(sInf S) = sInf ((↑) '' S : Set α) :=
  congrArg Subtype.val (dif_pos hS)

lemma Set.Iio.coe_iSup [ConditionallyCompleteLinearOrderBot α] {a : α} [Fact (¬ IsMin a)]
    {f : ι → Iio a} (hf : BddAbove (range f)) : ↑(iSup f) = (⨆ i, f i : α) :=
  (coe_sSup hf).trans (congrArg sSup (range_comp Subtype.val f).symm)

lemma Set.Iio.coe_iInf [ConditionallyCompleteLinearOrderBot α] {a : α} [Fact (¬ IsMin a)]
    [Nonempty ι] {f : ι → Iio a} : ↑(iInf f) = (⨅ i, f i : α) :=
  (coe_sInf (range_nonempty f)).trans (congrArg sInf (range_comp Subtype.val f).symm)

end Iio

section Icc

/-- Complete lattice structure on `Set.Icc` -/
noncomputable instance Set.Icc.completeLattice [ConditionallyCompleteLattice α]
    {a b : α} [Fact (a ≤ b)] : CompleteLattice (Set.Icc a b) where
  __ := (inferInstance : BoundedOrder ↑(Icc a b))
  sSup S := if hS : S = ∅ then ⟨a, le_rfl, Fact.out⟩ else ⟨sSup ((↑) '' S), by
    rw [← Set.not_nonempty_iff_eq_empty, not_not] at hS
    refine ⟨?_, csSup_le (hS.image Subtype.val) (fun _ ⟨c, _, hc⟩ ↦ hc ▸ c.property.2)⟩
    obtain ⟨c, hc⟩ := hS
    exact c.property.1.trans (le_csSup ⟨b, fun _ ⟨d, _, hd⟩ ↦ hd ▸ d.property.2⟩ ⟨c, hc, rfl⟩)⟩
  isLUB_sSup S := by
    split_ifs with hS
    · subst hS; simp only [isLUB_empty_iff, isBot_iff_eq_bot]; rfl
    · exact .of_image Subtype.coe_le_coe <| isLUB_csSup ((Set.ne_empty_iff_nonempty.mp hS).image _)
        ((Subtype.val_monotone _).map_bddAbove (OrderTop.bddAbove S))
  sInf S := if hS : S = ∅ then ⟨b, Fact.out, le_rfl⟩ else ⟨sInf ((↑) '' S), by
    rw [← Set.not_nonempty_iff_eq_empty, not_not] at hS
    refine ⟨le_csInf (hS.image Subtype.val) (fun _ ⟨c, _, hc⟩ ↦ hc ▸ c.property.1), ?_⟩
    obtain ⟨c, hc⟩ := hS
    exact le_trans (csInf_le ⟨a, fun _ ⟨d, _, hd⟩ ↦ hd ▸ d.property.1⟩ ⟨c, hc, rfl⟩) c.property.2⟩
  isGLB_sInf S := by
    split_ifs with hS
    · subst hS; simp only [isGLB_empty_iff, isTop_iff_eq_top]; rfl
    · exact .of_image Subtype.coe_le_coe <| isGLB_csInf ((Set.ne_empty_iff_nonempty.mp hS).image _)
        ((Subtype.val_monotone _).map_bddBelow (OrderBot.bddBelow S))

/-- Complete linear order structure on `Set.Icc` -/
noncomputable instance [ConditionallyCompleteLinearOrder α] {a b : α} [Fact (a ≤ b)] :
    CompleteLinearOrder (Set.Icc a b) :=
  { Set.Icc.completeLattice, Subtype.instLinearOrder _, LinearOrder.toBiheytingAlgebra _ with }

lemma Set.Icc.coe_sSup [ConditionallyCompleteLattice α] {a b : α} (h : a ≤ b)
    {S : Set (Set.Icc a b)} (hS : S.Nonempty) : have : Fact (a ≤ b) := ⟨h⟩
    ↑(sSup S) = sSup ((↑) '' S : Set α) :=
  congrArg Subtype.val (dite_eq_right hS.ne_empty)

lemma Set.Icc.coe_sInf [ConditionallyCompleteLattice α] {a b : α} (h : a ≤ b)
    {S : Set (Set.Icc a b)} (hS : S.Nonempty) : have : Fact (a ≤ b) := ⟨h⟩
    ↑(sInf S) = sInf ((↑) '' S : Set α) :=
  congrArg Subtype.val (dite_eq_right hS.ne_empty)

lemma Set.Icc.coe_iSup [ConditionallyCompleteLattice α] {a b : α} (h : a ≤ b)
    [Nonempty ι] {S : ι → Set.Icc a b} : have : Fact (a ≤ b) := ⟨h⟩
    ↑(iSup S) = (⨆ i, S i : α) :=
  (Set.Icc.coe_sSup h (range_nonempty S)).trans (congrArg sSup (range_comp Subtype.val S).symm)

lemma Set.Icc.coe_iInf [ConditionallyCompleteLattice α] {a b : α} (h : a ≤ b)
    [Nonempty ι] {S : ι → Set.Icc a b} : have : Fact (a ≤ b) := ⟨h⟩
    ↑(iInf S) = (⨅ i, S i : α) :=
  (Set.Icc.coe_sInf h (range_nonempty S)).trans (congrArg sInf (range_comp Subtype.val S).symm)

end Icc

namespace Set.Iic

variable [CompleteLattice α] {a : α}

instance instCompleteLattice : CompleteLattice (Iic a) where
  sSup S := ⟨sSup ((↑) '' S), by simpa using fun b hb _ ↦ hb⟩
  sInf S := ⟨a ⊓ sInf ((↑) '' S), by simp⟩
  isLUB_sSup _ := .of_image Subtype.coe_le_coe (isLUB_sSup _)
  isGLB_sInf _ :=
    ⟨fun _ hb ↦ inf_le_of_right_le <| sInf_le <| mem_image_of_mem Subtype.val hb,
      fun b hb ↦ le_inf_iff.mpr ⟨b.property, le_sInf fun _ ⟨_, hd, hd'⟩ ↦ hd' ▸ hb hd⟩⟩
  le_top := by simp
  bot_le := by simp

variable (S : Set <| Iic a) (f : ι → Iic a) (p : ι → Prop)

@[simp] theorem coe_sSup : (↑(sSup S) : α) = sSup ((↑) '' S) := rfl

@[simp] theorem coe_iSup : (↑(⨆ i, f i) : α) = ⨆ i, (f i : α) := by
  rw [iSup, coe_sSup]; congr; ext; simp

theorem coe_biSup : (↑(⨆ i, ⨆ (_ : p i), f i) : α) = ⨆ i, ⨆ (_ : p i), (f i : α) := by simp

@[simp] theorem coe_sInf : (↑(sInf S) : α) = a ⊓ sInf ((↑) '' S) := rfl

@[simp] theorem coe_iInf : (↑(⨅ i, f i) : α) = a ⊓ ⨅ i, (f i : α) := by
  rw [iInf, coe_sInf]; congr; ext; simp

theorem coe_biInf : (↑(⨅ i, ⨅ (_ : p i), f i) : α) = a ⊓ ⨅ i, ⨅ (_ : p i), (f i : α) := by
  cases isEmpty_or_nonempty ι
  · simp
  · simp_rw [coe_iInf, ← inf_iInf, ← inf_assoc, inf_idem]

end Set.Iic

attribute [deprecated Subtype.isLUB_of_csSup_image_mem +typeChanged (since := "2026-10-26")]
  subset_sSup_of_within
attribute [deprecated Subtype.isGLB_of_csInf_image_mem +typeChanged (since := "2026-10-26")]
  subset_sInf_of_within
attribute [deprecated Set.OrdConnected.sSup_empty_of_noBotOrder +typeChanged
  (since := "2026-10-26")]
  subset_sSup_emptyset
attribute [deprecated Set.OrdConnected.sInf_empty_of_noTopOrder +typeChanged
  (since := "2026-10-26")]
  subset_sInf_emptyset
attribute [deprecated csSup_of_not_bddAbove +typeChanged (since := "2026-10-26")]
  subset_sSup_of_not_bddAbove
attribute [deprecated csInf_of_not_bddBelow +typeChanged (since := "2026-10-26")]
  subset_sInf_of_not_bddBelow

@[deprecated (since := "2026-10-26")]
alias sSup_within_of_ordConnected := Set.OrdConnected.csSup_image_mem
@[deprecated (since := "2026-10-26")]
alias sInf_within_of_ordConnected := Set.OrdConnected.csInf_image_mem
