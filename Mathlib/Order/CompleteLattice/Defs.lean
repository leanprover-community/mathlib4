/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.Order.Bounds.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Definition of complete lattices

This file contains the definition of complete lattices with suprema/infima of arbitrary sets.

## Main definitions

* `sSup` and `sInf` are the supremum and the infimum of a set;
* `iSup (f : ι → α)` and `iInf (f : ι → α)` are indexed supremum and infimum of a function,
  defined as `sSup` and `sInf` of the range of this function;
* class `CompleteLattice`: a bounded lattice such that `sSup s` is always the least upper boundary
  of `s` and `sInf s` is always the greatest lower boundary of `s`;
* class `CompleteLinearOrder`: a linear ordered complete lattice.

## Naming conventions

In lemma names,

* `sSup` is called `sSup`
* `sInf` is called `sInf`
* `⨆ i, s i` is called `iSup`
* `⨅ i, s i` is called `iInf`
* `⨆ i j, s i j` is called `iSup₂`. This is an `iSup` inside an `iSup`.
* `⨅ i j, s i j` is called `iInf₂`. This is an `iInf` inside an `iInf`.
* `⨆ i ∈ s, t i` is called `biSup` for "bounded `iSup`". This is the special case of `iSup₂`
  where `j : i ∈ s`.
* `⨅ i ∈ s, t i` is called `biInf` for "bounded `iInf`". This is the special case of `iInf₂`
  where `j : i ∈ s`.

## Notation

* `⨆ i, f i` : `iSup f`, the supremum of the range of `f`;
* `⨅ i, f i` : `iInf f`, the infimum of the range of `f`.
-/

@[expose] public section

open OrderDual Set

variable {α β : Type*} {ι : Sort*}

@[to_dual]
instance OrderDual.supSet (α) [h : InfSet α] : SupSet αᵒᵈ :=
  ⟨fun s ↦ h.sInf s⟩

@[to_dual]
instance OrderDual.orderSupSet (α) [Preorder α] [OrderInfSet α] : OrderSupSet αᵒᵈ where
  isLUB_sSup_of_isLUB _ _ := IsGLB.isGLB_sInf (α := α)

/--
Note that we rarely use `CompleteSemilatticeSup`
(in fact, any such object is always a `CompleteLattice`, so it's usually best to start there).

Nevertheless it is sometimes a useful intermediate step in constructions.
-/
class CompleteSemilatticeSup (α : Type*) extends PartialOrder α, SupSet α where
  /-- Every set has a least upper bound. -/
  isLUB_sSup : ∀ s : Set α, IsLUB s (sSup s)

/--
Note that we rarely use `CompleteSemilatticeInf`
(in fact, any such object is always a `CompleteLattice`, so it's usually best to start there).

Nevertheless it is sometimes a useful intermediate step in constructions.
-/
@[to_dual]
class CompleteSemilatticeInf (α : Type*) extends PartialOrder α, InfSet α where
  /-- Every set has a greatest lower bound. -/
  isGLB_sInf : ∀ s : Set α, IsGLB s (sInf s)

section

variable [CompleteSemilatticeSup α] {s t : Set α} {a b l : α} {f : ι → α}

@[to_dual]
theorem isLUB_sSup (s : Set α) : IsLUB s (sSup s) :=
  CompleteSemilatticeSup.isLUB_sSup _

@[to_dual]
instance (priority := 100) CompleteSemilatticeSup.toOrderSupSet :
    OrderSupSet α where
  isLUB_sSup_of_isLUB _ _ _ := isLUB_sSup _

@[to_dual sInf_le]
theorem le_sSup (h : a ∈ s) : a ≤ sSup s :=
  (isLUB_sSup s).1 h

@[to_dual le_sInf]
theorem sSup_le (h : ∀ b ∈ s, b ≤ a) : sSup s ≤ a :=
  (isLUB_sSup s).2 h

@[to_dual]
lemma isLUB_iff_sSup_eq : IsLUB s a ↔ sSup s = a :=
  ⟨(isLUB_sSup s).unique, by rintro rfl; exact isLUB_sSup _⟩

@[to_dual]
theorem sSup_mem_upperBounds : sSup s ∈ upperBounds s :=
  (isLUB_le_iff <| isLUB_sSup s).mp <| refl _

@[to_dual sInf_le_of_le]
theorem le_sSup_of_le (hb : b ∈ s) (h : a ≤ b) : a ≤ sSup s :=
  le_trans h (le_sSup hb)

@[to_dual (attr := gcongr)]
theorem sSup_le_sSup (h : s ⊆ t) : sSup s ≤ sSup t :=
  (isLUB_sSup s).mono (isLUB_sSup t) h

@[to_dual (attr := simp) le_sInf_iff]
theorem sSup_le_iff : sSup s ≤ a ↔ ∀ b ∈ s, b ≤ a :=
  isLUB_le_iff (isLUB_sSup s)

@[to_dual sInf_le_iff]
theorem le_sSup_iff : a ≤ sSup s ↔ ∀ b ∈ upperBounds s, a ≤ b :=
  ⟨fun h _ hb => le_trans h (sSup_le hb), fun hb => hb _ fun _ => le_sSup⟩

@[to_dual iInf_le_iff]
theorem le_iSup_iff {s : ι → α} : a ≤ iSup s ↔ ∀ b, (∀ i, s i ≤ b) → a ≤ b := by
  simp [iSup, le_sSup_iff, upperBounds]

@[to_dual lt_sInf_iff]
theorem sSup_lt_iff : sSup s < l ↔ ∃ b < l, b ∈ upperBounds s where
  mp hsl := ⟨sSup s, hsl, sSup_mem_upperBounds⟩
  mpr := fun ⟨_, hbl, hbs⟩ ↦ sSup_le_iff.mpr hbs |>.trans_lt hbl

@[to_dual lt_iInf_iff]
theorem iSup_lt_iff : iSup f < l ↔ ∃ b < l, ∀ i, f i ≤ b :=
  sSup_lt_iff.trans <| exists_congr fun _ ↦ and_congr_right fun _ ↦ forall_mem_range

end

@[to_dual]
instance {α : Type*} [CompleteSemilatticeInf α] : CompleteSemilatticeSup αᵒᵈ where
  isLUB_sSup := isGLB_sInf (α := α)

/-- A complete lattice is a bounded lattice which has suprema and infima for every subset. -/
class CompleteLattice (α : Type*) extends Lattice α, CompleteSemilatticeSup α,
    CompleteSemilatticeInf α, BoundedOrder α

attribute [to_dual existing] CompleteLattice.toCompleteSemilatticeInf CompleteLattice.toInfSet
attribute [to_dual self (reorder := toSupSet toInfSet, isLUB_sSup isGLB_sInf)] CompleteLattice.mk

-- Shortcut instance to ensure that the path
-- `CompleteLattice α → CompletePartialOrder α → PartialOrder α` isn't taken,
-- as it tricks `#min_imports` into believing `Order.CompletePartialOrder` is a necessary import.
-- See note [lower instance priority]
instance (priority := 100) CompleteLattice.toPartialOrder' [CompleteLattice α] : PartialOrder α :=
  inferInstance

/-- This is an auxiliary structure containing the data needed by `completeLatticeOfInf`. -/
structure CompleteLatticeOfInfArgs (α : Type*) [LE α] [InfSet α]
    (isGLB_sInf : ∀ s : Set α, IsGLB s (sInf s))
    extends Bot α, Top α, Min α, Max α, SupSet α where
  bot := sInf univ
  isGLB_bot : have := isGLB_sInf univ; IsGLB univ (⊥ : α) := by
    first
    | intro h; exact h
    | exact _root_.isGLB_univ
    | fail "A `Bot` instance already exists; please provide an `OrderBot` instance."
  top := sInf ∅
  isGLB_top : have := isGLB_sInf ∅; IsGLB ∅ (⊤ : α) := by
    first
    | intro h; exact h
    | exact _root_.isGLB_empty
    | fail "A `Top` instance already exists; please provide an `OrderTop` instance."
  min a b := sInf {a, b}
  isGLB_inf : ∀ a b, have := isGLB_sInf {a, b}; IsGLB {a, b} (a ⊓ b) := by
    first
    | intro _ _ h; exact h
    | exact fun _ _ => _root_.isGLB_pair
    | fail "A `Min` instance already exists; please provide a `SemilatticeInf` instance."
  max a b := sInf (upperBounds {a, b})
  isLUB_sup : ∀ a b, have := isGLB_sInf (upperBounds {a, b}); IsLUB {a, b} (a ⊔ b) := by
    first
    | intro _ _ h; exact _root_.isGLB_upperBounds.mp h
    | exact fun _ _ => _root_.isLUB_pair
    | fail "A `Max` instance already exists; please provide a `SemilatticeSup` instance."
  sSup s := sInf (upperBounds s)
  isLUB_sSup : ∀ s, have := isGLB_sInf (upperBounds s); IsLUB s (sSup s) := by
    first
    | intro _ h; exact _root_.isGLB_upperBounds.mp h
    | fail "A `SupSet` instance already exists; please provide `{isLUB_sSup := …}` explicitly."

/-- This is an auxiliary structure containing the data needed by `completeLatticeOfSup`. -/
@[to_dual existing]
structure CompleteLatticeOfSupArgs (α : Type*) [LE α] [SupSet α]
    (isLUB_sSup : ∀ s : Set α, IsLUB s (sSup s))
    extends Top α, Bot α, Max α, Min α, InfSet α where
  top := sSup univ
  isLUB_top : have := isLUB_sSup univ; IsLUB univ (⊤ : α) := by
    first
    | intro h; exact h
    | exact _root_.isLUB_univ
    | fail "A `Top` instance already exists; please provide an `OrderTop` instance."
  bot := sSup ∅
  isLUB_bot : have := isLUB_sSup ∅; IsLUB ∅ (⊥ : α) := by
    first
    | intro h; exact h
    | exact _root_.isLUB_empty
    | fail "A `Bot` instance already exists; please provide an `OrderBot` instance."
  max a b := sSup {a, b}
  isLUB_sup : ∀ a b, have := isLUB_sSup {a, b}; IsLUB {a, b} (a ⊔ b) := by
    first
    | intro _ _ h; exact h
    | exact fun _ _ => _root_.isLUB_pair
    | fail "A `Max` instance already exists; please provide a `SemilatticeSup` instance."
  min a b := sSup (lowerBounds {a, b})
  isGLB_inf : ∀ a b, have := isLUB_sSup (lowerBounds {a, b}); IsGLB {a, b} (a ⊓ b) := by
    first
    | intro _ _ h; exact _root_.isLUB_lowerBounds.mp h
    | exact fun _ _ => _root_.isGLB_pair
    | fail "A `Min` instance already exists; please provide a `SemilatticeInf` instance."
  sInf s := sSup (lowerBounds s)
  isGLB_sInf : ∀ s, have := isLUB_sSup (lowerBounds s); IsGLB s (sInf s) := by
    first
    | intro _ h; exact _root_.isLUB_lowerBounds.mp h
    | fail "An `InfSet` instance already exists; please provide `{isGLB_sInf := …}` explicitly."

/-- Create a `CompleteLattice` from a `PartialOrder` and `InfSet`
that returns the greatest lower bound of a set.

This constructor can reuse the exising `Bot`, `Top`, `Min`, `Max` and `SupSet` instances; this
requires that the corresponding `OrderBot`, `OrderTop`, `SemilatticeInf` and `SemilatticeSup`
instances can also be synthesized. If a `SupSet` instance exists, then `isLUB_sSup` must be
provided manually as in this example:
```
instance : SupSet my_T where
  sSup := ...

instance : CompleteLattice my_T :=
  completeLatticeOfInf my_T _ { isLUB_sSup := ... }
```
-/
@[to_dual (attr := instance_reducible)
/-- Create a `CompleteLattice` from a `PartialOrder` and `SupSet`
that returns the least upper bound of a set.

This constructor can reuse the exising `Bot`, `Top`, `Min`, `Max` and `InfSet` instances; this
requires that the corresponding `OrderBot`, `OrderTop`, `SemilatticeInf` and `SemilatticeSup`
instances can also be synthesized. If an `InfSet` instance exists, then `isGLB_sInf` must be
provided manually as in this example:
```
instance : InfSet my_T where
  sInf := ...

instance : CompleteLattice my_T :=
  completeLatticeOfSup my_T _ { isGLB_sInf := ... }
```
-/]
def completeLatticeOfInf (α : Type*) [H1 : PartialOrder α] [H2 : InfSet α]
    (isGLB_sInf : ∀ s : Set α, IsGLB s (sInf s))
    (args : CompleteLatticeOfInfArgs α isGLB_sInf := by exact {})
    : CompleteLattice α where
  __ := args
  inf := args.min
  sup := args.max
  bot_le _ := args.isGLB_bot.1 trivial
  le_top a := args.isGLB_top.2 <| by simp
  le_inf a b c hab hac := by
    apply (args.isGLB_inf _ _).2
    simp [*]
  inf_le_left _ _ := (args.isGLB_inf _ _).1 <| mem_insert _ _
  inf_le_right _ _ := (args.isGLB_inf _ _).1 <| mem_insert_of_mem _ <| mem_singleton _
  sup_le a b c hac hbc := by
    apply (args.isLUB_sup _ _).2
    simp [*]
  le_sup_left _ _ := (args.isLUB_sup _ _).1 <| mem_insert _ _
  le_sup_right _ _ := (args.isLUB_sup _ _).1 <| mem_insert_of_mem _ <| mem_singleton _
  isGLB_sInf

/--
Any `CompleteSemilatticeInf` is in fact a `CompleteLattice`.

This constructor tries to resuse existing instances:
see the doc-string on `completeLatticeOfInf`.
-/
@[to_dual (attr := instance_reducible)
/--
Any `CompleteSemilatticeSup` is in fact a `CompleteLattice`.

This constructor tries to resuse existing instances:
see the doc-string on `completeLatticeOfSup`.
-/]
def completeLatticeOfCompleteSemilatticeInf (α : Type*) [CompleteSemilatticeInf α]
    (args : CompleteLatticeOfInfArgs α (fun s => isGLB_sInf s) := by exact {}) :
    CompleteLattice α :=
  completeLatticeOfInf α _ args

/-- A complete linear order is a linear order whose lattice structure is complete. -/
-- Note that we do not use `extends LinearOrder α`,
-- and instead construct the forgetful instance manually.
class CompleteLinearOrder (α : Type*) extends CompleteLattice α, BiheytingAlgebra α, Ord α where
  /-- A linear order is total. -/
  le_total (a b : α) : a ≤ b ∨ b ≤ a
  /-- In a linearly ordered type, we assume the order relations are all decidable. -/
  toDecidableLE : DecidableLE α
  /-- In a linearly ordered type, we assume the order relations are all decidable. -/
  toDecidableEq : DecidableEq α := @decidableEqOfDecidableLE _ _ toDecidableLE
  /-- In a linearly ordered type, we assume the order relations are all decidable. -/
  toDecidableLT : DecidableLT α := @decidableLTOfDecidableLE _ _ toDecidableLE
  compare a b := compareOfLessAndEq a b
  /-- Comparison via `compare` is equal to the canonical comparison given decidable `<` and `=`. -/
  compare_eq_compareOfLessAndEq : ∀ a b, compare a b = compareOfLessAndEq a b := by
    compareOfLessAndEq_rfl

instance CompleteLinearOrder.toLinearOrder [i : CompleteLinearOrder α] : LinearOrder α where
  __ := i
  min_def a b := by
    split_ifs with h
    · simp [h]
    · simp [(CompleteLinearOrder.le_total a b).resolve_left h]
  max_def a b := by
    split_ifs with h
    · simp [h]
    · simp [(CompleteLinearOrder.le_total a b).resolve_left h]

namespace OrderDual

instance instCompleteLattice [CompleteLattice α] : CompleteLattice αᵒᵈ where

instance instCompleteLinearOrder [CompleteLinearOrder α] : CompleteLinearOrder αᵒᵈ where
  __ := instCompleteLattice
  __ := instBiheytingAlgebra
  __ := instLinearOrder α

end OrderDual

open OrderDual

section

section OrderDual

@[to_dual (attr := simp)]
theorem toDual_sSup [SupSet α] (s : Set α) : toDual (sSup s) = sInf (ofDual ⁻¹' s) :=
  rfl

@[to_dual (attr := simp)]
theorem ofDual_sSup [InfSet α] (s : Set αᵒᵈ) : ofDual (sSup s) = sInf (toDual ⁻¹' s) :=
  rfl

@[to_dual (attr := simp)]
theorem toDual_iSup [SupSet α] (f : ι → α) : toDual (⨆ i, f i) = ⨅ i, toDual (f i) :=
  rfl

@[to_dual (attr := simp)]
theorem ofDual_iSup [InfSet α] (f : ι → αᵒᵈ) : ofDual (⨆ i, f i) = ⨅ i, ofDual (f i) :=
  rfl

end OrderDual

section CompleteLinearOrder

variable [CompleteLinearOrder α] {s : Set α} {a b l : α} {f : ι → α}

@[to_dual sInf_lt_iff]
theorem lt_sSup_iff : b < sSup s ↔ ∃ a ∈ s, b < a :=
  lt_isLUB_iff <| isLUB_sSup s

@[to_dual iInf_lt_iff]
theorem lt_iSup_iff : a < iSup f ↔ ∃ i, a < f i :=
  lt_sSup_iff.trans exists_range_iff

@[to_dual sInf_le_iff_forall_lt]
theorem le_sSup_iff_forall_lt : l ≤ sSup s ↔ ∀ b < l, ∃ a ∈ s, b < a := by
  grind [sSup_lt_iff, mem_upperBounds, not_le]

@[to_dual iInf_le_iff_forall_lt]
theorem le_iSup_iff_forall_lt : l ≤ iSup f ↔ ∀ b < l, ∃ i, b < f i :=
  le_sSup_iff_forall_lt.trans <| forall₂_congr fun _ _ ↦ exists_range_iff

@[to_dual]
theorem sSup_eq_top : sSup s = ⊤ ↔ ∀ b < ⊤, ∃ a ∈ s, b < a := by
  rw [eq_top_iff, le_sSup_iff_forall_lt]

@[to_dual]
theorem iSup_eq_top : iSup f = ⊤ ↔ ∀ b < ⊤, ∃ i, b < f i := by
  rw [eq_top_iff, le_iSup_iff_forall_lt]

@[to_dual]
theorem lt_biSup_iff {s : Set β} {f : β → α} : a < ⨆ i ∈ s, f i ↔ ∃ i ∈ s, a < f i := by
  simp [lt_iSup_iff]

end CompleteLinearOrder

end

namespace Equiv

variable (e : α ≃ β)

/-- Transfer `SupSet` across an `Equiv`. -/
protected abbrev supSet [SupSet β] : SupSet α where
  sSup s := e.symm (⨆ a ∈ s, e a)

lemma supSet_def [SupSet β] (s : Set α) :
    letI := e.supSet
    sSup s = e.symm (⨆ a ∈ s, e a) := rfl

/-- Transfer `InfSet` across an `Equiv`. -/
protected abbrev infSet [InfSet β] : InfSet α where
  sInf s := e.symm (⨅ a ∈ s, e a)

lemma infSet_def [InfSet β] (s : Set α) :
    letI := e.infSet
    sInf s = e.symm (⨅ a ∈ s, e a) := rfl

end Equiv
