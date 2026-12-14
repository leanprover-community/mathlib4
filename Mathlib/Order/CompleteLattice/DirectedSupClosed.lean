/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Order.CompleteLattice.Defs

import Mathlib.Data.Set.Lattice.Image

/-!
# Directed Suprema of `SetLike` Lattices

This file defines the `Prop`-valued mixin typeclass `SetLike.DirectedSupClosed A B`, asserting that
the carrier coercion `(· : A → Set B)` commutes with nonempty directed suprema.

Across Mathlib, algebraic, geometric, order-theoretic, and model-theoretic subobject complete
lattices (`Subsemigroup`, `Submonoid`, `Subgroup`, `Subsemiring`, `Subring`,
`NonUnitalSubsemiring`, `NonUnitalSubring`, `Submodule`, `Subalgebra`, `NonUnitalSubalgebra`,
`StarSubalgebra`, `NonUnitalStarSubalgebra`, `Subfield`, `IntermediateField`,
`FirstOrder.Language.Substructure`, `LieSubmodule`, `LieSubalgebra`, `AffineSubspace`,
`ConvexCone`, `Sublattice`, `BooleanSubalgebra`, `TwoSidedIdeal`, among others) duplicate nearly
identical proofs of `coe_sSup_of_directedOn`, `mem_sSup_of_directedOn`, `coe_iSup_of_directed`,
`mem_iSup_of_directed`, `mem_biSup_of_directedOn`, `coe_iSup_of_chain`, and `mem_iSup_of_chain`.
Factoring these results behind a single `Prop`-valued mixin eliminates boilerplate while avoiding
typeclass diamonds by kernel proof irrelevance.

This core module intentionally avoids `Finset` and `IsCompactlyGenerated` imports so that low-level
modules such as `Mathlib.Algebra.Group.Subsemigroup.Membership` incur zero transitive import
growth. Finset-level characterizations and the Birkhoff–Frink compactness bridge live in companion
modules (`DirectedSupClosed.Finset` and `DirectedSupClosed.CompactlyGenerated`).

## Main definitions

* `SetLike.DirectedSupClosed`: `Prop`-valued mixin stating that nonempty directed suprema in a
  `SetLike` type with `LE` and `SupSet` have carrier equal to the set-theoretic union of their
  members.

## Main results

* `SetLike.DirectedSupClosed.of_coe_iSup`: constructor from a family's `coe_iSup_of_directed`.
* `SetLike.DirectedSupClosed.of_mem_sSup`: constructor from a family's `mem_sSup_of_directedOn`.
* `SetLike.DirectedSupClosed.of_mem_iSup`: constructor from a family's `mem_iSup_of_directed`.
* `SetLike.DirectedSupClosed.of_exists_coe_eq_biUnion`: constructor showing that any nonempty
  directed union of carriers is realized by some subobject (eliminating `le_antisymm` boilerplate).
* `SetLike.DirectedSupClosed.of_coe_sSup`: constructor for `SetLike` lattices closed under
  arbitrary unions (`Opens`, `SubMulAction`, `UpperSet`, `LowerSet`).
* `SetLike.coe_sSup_of_directedOn` and `SetLike.mem_sSup_of_directedOn`: carrier and membership
  characterizations of nonempty directed `sSup`.
* `SetLike.coe_iSup_of_directed` and `SetLike.mem_iSup_of_directed`: carrier and membership
  characterizations of nonempty directed `iSup`.
* `SetLike.coe_biSup_of_directedOn` and `SetLike.mem_biSup_of_directedOn`: bounded indexed
  directed suprema.
* `SetLike.coe_iSup_of_monotone`, `SetLike.mem_iSup_of_monotone`, `SetLike.coe_iSup_of_chain`, and
  `SetLike.mem_iSup_of_chain`: specializations to directed monotone families and `ℕ`-chains.
* `SetLike.coe_sSup_of_directedOn_of_coe_bot` and `SetLike.coe_iSup_of_directed_of_coe_bot`:
  nonemptiness-free variants when `((⊥ : A) : Set B) = ∅`.
* `SetLike.map_sSup_of_directedOn` and `SetLike.map_iSup_of_directed`: automatic preservation of
  directed suprema by carrier-preserving forgetful maps.

## Implementation notes

Following `Mathlib/Basic/SetLike/Basic.lean`, `B` is **not** marked as an output parameter on
`SetLike.DirectedSupClosed` because `SetLike A B` already supplies `B` during typeclass synthesis.
Parametrizing the class by `[LE A] [SupSet A]` rather than `[CompleteLattice A]` follows
`IsMemLE` and permits reuse on `CompleteSemilatticeSup` and `ConditionallyCompleteLattice`.
Formulating the primitive axiom on `sSup` avoids universe-trapping the index type `ι` in
`coe_iSup_of_directed`.

## Tags

subobjects, SetLike, directed supremum, complete lattice
-/

@[expose] public section

namespace SetLike

/-- A `Prop`-valued mixin class for a `SetLike` type with `LE` and `SupSet` whose carrier coercion
commutes with nonempty directed suprema. -/
class DirectedSupClosed (A B : Type*) [SetLike A B] [LE A] [SupSet A] : Prop where
  /-- The carrier of a nonempty directed `sSup` is the union of the carriers of its elements. -/
  coe_sSup_of_directedOn' :
    ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S →
      ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B)

namespace DirectedSupClosed

universe u v

/-- Construct `SetLike.DirectedSupClosed` from a `coe_iSup_of_directed` theorem. -/
theorem of_coe_iSup {A : Type u} {B : Type v} [SetLike A B] [LE A] [SupSet A]
    (h : ∀ {ι : Type u} [Nonempty ι] {S : ι → A}, Directed (· ≤ ·) S →
      ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B)) :
    DirectedSupClosed A B where
  coe_sSup_of_directedOn' {S} hne hdir := by
    have : Nonempty S := hne.to_subtype
    rw [sSup_eq_iSup', h hdir.directed_val]
    ext x
    simp

/-- Construct `SetLike.DirectedSupClosed` from a `mem_sSup_of_directedOn` theorem. -/
theorem of_mem_sSup {A : Type u} {B : Type v} [SetLike A B] [LE A] [SupSet A]
    (h : ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S →
      ∀ {x : B}, x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s) :
    DirectedSupClosed A B where
  coe_sSup_of_directedOn' hne hdir := by
    ext x
    simpa [Set.mem_iUnion, SetLike.mem_coe] using h hne hdir (x := x)

/-- Construct `SetLike.DirectedSupClosed` from a `mem_iSup_of_directed` theorem. -/
theorem of_mem_iSup {A : Type u} {B : Type v} [SetLike A B] [LE A] [SupSet A]
    (h : ∀ {ι : Type u} [Nonempty ι] {S : ι → A}, Directed (· ≤ ·) S →
      ∀ {x : B}, x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i) :
    DirectedSupClosed A B :=
  of_coe_iSup fun hS ↦ by
    ext x
    simpa [Set.mem_iUnion, SetLike.mem_coe] using h hS (x := x)

/-- Construct `SetLike.DirectedSupClosed` by exhibiting, for every nonempty directed set `S`, an
element of `A` whose carrier equals `⋃ s ∈ S, (s : Set B)`. -/
theorem of_exists_coe_eq_biUnion {A : Type u} {B : Type v}
    [SetLike A B] [CompleteSemilatticeSup A] [IsMemLE A B]
    (h : ∀ {S : Set A}, S.Nonempty → DirectedOn (· ≤ ·) S →
      ∃ c : A, (c : Set B) = ⋃ s ∈ S, (s : Set B)) :
    DirectedSupClosed A B where
  coe_sSup_of_directedOn' {S} hne hdir := by
    obtain ⟨c, hc⟩ := h hne hdir
    have hEq : sSup S = c := le_antisymm
      (sSup_le fun s hs ↦ SetLike.coe_subset_coe.mp <|
        hc.symm ▸ Set.subset_biUnion_of_mem hs)
      (SetLike.coe_subset_coe.mp <|
        hc.symm ▸ Set.iUnion₂_subset fun s hs ↦ SetLike.coe_mono (le_sSup hs))
    exact hEq ▸ hc

/-- Construct `SetLike.DirectedSupClosed` when carrier coercion commutes with arbitrary `sSup`. -/
theorem of_coe_sSup {A : Type u} {B : Type v} [SetLike A B] [LE A] [SupSet A]
    (h : ∀ (S : Set A), ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B)) :
    DirectedSupClosed A B where
  coe_sSup_of_directedOn' _ _ := h _

end DirectedSupClosed

section SupSet

variable {A B : Type*} [SetLike A B] [LE A] [SupSet A] [DirectedSupClosed A B]

/-- The carrier of a nonempty directed `sSup` in a `DirectedSupClosed` lattice is the union of the
carriers of its elements. -/
theorem coe_sSup_of_directedOn {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) :
    ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B) :=
  DirectedSupClosed.coe_sSup_of_directedOn' hSne hS

/-- An element belongs to a nonempty directed `sSup` iff it belongs to some member of the set. -/
theorem mem_sSup_of_directedOn {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S)
    {x : B} : x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s := by
  rw [← SetLike.mem_coe, coe_sSup_of_directedOn hSne hS]
  simp

/-- The carrier of a nonempty directed `iSup` in a `DirectedSupClosed` lattice is the union of the
carriers of its terms. -/
theorem coe_iSup_of_directed {ι : Sort*} [Nonempty ι] {S : ι → A}
    (hS : Directed (· ≤ ·) S) : ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B) := by
  rw [← sSup_range, coe_sSup_of_directedOn (Set.range_nonempty S) hS.directedOn_range]
  ext x
  simp

/-- An element belongs to a nonempty directed `iSup` iff it belongs to some term of the family. -/
theorem mem_iSup_of_directed {ι : Sort*} [Nonempty ι] {S : ι → A}
    (hS : Directed (· ≤ ·) S) {x : B} : x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed hS]
  simp

end SupSet

section Preorder

variable {A B : Type*} [SetLike A B] [Preorder A] [SupSet A] [DirectedSupClosed A B]

/-- The carrier of the supremum of a monotone family indexed by a nonempty directed preorder is the
union of the carriers of its terms. -/
theorem coe_iSup_of_monotone {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {S : ι → A} (hS : Monotone S) : ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B) :=
  coe_iSup_of_directed hS.directed_le

/-- An element belongs to the supremum of a monotone family indexed by a nonempty directed preorder
iff it belongs to some term of the family. -/
theorem mem_iSup_of_monotone {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    {S : ι → A} (hS : Monotone S) {x : B} : x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i :=
  mem_iSup_of_directed hS.directed_le

/-- The carrier of the supremum of an order homomorphism from a nonempty directed preorder is the
union of the carriers of its terms. -/
theorem coe_iSup_of_orderHom {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (a : ι →o A) : ((⨆ i, a i : A) : Set B) = ⋃ i, (a i : Set B) :=
  coe_iSup_of_monotone a.monotone

/-- An element belongs to the supremum of an order homomorphism from a nonempty directed preorder
iff it belongs to some term of the family. -/
theorem mem_iSup_of_orderHom {ι : Type*} [Preorder ι] [Nonempty ι] [IsDirectedOrder ι]
    (a : ι →o A) {x : B} : x ∈ ⨆ i, a i ↔ ∃ i, x ∈ a i :=
  mem_iSup_of_monotone a.monotone

/-- The carrier of the supremum of an `ℕ`-indexed monotone chain is the union of its carriers. -/
theorem coe_iSup_of_chain (a : ℕ →o A) : ((⨆ k, a k : A) : Set B) = ⋃ k, (a k : Set B) :=
  coe_iSup_of_orderHom a

/-- An element belongs to the supremum of an `ℕ`-indexed monotone chain iff it belongs to some
term of the chain. -/
theorem mem_iSup_of_chain (a : ℕ →o A) {x : B} : x ∈ ⨆ k, a k ↔ ∃ k, x ∈ a k :=
  mem_iSup_of_orderHom a

end Preorder

section CompleteLattice

variable {A B : Type*} [SetLike A B] [CompleteLattice A] [DirectedSupClosed A B]

/-- The carrier of a nonempty bounded directed `iSup` is the union of the carriers of its
selected terms. -/
theorem coe_biSup_of_directedOn {ι : Type*} {p : ι → Prop} (hp : ∃ i, p i) {S : ι → A}
    (hS : DirectedOn (Function.onFun (· ≤ ·) S) {i | p i}) :
    ((⨆ i, ⨆ (_h : p i), S i : A) : Set B) = ⋃ (i) (_ : p i), (S i : Set B) := by
  have : Nonempty {i // p i} := nonempty_subtype.mpr hp
  rw [iSup_subtype', coe_iSup_of_directed]
  · ext x
    simp
  · rw [← Function.comp_def, directed_comp]
    exact hS.directed_val

/-- An element belongs to a nonempty bounded directed `iSup` iff it belongs to some selected
term. -/
theorem mem_biSup_of_directedOn {ι : Type*} {p : ι → Prop} (hp : ∃ i, p i) {S : ι → A}
    (hS : DirectedOn (Function.onFun (· ≤ ·) S) {i | p i}) {x : B} :
    x ∈ ⨆ i, ⨆ (_h : p i), S i ↔ ∃ i, p i ∧ x ∈ S i := by
  rw [← SetLike.mem_coe, coe_biSup_of_directedOn hp hS]
  simp

/-- When `⊥` has empty carrier, the carrier of any directed `sSup` (even empty) is the union of
the carriers of its elements. -/
theorem coe_sSup_of_directedOn_of_coe_bot (hbot : ((⊥ : A) : Set B) = ∅)
    {S : Set A} (hS : DirectedOn (· ≤ ·) S) :
    ((sSup S : A) : Set B) = ⋃ s ∈ S, (s : Set B) := by
  rcases S.eq_empty_or_nonempty with rfl | hne
  · simp [hbot]
  · exact coe_sSup_of_directedOn hne hS

/-- When `⊥` has empty carrier, membership in any directed `sSup` (even empty) reduces to
membership in some element of the set. -/
theorem mem_sSup_of_directedOn_of_coe_bot (hbot : ((⊥ : A) : Set B) = ∅)
    {S : Set A} (hS : DirectedOn (· ≤ ·) S) {x : B} :
    x ∈ sSup S ↔ ∃ s ∈ S, x ∈ s := by
  rw [← SetLike.mem_coe, coe_sSup_of_directedOn_of_coe_bot hbot hS]
  simp

/-- When `⊥` has empty carrier, the carrier of any directed `iSup` (even over an empty index type)
is the union of the carriers of its terms. -/
theorem coe_iSup_of_directed_of_coe_bot (hbot : ((⊥ : A) : Set B) = ∅)
    {ι : Sort*} {S : ι → A} (hS : Directed (· ≤ ·) S) :
    ((⨆ i, S i : A) : Set B) = ⋃ i, (S i : Set B) := by
  cases isEmpty_or_nonempty ι
  · simp [hbot]
  · exact coe_iSup_of_directed hS

/-- When `⊥` has empty carrier, membership in any directed `iSup` (even over an empty index type)
reduces to membership in some term of the family. -/
theorem mem_iSup_of_directed_of_coe_bot (hbot : ((⊥ : A) : Set B) = ∅)
    {ι : Sort*} {S : ι → A} (hS : Directed (· ≤ ·) S) {x : B} :
    x ∈ ⨆ i, S i ↔ ∃ i, x ∈ S i := by
  rw [← SetLike.mem_coe, coe_iSup_of_directed_of_coe_bot hbot hS]
  simp

/-- When `⊥` has empty carrier, membership in any bounded directed `iSup` (even when `p` is
unsatisfied) reduces to membership in some selected term. -/
theorem mem_biSup_of_directedOn_of_coe_bot (hbot : ((⊥ : A) : Set B) = ∅)
    {ι : Type*} {p : ι → Prop} {S : ι → A}
    (hS : DirectedOn (Function.onFun (· ≤ ·) S) {i | p i}) {x : B} :
    x ∈ ⨆ i, ⨆ (_h : p i), S i ↔ ∃ i, p i ∧ x ∈ S i := by
  rw [iSup_subtype', mem_iSup_of_directed_of_coe_bot hbot]
  · simp
  · rw [← Function.comp_def, directed_comp]
    exact hS.directed_val

end CompleteLattice

section Forget

variable {A A' B : Type*} [SetLike A B] [SetLike A' B]

/-- Any carrier-preserving forgetful map between `DirectedSupClosed` lattices preserves nonempty
directed `sSup`. -/
theorem map_sSup_of_directedOn [LE A] [SupSet A] [DirectedSupClosed A B]
    [LE A'] [SupSet A'] [DirectedSupClosed A' B] [IsMemLE A B] [IsMemLE A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B))
    {S : Set A} (hSne : S.Nonempty) (hS : DirectedOn (· ≤ ·) S) :
    f (sSup S) = sSup (f '' S) := by
  have hS' : DirectedOn (· ≤ ·) (f '' S) := by
    rintro _ ⟨a, ha, rfl⟩ _ ⟨b, hb, rfl⟩
    obtain ⟨c, hc, hac, hbc⟩ := hS a ha b hb
    refine ⟨f c, ⟨c, hc, rfl⟩, ?_, ?_⟩
    · change f a ≤ f c
      rw [← SetLike.coe_subset_coe, hf, hf, SetLike.coe_subset_coe]
      exact hac
    · change f b ≤ f c
      rw [← SetLike.coe_subset_coe, hf, hf, SetLike.coe_subset_coe]
      exact hbc
  apply SetLike.coe_injective
  rw [hf, coe_sSup_of_directedOn hSne hS, coe_sSup_of_directedOn (hSne.image f) hS']
  ext x
  simp [hf]

/-- Any carrier-preserving forgetful map between `DirectedSupClosed` lattices preserves nonempty
directed `iSup`. -/
theorem map_iSup_of_directed [LE A] [SupSet A] [DirectedSupClosed A B]
    [LE A'] [SupSet A'] [DirectedSupClosed A' B] [IsMemLE A B] [IsMemLE A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B))
    {ι : Sort*} [Nonempty ι] {S : ι → A} (hS : Directed (· ≤ ·) S) :
    f (⨆ i, S i) = ⨆ i, f (S i) := by
  have hS' : Directed (· ≤ ·) fun i ↦ f (S i) := fun i j ↦ by
    obtain ⟨k, hik, hjk⟩ := hS i j
    refine ⟨k, ?_, ?_⟩
    · change f (S i) ≤ f (S k)
      rw [← SetLike.coe_subset_coe, hf, hf, SetLike.coe_subset_coe]
      exact hik
    · change f (S j) ≤ f (S k)
      rw [← SetLike.coe_subset_coe, hf, hf, SetLike.coe_subset_coe]
      exact hjk
  apply SetLike.coe_injective
  rw [hf, coe_iSup_of_directed hS, coe_iSup_of_directed (S := fun i ↦ f (S i)) hS']
  simp [hf]

/-- Any carrier-preserving forgetful map sending `⊥` to `⊥` between `DirectedSupClosed` complete
lattices preserves all directed `iSup` (even over an empty index type). -/
theorem map_iSup_of_directed_of_map_bot [CompleteLattice A] [DirectedSupClosed A B]
    [CompleteLattice A'] [DirectedSupClosed A' B] [IsMemLE A B] [IsMemLE A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B)) (hbot : f ⊥ = ⊥)
    {ι : Sort*} {S : ι → A} (hS : Directed (· ≤ ·) S) :
    f (⨆ i, S i) = ⨆ i, f (S i) := by
  cases isEmpty_or_nonempty ι
  · simp [hbot]
  · exact map_iSup_of_directed f hf hS

end Forget

end SetLike
