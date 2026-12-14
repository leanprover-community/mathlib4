/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import Mathlib.Order.CompleteLattice.DirectedSupClosed.Finset
public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.GaloisConnection.Defs

import Mathlib.Order.GaloisConnection.Basic

/-!
# Birkhoff–Frink Algebraic Closure Systems for `SetLike.DirectedSupClosed`

This module establishes the Birkhoff–Frink characterization of algebraic closure systems for any
`SetLike` complete lattice equipped with a `GaloisInsertion` `l ⊣ SetLike.coe` (such as `closure`,
`span`, `adjoin`, `lieSpan`, `affineSpan`, or `hull`):

1. `SetLike.DirectedSupClosed A B` holds **if and only if** the closure operator `l` is finitary:
   `x ∈ l s → ∃ t : Finset B, (t : Set B) ⊆ s ∧ x ∈ l t`.
2. Whenever `SetLike.DirectedSupClosed A B` holds, every finitely generated subobject `l t`
   (`t : Finset B`) is a compact element (`IsCompactElement (l t)`), `A` is compactly generated
   (`IsCompactlyGenerated A`), and an element `a : A` is compact if and only if it is finitely
   generated (`∃ t : Finset B, l t = a`).

This unifies and replaces duplicated `IsCompactlyGenerated` and `fg_iff_compact` proofs across
`Submodule`, `IntermediateField`, `LieSubmodule`, and immediately supplies `IsCompactlyGenerated`
and finite-generation compactness characterizations for all other algebraic subobject lattices.

## Main results

* `SetLike.isCompactElement_singleton`: `l {x}` is compact for every `x : B`.
* `SetLike.isCompactElement_finset` and `SetLike.isCompactElement_finite`: `l s` is compact for
  every finite `s`.
* `SetLike.isCompactlyGenerated_of_galoisInsertion`: `A` is compactly generated.
* `SetLike.isCompactElement_iff_exists_finset` and `SetLike.isCompactElement_iff_exists_finite`:
  compact elements are precisely finitely generated elements.
* `SetLike.mem_closure_iff_exists_finset` and `SetLike.mem_closure_iff_exists_finite`:
  finitarity of the closure operator `l`.
* `SetLike.directedSupClosed_iff_finitary_closure`: Birkhoff–Frink equivalence between directed
  union closure (`DirectedSupClosed`) and finitarity of `l`.

## Tags

SetLike, directed supremum, compactly generated, algebraic lattice, Birkhoff-Frink
-/

@[expose] public section

namespace SetLike

section GaloisConnection

variable {A B : Type*} [SetLike A B] [CompleteLattice A] [DirectedSupClosed A B]
variable {l : Set B → A}

/-- In a `DirectedSupClosed` lattice with a closure Galois connection `l ⊣ SetLike.coe`, the
closure of a singleton is a compact element. -/
theorem isCompactElement_singleton (gc : GaloisConnection l (SetLike.coe : A → Set B)) (x : B) :
    IsCompactElement (l {x}) := by
  rw [isCompactElement_iff_le_of_directed_sSup_le]
  intro S hSne hS hle
  have hx : x ∈ sSup S := by
    have := gc.le_iff_le.mp hle
    exact this (Set.mem_singleton x)
  obtain ⟨a, haS, hxa⟩ := (mem_sSup_of_directedOn hSne hS).mp hx
  exact ⟨a, haS, gc.le_iff_le.mpr (Set.singleton_subset_iff.mpr hxa)⟩

/-- In a `DirectedSupClosed` lattice with a closure Galois connection `l ⊣ SetLike.coe`, the
closure of any `Finset` is a compact element. -/
theorem isCompactElement_finset (gc : GaloisConnection l (SetLike.coe : A → Set B))
    (s : Finset B) : IsCompactElement (l s) := by
  have hEq : l (s : Set B) = s.sup fun x ↦ l {x} := by
    rw [Finset.sup_eq_iSup, ← gc.l_iSup₂]
    congr 1
    ext x
    simp
  rw [hEq]
  exact isCompactElement_finsetSup s fun x _ ↦ isCompactElement_singleton gc x

/-- In a `DirectedSupClosed` lattice with a closure Galois connection `l ⊣ SetLike.coe`, the
closure of any finite set is a compact element. -/
theorem isCompactElement_finite (gc : GaloisConnection l (SetLike.coe : A → Set B))
    {s : Set B} (hs : s.Finite) : IsCompactElement (l s) :=
  hs.coe_toFinset ▸ isCompactElement_finset gc hs.toFinset

end GaloisConnection

section GaloisInsertion

variable {A B : Type*} [SetLike A B] [CompleteLattice A]
variable {l : Set B → A}

private theorem eq_sSup_image_singleton (gi : GaloisInsertion l (SetLike.coe : A → Set B))
    (a : A) : a = sSup ((fun x ↦ l {x}) '' (a : Set B)) := by
  rw [sSup_image, ← gi.gc.l_iSup₂]
  have hU : (⨆ x ∈ (a : Set B), ({x} : Set B)) = (a : Set B) := by
    ext x
    simp
  rw [hU, gi.l_u_eq]

/-- **Birkhoff–Frink theorem**: any `DirectedSupClosed` lattice admitting a `GaloisInsertion`
`l ⊣ SetLike.coe` is compactly generated (`IsCompactlyGenerated`). -/
theorem isCompactlyGenerated_of_galoisInsertion [DirectedSupClosed A B]
    (gi : GaloisInsertion l (SetLike.coe : A → Set B)) : IsCompactlyGenerated A where
  exists_isLUB a := by
    refine ⟨(fun x ↦ l {x}) '' (a : Set B), ?_, ?_⟩
    · rintro _ ⟨x, _, rfl⟩
      exact isCompactElement_singleton gi.gc x
    · rw [isLUB_iff_sSup_eq]
      exact (eq_sSup_image_singleton gi a).symm

/-- In a `DirectedSupClosed` algebraic closure system, an element is compact if and only if it is
the closure of a `Finset`. -/
theorem isCompactElement_iff_exists_finset [DirectedSupClosed A B]
    (gi : GaloisInsertion l (SetLike.coe : A → Set B)) {a : A} :
    IsCompactElement a ↔ ∃ s : Finset B, l s = a := by
  constructor
  · intro ha
    rw [isCompactElement_iff_exists_le_sSup_of_le_sSup] at ha
    obtain ⟨u, huSub, hle⟩ := ha ((fun x ↦ l {x}) '' (a : Set B))
      (le_of_eq (eq_sSup_image_singleton gi a))
    classical
    obtain ⟨t, htSub, rfl⟩ := Finset.subset_set_image_iff.mp huSub
    refine ⟨t, le_antisymm ?_ ?_⟩
    · exact gi.gc.le_iff_le.mpr htSub
    · refine hle.trans ?_
      rw [Finset.sup_image, Finset.sup_eq_iSup]
      exact iSup₂_le fun x hx ↦ gi.gc.monotone_l (Set.singleton_subset_iff.mpr hx)
  · rintro ⟨s, rfl⟩
    exact isCompactElement_finset gi.gc s

/-- In a `DirectedSupClosed` algebraic closure system, an element is compact if and only if it is
the closure of a finite set. -/
theorem isCompactElement_iff_exists_finite [DirectedSupClosed A B]
    (gi : GaloisInsertion l (SetLike.coe : A → Set B)) {a : A} :
    IsCompactElement a ↔ ∃ s : Set B, s.Finite ∧ l s = a := by
  rw [isCompactElement_iff_exists_finset gi]
  exact ⟨fun ⟨t, ht⟩ ↦ ⟨t, t.finite_toSet, ht⟩,
    fun ⟨s, hs, hEq⟩ ↦ ⟨hs.toFinset, by simpa [hs.coe_toFinset] using hEq⟩⟩

/-- In a `DirectedSupClosed` algebraic closure system, the closure operator `l` is finitary: an
element belongs to `l s` iff it belongs to `l t` for some `Finset` `t ⊆ s`. -/
theorem mem_closure_iff_exists_finset [DirectedSupClosed A B]
    (gi : GaloisInsertion l (SetLike.coe : A → Set B)) {s : Set B} {x : B} :
    x ∈ l s ↔ ∃ t : Finset B, (t : Set B) ⊆ s ∧ x ∈ l t := by
  constructor
  · intro hx
    have hEq : l s = ⨆ y ∈ s, l {y} := by
      rw [← gi.gc.l_iSup₂]
      congr 1
      ext y
      simp
    have hEq' : l s = ⨆ y : s, l {y.val} := by
      rw [hEq, iSup_subtype']
    rw [hEq', mem_iSup_iff_exists_finset] at hx
    obtain ⟨u, hu⟩ := hx
    refine ⟨u.map (Function.Embedding.subtype (· ∈ s)), by simp, ?_⟩
    have hle : (⨆ y ∈ u, l ({y.val} : Set B)) ≤
        l ((u.map (Function.Embedding.subtype (· ∈ s)) : Finset B) : Set B) := by
      refine iSup₂_le fun y hy ↦ gi.gc.monotone_l ?_
      intro z hz
      simp only [Set.mem_singleton_iff] at hz
      subst hz
      simp [hy]
    exact gi.gc.monotone_u hle hu
  · rintro ⟨t, ht, hx⟩
    exact gi.gc.monotone_u (gi.gc.monotone_l ht) hx

/-- Finite-set form of `SetLike.mem_closure_iff_exists_finset`. -/
theorem mem_closure_iff_exists_finite [DirectedSupClosed A B]
    (gi : GaloisInsertion l (SetLike.coe : A → Set B)) {s : Set B} {x : B} :
    x ∈ l s ↔ ∃ t : Set B, t.Finite ∧ t ⊆ s ∧ x ∈ l t := by
  rw [mem_closure_iff_exists_finset gi]
  exact ⟨fun ⟨t, hts, hx⟩ ↦ ⟨t, t.finite_toSet, hts, hx⟩,
    fun ⟨t, ht, hts, hx⟩ ↦ ⟨ht.toFinset, by simpa [ht.coe_toFinset] using hts,
      by simpa [ht.coe_toFinset] using hx⟩⟩

/-- **Birkhoff–Frink characterization**: a `SetLike` complete lattice with a `GaloisInsertion`
`l ⊣ SetLike.coe` is `DirectedSupClosed` if and only if its closure operator `l` is finitary. -/
theorem directedSupClosed_iff_finitary_closure
    (gi : GaloisInsertion l (SetLike.coe : A → Set B)) :
    DirectedSupClosed A B ↔
      ∀ (s : Set B) (x : B), x ∈ l s → ∃ t : Finset B, (t : Set B) ⊆ s ∧ x ∈ l t := by
  constructor
  · intro _ s x hx
    exact (mem_closure_iff_exists_finset gi).mp hx
  · intro hfin
    refine DirectedSupClosed.of_mem_sSup fun {S} hSne hS {x} ↦ ?_
    constructor
    · intro hx
      have hsSup : sSup S = l (⋃ a ∈ S, (a : Set B)) := by
        simp_rw [← Set.iSup_eq_iUnion, gi.gc.l_iSup₂, gi.l_u_eq, sSup_eq_iSup]
      rw [hsSup] at hx
      obtain ⟨t, htSub, hxt⟩ := hfin _ x hx
      have hExists : ∀ u : Finset B, (u : Set B) ⊆ ⋃ a ∈ S, (a : Set B) →
          ∃ a ∈ S, (u : Set B) ⊆ (a : Set B) := by
        classical
        intro u
        induction u using Finset.induction_on with
        | empty =>
          intro _
          obtain ⟨a, ha⟩ := hSne
          exact ⟨a, ha, by simp⟩
        | @insert y u _ ih =>
          intro huSub
          have hy : y ∈ ⋃ a ∈ S, (a : Set B) := huSub (by simp)
          simp only [Set.mem_iUnion, SetLike.mem_coe, exists_prop] at hy
          obtain ⟨a₁, ha₁S, hya₁⟩ := hy
          obtain ⟨a₂, ha₂S, hu₂⟩ := ih (Set.Subset.trans (by simp) huSub)
          obtain ⟨a, haS, ha₁, ha₂⟩ := hS a₁ ha₁S a₂ ha₂S
          refine ⟨a, haS, ?_⟩
          intro z hz
          simp only [Finset.coe_insert, Set.mem_insert_iff] at hz
          rcases hz with rfl | hzu
          · exact gi.gc.monotone_u ha₁ hya₁
          · exact gi.gc.monotone_u ha₂ (hu₂ hzu)
      obtain ⟨a, haS, hta⟩ := hExists t htSub
      refine ⟨a, haS, ?_⟩
      have hle : l t ≤ a := gi.gc.le_iff_le.mpr hta
      exact gi.gc.monotone_u hle hxt
    · rintro ⟨a, haS, hxa⟩
      exact gi.gc.monotone_u (le_sSup haS) hxa

end GaloisInsertion

end SetLike
