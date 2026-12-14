/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import Mathlib.Order.CompleteLattice.DirectedSupClosed
public import Mathlib.Data.Finset.Lattice.Fold

import Mathlib.Order.CompleteLattice.Finset

/-!
# Finite Subfamily Suprema for `SetLike.DirectedSupClosed`

This module provides finite-subfamily supremum characterizations for `SetLike.DirectedSupClosed`
complete lattices, separated from `DirectedSupClosed` so that low-level modules without `Finset`
imports remain unaffected.

## Main results

* `SetLike.coe_iSup_eq_iUnion_finset_coe_biSup`: the carrier of an arbitrary `iSup` is the union of
  the carriers of all finite sub-suprema.
* `SetLike.mem_iSup_iff_exists_finset`: an element belongs to an arbitrary `iSup` iff it belongs to
  the supremum over some `Finset` of indices.
* `SetLike.coe_sSup_eq_iUnion_finset_coe_biSup` and `SetLike.mem_sSup_iff_exists_finset`:
  corresponding finite-subset characterizations for `sSup`.
* `SetLike.mem_sSup_iff_exists_finset_sup`: `Finset.sup` form of `mem_sSup_iff_exists_finset`.

## Tags

SetLike, directed supremum, finset, complete lattice
-/

@[expose] public section

namespace SetLike

variable {A B : Type*} [SetLike A B] [CompleteLattice A] [DirectedSupClosed A B]

/-- The carrier of an arbitrary `iSup` is the directed union of the carriers of all finite
sub-suprema. -/
theorem coe_iSup_eq_iUnion_finset_coe_biSup {ι : Type*} (S : ι → A) :
    ((⨆ i, S i : A) : Set B) = ⋃ s : Finset ι, ((⨆ i ∈ s, S i : A) : Set B) := by
  rw [iSup_eq_iSup_finset, coe_iSup_of_directed <| Monotone.directed_le fun _ _ ↦ biSup_mono]

/-- An element belongs to an arbitrary `iSup` iff it belongs to the supremum over some `Finset` of
indices. -/
theorem mem_iSup_iff_exists_finset {ι : Type*} (S : ι → A) {x : B} :
    x ∈ ⨆ i, S i ↔ ∃ s : Finset ι, x ∈ ⨆ i ∈ s, S i := by
  rw [← SetLike.mem_coe, coe_iSup_eq_iUnion_finset_coe_biSup]
  simp

/-- The carrier of an arbitrary `sSup` is the union of the carriers of suprema of finite
subsets. -/
theorem coe_sSup_eq_iUnion_finset_coe_biSup (S : Set A) :
    ((sSup S : A) : Set B) =
      ⋃ (s : Finset A) (_ : (s : Set A) ⊆ S), ((⨆ a ∈ s, a : A) : Set B) := by
  have : Nonempty {s : Finset A // (s : Set A) ⊆ S} := ⟨⟨∅, by simp⟩⟩
  have hEq : sSup S = ⨆ s : {s : Finset A // (s : Set A) ⊆ S}, ⨆ a ∈ s.val, a := by
    apply le_antisymm
    · refine sSup_le fun a ha ↦ le_iSup_of_le ⟨{a}, by simpa using ha⟩ ?_
      exact le_iSup₂ (f := fun (b : A) (_ : b ∈ ({a} : Finset A)) ↦ b) a
        (Finset.mem_singleton_self a)
    · exact iSup_le fun s ↦ iSup₂_le fun a ha ↦ le_sSup (s.property ha)
  have hDir : Directed (· ≤ ·) fun s : {s : Finset A // (s : Set A) ⊆ S} ↦ ⨆ a ∈ s.val, a := by
    classical
    intro s t
    refine ⟨⟨s.val ∪ t.val, by simp [Set.union_subset, s.property, t.property]⟩, ?_, ?_⟩
    · exact biSup_mono fun a ha ↦ Finset.mem_union_left t.val ha
    · exact biSup_mono fun a ha ↦ Finset.mem_union_right s.val ha
  rw [hEq, coe_iSup_of_directed hDir]
  ext x
  simp

/-- An element belongs to an arbitrary `sSup` iff it belongs to the supremum of some finite
subset. -/
theorem mem_sSup_iff_exists_finset (S : Set A) {x : B} :
    x ∈ sSup S ↔ ∃ s : Finset A, (s : Set A) ⊆ S ∧ x ∈ ⨆ a ∈ s, a := by
  rw [← SetLike.mem_coe, coe_sSup_eq_iUnion_finset_coe_biSup]
  simp

/-- An element belongs to an arbitrary `sSup` iff it belongs to `s.sup id` for some finite
subset `s ⊆ S`. -/
theorem mem_sSup_iff_exists_finset_sup (S : Set A) {x : B} :
    x ∈ sSup S ↔ ∃ s : Finset A, (s : Set A) ⊆ S ∧ x ∈ s.sup id := by
  simp_rw [Finset.sup_eq_iSup, id_eq]
  exact mem_sSup_iff_exists_finset S

end SetLike
