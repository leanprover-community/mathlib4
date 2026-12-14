/-
Copyright (c) 2026 Jordan D. Endres. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jordan D. Endres
-/
module

public import Mathlib.Order.CompleteLattice.DirectedSupClosed
public import Mathlib.Order.ScottContinuity

import Mathlib.Data.Set.Lattice.Image
import Mathlib.Order.CompleteLattice.Basic

/-!
# Equivalence Between `SetLike.DirectedSupClosed` and Scott Continuity

This module connects the `Prop`-valued mixin `SetLike.DirectedSupClosed` to Mathlib's
`UpperScottContinuous` API (`Mathlib.Order.ScottContinuity`).

## Main results

* `SetLike.directedSupClosed_iff_upperScottContinuous`: for a `SetLike` complete semilattice with
  concrete inclusion order, `SetLike.DirectedSupClosed A B` holds if and only if the carrier
  coercion `(SetLike.coe : A → Set B)` is `UpperScottContinuous`.
* `SetLike.upperScottContinuous_coe`: `@[fun_prop]` lemma stating that `SetLike.coe` is
  `UpperScottContinuous` whenever `[SetLike.DirectedSupClosed A B]` holds.
* `SetLike.upperScottContinuous_of_coe_eq`: every carrier-preserving map between `DirectedSupClosed`
  lattices is `UpperScottContinuous`.

## Tags

SetLike, directed supremum, Scott continuity
-/

@[expose] public section

namespace SetLike

variable {A B : Type*} [SetLike A B] [CompleteSemilatticeSup A]

/-- A `SetLike` complete semilattice is `DirectedSupClosed` if and only if its carrier coercion
`(· : A → Set B)` is `UpperScottContinuous`. -/
theorem directedSupClosed_iff_upperScottContinuous :
    DirectedSupClosed A B ↔ UpperScottContinuous (SetLike.coe : A → Set B) := by
  constructor
  · intro h d hdne hdir a ha
    rw [isLUB_iff_sSup_eq] at ha
    rw [← ha, isLUB_iff_sSup_eq, coe_sSup_of_directedOn hdne hdir, Set.sSup_eq_sUnion,
      Set.sUnion_image]
  · intro h
    refine ⟨fun {S} hne hdir ↦ ?_⟩
    have hLUB := h hne hdir (isLUB_sSup S)
    rw [isLUB_iff_sSup_eq, Set.sSup_eq_sUnion, Set.sUnion_image] at hLUB
    exact hLUB.symm

/-- The carrier coercion of a `DirectedSupClosed` lattice is `UpperScottContinuous`. -/
@[fun_prop]
theorem upperScottContinuous_coe [DirectedSupClosed A B] :
    UpperScottContinuous (SetLike.coe : A → Set B) :=
  directedSupClosed_iff_upperScottContinuous.mp inferInstance

/-- Any carrier-preserving forgetful map between `DirectedSupClosed` complete semilattices is
`UpperScottContinuous`. -/
theorem upperScottContinuous_of_coe_eq {A' : Type*} [SetLike A' B] [CompleteSemilatticeSup A']
    [IsMemLE A B] [IsMemLE A' B] [DirectedSupClosed A B] [DirectedSupClosed A' B]
    (f : A → A') (hf : ∀ a, (f a : Set B) = (a : Set B)) :
    UpperScottContinuous f := by
  intro d hdne hdir a ha
  rw [isLUB_iff_sSup_eq] at ha ⊢
  rw [← ha]
  exact (map_sSup_of_directedOn f hf hdne hdir).symm

end SetLike
