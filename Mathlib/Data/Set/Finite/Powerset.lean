/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Kyle Miller
-/
module

public import Mathlib.Data.Finset.Powerset

import Mathlib.Data.Set.Finite.Basic

/-!
# Finiteness of the powerset of a finite set

## Implementation notes

Each result in this file should come in three forms: a `Fintype` instance, a `Finite` instance
and a `Set.Finite` constructor.

## Tags

finite sets
-/

public section

assert_not_exists IsOrderedRing MonoidWithZero

universe u v w x

variable {α : Type u} {s : Set α}

namespace Set

/-! ### Constructors for `Set.Finite`

Every constructor here should have a corresponding `Fintype` instance in the `Fintype` module.

The implementation of these constructors ideally should be no more than `Set.toFinite`,
after possibly setting up some `Fintype` and classical `Decidable` instances.
-/

section SetFiniteConstructors

/-- There are finitely many subsets of a given finite set -/
theorem Finite.finite_subsets {α : Type u} {a : Set α} (h : a.Finite) : { b | b ⊆ a }.Finite := by
  refine ((Finset.powerset h.toFinset).map Finset.coeEmb.toEmbedding).finite_toSet.subset
    fun s hs => ?_
  simp only [Finset.coe_map, Set.mem_image, Finset.mem_coe, Finset.mem_powerset, Finset.coeEmb]
  exact ⟨(h.subset hs).toFinset, by simp [show s ⊆ a from hs], by simp⟩

protected theorem Finite.powerset (h : s.Finite) : (𝒫 s).Finite :=
  h.finite_subsets

end SetFiniteConstructors

protected theorem Infinite.powerset (h : s.Infinite) : (𝒫 s).Infinite :=
  infinite_coe_iff.1 <| (Equiv.infinite_iff <| Equiv.Set.powerset s).2 h.to_subtype.set

@[simp]
theorem finite_powerset_iff : (𝒫 s).Finite ↔ s.Finite :=
  ⟨fun h => by by_contra!; simp_all [Infinite.powerset], Finite.powerset⟩

@[simp]
theorem infinite_powerset_iff : (𝒫 s).Infinite ↔ s.Infinite := by
  simp [← not_finite, finite_powerset_iff]

end Set
