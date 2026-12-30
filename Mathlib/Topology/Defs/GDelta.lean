/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Yury Kudryashov
-/
module

public import Mathlib.Data.Set.Countable
public import Mathlib.Topology.Defs.Basic

/-!
# `Gδ` sets and `Gδ` spaces

In this file we define `Gδ` sets and spaces where all closed sets are `Gδ`.

## Main definitions

* `IsGδ`: a set `s` is a `Gδ` set if it can be represented as an intersection
  of countably many open sets;
* `GDeltaSpace`: a typeclass saying that all closed sets in a topological space are `Gδ` sets.

See `Mathlib/Topology/GDelta/Basic.lean` for basic properties of `Gδ` sets.

## Tags

Gδ set, Gδ space
-/

@[expose] public section

open Set

variable {X : Type*} [TopologicalSpace X]

/-- A Gδ set is a countable intersection of open sets. -/
@[wikidata Q127244]
def IsGδ (s : Set X) : Prop :=
  ∃ T : Set (Set X), (∀ t ∈ T, IsOpen t) ∧ T.Countable ∧ s = ⋂₀ T

/-- A topological space is called a _Gδ space_ if all closed sets are Gδ sets.

Equivalently, every open set is a countable union of closed sets,
see `IsOpen.exists_iUnion_isClosed`.

A normal Gδ space is called a _perfectly normal space_, see `PerfectlyNormalSpace`.

Some authors (e.g., Engelking) call these spaces _perfect spaces_.
In Mathlib, `PerfectSpace` means a space with no isolated points
(i.e., `Set.univ` is a perfect set), which is an unrelated notion. -/
@[pibase topology P000132]
class GDeltaSpace (X : Type*) [TopologicalSpace X] : Prop where
  /-- In a Gδ space, all closed sets are Gδ sets. -/
  closed_gdelta : ∀ ⦃s : Set X⦄, IsClosed s → IsGδ s

/-- In a Gδ space, all closed sets are Gδ sets. -/
theorem IsClosed.isGδ [GDeltaSpace X] {s : Set X} (hs : IsClosed s) : IsGδ s :=
  GDeltaSpace.closed_gdelta hs
