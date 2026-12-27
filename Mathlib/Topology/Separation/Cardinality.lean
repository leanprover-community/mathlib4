/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.SetTheory.Cardinal.Continuum
public import Mathlib.Topology.Separation.Basic

/-!
# Cardinality of T₀ spaces

In this file we prove that a T₀ space with a basis of cardinality `κ` has cardinality at most
`2 ^ κ`. In particular, a second countable T₀ space has cardinality at most continuum.
-/

public section

open Cardinal TopologicalSpace

variable {X : Type*} [TopologicalSpace X] [T0Space X]

/-- A T₀ space with a basis of cardinality `κ` has cardinality at most `2 ^ κ`: a point is
determined by the basic open sets containing it. -/
lemma TopologicalSpace.IsTopologicalBasis.mk_le_two_pow_mk {B : Set (Set X)}
    (hB : IsTopologicalBasis B) : #X ≤ 2 ^ #B := by
  have hinj : Function.Injective fun x : X ↦ {s : B | x ∈ s.val} := fun x y hxy ↦
    hB.eq_iff.2 fun s hs ↦ Set.ext_iff.1 hxy ⟨s, hs⟩
  simpa using mk_le_of_injective hinj

variable (X) in
/-- A second countable T₀ space has cardinality at most continuum. -/
lemma TopologicalSpace.mk_le_continuum [SecondCountableTopology X] : #X ≤ 𝔠 := by
  grw [(isBasis_countableBasis X).mk_le_two_pow_mk, ← two_power_aleph0]
  exact power_le_power_left two_ne_zero (countable_countableBasis X).le_aleph0
