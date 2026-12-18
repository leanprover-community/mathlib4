/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Positive.Basic
public import Mathlib.Topology.Constructions

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Topology on the positive elements of an ordered type
-/

@[expose] public section

open Topology

variable {M : Type*} [Zero M] [LT M] [TopologicalSpace M]

namespace Pos

instance instTopologicalSpace : TopologicalSpace (Pos M) := .induced val ‹_›

@[fun_prop]
lemma isInducing_val : IsInducing (val : Pos M → M) := ⟨rfl⟩

@[fun_prop]
lemma isEmbedding_val : IsEmbedding (val : Pos M → M) := ⟨isInducing_val, val_injective⟩

@[fun_prop]
lemma continuous_val : Continuous (val : Pos M → M) := isInducing_val.continuous

end Pos

@[fun_prop]
lemma Continuous.posMk {X : Type*} [TopologicalSpace X] {f : X → M} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) : Continuous fun x ↦ (⟨f x, hf₀ x⟩ : Pos M) :=
  Pos.isInducing_val.continuous_iff.mpr hf

lemma IsOpenMap.posMk {X : Type*} [TopologicalSpace X] {f : X → M} (hf : IsOpenMap f)
    (hf₀ : ∀ x, 0 < f x) : IsOpenMap fun x ↦ (⟨f x, hf₀ x⟩ : Pos M) := fun u hu ↦ by
  convert (hf u hu).preimage Pos.continuous_val
  exact Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_right' Pos.ext_iff

lemma IsClosedMap.posMk {X : Type*} [TopologicalSpace X] {f : X → M} (hf : IsClosedMap f)
    (hf₀ : ∀ x, 0 < f x) : IsClosedMap fun x ↦ (⟨f x, hf₀ x⟩ : Pos M) := fun u hu ↦ by
  convert (hf u hu).preimage Pos.continuous_val
  exact Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_right' Pos.ext_iff
