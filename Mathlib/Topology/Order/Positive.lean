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

namespace Positive

instance instTopologicalSpace : TopologicalSpace (Positive M) := .induced val ‹_›

@[fun_prop]
lemma isInducing_val : IsInducing (val : Positive M → M) := ⟨rfl⟩

@[fun_prop]
lemma isEmbedding_val : IsEmbedding (val : Positive M → M) := ⟨isInducing_val, val_injective⟩

@[fun_prop]
lemma continuous_val : Continuous (val : Positive M → M) := isInducing_val.continuous

end Positive

@[fun_prop]
lemma Continuous.positiveMk {X : Type*} [TopologicalSpace X] {f : X → M} (hf : Continuous f)
    (hf₀ : ∀ x, 0 < f x) : Continuous fun x ↦ (⟨f x, hf₀ x⟩ : Positive M) :=
  Positive.isInducing_val.continuous_iff.mpr hf

lemma IsOpenMap.positiveMk {X : Type*} [TopologicalSpace X] {f : X → M} (hf : IsOpenMap f)
    (hf₀ : ∀ x, 0 < f x) : IsOpenMap fun x ↦ (⟨f x, hf₀ x⟩ : Positive M) := fun u hu ↦ by
  convert (hf u hu).preimage Positive.continuous_val
  exact Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_right' Positive.ext_iff

lemma IsClosedMap.positiveMk {X : Type*} [TopologicalSpace X] {f : X → M} (hf : IsClosedMap f)
    (hf₀ : ∀ x, 0 < f x) : IsClosedMap fun x ↦ (⟨f x, hf₀ x⟩ : Positive M) := fun u hu ↦ by
  convert (hf u hu).preimage Positive.continuous_val
  exact Set.ext fun _ ↦ exists_congr fun _ ↦ and_congr_right' Positive.ext_iff
