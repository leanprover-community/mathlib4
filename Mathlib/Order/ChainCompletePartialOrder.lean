/-
Copyright (c) 2025 Finn Mortimore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Finn Mortimore
-/
module

public import Mathlib.Order.OmegaCompletePartialOrder

/-!
# Chain complete partial orders

This file defines chain complete partial orders, which are partial orders where every nonempty chain
has a supremum.
These are stronger than `OmegaCompletePartialOrder`s which require only some chains to have a
supremum, but weaker than `CompletePartialOrder`s which require every directed set to have a
supremum.

## Main definitions

* `ChainCompletePartialOrder`: A partial order such that every nonempty chain has a supremum
-/

public section

variable {α : Type*}

variable (α) in
/-- The type of nonempty chains of an order -/
@[ext]
structure NonemptyChain [LE α] where
  /-- The underlying set of a nonempty chain -/
  carrier : Set α
  nonempty' : carrier.Nonempty
  isLEChain' : IsLEChain carrier

@[deprecated (since := "2026-12-24")] alias NonemptyChain.Nonempty' := NonemptyChain.nonempty'
@[deprecated (since := "2026-12-24")] alias NonemptyChain.isChain' := NonemptyChain.isLEChain'

instance [LE α] : SetLike (NonemptyChain α) α where
  coe := NonemptyChain.carrier
  coe_injective _ _ := NonemptyChain.ext

instance [LE α] : PartialOrder (NonemptyChain α) := .ofSetLike (NonemptyChain α)

protected theorem NonemptyChain.nonempty [LE α] (c : NonemptyChain α) : (c : Set α).Nonempty :=
  c.nonempty'

protected theorem NonemptyChain.isLEChain [LE α] (c : NonemptyChain α) : IsLEChain (c : Set α) :=
  c.isLEChain'

variable (α) in
/-- A chain complete partial order (CCPO) is a partial order such that every
nonempty chain has a supremum (which we call `cSup`) -/
class ChainCompletePartialOrder extends PartialOrder α where
  /-- The supremum of a nonempty chain -/
  cSup : NonemptyChain α → α
  /-- `cSup` is an upper bound of the nonempty chain -/
  le_cSup (c : NonemptyChain α) (x : α) : x ∈ c.carrier → x ≤ cSup c
  /-- `cSup` is a lower bound of the set of upper bounds of the nonempty chain -/
  cSup_le (c : NonemptyChain α) (x : α) : (∀ y ∈ c.carrier, y ≤ x) → cSup c ≤ x

open ChainCompletePartialOrder

theorem IsLUB.cSup [ChainCompletePartialOrder α] (c : NonemptyChain α) : IsLUB c (cSup c) :=
  ⟨(le_cSup _ · ·), (cSup_le _ · ·)⟩

instance [ChainCompletePartialOrder α] : OmegaCompletePartialOrder α where
  ωSup c := cSup (.mk (Set.range c) (Set.range_nonempty c) c.isLEChain_range)
  le_ωSup _ i := le_cSup _ _ (Set.mem_range_self i)
  ωSup_le _ _ hx := cSup_le _ _ (fun _ ⟨i, hi⟩ ↦ hi ▸ hx i)
