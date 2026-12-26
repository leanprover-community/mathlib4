/-
Copyright (c) 2026 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim
-/
module

public import Mathlib.Order.CompleteBooleanAlgebra
public import Mathlib.Order.DeMorgan.Heyting

/-!
# Complete De Morgan algebras

This file defines complete De Morgan algebras.

## Typeclasses

* `CompleteDeMorganAlgebra`: Complete De Morgan algebra: A De Morgan algebra whose `⊓`
  and `⊔` distribute over `⨆` and `⨅` respectively.
-/

@[expose] public section

universe u v w

variable {α : Type u} {β : Type v} {ι : Sort w}

/--
A complete De Morgan algebra is a De Morgan algebra that is also a complete distributive lattice.
-/
class CompleteDeMorganAlgebra (α) extends CompleteDistribLattice α, DeMorganAlgebra α

-- See note [lower instance priority]
instance (priority := 100) CompleteDeMorganAlgebra.toDeMorganBiheytingAlgebra
    [CompleteDeMorganAlgebra α] : DeMorganBiheytingAlgebra α where
  __ := CompleteDistribLattice.toBiheytingAlgebra
  __ := CompleteDeMorganAlgebra.toDeMorganAlgebra

instance Prod.instCompleteDeMorganAlgebra [CompleteDeMorganAlgebra α] [CompleteDeMorganAlgebra β] :
    CompleteDeMorganAlgebra (α × β) where
  __ := instCompleteDistribLattice
  __ := instDeMorganAlgebra

instance Pi.instCompleteDeMorganAlgebra {ι : Type*} {π : ι → Type*}
    [∀ i, CompleteDeMorganAlgebra (π i)] : CompleteDeMorganAlgebra (∀ i, π i) where
  __ := instCompleteDistribLattice
  __ := instDeMorganAlgebra

instance OrderDual.instCompleteDeMorganAlgebra [CompleteDeMorganAlgebra α] :
    CompleteDeMorganAlgebra αᵒᵈ where
  __ := instCompleteDistribLattice
  __ := instDeMorganAlgebra

section CompleteDeMorganAlgebra

variable [CompleteDeMorganAlgebra α] {s : Set α} {f : ι → α}

theorem dmnot_iInf : ∼(iInf f) = ⨆ i, ∼(f i) :=
  le_antisymm
    (dmnot_le_of_dmnot_le <| le_iInf fun i => dmnot_le_of_dmnot_le <|
      le_iSup (DMNot.dmnot ∘ f) i)
    (iSup_le fun _ => dmnot_anti <| iInf_le _ _)

@[to_dual existing]
theorem dmnot_iSup : ∼(iSup f) = ⨅ i, ∼(f i) :=
  dmnot_injective (by simp [dmnot_iInf])

@[to_dual]
theorem dmnot_sInf : ∼(sInf s) = ⨆ i ∈ s, ∼i := by simp only [sInf_eq_iInf, dmnot_iInf]

@[to_dual]
theorem dmnot_sInf' : ∼(sInf s) = sSup (DMNot.dmnot '' s) :=
  dmnot_sInf.trans sSup_image.symm

end CompleteDeMorganAlgebra

section lift

-- See note [reducible non-instances]
/-- Pullback a `CompletelyDeMorganAlgebra` along an injection. -/
protected abbrev Function.Injective.completeDeMorganAlgebra [Max α] [Min α] [LE α] [LT α]
    [SupSet α] [InfSet α] [Top α] [Bot α] [Compl α] [HImp α] [HNot α] [SDiff α] [DMNot α]
    [CompleteDeMorganAlgebra β] (f : α → β) (hf : Injective f)
    (le : ∀ {x y}, f x ≤ f y ↔ x ≤ y) (lt : ∀ {x y}, f x < f y ↔ x < y)
    (map_sup : ∀ a b, f (a ⊔ b) = f a ⊔ f b) (map_inf : ∀ a b, f (a ⊓ b) = f a ⊓ f b)
    (map_sSup : ∀ s, f (sSup s) = ⨆ a ∈ s, f a) (map_sInf : ∀ s, f (sInf s) = ⨅ a ∈ s, f a)
    (map_top : f ⊤ = ⊤) (map_bot : f ⊥ = ⊥)
    (map_compl : ∀ a, f aᶜ = (f a)ᶜ) (map_himp : ∀ a b, f (a ⇨ b) = f a ⇨ f b)
    (map_hnot : ∀ a, f (￢a) = ￢f a) (map_sdiff : ∀ a b, f (a \ b) = f a \ f b)
    (map_dmnot : ∀ a, f (∼a) = ∼(f a)) :
    CompleteDeMorganAlgebra α where
  __ := hf.completeDistribLattice f le lt map_sup map_inf map_sSup map_sInf map_top map_bot
    map_compl map_himp map_hnot map_sdiff
  __ := hf.deMorganAlgebra f le lt map_sup map_inf map_top map_bot map_dmnot

namespace Equiv

variable (e : α ≃ β)

/-- Transfer `CompleteDeMorganAlgebra` across an `Equiv`. -/
protected abbrev completeDeMorganAlgebra [CompleteDeMorganAlgebra β] :
    CompleteDeMorganAlgebra α := by
  let completeDistribLattice := e.completeDistribLattice
  let deMorganAlgebra := e.deMorganAlgebra
  apply e.injective.completeDeMorganAlgebra <;> intros <;> first | rfl | exact e.apply_symm_apply _

end Equiv

end lift

instance Prop.instCompleteDeMorganAlgebra : CompleteDeMorganAlgebra Prop where
  __ := Prop.instCompleteLattice
  __ := Prop.instBooleanAlgebra.toBiheytingAlgebra
  __ := Prop.instDeMorganAlgebra

instance PUnit.instCompleteDeMorganAlgebra : CompleteDeMorganAlgebra PUnit where
