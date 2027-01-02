/-
Copyright (c) 2027 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim, Thomas Waring
-/

module

public import Mathlib.Order.Heyting.Basic
public import Mathlib.Order.WithBot

/-!
# Heyting algebras on `WithBot` and Co-Heyting algebras on `WithTop`

This file extends `HImp` from `α` to `WithBot α` and `SDiff` from `α` to `WithTop α`, and shows that
`WithBot α` is a Heyting algebra when `α` is a generalized Heyting algebra, and `WithTop α` is a
co-Heyting algebra when `α` is a generalized co-Heyting algebra.
-/

@[expose] public section

to_dual_name_hint Compl HNot
to_dual_name_hint SDiff HImp

variable {α : Type*}

namespace WithBot

/-- Heyting implication for `WithBot α`. Not an instance to avoid diamonds arising from
`LinearOrder.toBiheytingAlgebra`. -/
@[to_dual /-- SDiff for `WithTop α`. Not an instance to avoid diamonds arising from
`LinearOrder.toBiheytingAlgebra`. -/]
protected abbrev himp (α : Type*) [HImp α] [Top α] : HImp (WithBot α) where
  himp a b := a.recBotCoe ⊤ fun a ↦ b.recBotCoe ⊥ fun b ↦ (a ⇨ b : α)

@[to_dual (attr := simp) sdiff_top]
lemma bot_himp [HImp α] [Top α] (a : WithBot α) :
  letI := WithBot.himp α; ⊥ ⇨ a = ⊤ := rfl

@[to_dual (attr := simp) top_sdiff]
lemma coe_himp_bot [HImp α] [Top α] (a : α) :
  letI := WithBot.himp α; (a : WithBot α) ⇨ ⊥ = ⊥ := rfl

@[to_dual (attr := simp)]
lemma coe_himp [HImp α] [Top α] (a b : α) :
  letI := WithBot.himp α; ↑(a ⇨ b : α) = (a : WithBot α) ⇨ b := rfl

/-- Heyting algebra structure on `WithBot α`. Not an instance to avoid diamonds arising from
`LinearOrder.toBiheytingAlgebra`. -/
protected abbrev heytingAlgebra (α : Type*) [GeneralizedHeytingAlgebra α] :
    HeytingAlgebra (WithBot α) where
  __ := WithBot.himp α
  le_himp_iff {a b c} := by
    cases b with
    | bot => simp
    | coe b =>
      cases a with
      | bot => simp
      | coe a =>
        cases c with
        | bot => simp [← WithBot.coe_inf]
        | coe c => simp [← WithBot.coe_himp, ← WithBot.coe_inf]
  compl := (· ⇨ ⊥)
  himp_bot _ := rfl

/-- Co-heyting algebra structure on `WithTop α`. Not an instance to avoid diamonds arising from
`LinearOrder.toBiheytingAlgebra`. -/
@[to_dual existing]
protected abbrev _root_.WithTop.coheytingAlgebra (α : Type*) [GeneralizedCoheytingAlgebra α] :
    CoheytingAlgebra (WithTop α) where
  __ := WithTop.sdiff α
  sdiff_le_iff {a b c} := by
    cases b with
    | top => simp
    | coe b =>
      cases c with
      | top => simp
      | coe c =>
        cases a with
        | top => simp [← WithTop.coe_sup]
        | coe c => simp [← WithTop.coe_sdiff, ← WithTop.coe_sup]
  hnot := (⊤ \ ·)
  top_sdiff _ := rfl

@[to_dual (attr := simp)]
lemma compl_coe [GeneralizedHeytingAlgebra α] (a : α) :
  letI := WithBot.heytingAlgebra α; (a : WithBot α)ᶜ = ⊥ := rfl

end WithBot
