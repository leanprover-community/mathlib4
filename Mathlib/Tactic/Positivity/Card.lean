/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.SetTheory.Cardinal.Finite  -- shake: keep (Qq dependency)
public import Mathlib.Tactic.Positivity.Core

/-!
# Positivity extensions for `Nat.card` and `ENat.card`

This file provides `positivity` extensions that cannot be in `SetTheory.Cardinal.Finite` because
that file doesn't know about fields.
-/

public meta section

namespace Mathlib.Meta.Positivity

open Qq Lean Meta

/-- Extension for `Nat.card`. `Nat.card α` is positive if `α` is nonempty and finite. -/
@[positivity Nat.card _]
def evalNatCard : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ), ~q(Nat.card $β) =>
    let _instβno ← synthInstanceQ q(Nonempty $β)
    let _instβfin ← synthInstanceQ q(Finite $β)
    assumeInstancesCommute
    return .nonzero q((Nat.card_pos (α := $β)).ne')
  | _ => throwError "not Nat.card"

example {α : Type*} [Nonempty α] [Finite α] : 0 < Nat.card α := by positivity
example {α : Type*} : 0 ≤ Nat.card α := by positivity

/-- Extension for `ENat.card`. `ENat.card α` is positive if `α` is nonempty. -/
@[positivity ENat.card _]
def evalENatCard : PositivityExt where eval {u α} _ _ e := do
  match u, α, e with
  | 0, ~q(ℕ∞), ~q(ENat.card $β) =>
    let _instβno ← synthInstanceQ q(Nonempty $β)
    assumeInstancesCommute
    return .nonzero q(ENat.card_ne_zero (α := $β))
  | _ => throwError "not ENat.card"

example {α : Type*} [Nonempty α] : 0 < ENat.card α := by positivity
example {α : Type*} : 0 ≤ ENat.card α := by positivity

end Mathlib.Meta.Positivity
