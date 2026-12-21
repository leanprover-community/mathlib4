module

public import Mathlib.Tactic.ClickSuggestions.Util

set_option doc.verso true
set_option doc.verso.suggestions false

set_option doc.verso.suggestions false

/-!
This file tests `isExplicitEq`, the function used to decide when two expressions are the same
and should be deduplicated.
-/

open Lean Meta Elab

elab "check_same" e₁:term ", " e₂:term : command => Command.runTermElabM fun _ ↦ do
  let e₁ ← Term.elabTerm e₁ none; let e₂ ← Term.elabTerm e₂ none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e₁ ← instantiateMVars e₁; let e₂ ← instantiateMVars e₂
  guard <| ← Mathlib.Tactic.ClickSuggestions.isExplicitEq e₁ e₂

elab "check_not_same" e₁:term ", " e₂:term : command => Command.runTermElabM fun _ ↦ do
  let e₁ ← Term.elabTerm e₁ none; let e₂ ← Term.elabTerm e₂ none
  Term.synthesizeSyntheticMVarsNoPostponing
  let e₁ ← instantiateMVars e₁; let e₂ ← instantiateMVars e₂
  guard !(← Mathlib.Tactic.ClickSuggestions.isExplicitEq e₁ e₂)

variable (a b : Nat)

check_not_same PUnit.{0}, PUnit.{1}
check_not_same a ≤ b, b ≥ a
check_not_same 1 + 1, 2
check_not_same (1 : Nat), (1 : Int)
check_not_same ((1 : Nat) : Int), (1 : Int)
check_not_same ((1 : Nat) : Rat), ((1 : Int) : Rat)
check_not_same
  1,
  have : One Nat := ⟨0 + 1 + 0⟩; 1

-- Over-applications are handled correctly.
instance {n} : OfNat (Nat → Nat) n := ⟨fun _ ↦ n⟩
instance : Add (Nat → Nat) := ⟨fun f g i ↦ f i + g i⟩

check_not_same (1 + 2 : Nat → Nat) 3, (1 + 2 : Nat → Nat) (2).succ

check_same
  1,
  haveI : One Nat := ⟨0 + 1 + 0⟩; 1
check_same
  fun _x : Int ↦ 1,
  fun _y : Int ↦ haveI : One Nat := ⟨0 + 1 + 0⟩; 1
check_same
  ∀ x : Nat, x = 1,
  ∀ x : Nat, x = haveI : One Nat := ⟨0 + 1 + 0⟩; 1

-- implicit arguments are checked at `implicit` transparency
def MyNat := Nat

check_not_same ∀ _ : Nat, True, ∀ _ : MyNat, True
check_not_same ∃ _ : Nat, True, ∃ _ : MyNat, True
check_not_same @id Nat Nat.zero, @id MyNat Nat.zero

attribute [implicit_reducible] MyNat

check_same ∀ _ : Nat, True, ∀ _ : MyNat, True
check_same ∃ _ : Nat, True, ∃ _ : MyNat, True
check_same @id Nat Nat.zero, @id MyNat Nat.zero
