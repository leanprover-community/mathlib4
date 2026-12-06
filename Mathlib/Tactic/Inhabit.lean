/-
Copyright (c) 2022 Joshua Clune. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joshua Clune
-/
module

public meta import Lean.Elab.Tactic.ElabTerm
public import Mathlib.Init
public import Mathlib.Tactic.TypeStar

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The `inhabit` tactic

Defines the `inhabit α` tactic, which tries to construct an `Inhabited α` instance,
constructively or otherwise.
-/

public meta section

open Lean.Meta

namespace Lean.Elab.Tactic

/-- Derives `Inhabited α` from `Nonempty α` with `Classical.choice`. -/
@[instance_reducible]
noncomputable def nonempty_to_inhabited (α : Sort*) (_ : Nonempty α) : Inhabited α :=
  Inhabited.mk (Classical.ofNonempty)

/-- Derives `Inhabited α` from `Nonempty α` without `Classical.choice`
assuming `α` is of type `Prop`. -/
@[instance_reducible]
def nonempty_prop_to_inhabited (α : Prop) (α_nonempty : Nonempty α) : Inhabited α :=
  Inhabited.mk <| Nonempty.elim α_nonempty id

/--
`inhabit α` tries to derive a `Nonempty α` instance and
then uses it to make an `Inhabited α` instance.
If the target is a `Prop`, this is done constructively. Otherwise, it uses `Classical.choice`.
-/
syntax (name := inhabit) "inhabit " atomic(ident " : ")? term : tactic

/-- `evalInhabit` takes in the MVarId of the main goal, runs the core portion of the inhabit tactic,
and returns the resulting MVarId -/
def evalInhabit (goal : MVarId) (h_name : Option Ident) (term : Syntax) : TacticM MVarId := do
  goal.withContext do
    let e ← Tactic.elabTerm term none
    let e_lvl ← Meta.getLevel e
    let inhabited_e := mkApp (mkConst ``Inhabited [e_lvl]) e
    let nonempty_e := mkApp (mkConst ``Nonempty [e_lvl]) e
    let nonempty_e_pf ← synthInstance nonempty_e
    let h_name : Name :=
      match h_name with
      | some h_name => h_name.getId
      | none => `inhabited_h
    let pf ←
      if ← isProp e then Meta.mkAppM ``nonempty_prop_to_inhabited #[e, nonempty_e_pf]
      else Meta.mkAppM ``nonempty_to_inhabited #[e, nonempty_e_pf]
    let (_, r) ← (← goal.assert h_name inhabited_e pf).intro1P
    return r

elab_rules : tactic
  | `(tactic| inhabit $[$h_name:ident :]? $term) => do
    let goal ← evalInhabit (← getMainGoal) h_name term
    replaceMainGoal [goal]

end Lean.Elab.Tactic
