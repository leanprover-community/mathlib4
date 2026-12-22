/-
Copyright (c) 2023 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public meta import Lean.Meta.Tactic.TryThis
public meta import Mathlib.Lean.Elab.InfoTree
public meta import Qq.MatchImpl
public import Batteries.Linter.UnreachableTactic
public import Mathlib.Tactic.Basic

/-!
# The `says` tactic combinator.

If you write `X says`, where `X` is a tactic that produces a "Try this: Y" message,
then you will get a message "Try this: X says Y".
Once you've clicked to replace `X says` with `X says Y`,
afterwards `X says Y` will only run `Y`.

The typical usage case is:

```
simp? [X] says simp only [X, Y, Z]
```

If you use `set_option says.verify true` (set automatically during CI) then `X says Y`
runs `X` and verifies that it still prints "Try this: Y".
-/

public meta section

open Lean Elab Tactic
open Lean.Meta.Tactic.TryThis

namespace Mathlib.Tactic.Says

/-- If this option is `true`, verify for `X says Y` that `X says` outputs `Y`. -/
register_option says.verify : Bool :=
  { defValue := false
    descr := "Verify the output" }

/-- This option is only used in CI to negate `says.verify`. -/
register_option says.no_verify_in_CI : Bool :=
  { defValue := false
    descr := "Disable reverification, even if the `CI` environment variable is set." }

open Parser Tactic

/--
Run `evalTactic`, capturing a "Try this:" message and converting it back to syntax.
-/
def evalTacticCapturingTryThis (tac : TSyntax `tactic) : TacticM (TSyntax ``tacticSeq) := do
  let { trees, ..} ← withResetServerInfo <| evalTactic tac
  let suggestions := collectTryThisSuggestions trees
  let some s := suggestions[0]?
    | throwError m!"Tactic `{tac}` did not produce a 'Try this:' suggestion."
  let suggestion ← do
    if let some msg := s.messageData? then
      pure <| SuggestionText.string <| ← msg.toString
    else
      pure s.suggestion
  match suggestion with
  | .tsyntax (kind := ``tacticSeq) stx =>
    return stx
  | .tsyntax (kind := `tactic) stx =>
    return ← `(tacticSeq| $stx:tactic)
  | .tsyntax stx =>
    throwError m!"Tactic `{tac}` produced a 'Try this:' suggestion with a non-tactic syntax: {stx}"
  | .string s =>
    match Mathlib.GuardExceptions.parseAsTacticSeq (← getEnv) s with
    | .ok stx => return stx
    | .error err => throwError m!"Failed to parse 'Try this:' suggestion: {s}\n{err}"

/--
Run `x` without keeping any state changes, including name generators, caches, recorded
dependencies, and info state, so that verifying `tac₁` in CI leaves the exact same elaboration
state as a non-CI build before `tac₂` runs.
-/
private def withoutModifyingFullState {α : Type} (x : TacticM α) : TacticM α := do
  let coreSt ← getThe Core.State
  let metaSt ← getThe Meta.State
  try
    withoutModifyingState x
  finally
    modifyThe Core.State fun s =>
      { s with
        nextMacroScope := coreSt.nextMacroScope
        ngen := coreSt.ngen
        auxDeclNGen := coreSt.auxDeclNGen
        cache := coreSt.cache
        recordedDeps := coreSt.recordedDeps
        infoState := coreSt.infoState }
    modifyThe Meta.State fun s =>
      { s with cache := metaSt.cache, diag := metaSt.diag }

/--
`tac₁ says tac₂` runs `tac₂`. In CI it also runs `tac₁` and validates that `tac₁` produces
a "Try this: `tac₂`" message. Use `set_option says.verify true` to enable the validation step on
your own machine.

The `says` combinator is intended to be used when `tac₁` is meaningful but slow and `tac₂` is faster
but hard to read: for example, `simp? [X] says simp only [X, Y, Z]`.

To generate or update the correct value of `tac₂`, write `tac₁ says`. You will get a message
"Try this: `tac₁ says tac₂`.
-/
syntax (name := says) tactic " says" (colGt tacticSeq)? : tactic

elab_rules : tactic
  | `(tactic| $tac:tactic says%$tk $[$result:tacticSeq]?) => do
  let verify := says.verify.get (← getOptions) ||
    !says.no_verify_in_CI.get (← getOptions) && (← IO.getEnv "CI").isSome
  match result with
  | some r =>
    if verify then
      let stx ← withoutModifyingFullState <| evalTacticCapturingTryThis tac
      let stx' := (← Lean.PrettyPrinter.ppTactic ⟨Syntax.stripPos stx⟩).pretty
      let r' := (← Lean.PrettyPrinter.ppTactic ⟨Syntax.stripPos r⟩).pretty
      if stx' != r' then
        throwError m!"Tactic `{tac}` produced `{stx'}`,\nbut was expecting it to produce `{r'}`!"
          ++ m!"\n\nYou can reproduce this error locally using `set_option says.verify true`."
    evalTactic r
  | none =>
    let stx ← evalTacticCapturingTryThis tac
    addSuggestion tk (← `(tactic| $tac says $stx)) (origSpan? := (← `(tactic| $tac says)))

initialize Batteries.Linter.UnreachableTactic.addIgnoreTacticKind `Mathlib.Tactic.Says.says

end Says

end Mathlib.Tactic
