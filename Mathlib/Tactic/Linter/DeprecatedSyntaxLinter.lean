/-
Copyright (c) 2024 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa, Jeremy Tan, Adomas Baliuka
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Parser.Command
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep
public meta import Lean.Linter.Basic
public import Lean.Parser.Command

/-!
# Linter against deprecated syntax

The `admit` tactic is a synonym for the much more common `sorry`, so the latter should be preferred.

The `include_str` term elaborator is not allowed in mathlib, as the Mathlib cache and Lake would
not track the file that it reads.

This linter is an incentive to discourage uses of such deprecated syntax, without being a ban.
It is not inherently limited to tactics.
-/

meta section

open Lean Elab Linter

namespace Mathlib.Linter.Style

/-- Deprecated in favor of `linter.deprecated.syntax`. -/
@[deprecated "this option has no effect. Use `linter.deprecated.syntax` to control warnings for \
  all deprecated syntax" (since := "2026-12-18")]
public register_option linter.style.refine : Bool := {
  defValue := false
  descr := "deprecated: use the `linter.deprecated.syntax` option instead"
}

/-- Deprecated in favor of `linter.deprecated.syntax`. -/
@[deprecated "this option has no effect. Use `linter.deprecated.syntax` to control warnings for \
  all deprecated syntax" (since := "2026-12-18")]
public register_option linter.style.cases : Bool := {
  defValue := false
  descr := "deprecated: use the `linter.deprecated.syntax` option instead"
}

/-- Deprecated in favor of `linter.deprecated.syntax`. -/
@[deprecated "this option has no effect. Use `linter.deprecated.syntax` to control warnings for \
  all deprecated syntax" (since := "2026-12-18")]
public register_option linter.style.induction : Bool := {
  defValue := false
  descr := "deprecated: use the `linter.deprecated.syntax` option instead"
}

/-- The option `linter.style.admit` of the deprecated syntax linter flags usages of
the `admit` tactic, which is a synonym for the much more common `sorry`. -/
public register_option linter.style.admit : Bool := {
  defValue := false
  descr := "enable the admit linter"
}

/-- Lean now checks for native computation by default. -/
@[deprecated "this option has no effect. Lean now checks for native computation by default"
  (since := "2026-12-18")]
public register_option linter.style.native : Bool := {
  defValue := false
  descr := "deprecated: Lean now checks for native computation by default"
}

/-- Lean now checks for native computation by default. -/
@[deprecated "this option has no effect. Lean now checks for native computation by default"
  (since := "2026-08-28")]
public register_option linter.style.nativeDecide : Bool := {
  defValue := false
  descr := "deprecated: Lean now checks for native computation by default"
}

/-- The option `linter.style.includeStr` of the deprecated syntax linter flags usages of the
`include_str` term elaborator, which is disallowed in mathlib: the Mathlib cache and Lake would not
track the file that it reads. -/
public register_option linter.style.includeStr : Bool := {
  defValue := false
  descr := "enable the `include_str` linter"
}

/--
The option `linter.style.maxHeartbeats` of the deprecated syntax linter flags usages of
`set_option <name-containing-maxHeartbeats> n in cmd` that do not add a comment explaining
the reason for the modification of the `maxHeartbeats`.

This includes `set_option maxHeartbeats n in` and `set_option synthInstance.maxHeartbeats n in`.
-/
public register_option linter.style.maxHeartbeats : Bool := {
  defValue := false
  descr := "enable the maxHeartbeats linter"
}

/-- If the input syntax is of the form `set_option <option> num in <string> cmd`,
where `<option>` contains `maxHeartbeats`, then it returns

* the `<option>`, as a name (typically, `maxHeartbeats` or `synthInstance.maxHeartbeats`);
* the number `num` and
* whatever is in `<string>`. Note that `<string>` can only consist of whitespace and comments.

Otherwise, it returns `none`.
-/
def getSetOptionMaxHeartbeatsComment : Syntax → Option (Name × Nat × Substring.Raw)
  | stx@`(command|set_option $mh $n:num in $_) =>
    let opt := mh.getId
    if !opt.components.contains `maxHeartbeats then
      none
    else
      if let some inAtom := stx.find? (·.getAtomVal == "in") then
        inAtom.getTrailing?.map (opt, n.getNat, ·)
      else
        -- This branch should be unreachable.
        some default
  | _ => none

/-- `getDeprecatedSyntax t` returns all usages of deprecated syntax in the input syntax `t`. -/
partial
def getDeprecatedSyntax : Syntax → Array (SyntaxNodeKind × Syntax × MessageData)
  | stx@(.node _ kind args) =>
    let rargs := args.flatMap getDeprecatedSyntax
    match kind with
    | ``Lean.Parser.Tactic.tacticAdmit =>
      rargs.push (kind, stx,
        "The `admit` tactic is discouraged: \
         please strongly consider using the synonymous `sorry` instead.")
    | ``Lean.includeStr =>
      rargs.push (kind, stx, m!"Using `include_str` is not allowed in mathlib.\n\n\
        This is because the cache and Lake only track the Lean imports of any given module. \
        If the module reads a file via `include_str` and that file is changed, \
        `cache get` gives stale outputs for the module, and `lake build` fails to detect that the \
        module should be rebuilt.\
        {.hint' m!"Define the content of the file as a string literal in a Lean file and use that \
          constant instead."}")
    | ``Lean.Parser.Command.in =>
      match getSetOptionMaxHeartbeatsComment stx with
      | none => rargs
      | some (opt, n, trailing) =>
        -- Since we are now seeing the currently outermost `maxHeartbeats` option,
        -- we remove all subsequent potential flags and only decide whether to lint or not
        -- based on whether the current option has a comment.
        let rargs := rargs.filter (·.1 != `MaxHeartbeats)
        if trailing.toString.trimAsciiStart.isEmpty then
          rargs.push (`MaxHeartbeats, stx,
            s!"Please, add a comment explaining the need for modifying the maxHeartbeat limit, \
              as in\nset_option {opt} {n} in\n-- reason for change\n...")
        else
          rargs
    | _ => rargs
  | _ => default

/--
The deprecated syntax linter flags usages of deprecated syntax and suggests
replacement syntax. For each individual case, linting can be turned on or off separately.

* `admit`, superseded by `sorry` (controlled by `linter.style.admit`)
* `include_str`, which reads a file that the Mathlib cache and Lake would not track
  (controlled by `linter.style.includeStr`)
* `set_option maxHeartbeats`, should contain an explanatory comment
  (controlled by `linter.style.maxHeartbeats`)
-/
def deprecatedSyntaxLinter : Linter where run stx := do
  unless getLinterValue linter.style.admit (← getLinterOptions) ||
      getLinterValue linter.style.includeStr (← getLinterOptions) ||
      getLinterValue linter.style.maxHeartbeats (← getLinterOptions) do
    return
  if (← MonadState.get).messages.hasErrors then
    return
  let deprecations := getDeprecatedSyntax stx
  -- Using `withSetOptionIn` here, allows the linter to parse also the "leading" `set_option`s
  -- but then flagging them only if the corresponding option is still set after elaborating the
  -- leading `set_option`s.
  -- In particular, this means that the linter "sees" `set_option maxHeartbeats 10 in ...`,
  -- records it in `deprecations` and then acts on it, according to the correct options.
  (withSetOptionIn fun _ ↦ do
    for (kind, stx', msg) in deprecations do
      match kind with
      | ``Lean.Parser.Tactic.tacticAdmit => Linter.logLintIf linter.style.admit stx' msg
      | ``Lean.includeStr => Linter.logLintIf linter.style.includeStr stx' msg
      | `MaxHeartbeats => Linter.logLintIf linter.style.maxHeartbeats stx' msg
      | _ => continue) stx

initialize addLinter deprecatedSyntaxLinter

end Mathlib.Linter.Style
