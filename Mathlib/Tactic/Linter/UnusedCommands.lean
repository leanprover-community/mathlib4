/-
Copyright (c) 2026 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Hint
public meta import Lean.Parser.Command
public meta import Lean.Parser.Syntax
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep

/-!
# The "unusedCommands" linter

The "unusedCommands" linter flags commands that can be removed from a module without changing it.
Its message contains a link that removes them.

For instance, in
```
section
variable (n : Nat)
open Nat
end
```
the scope ends before any command could use the variable or the open namespace, so the linter flags
all four commands. If there is a theorem between `section` and `variable`, then the linter flags
only `variable` and `open`.

## Implementation notes

This is a *module linter*: it runs once, at the end of the module, and it receives the array of all
the commands of the module. It only looks at the syntax and it reads the array once.

The commands are of three kinds.

* `section`, `namespace` and `end` open and close scopes.
* The commands in `scopeOnlyKinds`, such as `open` and `variable`, only change the current scope.
  The same is true of `local notation` and of `attribute` commands that only add local attributes,
  such as `local simp`, or remove attributes, such as `-simp`.
* Every other command may depend on all the scopes that are open when it runs. This includes module
  docstrings, since Verso elaborates them in the current scope.

A command that only changes the scope is unused if its scope ends before a command of the third
kind. A `section` or `namespace` is unused, together with its `end`, if it contains no command of
the third kind.

The end of the module closes all the scopes, with two exceptions. The linter never flags a
`section` or a `namespace` without an `end`: the "missingEnd" linter deals with those. It also does
not flag a `set_option` that reaches the end of the module, since module linters read their options
there.

A command `A in B` is short for `section A B end`. Thus, if both `A` and `B` only change the scope,
then the command is unused, no matter what follows. An example is `open Nat in variable (n : Nat)`.
The exception is when `B` is a `local notation` or an `attribute`: Lean keeps their effect until the
end of the scope around `A in B`, so the linter treats `A in B` like `B`.

An empty `namespace X ... end X` does have an effect: it makes `X` available to later `open X`
commands. The linter flags it on purpose, since a namespace should exist because of what it
contains.

Lean does not support code actions in module linters. For this reason, the link that removes the
commands is available in the infoview, but not in the light bulb menu.

## Limitations

* The link also removes the comments between the unused commands.
* The linter reads its option at the end of the module, so `set_option ... in` does not silence it.
-/

public meta section

open Lean Elab Command Linter

namespace Mathlib.Linter

/-- The "unusedCommands" linter flags commands that can be removed from a module without changing
it, such as a `variable` that is followed by the `end` of its section. -/
public register_option linter.unusedCommands : Bool := {
  defValue := false
  descr := "enable the unusedCommands linter"
}

namespace UnusedCommands

/-- The commands whose only effect is to change the current scope. They do nothing if the scope
ends before another command uses it. -/
def scopeOnlyKinds : List Name := [
    ``Parser.Command.open,
    ``Parser.Command.variable,
    ``Parser.Command.universe,
    ``Parser.Command.include,
    ``Parser.Command.omit,
    ``Parser.Command.set_option
  ]

/-- The commands that introduce a notation. The last one is the `notation3` of Mathlib, which is not
available in this file. -/
def notationKinds : List Name := [
    ``Parser.Command.notation,
    ``Parser.Command.mixfix,
    `Mathlib.Notation3.notation3
  ]

/-- Whether `stx` is the modifier `local` of a notation or of an attribute. -/
def isLocalModifier (stx : Syntax) : Bool :=
  stx.isOfKind ``Parser.Term.attrKind && stx[0][0].isOfKind ``Parser.Term.local

/-- Whether `cmd` is a `local notation`, or an `attribute` command that only adds local attributes
or removes attributes. The effect of these commands lasts until the end of the scope. -/
def isLocal (cmd : Syntax) : Bool :=
  if cmd.isOfKind ``Parser.Command.attribute then
    cmd[2].getSepArgs.all fun attr =>
      attr.isOfKind ``Parser.Command.eraseAttr || isLocalModifier attr[0]
  else
    notationKinds.contains cmd.getKind && cmd.getArgs.any isLocalModifier

/-- Whether the only effect of `cmd` is to change the current scope. For `A in B`, this means that
both `A` and `B` only change the scope. -/
partial def isScopeOnly (cmd : Syntax) : Bool :=
  if cmd.isOfKind ``Parser.Command.in then
    isScopeOnly cmd[0] && isScopeOnly cmd[2]
  else
    scopeOnlyKinds.contains cmd.getKind || isLocal cmd

/-- The last command of a chain `A in B in ... in Z`. This is `cmd` itself if there is no `in`. -/
partial def lastCommand (cmd : Syntax) : Syntax :=
  if cmd.isOfKind ``Parser.Command.in then lastCommand cmd[2] else cmd

/-- The number of scopes that a `section`, `namespace` or `end` command opens or closes. For
example, this is `2` for `namespace A.B` and `1` for a `section` without a name. -/
def numScopes (cmd : Syntax) : Nat :=
  match cmd.find? (·.isIdent) with
  | some id => id.getId.getNumParts
  | none => 1

/-- What the linter concludes about a command. -/
inductive Verdict where
  /-- The command stays as it is. -/
  | needed
  /-- The command can be removed. -/
  | unused
  /-- The command is an `end` that also closes some unused scopes. Without them, it should close
  only the outermost `n` of its scopes. -/
  | shorten (n : Nat)
  deriving Inhabited

/-- The information that the linter stores about each scope that is currently open.
Commands are represented by their index in the module. -/
structure OpenScope where
  /-- The command that opened the scope. This is `none` for the scope of the whole module. A command
  such as `namespace A.B` opens several scopes: it is stored only in the outermost one. -/
  opener? : Option Nat := none
  /-- The commands of this scope that are unused if the scope ends now. -/
  pending : Array Nat := #[]
  /-- Whether some command may depend on this scope. -/
  used : Bool := false
  deriving Inhabited

/-- Record that a command that may depend on the scope `s` was found. -/
def OpenScope.markUsed (s : OpenScope) : OpenScope :=
  { s with pending := #[], used := true }

/-- `findUnused cmds` returns the verdict about each command in `cmds`. The input `cmds` should
consist of all the commands of a module, in order. -/
def findUnused (cmds : Array Syntax) : Array Verdict := Id.run do
  let mut verdicts : Array Verdict := Array.replicate cmds.size .needed
  -- The scopes that are currently open. The first one is the scope of the whole module.
  let mut scopes : Array OpenScope := #[{}]
  let mut prevStop? : Option String.Pos.Raw := none
  for i in [0:cmds.size] do
    let cmd := cmds[i]!
    -- Lean leaves out of `cmds` the text that it could not parse. We find it as a gap between two
    -- commands, and we assume that it uses the scopes. This avoids spurious warnings while editing.
    match prevStop?, cmd.getPos? with
    | some stop, some start =>
      if stop != start then
        scopes := scopes.map (·.markUsed)
    | _, _ => pure ()
    prevStop? := cmd.getTrailingTailPos?
    if cmd.isOfKind ``Parser.Command.section || cmd.isOfKind ``Parser.Command.namespace then
      scopes := scopes.push { opener? := some i }
      for _ in [1:numScopes cmd] do
        scopes := scopes.push {}
    else if cmd.isOfKind ``Parser.Command.end then
      -- An `end` never closes the scope of the module: if it tries to, then Lean reports an error.
      let depth := min (numScopes cmd) (scopes.size - 1)
      let closed := scopes.extract (scopes.size - depth) scopes.size
      scopes := scopes.shrink (scopes.size - depth)
      for s in closed do
        for j in s.pending do
          verdicts := verdicts.set! j .unused
        unless s.used do
          if let some j := s.opener? then
            verdicts := verdicts.set! j .unused
      unless closed.isEmpty do
        -- A command that uses a scope also uses the outer ones. Thus, from the first scope whose
        -- opener is unused onwards, all the scopes in `closed` are unused.
        let keep := (closed.findIdx? fun s => !s.used && s.opener?.isSome).getD closed.size
        if keep == 0 then
          verdicts := verdicts.set! i .unused
        else
          if keep < closed.size then
            verdicts := verdicts.set! i (.shorten keep)
          if closed.all (!·.used) then
            -- This is the case of `end B` after `namespace A.B`: the `end` is unused only if the
            -- outer scope turns out to be unused as well.
            scopes := scopes.modify (scopes.size - 1) fun s =>
              { s with pending := s.pending.push i }
    else if isScopeOnly cmd then
      -- The scope of `A in B` ends right after `B`, but this does not affect local notations and
      -- attributes.
      if cmd.isOfKind ``Parser.Command.in && !isLocal (lastCommand cmd) then
        verdicts := verdicts.set! i .unused
      else
        scopes := scopes.modify (scopes.size - 1) fun s => { s with pending := s.pending.push i }
    else
      scopes := scopes.map (·.markUsed)
  -- The end of the module closes the remaining scopes.
  for s in scopes do
    for j in s.pending do
      let cmd := cmds[j]!
      unless cmd.isOfKind ``Parser.Command.set_option || cmd.isOfKind ``Parser.Command.end do
        verdicts := verdicts.set! j .unused
  return verdicts

/-- A maximal block of consecutive unused commands. -/
structure UnusedBlock where
  /-- The unused commands. -/
  cmds : Array Syntax := #[]
  /-- If the block is followed by an `end` that should close fewer scopes once the block is gone,
  then this is the `end` command, with the number of scopes that it should close. -/
  shortenEnd? : Option (Syntax × Nat) := none

/-- Split the unused commands of a module into maximal blocks of consecutive commands. -/
def unusedBlocks (cmds : Array Syntax) : Array UnusedBlock := Id.run do
  let verdicts := findUnused cmds
  let mut blocks : Array UnusedBlock := #[]
  let mut block : UnusedBlock := {}
  for i in [0:cmds.size] do
    match verdicts[i]! with
    | .unused => block := { block with cmds := block.cmds.push cmds[i]! }
    | verdict =>
      unless block.cmds.isEmpty do
        if let .shorten n := verdict then
          block := { block with shortenEnd? := some (cmds[i]!, n) }
        blocks := blocks.push block
        block := {}
  unless block.cmds.isEmpty do
    blocks := blocks.push block
  return blocks

/-- The edit that removes `block` from `source`, as a range and the text that replaces it. This is
`none` if the commands have no position in `source`. -/
def UnusedBlock.edit? (block : UnusedBlock) (source : String) :
    Option (Lean.Syntax.Range × String) := do
  let range ← (mkNullNode block.cmds).getRange?
  if let some (endCmd, n) := block.shortenEnd? then
    let id ← endCmd.find? (·.isIdent)
    let endRange ← endCmd.getRange?
    let name := id.getId.dropLastComponents (id.getId.getNumParts - n)
    return ({ start := range.start, stop := endRange.stop }, s!"end {name}")
  -- Remove the blank space after the block, but not the comments, since they may be about the next
  -- command.
  let rest : Substring.Raw := ⟨source, range.stop, source.rawEndPos⟩
  let stop := (rest.takeWhile (·.isWhitespace)).stopPos
  if stop != source.rawEndPos then
    return ({ start := range.start, stop }, "")
  -- At the end of the file, remove the blank lines before the block instead.
  let initial : Substring.Raw := ⟨source, 0, range.start⟩
  let start := (initial.dropRightWhile (·.isWhitespace)).stopPos
  return ({ start, stop }, "\n")

/-- The first line of the source of `cmd`, followed by `…` if there are more lines. -/
def firstLine (cmd : Syntax) : String :=
  match cmd.getSubstring? (withLeading := false) (withTrailing := false) with
  | none => ""
  | some source =>
    match source.toString.splitOn "\n" with
    | [] => ""
    | [line] => line
    | line :: _ => line ++ " …"

@[inherit_doc Mathlib.Linter.linter.unusedCommands]
def unusedCommands : ModuleLinter where run cmds := do
  unless getLinterValue linter.unusedCommands (← getLinterOptions) do
    return
  let source := (← getFileMap).source
  for block in unusedBlocks cmds do
    let some (range, newText) := block.edit? source | continue
    let (subject, reason, action) :=
      if block.cmds.size == 1 then
        ("This command is", "Its scope ends before another command could use it.",
          "Remove the unused command")
      else
        ("These commands are", "Their scope ends before another command could use them.",
          "Remove the unused commands")
    let action := if block.shortenEnd?.isSome then s!"{action} and write `{newText}`" else action
    let hint ← liftCoreM <| MessageData.hint m!"{reason}" #[{
      suggestion := .string newText
      span? := some (.ofRange range)
      messageData? := some m!"{action}"
      diffGranularity := .none }]
    let lines := "\n".intercalate (block.cmds.toList.map fun cmd => "  " ++ firstLine cmd)
    logLint linter.unusedCommands (mkNullNode block.cmds) m!"{subject} unused:\n{lines}{hint}"

initialize addModuleLinter unusedCommands

end UnusedCommands

end Mathlib.Linter
