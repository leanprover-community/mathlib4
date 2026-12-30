/-
Copyright (c) 2024 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa
-/
module

public meta import Lean.DefEqAttrib
public meta import Lean.Elab.Command
public meta import Lean.Linter.Basic
public meta import Lean.Meta.Eqns
public meta import Lean.Meta.Hint
public meta import Lean.Parser.Syntax
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep
public meta import Std.Data.HashSet

/-!
# The `unnecessarySetOptionIn` linter

This linter flags each `set_option ... in` in front of a declaration that can be removed without
causing errors or new warnings on that declaration. There are two kinds of these, each with its own
option and its own message.

* **The option does nothing.** The result is the same without it, so nothing that comes later can
  tell the difference, not even in another file: just remove it. This is what
  `linter.unnecessarySetOptionIn` flags.
* **The option changes something, which may not be needed.** The declaration works without it, but
  the result is different: for instance, `backward.privateInPublic` makes a private declaration
  visible in other modules. Only what comes later shows if the change is used, and somebody has to
  decide if it is wanted. This is what `linter.unnecessarySetOptionIn.tryHarder` flags, and the
  message says what changes.

## How it works

The linter elaborates the command again without the `set_option`, starting from the environment
that was there *before* the command. If this second run has errors, or warnings that the command did
not already have, including warnings from other linters, then the `set_option` is needed. Otherwise,
the linter compares

* the new declarations: names, types, values of definitions, visibility and `defeq` tags, also for
  the auxiliary definitions that they use, such as the ones for `match`;
* the equation lemmas of the new definitions;
* all other data that the file stores for the files that import it, such as what attributes add.

Proofs are not compared, nor are declarations that only appear in proofs.

If a command has several `set_option ... in`, then the linter tries them one at a time, from the
outside in, and leaves out the ones that do nothing. This means that all of those can be removed
together.

For `set_option linter.foo false in`, the second run sets `linter.foo` to `true`, instead of just
dropping the option. Otherwise, silencing a linter that is off by default would always look
unnecessary.

## What is not flagged

* A `set_option ... in` with a comment right after the `in` or on the line before: the comment is
  taken as a sign that the option is there on purpose. `scripts/rm_set_option.py` does the same.
* Options that only affect output or compilation, such as `pp` and `trace`.
* Options of environment linters, since those linters do not run while the file is elaborated.
* `maxHeartbeats`, unless `linter.unnecessarySetOptionIn.heartbeats` is `true`, since the number of
  heartbeats changes easily with unrelated modifications.
* A `set_option ... in` inside a term or a tactic block, and a `set_option` without `in`.
* The first command of a file.

## Implementation notes

Usually the `set_option` is needed and the second run has errors. Lean still adds such a broken
declaration to the environment and applies its attributes to it, and this can panic, for instance
with `@[simps]`. In CI, a panic stops the build of the file. This is why the linter first elaborates
the command without its attributes, and goes on only if this has no errors.

Some options have a delayed effect. Lean generates the equation lemmas of a definition only when
they are needed, possibly in another file, and it uses the options that were set at the definition:
see `Lean.Meta.eqnAffectingOptions`. Lean stores these options with the definition, so that the
stored data is always different without them. This is why the linter ignores that data and compares
the equation lemmas instead.

Linters run after the command, when its declarations are already in the environment, so elaborating
it again would fail with "already declared". A stateful linter solves this: all it does is to store
the environment after each command, and this is what the next command starts from.

The re-elaboration itself is in an ordinary linter that reads that state, not in the stateful one:
each run of the stateful linters waits for the previous one, so slow work there would be sequential
through the whole file.

The linter is off by default, because it elaborates every command with a tested `set_option` at
least twice. Mathlib turns it on in its `lakefile.lean`.
-/

meta section

open Lean Elab Command Linter

namespace Mathlib.Linter

/--
The `unnecessarySetOptionIn` linter flags each `set_option ... in` in front of a declaration that
does nothing: without it, there are no errors or new warnings and the result is the same.

Such options are often left-overs of adaptations that are no longer needed.
-/
public register_option linter.unnecessarySetOptionIn : Bool := {
  defValue := false
  descr := "enable the unnecessarySetOptionIn linter"
}

/--
If `true`, then the `unnecessarySetOptionIn` linter also flags each `set_option ... in` that changes
the result, if there are no errors or new warnings on the declaration without it. The message says
what changes. Before removing such an option, check whether something relies on the change.
-/
public register_option linter.unnecessarySetOptionIn.tryHarder : Bool := {
  defValue := false
  descr := "make the unnecessarySetOptionIn linter also flag the options that change something, \
    but may not be needed"
}

/--
If `true`, then the `unnecessarySetOptionIn` linter also tests `maxHeartbeats` and
`synthInstance.maxHeartbeats`.
-/
public register_option linter.unnecessarySetOptionIn.heartbeats : Bool := {
  defValue := false
  descr := "make the unnecessarySetOptionIn linter also test the options that limit heartbeats"
}

namespace UnnecessarySetOptionIn

/--
Internal option, set while the linter elaborates a command again. It stops the linter from acting
on its own runs.
-/
def inTrial : Name := `_unnecessarySetOptionIn.inTrial

/-- Stores the environment after each command, for use by the linter on the next command. -/
initialize envAfter : StatefulLinter (Option Environment) Unit ←
  registerStatefulLinter (τ := Unit) (init := none)
    (post := fun _ _ _ _ _ => do return some (← getEnv))

/-- The kinds of commands on which the linter acts. -/
def testedKinds : List SyntaxNodeKind := [
    ``Parser.Command.declaration,
    `lemma,
    ``Parser.Command.mutual,
    ``Parser.Command.notation,
    ``Parser.Command.mixfix
  ]

/-- Options starting with one of these have effects that the linter does not see. -/
def ignoredRoots : List Name := [
    `pp, `trace, `profiler, `diagnostics, `format, `doc,
    `Elab, `compiler, `interpreter, `debug, `internal, `warningAsError
  ]

/-- Should the linter test `opt`? The input `heartbeats` is whether to test heartbeat limits. -/
def isTested (opt : Name) (heartbeats : Bool) : CommandElabM Bool := do
  if ignoredRoots.any (·.isPrefixOf opt) then return false
  if linter.unnecessarySetOptionIn.name.isPrefixOf opt then return false
  if opt == `maxHeartbeats || opt == `synthInstance.maxHeartbeats then return heartbeats
  return !(← envLinterOptionsRef.get).any fun envOpt => envOpt.name == opt

/--
Splits `cmd₁ in cmd₂ in ... in cmd` into the syntax nodes of its `in`s, outermost first, and `cmd`.
-/
partial def splitIn (stx : Syntax) (layers : Array Syntax := #[]) : Array Syntax × Syntax :=
  if stx.isOfKind ``Parser.Command.in then
    splitIn stx[2] (layers.push stx)
  else
    (layers, stx)

/-- Puts `layers` in front of `cmd`: this is the inverse of `splitIn`. -/
def joinIn (layers : Array Syntax) (cmd : Syntax) : Syntax :=
  layers.foldr (init := cmd) fun layer inner => layer.setArg 2 inner

/--
Does the `... in` node `layer` have a comment right after its `in` or on the line before it?
Returns `true` also if `layer` has no position, since then it does not come from the source file.
-/
def hasComment (layer : Syntax) : CommandElabM Bool := do
  let some start := layer.getPos? | return true
  let some inStop := layer[1].getTailPos? | return true
  let some next := layer[2].getPos? | return true
  let map ← getFileMap
  let text (a b : String.Pos.Raw) : String :=
    (String.Pos.Raw.extract map.source a b).trimAscii.copy
  -- Only whitespace and comments can be between `in` and the next command.
  unless (text inStop next).isEmpty do return true
  let line := (map.toPosition start).line
  if line ≤ 1 then return false
  return (text (map.lineStart (line - 1)) (map.lineStart line)).startsWith "--"

/-- Removes the attributes from all declarations in `cmd`: see the implementation notes. -/
def eraseAttributes (cmd : Syntax) : Syntax :=
  cmd.rewriteBottomUp fun stx =>
    if stx.isOfKind ``Parser.Command.declModifiers then stx.setArg 1 mkNullNode else stx

/-- The result of elaborating a command and running the linters on it. -/
structure Outcome where
  /-- Whether there were errors. -/
  failed : Bool
  /-- The warnings, with their positions. -/
  warnings : Std.HashSet String
  /-- The environment at the end. -/
  env : Environment

/--
Elaborates `stx` starting from the environment `env`, runs the linters on it and reports the
outcome. The state is restored at the end.

The input `setOpts` modifies the options that are in effect outside of `stx`. If `lint` is `false`,
then the linters do not run.
-/
def elabFrom (env : Environment) (setOpts : Options → Options) (stx : Syntax)
    (lint : Bool := true) : CommandElabM Outcome := do
  let saved ← get
  -- Do not change `Elab.async` here: with `backward.privateInPublic`, whether a private theorem is
  -- exported depends on it, so that `exportedForm` would not see the effect of that option.
  let opts := warningAsError.set (setOpts (← getOptions)) false
  let opts := opts.setBool inTrial true
  try
    set { saved with
      env := env
      messages := {}
      snapshotTasks := #[]
      infoState := {}
      traceState := {}
      -- `set_option maxRecDepth` also changes this field, so we cannot rely on its current value.
      maxRecDepth := maxRecDepth.get opts }
    withReader ({ · with snap? := none }) <| withScope (fun scope => { scope with opts := opts }) do
      elabCommand stx
      -- Proofs may be elaborated in separate tasks: wait for them and collect their messages, as
      -- `#guard_msgs` does.
      let late := (← get).snapshotTasks.foldl (init := MessageLog.empty) fun log task =>
        task.get.getAll.foldl (init := log) fun log snap => log ++ snap.diagnostics.msgLog
      modify fun s => { s with messages := s.messages ++ late, snapshotTasks := #[] }
      if lint && !(← get).messages.hasErrors then
        let infoState ← getInfoState
        modifyInfoState fun _ => infoState.substituteLazy.get
        runLinters stx
      let messages := (← get).messages
      let mut warnings : Std.HashSet String := {}
      for msg in messages.toList do
        if msg.severity == .warning then
          let text ← msg.data.toString
          warnings := warnings.insert s!"{msg.pos.line}:{msg.pos.column}: {text}"
      return { failed := messages.hasErrors, warnings := warnings, env := ← getEnv }
  finally
    set saved

/--
The declarations in `env` that are not in `old` and that the linter compares. These are the ones
that are not autogenerated, and the auxiliary definitions in their types and values, but not in
proofs.
-/
def newDecls (old env : Environment) : Array (Name × ConstantInfo) := Id.run do
  let isAux (name : Name) := (privateToUserName name).isInternalDetail || isReservedName env name
  let oldDecls := old.constants.map₂
  let mut todo := #[]
  for (name, _) in env.constants.map₂ do
    unless oldDecls.contains name || isAux name do todo := todo.push name
  let mut seen : NameSet := {}
  let mut decls := #[]
  while h : 0 < todo.size do
    let name := todo[todo.size - 1]
    todo := todo.pop
    if seen.contains name || oldDecls.contains name then continue
    seen := seen.insert name
    let some info := env.constants.map₂.find? name | continue
    if info.isTheorem && isAux name then continue
    decls := decls.push (name, info)
    -- `value?` is `none` on theorems, so this does not look at proofs.
    todo := todo ++ info.type.getUsedConstants ++ (info.value?.map (·.getUsedConstants)).getD #[]
  return decls.qsort fun a b => a.1.lt b.1

/--
What other modules see of `name`: `none` if it is not exported, and otherwise whether its value is
exported.
-/
def exportedForm (env : Environment) (name : Name) : Option Bool :=
  ((env.setExporting true).find? name).map (·.value?.isSome)

/-- The equation lemmas of `decl`, with their types and `defeq` tags, as a later file sees them. -/
def eqnsOf (decl : Name) : MetaM (Array (Name × Expr × Bool × Bool)) := do
  let eqns := (← observing? (Meta.getEqnsFor? decl)).join.getD #[]
  let unfold? := (← observing? (Meta.getUnfoldEqnFor? decl (nonRec := true))).join
  (eqns ++ unfold?.toArray).mapM fun eqn => do
    let env ← getEnv
    let type := (← getConstInfo eqn).type
    return (eqn, type, defeqAttr.hasTag env eqn, backwardDefeqAttr.hasTag env eqn)

/-- Runs `act` in the environment `env`. The state is restored at the end. -/
def runInEnv {α : Type} (env : Environment) (act : MetaM α) : CommandElabM α := do
  let saved ← get
  try
    modify ({ · with env := env })
    liftCoreM act.run'
  finally
    set saved

/--
What the environment extensions store for the files that import the current one.

We leave out the options for the equation lemmas: see the implementation notes in the module
documentation.
-/
def storedData (env : Environment) :
    BaseIO (Array (Name × OLeanEntries (Array EnvExtensionEntry))) := do
  let mut data := #[]
  for ext in ← persistentEnvExtensionsRef.get do
    if ext.name == ``Meta.eqnOptionsExt then continue
    -- `Lean.mkModuleData` reads the states in the same way.
    let mode := match ext.toEnvExtension.asyncMode with
      | .async _ => .sync
      | mode => mode
    data := data.push (ext.name, ext.exportEntriesFn env (ext.getState (asyncMode := mode) env))
  return data

/-- Implementation of `sameObject`. -/
unsafe def sameObjectUnsafe {α : Type} (a b : α) : Bool :=
  let (a, b) := ShareCommon.shareCommon (a, b)
  ptrAddrUnsafe a == ptrAddrUnsafe b

/--
Are `a` and `b` structurally equal? This works on data of any type, such as the entries of an
environment extension. It may return `false` on equal data that contains functions.
-/
@[implemented_by sameObjectUnsafe]
opaque sameObject {α : Type} (a b : α) : Bool

/--
The differences between `env₁` and `env₂`, two ways to extend `old`. Each one says what is the case
in `env₂`, but not in `env₁`. See the module documentation for what is compared.
-/
def differences (old env₁ env₂ : Environment) : CommandElabM (Array String) := do
  let show' (name : Name) := s!"`{privateToUserName name}`"
  let decls := newDecls old env₁
  let mut diffs := #[]
  for (name, info₁) in decls do
    let some info₂ := env₂.constants.find? name
      | diffs := diffs.push s!"there is no {show' name}"
        continue
    if info₁.type != info₂.type || info₁.levelParams != info₂.levelParams then
      diffs := diffs.push s!"the type of {show' name} is different"
    if info₁.value? != info₂.value? || info₁.isTheorem != info₂.isTheorem then
      diffs := diffs.push s!"the value of {show' name} is different"
    match exportedForm env₁ name, exportedForm env₂ name with
    | some _, none => diffs := diffs.push s!"{show' name} is not visible in other modules"
    | none, some _ => diffs := diffs.push s!"{show' name} is visible in other modules"
    | some true, some false =>
      diffs := diffs.push s!"the value of {show' name} is not visible in other modules"
    | some false, some true =>
      diffs := diffs.push s!"the value of {show' name} is visible in other modules"
    | _, _ => pure ()
    for (attr, attrName) in [(defeqAttr, "defeq"), (backwardDefeqAttr, "backward_defeq")] do
      match attr.hasTag env₁ name, attr.hasTag env₂ name with
      | true, false => diffs := diffs.push s!"{show' name} does not have the `{attrName}` tag"
      | false, true => diffs := diffs.push s!"{show' name} has the `{attrName}` tag"
      | _, _ => pure ()
  for (name, _) in newDecls old env₂ do
    unless env₁.constants.contains name do diffs := diffs.push s!"there is also {show' name}"
  -- If the declarations are different, then the rest usually is as well: this is not informative.
  unless diffs.isEmpty do return diffs
  let defs := decls.filterMap fun (name, info) => if info.isTheorem then none else some name
  let eqns₁ ← runInEnv env₁ <| defs.mapM eqnsOf
  let eqns₂ ← runInEnv env₂ <| defs.mapM eqnsOf
  for name in defs, eqns in eqns₁.zip eqns₂ do
    if eqns.1 != eqns.2 then
      diffs := diffs.push s!"the equation lemmas of {show' name} are different"
  for (name, data₁) in ← storedData env₁, (_, data₂) in ← storedData env₂ do
    unless sameObject data₁ data₂ do diffs := diffs.push s!"the data in `{name}` is different"
  return diffs

@[inherit_doc linter.unnecessarySetOptionIn]
def unnecessarySetOptionInLinter : Linter where run stx := do
  unless stx.isOfKind ``Parser.Command.in do return
  if (← getOptions).getBool inTrial then return
  let (enabled, tryHarder, heartbeats) ← withSetOptionIn (fun _ => do
    let opts ← getLinterOptions
    return (getLinterValue linter.unnecessarySetOptionIn opts,
      getLinterValue linter.unnecessarySetOptionIn.tryHarder opts,
      getLinterValue linter.unnecessarySetOptionIn.heartbeats opts)) stx
  unless enabled || tryHarder do return
  if (← get).messages.hasErrors then return
  let (layers, cmd) := splitIn stx
  unless testedKinds.contains cmd.getKind do return
  let some prevStates := (← get).prevLinterStates | return
  let some env := envAfter.prevState prevStates.get | return
  -- All layers, except for the ones that do nothing.
  let mut kept := layers
  -- The outcome with the layers in `kept`, computed only when it is needed.
  let mut current? : Option Outcome := none
  for layer in layers do
    unless layer[0].isOfKind ``Parser.Command.set_option do continue
    let opt := layer[0][1].getId.eraseMacroScopes
    unless ← isTested opt heartbeats do continue
    if ← hasComment layer then continue
    let some start := layer.getPos? | continue
    let some stop := layer[2].getPos? | continue
    let silencesLinter := opt.getRoot == `linter && layer[0][3] matches .atom _ "false"
    let setOpts : Options → Options :=
      if silencesLinter then fun opts => opts.setBool opt true else id
    let rest := kept.filter (·.getPos? != some start)
    -- Usually the option is needed and the linter stops here, after a single elaboration.
    let bare := eraseAttributes cmd
    if bare != cmd then
      if (← elabFrom env setOpts (joinIn rest bare) (lint := false)).failed then continue
    let trial ← elabFrom env setOpts (joinIn rest cmd)
    if trial.failed then continue
    let current ← match current? with
      | some current => pure current
      | none => elabFrom env id (joinIn kept cmd)
    current? := some current
    if current.failed then continue
    if trial.warnings.any fun warning => !current.warnings.contains warning then continue
    let diffs ← differences env current.env trial.env
    if diffs.isEmpty then
      kept := rest
      current? := some trial
    unless if diffs.isEmpty then enabled else tryHarder do continue
    let hint (msg : MessageData) := liftCoreM <| MessageData.hint msg #[{
      suggestion := ""
      span? := some (Syntax.ofRange { start := start, stop := stop })
      messageData? := some m!"(delete)"
      diffGranularity := .none
      toCodeActionTitle? := some fun _ => s!"Remove `set_option {opt}`"
    }]
    let ref := mkNullNode #[layer[0], layer[1]]
    -- We use a string, since the formatter could break the line inside the syntax.
    let removed := s!"`set_option {opt} {(layer[0][3].reprint.getD "").trimAscii} in`"
    if diffs.isEmpty then
      let reason := if silencesLinter then
          m!"the linter reports nothing on this command"
        else
          m!"the result is the same without it"
      logLint linter.unnecessarySetOptionIn ref
        m!"{removed} is unnecessary: {reason}.{← hint m!"Remove it."}"
    else
      let more := if 5 < diffs.size then #[s!"... and {diffs.size - 5} more"] else #[]
      let list := String.join ((diffs.take 5 ++ more).map ("\n* " ++ ·)).toList
      logLint linter.unnecessarySetOptionIn.tryHarder ref
        m!"{removed} may be unnecessary, but it changes something. Without it, there are no \
        errors or new warnings on this command, but{list}\
        {← hint m!"If nothing relies on this, then remove it."}"

initialize addLinter unnecessarySetOptionInLinter

end UnnecessarySetOptionIn

end Mathlib.Linter
