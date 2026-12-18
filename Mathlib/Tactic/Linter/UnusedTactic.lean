/-
Copyright (c) 2024 Damiano Testa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damiano Testa
-/
module

public meta import Lean.Elab.InfoTree.Util
public meta import Lean.Parser.Syntax
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep
public import Batteries.Tactic.Unreachable

meta import Mathlib.Util.VersoRoles

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The unused tactic linter

The unused linter makes sure that every tactic call actually changes _something_.

The inner workings of the linter are as follows.

The linter inspects the goals before and after each tactic execution.
If they are not identical, the linter is happy.
If they are identical, then the linter checks if the tactic is whitelisted.
Possible reason for whitelisting are

* tactics that emit messages, such as `extract_goal` or `says`;
* tactics that are in place to assert something, such as `guard`;
* tactics that allow to work on a specific goal, such as `on_goal`;
* "flow control" tactics, such as `success_if_fail` and related.

## Special cases

- `try`: the only thing `try` does is to do nothing if the inner tactic throws an error.
  So, to check that `try` was used, we check that the goals did not change.
- `<;>`/`all_goals`/`any_goals`: if there is exactly 1 goal, then these are redundant.
  If there are no goals, then these could in principle not be redundant,
  but we lint against such cases as well.
  We also warn if `any_goals` can be replaced with `all_goals`, or with `on_goal n =>`.
- `t <;> [t1; t2; ...]`: padding `skip`s (to match the number of goals) are considered used.

## Notable exclusions

* The tactic does not check the discharger for `linear_combination`,
  but checks `linear_combination` itself.
  The main reason is that `skip` is a common discharger tactic and the linter would
  then always fail whenever the user explicitly chose to pass `skip` as a discharger tactic.

## Implementation notes

Yet another linter copied from the `unreachableTactic` linter!
-/

meta section

open Lean Elab Std Linter

namespace Mathlib.Linter

/--
The unused tactic linter makes sure that every tactic call actually changes _something_.
It has special support for tactics `<;>`, `try`, `all_goals` and `any_goals`.
-/
public register_option linter.unusedTactic : Bool := {
  defValue := true
  descr := "enable the unused tactic linter"
}

namespace UnusedTactic

/--
`Parser`s/tactics allowed to not change the tactic state.
This can be increased dynamically, using `allow_unused_tactic` or `local allow_unused_tactic`.
-/
def initialAllowedUnusedTactics : Std.HashSet SyntaxNodeKind :=
  .ofArray #[
    `«tactic#adaptation_note_»,
    `tacticSleep_heartbeats_,
    ``Lean.Parser.Tactic.show,
    ``Lean.Parser.Tactic.Conv.skip,
    `Batteries.Tactic.«tacticOn_goal_=>_»,
    `Mathlib.Tactic.change?,
    `Mathlib.Tactic.Says.says,
    `Mathlib.Tactic.tacticMatch_target_,
    `Mathlib.Tactic.«tacticRename_bvar_→__»,
    -- the following `SyntaxNodeKind`s play a role in silencing `test`s,
    ``Lean.Parser.Tactic.guardHyp,
    ``Lean.Parser.Tactic.guardHypConv,
    ``Lean.Parser.Tactic.guardTarget,
    ``Lean.Parser.Tactic.guardTargetConv,
    ``Lean.Parser.Tactic.failIfSuccess,
    ``Lean.Parser.Tactic.traceState,
    ``Lean.Parser.Tactic.Conv.convTrace_state,
    `Mathlib.Tactic.successIfFailWithMsg,
    `Mathlib.Tactic.failIfNoProgress,
    `Mathlib.Tactic.ExtractGoal.extractGoal,
  ]

/--
Defines the `allowedUnusedTacticExt` extension for adding a `HashSet` of `allowedUnusedTactic`s
to the environment.
-/
initialize allowedUnusedTacticExt :
    SimpleScopedEnvExtension SyntaxNodeKind (Std.HashSet SyntaxNodeKind) ←
  registerSimpleScopedEnvExtension {
    initial := initialAllowedUnusedTactics
    addEntry := .insert
  }

/--
`addAllowedUnusedTactic stxNodes` takes as input a `HashSet` of `SyntaxNodeKind`s and extends the
`allowedUnusedTacticExt` environment extension with its content.

These are tactics that the unused tactic linter will ignore, since they are expected to not change
the tactic state.

See the `allow_unused_tactic ids` command for dynamically extending the extension as a user-facing
command.
-/
def addAllowedUnusedTactic {m : Type → Type} [Monad m] [MonadEnv m]
    (stxNodes : Std.HashSet SyntaxNodeKind) :
    m Unit :=
  stxNodes.foldM (init := ()) fun _ d => modifyEnv (allowedUnusedTacticExt.addEntry · d)

/--
`allow_unused_tactic` takes as input a space-separated list of identifiers.
These identifiers are then allowed by the unused tactic linter:
even if these tactics do not modify goals, there will be no warning emitted.

Note: for this to work, these identifiers should be the `SyntaxNodeKind` of each tactic.

For instance, you can allow the `done` and `skip` tactics using
```code lean
allow_unused_tactic Lean.Parser.Tactic.done Lean.Parser.Tactic.skip
```

This change is global and persistent across imports. For a file-local or scoped change, use
`local allow_unused_tactic` or `scoped allow_unused_tactic`, respectively.

The command `#show_kind tac` may help to find the `SyntaxNodeKind`.
-/
elab (name := allowUnusedTactic) attrKind:attrKind "allow_unused_tactic"
    ppSpace colGt ids:ident* : command => do
  let ids ← Command.liftCoreM do ids.mapM fun id ↦ do
    try
      realizeGlobalConstNoOverload id
    catch e =>
      throwErrorAt id m!"{e.toMessageData}\n\
        The command `#show_kind {id}` may help to find the correct `SyntaxNodeKind`."
  let attrKind ← liftMacroM <| toAttributeKind attrKind
  for id in ids do
    allowedUnusedTacticExt.add id attrKind
    if attrKind != .local then
      if (← getEnv).isImportedConst id then
        recordIndirectModUse "allow_unused_tactic" id

/-- `#allow_unused_tactic` is deprecated in favour of `allow_unused_tactic` -/
syntax (name := hashStx) "#allow_unused_tactic" ("!")? ppSpace colGt ident* : command

macro_rules
| `(command| #allow_unused_tactic $ids) => `(command| local allow_unused_tactic $ids)
| `(command| #allow_unused_tactic ! $ids) => `(command| allow_unused_tactic $ids)

deprecated_syntax hashStx "use `allow_usused_tactic` instead of `#allow_unused_tactic"
  (since := "2026-08-07")

/--
`#show_kind tac` takes as input the syntax of a tactic and returns the `SyntaxNodeKind`
at the head of the tactic syntax tree.

The input syntax needs to parse, though it can be _extremely_ elided.
For instance, to see the `SyntaxNodeKind` of the `refine` tactic, you could use
```code lean
#show_kind refine _
```
The trailing underscore `_` makes the syntax valid, since `refine` expects something else.
-/
elab "#show_kind " stx:tactic : command =>
  logInfoAt stx m!"The `{.ofConstName ``SyntaxNodeKind}` is `{stx.raw.getKind}`."

/--
A list of blocklisted syntax kinds, which are expected to have subterms that contain
unused tactics.
-/
initialize ignoreTacticKindsRef : IO.Ref NameHashSet ←
  IO.mkRef <| .ofArray #[
    `Mathlib.Tactic.Says.says,
    ``Parser.Term.binderTactic,
    ``Lean.Parser.Term.dynamicQuot,
    ``Lean.Parser.Tactic.quotSeq,
    ``Lean.Parser.Tactic.tacticStop_,
    ``Lean.Parser.Command.notation,
    ``Lean.Parser.Command.mixfix,
    ``Lean.Parser.Tactic.discharger,
    ``Lean.Parser.Command.registerTryTactic,
    `Mathlib.Tactic.Hint.registerHintStx,
    `Mathlib.Tactic.LinearCombination.linearCombination,
    `Aesop.Frontend.Parser.addRules,
    `Aesop.Frontend.Parser.aesopTactic,
    `Aesop.Frontend.Parser.aesopTactic?,
    ``Mathlib.Linter.UnusedTactic.«command#show_kind_»,
    -- the following `SyntaxNodeKind`s play a role in silencing `test`s
    ``Lean.Parser.Tactic.failIfSuccess,
    `Mathlib.Tactic.successIfFailWithMsg,
    `Mathlib.Tactic.failIfNoProgress
  ]

/-- Is this a syntax kind that contains intentionally unused tactic subterms? -/
public def isIgnoreTacticKind (ignoreTacticKinds : NameHashSet) (k : SyntaxNodeKind) : Bool :=
  k matches .str _ "quot" ||
  ignoreTacticKinds.contains k

/--
Adds a new syntax kind whose children will be ignored by the `unusedTactic` linter.
This should be called from an `initialize` block.
-/
public def addIgnoreTacticKind (kind : SyntaxNodeKind) : BaseIO Unit :=
  ignoreTacticKindsRef.modify (·.insert kind)

/-- Accumulates the set of all `tactic` and `conv` syntaxes.
This includes `<;>` but excludes all other tactics whose syntax is atomic, such as `;`.
This also excludes terminal `· tacs` syntax that follows another `· tacs`.
-/
partial def getTactics (ignoreTacticKinds : NameHashSet)
    (tactics convs : Parser.SyntaxNodeKindSet) (stx : Syntax) :
    StateRefT (Std.HashMap Syntax.Range (Syntax × Option MessageData)) BaseIO Unit := do
  if let .node _ k args := stx then
    if !isIgnoreTacticKind ignoreTacticKinds k then
      args.forM (getTactics ignoreTacticKinds tactics convs)
    if tactics.contains k || convs.contains k then
      if let some r := stx.getRange? true then
        modify (·.insert r (stx, none))
      -- The `<;>` syntax is an atom, so to add it we special case it.
      if k == ``Lean.Parser.Tactic.«tactic_<;>_» || k == ``Lean.Parser.Tactic.Conv.«conv_<;>_» then
        if let some arg := args[1]? then
          if let some r := arg.getRange? true then
            modify (·.insert r (arg, none))
    else
      -- To allow terminal `· tacs` following other `· tacs`, remove them from the result.
      if k == ``Lean.Parser.Tactic.tacticSeq1Indented then
        if let .node _ _ tacs := stx[0] then
          if h : 3 ≤ tacs.size then
            let n := (tacs.size - 1) / 2
            if 2 ≤ n && tacs[2 * n].isOfKind ``cdot
              && tacs[2 * n - 2].isOfKind ``cdot then
              if let some r := tacs[n * 2].getRange? then
                modify (·.erase r)

/-- `getNames mctx` extracts the names of all the local declarations implied by the
`MetavarContext` `mctx`. -/
@[deprecated "This was only used for the `swap_var` special case, which is now deprecated."
  (since := "2026-12-03")]
def getNames (mctx : MetavarContext) : List Name :=
  let lcts := mctx.decls.toList.map (MetavarDecl.lctx ∘ Prod.snd)
  let locDecls := (lcts.map (PersistentArray.toList ∘ LocalContext.decls)).flatten.reduceOption
  locDecls.map LocalDecl.userName

/--
For each `TacticInfo` in the info tree that corresponds to a tactic syntax:

* If the tactic is used, erase it from the set of tactics.
* If the tactic is unused, add a message to this tactic, if it doesn't have a message already.
-/
def eraseUsedTactics (exceptions : Std.HashSet SyntaxNodeKind)
    (trees : PersistentArray InfoTree)
    (tactics convs : Parser.SyntaxNodeKindSet)
    (map : Std.HashMap Syntax.Range (Syntax × Option MessageData)) :
    Std.HashMap Syntax.Range (Syntax × Option MessageData) :=
  trees.foldl (init := map) <| InfoTree.foldInfo fun _ i ranges => Id.run do
    let .ofTacticInfo i := i | return ranges
    let stx := i.stx
    let some r := stx.getRange? true | return ranges
    let withMsg (msg : MessageData) (stx? : Option Syntax := none) :=
      ranges.modify r fun | (stx, none) => (stx?.getD stx, msg) | x => x
    match stx with
    | .atom _ "<;>" =>
      -- Bespoke check for `<;>`: if it generates at most 1 goal, we consider it unused.
      match i.goalsAfter with
      | [] => return withMsg m!"`<;>` can be removed"
      | [_] => return withMsg m!"`<;>` can be replaced with `;`"
      | _ => return ranges.erase r
    | .node _ kind args =>
      unless tactics.contains kind || convs.contains kind do return ranges
      -- if the tactic is allowed to not change the goals
      if exceptions.contains kind then
        return ranges.erase r
      if i.goalsBefore.isEmpty then
        return withMsg m!"there are no goals left for `{stx}`"
      match kind with
      | ``Lean.cdot =>
        -- `· tacs`/`focus tacs`/`{ tacs }` is unused if it successfully closes the one remaining goal.
        -- Unfortunately, it is impossible to tell whether the tactic failed,
        -- so we also lint agains tactic failures.
        if i.goalsBefore matches [_] then
          let dot := if let .atom _ s := stx[0][0] then s else "·"
          return withMsg s!"`{dot}` can be removed.\n\
            In case `{dot}` follows `<;>`, you might have to use `all_goals` instead of `<;>`.\n\
            In case the goal wasn't closed, `{dot}` may still be necessary" stx[0]
      | ``Lean.Parser.Tactic.focus =>
        if i.goalsBefore matches [_] then
          return withMsg "`focus` can be removed"
      | ``Lean.Parser.Tactic.tacticSeqBracketed =>
        if i.goalsBefore matches [_] then
          return withMsg "the `{}` brackets can be removed or replaced with `()` brackets.\n\
          In case the goal wasn't closed, the brackets may still be necessary"
      | ``Lean.Parser.Tactic.tacticTry_ =>
        -- `try` is unused if the inner tactic succeeded.
        if i.goalsAfter != i.goalsBefore then
          return withMsg "`try` can be removed" stx[0]
      | ``Lean.Parser.Tactic.allGoals =>
        -- `all_goals` is unused if it acts on 1 goal.
        if i.goalsBefore matches [_] then
          return withMsg m!"`all_goals` can be removed" stx[0]
      | ``Lean.Parser.Tactic.anyGoals =>
        -- `any_goals` is unused if it acts on 1 goal,
        -- or if the inner tactic succeeded on all goals, or on at most one goal.
        if i.goalsBefore matches [_] then
          return withMsg "`any_goals` can be removed" stx[0]
        let touched := i.goalsBefore.filter (!i.goalsAfter.contains ·)
        if touched == i.goalsBefore then
          return withMsg "`any_goals` can be replaced with `all_goals`" stx[0]
        else if touched.isEmpty then
          return withMsg m!"`any_goals` failed on each goal" stx[0]
        else if let [goal] := touched then
          let n := i.goalsBefore.idxOf goal + 1
          return withMsg m!"`any_goals` can be replaced with `on_goal {n} =>`"
      | `Batteries.Tactic.seq_focus =>
        -- In `t <;> [t1; t2; ...]`, padding `skip`s are used.
        -- A padding `skip` is always a direct element of the bracketed list,
        -- which is the fourth child of the `seq_focus` node.
        let ranges := ranges.erase r
        let some list := args[3]? | return ranges
        let .node _ _ elems := list | return ranges
        return elems.foldl (fun ranges el =>
          if el.getKind == ``Lean.Parser.Tactic.skip then
            if let some r' := el.getRange? true then ranges.erase r' else ranges
          else ranges) ranges
      | _ =>
        -- The tactic is unused if the goals stay the same.
        if i.goalsAfter == i.goalsBefore then
          return withMsg m!"`{stx}` does not change the goal"
      return ranges.erase r
    | _ => return ranges

/-- The main entry point to the unused tactic linter. -/
def unusedTacticLinter : Linter where run := withSetOptionIn fun stx => do
  unless getLinterValue linter.unusedTactic (← getLinterOptions) && (← getInfoState).enabled do
    return
  if (← get).messages.hasErrors then
    return
  let env ← getEnv
  let cats := (Parser.parserExtension.getState env).categories
  -- These lookups may fail when the linter is run in a fresh, empty environment
  let some tactics := Parser.ParserCategory.kinds <$> cats.find? `tactic
    | return
  -- Most parsers create syntax nodes with their own name, but the `nestedTactic` parser creates
  -- `tacticSeqBracketed` syntax nodes, so we have to add this to the set manually.
  let tactics := tactics.insert ``Lean.Parser.Tactic.tacticSeqBracketed
  let some convs := Parser.ParserCategory.kinds <$> cats.find? `conv
    | return
  let trees ← getInfoTrees
  let exceptions := allowedUnusedTacticExt.getState env
  let (_, map) ← (getTactics (← ignoreTacticKindsRef.get) tactics convs stx).run {}
  let map := eraseUsedTactics exceptions trees tactics convs map
  let unused := map.toArray
  let key (r : Lean.Syntax.Range) := (r.start.byteIdx, (-r.stop.byteIdx : Int))
  let mut last : Lean.Syntax.Range := ⟨0, 0⟩
  for (r, stx, msg?) in let _ := @lexOrd; let _ := @ltOfOrd.{0}; unused.qsort (key ·.1 < key ·.1) do
    if stx.getKind ∈ [``Batteries.Tactic.unreachable, ``Batteries.Tactic.unreachableConv] then
      continue
    if last.start ≤ r.start && r.stop ≤ last.stop then continue
    let msg := msg?.getD m!"`{stx}` is never executed"
    Linter.logLint linter.unusedTactic stx m!"Unused tactic linter: {msg}."
    last := r

initialize addLinter unusedTacticLinter
