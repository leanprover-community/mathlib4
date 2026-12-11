/-
Copyright (c) 2026 Aditya Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Menon
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Meta.Tactic.TryThis
public meta import Lean.Parser.Term
public meta import Mathlib.Lean.Linter
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep

/-!
# Linter for trailing `_` placeholders

When a function application ends with at least
`linter.style.ellipsisPlaceholders.minTrailingHoles` consecutive `_` placeholders
(default: `5`), the linter suggests replacing them with `..`.

For example, `foo 1 _ _ _ _ _` becomes `foo 1 ..`.

Applications written with `@` are ignored, because `@f ..` also fills implicit arguments.
A run is reported only when `..` inserts exactly those explicit arguments, so a shorter
prefix such as `f _ _ _ _ _` is left alone when `f` takes further arguments.
Only anonymous `_` holes count. A run containing `?_` or a typed hole `(_ : T)` is left alone,
since `..` does not substitute for those.

`..` that stands for 0 or 1 holes is a separate linter.
-/

meta section

open Lean Elab Command Linter Meta

namespace Mathlib.Linter

/-- Enable the trailing-ellipsis linter. -/
public register_option linter.style.ellipsisPlaceholders : Bool := {
  defValue := false
  descr := "enable the ellipsisPlaceholders linter"
}

/-- Minimum trailing `_` count before suggesting `..` (inclusive lower bound; `5` means `≥ 5`). -/
public register_option linter.style.ellipsisPlaceholders.minTrailingHoles : Nat := {
  defValue := 5
  descr := "minimum trailing `_` count (≥) before suggesting `..` in function applications"
}

namespace Style.ellipsisPlaceholders

/-!
### Syntax analysis
-/

/-- Parsed application meeting the configured trailing-hole threshold. -/
private structure AppCandidate where
  stx : Syntax
  fn : Syntax
  args : Array Syntax
  trailingHoles : Nat

private def isNamedArg (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.namedArgument

private def isSyntheticHole (stx : Syntax) : Bool :=
  stx.isOfKind ``Lean.Parser.Term.syntheticHole

/-- Whether syntax is an `_` placeholder, optionally through parentheses. -/
private partial def isHoleLike (stx : Syntax) (allowParen : Bool := true) : Bool :=
  if isNamedArg stx then
    false
  else if stx.isOfKind ``Lean.Parser.Term.hole then
    true
  else if stx.isOfKind ``Lean.Parser.Term.typeAscription then
    stx.getNumArgs > 1 && isHoleLike stx[1] allowParen
  else if allowParen && stx.isOfKind ``Lean.Parser.Term.paren then
    stx.getNumArgs > 1 && isHoleLike stx[1] allowParen
  else
    false

private abbrev isHoleArg (stx : Syntax) : Bool :=
  isHoleLike stx true

/-- Whether syntax is a typed hole `(_ : T)` (possibly parenthesized). -/
private partial def isTypedHoleArg (stx : Syntax) : Bool :=
  if stx.isOfKind ``Lean.Parser.Term.typeAscription then
    stx.getNumArgs > 1 && (stx[1].isOfKind ``Lean.Parser.Term.hole ||
      (stx[1].isOfKind ``Lean.Parser.Term.paren && stx[1].getNumArgs > 1 &&
        stx[1][1].isOfKind ``Lean.Parser.Term.hole))
  else if stx.isOfKind ``Lean.Parser.Term.paren && stx.getNumArgs > 1 then
    isTypedHoleArg stx[1]
  else
    false

private structure AppArgAnalysis where
  trailingHoles : Nat
  hasSyntheticInSuffix : Bool
  hasTypedHoleInSuffix : Bool

/-- Count trailing plain `_` holes and detect `?_` anywhere in the hole suffix. -/
private def analyzeAppArgs (args : Array Syntax) : AppArgAnalysis :=
  let trailingHoles :=
    let rec count (i acc : Nat) : Nat :=
      if i > 0 then
        let j := i - 1
        if h : j < args.size then
          if isHoleArg args[j] then count j (acc + 1) else acc
        else acc
      else acc
    count args.size 0
  let suffixStart :=
    let rec walkSuffix (i : Nat) : Nat :=
      if i > 0 then
        let j := i - 1
        if h : j < args.size then
          if isHoleArg args[j] || isSyntheticHole args[j] then walkSuffix j else i
        else 0
      else 0
    walkSuffix args.size
  let hasSyntheticInSuffix :=
    let rec anySynthetic (i : Nat) : Bool :=
      if h : i < args.size then
        isSyntheticHole args[i] || anySynthetic (i + 1)
      else
        false
    anySynthetic suffixStart
  let hasTypedHoleInSuffix :=
    let rec anyTyped (i : Nat) : Bool :=
      if i > 0 then
        let j := i - 1
        if h : j < args.size then
          if isHoleArg args[j] then
            isTypedHoleArg args[j] || anyTyped j
          else
            false
        else
          false
      else
        false
    anyTyped args.size
  { trailingHoles, hasSyntheticInSuffix, hasTypedHoleInSuffix }

private def splitAppArgs (rawArgs : Array Syntax) : Array Syntax × Bool :=
  if rawArgs.isEmpty then
    (rawArgs, false)
  else if rawArgs.back!.isOfKind ``Lean.Parser.Term.ellipsis then
    (rawArgs.pop, true)
  else
    (rawArgs, false)

/-- `@f` and `(@f)`. `@f ..` fills implicits, so those applications are not rewritten. -/
private partial def isExplicit (stx : Syntax) : Bool :=
  if stx.isOfKind ``Lean.Parser.Term.paren && stx.getNumArgs > 1 then
    isExplicit stx[1]
  else if stx.getKind == nullKind && stx.getNumArgs == 1 then
    isExplicit stx[0]
  else
    stx.isOfKind ``Lean.Parser.Term.explicit

private def analyzeApp? (stx : Syntax) (minTrailingHoles : Nat) : Option AppCandidate :=
  if !stx.isOfKind ``Lean.Parser.Term.app then
    none
  else if stx.getNumArgs < 2 then
    none
  else if isExplicit stx[0] then
    none
  else
    let rawArgs := stx[1].getArgs
    let (args, hasEllipsis) := splitAppArgs rawArgs
    if hasEllipsis then
      none
    else
      let analysis := analyzeAppArgs args
      if analysis.hasSyntheticInSuffix || analysis.hasTypedHoleInSuffix ||
          analysis.trailingHoles < minTrailingHoles then
        none
      else
        some { stx, fn := stx[0], args, trailingHoles := analysis.trailingHoles }

/-- Syntax that contains terms which are not function applications in the current file. -/
private def skippedContextKinds : Array SyntaxNodeKind := #[
  ``Lean.Parser.Term.namedPattern,
  ``Lean.Parser.Term.attributes,
  ``Lean.Parser.Term.quot,
  ``Lean.Parser.Term.precheckedQuot,
  ``Lean.Parser.Term.dynamicQuot,
  ``Lean.Parser.Command.quot,
  ``Lean.Parser.Tactic.quot,
  ``Lean.Parser.Tactic.quotSeq]

private def markerBeforeTermKind (k : SyntaxNodeKind) : Option String :=
  if k == ``Lean.Parser.Term.matchAlt || k == ``Lean.Parser.Term.matchAltExpr then
    some "=>"
  else if k == ``Lean.Parser.Term.letDecl || k == ``Lean.Parser.Term.letIdDecl ||
      k == ``Lean.Parser.Term.letPatDecl then
    some ":="
  else if k == ``Lean.Parser.Term.fun then
    some "=>"
  else
    none

/-- Traverse command syntax, skipping patterns, quotations, and other non-term regions. -/
private partial def collectApps (stx : Syntax) (minTrailingHoles : Nat) : Array AppCandidate :=
  go stx #[] true
where
  go (stx : Syntax) (acc : Array AppCandidate) (inTerm : Bool) : Array AppCandidate :=
    let acc :=
      if inTerm then
        match analyzeApp? stx minTrailingHoles with
        | some c => acc.push c
        | none => acc
      else
        acc
    match stx with
    | .node _ k args =>
      if skippedContextKinds.contains k then
        args.foldl (fun a s => go s a false) acc
      else if let some marker := markerBeforeTermKind k then
        goUntilMarker args acc marker
      else
        args.foldl (fun a s => go s a inTerm) acc
    | _ => acc

  goUntilMarker (args : Array Syntax) (acc : Array AppCandidate) (marker : String) :
      Array AppCandidate :=
    let rec loop (i : Nat) (acc : Array AppCandidate) (inTerm : Bool) : Array AppCandidate :=
      if h : i < args.size then
        let arg := args[i]
        if arg.isAtom && arg.getAtomVal == marker then
          loop (i + 1) acc true
        else
          loop (i + 1) (go arg acc inTerm) inTerm
      else
        acc
    loop 0 acc false

/-- `true` when the command source contains `_`. Commands without one cannot match. -/
private def sourceHasHole (stx : Syntax) : CommandElabM Bool := do
  let some range := stx.getRange? | return true
  let text := (← getFileMap).source
  let slice : Substring.Raw := { str := text, startPos := range.start, stopPos := range.stop }
  return slice.any (· == '_')

private def mkEllipsis (info : SourceInfo) : Syntax :=
  mkNode ``Lean.Parser.Term.ellipsis #[Syntax.atom info ".."]

private def rewriteApp (c : AppCandidate) : Syntax :=
  let info := c.stx.getHeadInfo
  let newArgs := c.args.take (c.args.size - c.trailingHoles) |>.push (mkEllipsis info)
  mkNode ``Lean.Parser.Term.app #[c.fn, mkNullNode newArgs]

/-- `x.f` has already supplied `x`. That argument is not in the argument list. -/
private def funLeading (fn : Syntax) : Nat :=
  if fn.isOfKind ``Lean.Parser.Term.proj then 1 else 0

/-- Arguments supplied before the trailing hole run: positional count, and names from `(`x := e`)`. -/
private def suppliedPrefix (c : AppCandidate) : Nat × List Name :=
  let supplied := c.args.take (c.args.size - c.trailingHoles)
  supplied.foldl (init := (0, [])) fun (n, names) arg =>
    if arg.isOfKind ``Lean.Parser.Term.namedArgument && arg.getNumArgs > 1 then
      (n, arg[1].getId.eraseMacroScopes :: names)
    else
      (n + 1, names)

private partial def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

/-- How many explicit `_`s `..` inserts after `positional` arguments and the `named` bindings.
`none` if the function type is stuck. -/
private def countEllipsisHoles (fType : Expr) (positional : Nat) (named : List Name) :
    MetaM (Option Nat) := do
  go 256 positional named 0 fType
where
  go (fuel positional : Nat) (named : List Name) (holes : Nat) (fType : Expr) :
      MetaM (Option Nat) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let fType ← whnf (← instantiateMVars fType)
      match fType with
      | .forallE binderName paramType body bi =>
        let bname := binderName.eraseMacroScopes
        if named.contains bname then
          let arg ← mkFreshExprMVar paramType
          go fuel positional (named.erase bname) holes (body.instantiate1 arg)
        else if bi.isStrictImplicit && positional == 0 && named.isEmpty then
          return some holes
        else if !bi.isExplicit then
          let arg ← mkFreshExprMVar paramType
          go fuel positional named holes (body.instantiate1 arg)
        else if positional > 0 then
          let arg ← mkFreshExprMVar paramType
          go fuel (positional - 1) named holes (body.instantiate1 arg)
        else if paramType.isOptParam || paramType.isAutoParam then
          let arg ← mkFreshExprMVar paramType
          go fuel 0 named holes (body.instantiate1 arg)
        else
          let arg ← mkFreshExprMVar paramType
          go fuel 0 named (holes + 1) (body.instantiate1 arg)
      | _ =>
        if positional > 0 || !named.isEmpty then
          return none
        else if fType.isMVar || (stripMData fType).getAppFn.isMVar then
          return none
        else
          return some holes

private def syntaxMatches (a b : Syntax) : Bool :=
  a == b ||
    match a.getRange?, b.getRange? with
    | some ra, some rb => ra == rb
    | _, _ => false

private def collectSnaps (tree : InfoTree) : Array (ContextInfo × TermInfo) :=
  tree.foldInfo (init := #[]) fun ctx info acc =>
    match info with
    | .ofTermInfo ti => acc.push (ctx, ti)
    | _ => acc

/-- `true` when every elaboration of `c` says `..` inserts exactly `c.trailingHoles` arguments. -/
private def ellipsisMatches (snaps : Array (ContextInfo × TermInfo)) (c : AppCandidate) :
    CommandElabM Bool := do
  let (positional, named) := suppliedPrefix c
  let positional := positional + funLeading c.fn
  let mut saw := false
  for (ctx, ti) in snaps do
    unless syntaxMatches ti.stx c.stx do
      continue
    saw := true
    let counted ←
      match ← liftIO (ctx.runMetaM ti.lctx do
          withNewMCtxDepth do
            let app := stripMData (← instantiateMVars ti.expr)
            countEllipsisHoles (← inferType app.getAppFn) positional named).toBaseIO with
      | .ok n => pure n
      | .error _ => pure none
    match counted with
    | some n =>
      if n != c.trailingHoles then
        return false
    | none => return false
  return saw

private def warn (c : AppCandidate) : CommandElabM Unit := do
  Linter.logLint linter.style.ellipsisPlaceholders c.stx <|
    m!"Replace {c.trailingHoles} trailing `_` placeholders with `..`."
  liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion c.stx
    { suggestion := .tsyntax (kind := `term) ⟨rewriteApp c⟩ } (origSpan? := c.stx)

@[inherit_doc linter.style.ellipsisPlaceholders]
def ellipsisPlaceholdersLinter : Linter where
  run := whenLinterActivated linter.style.ellipsisPlaceholders fun stx => do
    let minTrailingHoles := linter.style.ellipsisPlaceholders.minTrailingHoles.get (← getOptions)
    if minTrailingHoles == 0 then
      return
    unless ← sourceHasHole stx do
      return
    let candidates := collectApps stx minTrailingHoles
    if candidates.isEmpty then
      return
    let mut snaps : Array (ContextInfo × TermInfo) := #[]
    for tree in ← getInfoTrees do
      snaps := snaps ++ collectSnaps tree
    for c in candidates do
      if ← ellipsisMatches snaps c then
        warn c

initialize addLinter ellipsisPlaceholdersLinter

end Style.ellipsisPlaceholders

end Mathlib.Linter
