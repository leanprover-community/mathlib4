/-
Copyright (c) 2026 Aditya Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Menon
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Term
public meta import Lean.Meta.Tactic.TryThis
public meta import Mathlib.Lean.ContextInfo
public meta import Mathlib.Lean.Elab.InfoTree
public meta import Mathlib.Lean.Linter
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep
public meta import Lean.Parser.Term

/-!
# Linter for trailing `_` placeholders in function applications

When a function application ends with at least
`linter.style.ellipsisPlaceholders.minTrailingHoles` consecutive `_` placeholders
(default: `5`, i.e. `≥ 5`), the linter suggests replacing them with `..`.

For example, `foo 1 _ _ _ _ _` becomes `foo 1 ..`.

This is a **high-recall** finder: it only requires that the rewritten term elaborates at the
expected type. It deliberately does **not** reject partial applications, proof-body metavariable
sites, or function-valued codomains. False positives are expected to be rare enough to triage by
hand (or by rebuilding after a mass apply).

The Mathlib CI threshold starts at **5** trailing holes; it is expected to drop to **4** later via
the `minTrailingHoles` option. Suggestions of the form `@f ..` may still appear; some are fine and
some over-fill implicits, so treat them carefully.

This linter does **not** cover awkward 0- or 1-hole applications; that is left to a separate style
linter.

Only anonymous `_` holes count toward the trailing run. Synthetic holes `?_` are ignored for
counting, and any application whose suffix (after the last concrete argument) contains `?_` is
skipped entirely, since `..` does not reliably substitute for them.

Set `linter.style.ellipsisPlaceholders.trace` to log skipped sites during validation.
-/

meta section

open Lean Elab Command Linter Meta Term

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

/-- Log when a candidate is skipped after validation fails or throws. -/
public register_option linter.style.ellipsisPlaceholders.trace : Bool := {
  defValue := false
  descr := "trace ellipsisPlaceholders validation skips"
}

namespace Style.ellipsisPlaceholders

/-!
### Syntax analysis
-/

/-- Parsed application meeting the configured trailing-hole threshold. -/
structure AppCandidate where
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

private def analyzeApp? (stx : Syntax) (minTrailingHoles : Nat) : Option AppCandidate :=
  if !stx.isOfKind ``Lean.Parser.Term.app then
    none
  else if stx.getNumArgs < 2 then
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

private def skippedContextKinds : Array SyntaxNodeKind := #[
  ``Lean.Parser.Term.namedPattern,
  ``Lean.Parser.Term.attributes]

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

/-- Traverse command syntax, skipping patterns and other non-term regions. -/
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

private def candidateRangeKey (stx : Syntax) : Option (Nat × Nat) :=
  stx.getRange?.map fun r => (r.start.byteIdx, r.stop.byteIdx)

private def syntaxRangesMatch (a b : Syntax) : Bool :=
  match a.getRange?, b.getRange? with
  | some ra, some rb => ra == rb
  | _, _ => false

private def termInfoMatchesCandidate (ti : TermInfo) (c : AppCandidate) : Bool :=
  ti.stx == c.stx || syntaxRangesMatch c.stx ti.stx

/-!
### Validation (high recall)
-/

private def traceSkip (msg : MessageData) : CommandElabM Unit := do
  if linter.style.ellipsisPlaceholders.trace.get (← getOptions) then
    logInfo msg

/-- True when `replacement` elaborates at the expected type of `info`.

Deliberately does **not** require defeq with the original term, and does not reject partial
applications / function-valued codomains. Validation runs under `withNewMCtxDepth` so temporary
metavariables do not pollute the surrounding context.
-/
private def replacementElaborates (ctx : ContextInfo) (lctx : LocalContext) (info : TermInfo)
    (replacement : Syntax) : CommandElabM Bool := do
  try
    ctx.runMetaMWithMessages lctx do
      withNewMCtxDepth do
        let _ ← TermElabM.run' do
          withoutErrToSorry do
            withSynthesize do
              let expected ← match info.expectedType? with
                | some ty => instantiateMVars ty
                | none => inferType (← instantiateMVars info.expr)
              discard <| elabTermEnsuringType replacement expected
        return true
  catch e =>
    traceSkip m!"ellipsisPlaceholders: elaboration failed ({e.toMessageData})"
    return false

private def mkEllipsis (info : SourceInfo) : Syntax :=
  mkNode ``Lean.Parser.Term.ellipsis #[Syntax.atom info ".."]

private def rewriteApp (c : AppCandidate) : Syntax :=
  let info := c.stx.getHeadInfo
  let newArgs := c.args.take (c.args.size - c.trailingHoles) |>.push (mkEllipsis info)
  mkNode ``Lean.Parser.Term.app #[c.fn, mkNullNode newArgs]

private partial def replaceSyntax (root old new : Syntax) : Syntax :=
  if root == old || syntaxRangesMatch root old then
    new
  else
    match root with
    | .node info k args => .node info k (args.map fun arg => replaceSyntax arg old new)
    | _ => root

private def rewriteStopPos (stx : Syntax) : Nat :=
  stx.getRange?.map (·.stop.byteIdx) |>.getD 0

/-- Apply validated rewrites from right to left so ranges stay stable. -/
private def applyAllRewrites (stx : Syntax) (rewrites : Array (Syntax × Syntax)) : Syntax :=
  let rewrites := rewrites.qsort fun a b => rewriteStopPos a.1 > rewriteStopPos b.1
  rewrites.foldl (fun acc (old, new) => replaceSyntax acc old new) stx

private def foldInfoM {α m} [Monad m] (f : ContextInfo → Info → α → m α) (init : α) (t : InfoTree) :
    m α :=
  InfoTree.foldInfo (fun ctx i ma => do f ctx i (← ma)) (pure init) t

/-- Collect `(old, new)` rewrites that elaborate for a command. Requires info trees. -/
private def collectValidatedRewrites (cmdStx : Syntax) (minTrailingHoles : Nat) :
    CommandElabM (Array (Syntax × Syntax)) := do
  let candidates := collectApps cmdStx minTrailingHoles
  if candidates.isEmpty then
    return #[]
  let mut acc : Array (Syntax × Syntax) × Std.HashSet (Nat × Nat) := (#[], {})
  for tree in ← getInfoTrees do
    acc ← foldInfoM (fun ctx info acc => do
      let (rewrites, seen) := acc
      let .ofTermInfo ti := info | return acc
      let mut rewrites := rewrites
      let mut seen := seen
      for c in candidates do
        unless termInfoMatchesCandidate ti c do
          continue
        match candidateRangeKey c.stx with
        | none => continue
        | some key =>
          if seen.contains key then
            continue
          let some (lctx, _) := Info.getLCtx? info | continue
          let suggested := rewriteApp c
          unless ← replacementElaborates ctx lctx ti suggested do
            continue
          rewrites := rewrites.push (c.stx, suggested)
          seen := seen.insert key
      return (rewrites, seen)) acc tree
  return acc.1

/-- Re-elaborate a command after applying all validated rewrites; return an error if it fails. -/
private def validateCommandWithAllRewrites (cmdStx : Syntax) (minTrailingHoles : Nat) :
    CommandElabM (Option MessageData) := do
  let rewrites ← collectValidatedRewrites cmdStx minTrailingHoles
  if rewrites.isEmpty then
    return none
  let modified := applyAllRewrites cmdStx rewrites
  try
    elabCommand modified
    return none
  catch e =>
    return some e.toMessageData

/-!
### Linter driver
-/

private def tryLintCandidate (ctx : ContextInfo) (lctx : LocalContext) (ti : TermInfo)
    (c : AppCandidate) : CommandElabM Bool := do
  try
    let suggested := rewriteApp c
    unless ← replacementElaborates ctx lctx ti suggested do
      return false
    Linter.logLint linter.style.ellipsisPlaceholders c.stx <|
      m!"Replace {c.trailingHoles} trailing `_` placeholders with `..`."
    liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion c.stx
      { suggestion := .tsyntax (kind := `term) ⟨suggested⟩ } (origSpan? := c.stx)
    return true
  catch e =>
    traceSkip m!"ellipsisPlaceholders: skipped application ({e.toMessageData})"
    return false

private def lintCandidatesFromTree (tree : InfoTree) (candidates : Array AppCandidate)
    (seen : Std.HashSet (Nat × Nat)) : CommandElabM (Std.HashSet (Nat × Nat)) :=
  foldInfoM (fun ctx info seen => do
    let .ofTermInfo ti := info | return seen
    let mut seen := seen
    for c in candidates do
      unless termInfoMatchesCandidate ti c do
        continue
      match candidateRangeKey c.stx with
      | none => continue
      | some key =>
        if seen.contains key then
          continue
        let some (lctx, _) := Info.getLCtx? info | continue
        if ← tryLintCandidate ctx lctx ti c then
          seen := seen.insert key
    return seen) seen tree

@[inherit_doc linter.style.ellipsisPlaceholders]
def ellipsisPlaceholdersLinter : Linter where
  run := whenLinterActivated linter.style.ellipsisPlaceholders fun stx => do
    unless (← getInfoState).enabled do
      return
    let minTrailingHoles := linter.style.ellipsisPlaceholders.minTrailingHoles.get (← getOptions)
    if minTrailingHoles == 0 then
      return
    let candidates := collectApps stx minTrailingHoles
    if candidates.isEmpty then
      return
    let mut seen : Std.HashSet (Nat × Nat) := {}
    for tree in ← getInfoTrees do
      seen ← lintCandidatesFromTree tree candidates seen

initialize addLinter ellipsisPlaceholdersLinter

/-- Test-only: elaborate `cmd`, apply every validated ellipsis rewrite, and re-elaborate. -/
elab "#guard_ellipsis_rewrites " cmd:command : command => do
  elabCommand cmd
  let minTrailingHoles := linter.style.ellipsisPlaceholders.minTrailingHoles.get (← getOptions)
  match ← validateCommandWithAllRewrites cmd.raw minTrailingHoles with
  | none => pure ()
  | some err =>
    throwError "batch ellipsis rewrite failed to re-elaborate:{indentD err}"

end Style.ellipsisPlaceholders

end Mathlib.Linter
