/-
Copyright (c) 2026 Aditya Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Menon
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.InfoTree.Util
public meta import Lean.Meta.Tactic.TryThis
public meta import Lean.Parser.Term
public meta import Mathlib.Lean.Linter
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep

/-!
# Linter for `..` standing for 0 or 1 holes

`linter.style.ellipsisPlaceholders` suggests rewriting long runs of trailing `_` as `..`.
The other direction is also a style issue: `..` that inserts only **0 or 1** `_` placeholders.

* `id 1 ..` inserts nothing. Write `id 1`.
* `id ..` inserts one hole. Write `id _`.
* `Nat.add ..` inserts two holes, so this linter stays silent.

Counting follows the application elaborator. Implicit and instance arguments are not holes
unless `@` makes them explicit. Optional and auto parameters keep their defaults, so they are
not holes either. Field notation such as `n.add ..` counts the receiver as already supplied.

The option is off unless set. It is not part of `linter.mathlibStandardSet`.
-/

meta section

open Lean Elab Command Linter Meta

namespace Mathlib.Linter

/-- Warn when `..` in a function application stands for 0 or 1 `_` placeholders. -/
public register_option linter.style.ellipsisFewHoles : Bool := {
  defValue := false
  descr := "warn when `..` in a function application stands for 0 or 1 `_` placeholders"
}

namespace Style.ellipsisFewHoles

/-- Warn when `..` inserts at most this many `_` placeholders. -/
private def fewHoleCutoff : Nat := 1

/-!
### Syntax
-/

/-- An application whose argument list ends in `..`. -/
private structure Candidate where
  app : Syntax
  fn : Syntax
  /-- Arguments preceding `..`. -/
  args : Array Syntax
  positional : Nat
  named : List Name
  /-- `true` when the function syntax is `@f`, so implicits are explicit holes. -/
  explicit : Bool

private partial def stripParens (stx : Syntax) : Syntax :=
  if stx.isOfKind ``Lean.Parser.Term.paren && stx.getNumArgs > 1 then
    stripParens stx[1]
  else if stx.getKind == nullKind && stx.getNumArgs == 1 then
    stripParens stx[0]
  else
    stx

private def isAtomicFn (stx : Syntax) : Bool :=
  stx.isIdent ||
    stx.isOfKind ``Lean.Parser.Term.explicit ||
    stx.isOfKind ``Lean.Parser.Term.explicitUniv ||
    stx.isOfKind ``Lean.Parser.Term.dotIdent

private def parseApp? (stx : Syntax) : Option Candidate :=
  if !stx.isOfKind ``Lean.Parser.Term.app || stx.getNumArgs < 2 then
    none
  else
    let raw := stx[1].getArgs
    if raw.isEmpty || !raw.back!.isOfKind ``Lean.Parser.Term.ellipsis then
      none
    else
      let args := raw.pop
      if args.any (·.isOfKind ``Lean.Parser.Term.ellipsis) then
        none
      else
        let (positional, named) := args.foldl (init := (0, ([] : List Name))) fun (n, names) arg =>
          if arg.isOfKind ``Lean.Parser.Term.namedArgument && arg.getNumArgs > 1 then
            (n, arg[1].getId.eraseMacroScopes :: names)
          else
            (n + 1, names)
        some {
          app := stx
          fn := stx[0]
          args
          positional
          named
          explicit := stx[0].isOfKind ``Lean.Parser.Term.explicit
        }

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

/-- Applications ending in `..`, skipping patterns and other non-term regions. -/
private partial def collectCandidates (stx : Syntax) : Array Candidate :=
  go stx #[] true
where
  go (stx : Syntax) (acc : Array Candidate) (inTerm : Bool) : Array Candidate :=
    let acc :=
      if inTerm then
        match parseApp? stx with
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

  goUntilMarker (args : Array Syntax) (acc : Array Candidate) (marker : String) : Array Candidate :=
    let rec loop (i : Nat) (acc : Array Candidate) (inTerm : Bool) : Array Candidate :=
      if h : i < args.size then
        let arg := args[i]
        if arg.isAtom && arg.getAtomVal == marker then
          loop (i + 1) acc true
        else
          loop (i + 1) (go arg acc inTerm) inTerm
      else
        acc
    loop 0 acc false

private def headTargets (fn : Syntax) : Array Syntax := Id.run do
  let mut targets := #[fn]
  let stripped := stripParens fn
  if stripped != fn then
    targets := targets.push stripped
  if stripped.isOfKind ``Lean.Parser.Term.explicit && stripped.getNumArgs > 1 then
    targets := targets.push stripped[1]
  return targets

private partial def stripMData : Expr → Expr
  | .mdata _ e => stripMData e
  | e => e

/-!
### How many `_`s `..` inserts
-/

/-- Number of `_` placeholders inserted for the trailing `..`, or `none` if the type is stuck. -/
private def countEllipsisHoles (fType : Expr) (positional : Nat) (named : List Name)
    (explicit : Bool) : MetaM (Option Nat) := do
  -- `progress` records that a binder was seen. The result type may be a metavariable
  -- (`id`'s codomain) without meaning the function type itself was stuck.
  go 256 positional named 0 false fType
where
  go (fuel positional : Nat) (named : List Name) (holes : Nat) (progress : Bool) (fType : Expr) :
      MetaM (Option Nat) := do
    match fuel with
    | 0 => return none
    | fuel + 1 =>
      let fType := stripMData (← whnfForall (← instantiateMVars fType))
      match fType with
      | .forallE binderName paramType body bi =>
        let paramType := stripMData paramType
        let bname := binderName.eraseMacroScopes
        if named.contains bname then
          let arg ← mkFreshExprMVar paramType
          go fuel positional (named.erase bname) holes true (body.instantiate1 arg)
        else if !explicit && bi.isStrictImplicit && positional == 0 && named.isEmpty then
          -- Strict implicits stop elaboration, even when `..` is present.
          return some holes
        else if !explicit && !bi.isExplicit then
          let arg ← mkFreshExprMVar paramType
          go fuel positional named holes true (body.instantiate1 arg)
        else if positional > 0 then
          let arg ← mkFreshExprMVar paramType
          go fuel (positional - 1) named holes true (body.instantiate1 arg)
        else if !explicit && (paramType.isOptParam || paramType.isAutoParam) then
          let arg ← mkFreshExprMVar paramType
          go fuel 0 named holes true (body.instantiate1 arg)
        else
          let arg ← mkFreshExprMVar paramType
          go fuel 0 named (holes + 1) true (body.instantiate1 arg)
      | _ =>
        if positional > 0 || !named.isEmpty then
          return none
        else if !progress && (fType.isMVar || fType.getAppFn.isMVar) then
          return none
        else
          return some holes

private def syntaxMatches (a b : Syntax) : Bool :=
  a == b ||
    match a.getRange?, b.getRange? with
    | some ra, some rb => ra == rb
    | _, _ => false

private def rangeKey (stx : Syntax) : Option (Nat × Nat) :=
  stx.getRange?.map fun r => (r.start.byteIdx, r.stop.byteIdx)

private def collectSnaps (tree : InfoTree) : Array (ContextInfo × TermInfo) :=
  tree.foldInfo (init := #[]) fun ctx info acc =>
    match info with
    | .ofTermInfo ti => acc.push (ctx, ti)
    | _ => acc

private def findHeadExpr? (snaps : Array (ContextInfo × TermInfo)) (fn : Syntax) : Option Expr := do
  for target in headTargets fn do
    for (_, ti) in snaps do
      if syntaxMatches ti.stx target then
        return ti.expr
  none

/-- `suffix` is a suffix of `full` (`two` of a private name, `Nat.add` of itself). -/
private def isNameSuffix (suffix full : Name) : Bool :=
  match suffix, full with
  | .anonymous, _ => true
  | .str p₁ s₁, .str p₂ s₂ => s₁ == s₂ && isNameSuffix p₁ p₂
  | .num p₁ n₁, .num p₂ n₂ => n₁ == n₂ && isNameSuffix p₁ p₂
  | _, _ => false

private def lastNameComponent? : Name → Option String
  | .str _ s => some s
  | .num p _ => lastNameComponent? p
  | .anonymous => none

/-- `n.add` elaborates to `Nat.add n`. A constant `Nat.add` or a private `two` does not. -/
private def isFieldNotation (fnStx : Syntax) (fnExpr : Expr) : Bool :=
  fnStx.isIdent &&
    match (stripMData fnExpr).getAppFn.constName? with
    | some c =>
      let id := fnStx.getId
      lastNameComponent? id == lastNameComponent? c && !isNameSuffix id c
    | none => false

private def countInMeta (ti : TermInfo) (c : Candidate) (head? : Option Expr) :
    MetaM (Option Nat) := do
  try
    withLocalInstances (ti.lctx.decls.toList.filterMap id) do
      withNewMCtxDepth do
        let fn := stripParens c.fn
        let appExpr := stripMData (← instantiateMVars ti.expr)
        let counted ← match head? with
          | some h =>
            pure (some (← inferType (← instantiateMVars h), c.positional))
          | none =>
            let f := appExpr.getAppFn
            let field := isFieldNotation fn f || fn.isOfKind ``Lean.Parser.Term.proj
            if isAtomicFn fn || field then
              let extra := if field then 1 else 0
              pure (some (← inferType f, c.positional + extra))
            else
              pure none
        match counted with
        | none => return none
        | some (fType, positional) =>
          countEllipsisHoles fType positional c.named c.explicit
  catch _ =>
    return none

private def countAt (snap : ContextInfo × TermInfo) (c : Candidate) (head? : Option Expr) :
    CommandElabM (Option Nat) := do
  let (ctx, ti) := snap
  match ← liftIO (ctx.runMetaM ti.lctx (countInMeta ti c head?)).toBaseIO with
  | .ok n => return n
  | .error _ => return none

private def fewHolesMessage (n : Nat) : MessageData :=
  if n == 0 then
    m!"`..` fills in 0 `_` placeholders. Remove `..`."
  else
    m!"`..` fills in {n} `_` placeholder. Replace `..` with `_`."

private def suggestionFor (c : Candidate) (holes : Nat) : Syntax :=
  let info := c.app[1].getArgs.back!.getHeadInfo
  if holes == 0 then
    if c.args.isEmpty then
      c.fn
    else
      mkNode ``Lean.Parser.Term.app #[c.fn, mkNullNode c.args]
  else
    let hole := mkNode ``Lean.Parser.Term.hole #[Syntax.atom info "_"]
    mkNode ``Lean.Parser.Term.app #[c.fn, mkNullNode (c.args.push hole)]

private def warn (c : Candidate) (holes : Nat) : CommandElabM Unit := do
  Linter.logLint linter.style.ellipsisFewHoles c.app (fewHolesMessage holes)
  liftCoreM <| Lean.Meta.Tactic.TryThis.addSuggestion c.app
    { suggestion := .tsyntax (kind := `term) ⟨suggestionFor c holes⟩ } (origSpan? := c.app)

/-!
### Linter driver
-/

@[inherit_doc linter.style.ellipsisFewHoles]
def ellipsisFewHolesLinter : Linter where
  run := whenLinterActivated linter.style.ellipsisFewHoles fun stx => do
    unless (← getInfoState).enabled do
      return
    let candidates := collectCandidates stx
    if candidates.isEmpty then
      return
    let mut allSnaps : Array (Array (ContextInfo × TermInfo)) := #[]
    for tree in ← getInfoTrees do
      allSnaps := allSnaps.push (collectSnaps tree)
    let mut seen : Std.HashSet (Nat × Nat) := {}
    for c in candidates do
      let some key := rangeKey c.app | continue
      if seen.contains key then
        continue
      let mut few? : Option Nat := none
      let mut conflict := false
      let mut many := false
      for snaps in allSnaps do
        let head? := findHeadExpr? snaps c.fn
        for snap in snaps do
          unless syntaxMatches snap.2.stx c.app do
            continue
          if snap.2.expr.isSyntheticSorry then
            continue
          match ← countAt snap c head? with
          | none => pure ()
          | some n =>
            if n ≤ fewHoleCutoff then
              match few? with
              | none => few? := some n
              | some m => if m != n then conflict := true
            else
              many := true
      if !conflict && !many then
        if let some n := few? then
          warn c n
          seen := seen.insert key

initialize addLinter ellipsisFewHolesLinter

end Style.ellipsisFewHoles

end Mathlib.Linter
