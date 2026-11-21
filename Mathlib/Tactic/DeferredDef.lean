/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public meta import Lean.Elab.ConfigEval
public import Mathlib.Init

/-!
# `deferred_def`: definitions elaborated at their call sites

## Main definitions

* `deferred_def`: a definition whose body is elaborated afresh at each call site, with the actual
  arguments of the call in scope.

## Implementation details

See the docstring of `deferred_def`.
-/

/-! ### The logical part of `deferred_def`, which appears in the terms it produces -/

@[expose] public section

namespace Mathlib.Tactic.DeferredDef

/-- `WithArgs args β` is just `β`. It is the type of the hidden autoParam argument of a
`deferred_def`, in which `args` records the arguments of the call, so that the body of the
`deferred_def` (the autoParam's tactic) can see them. -/
@[reducible] def WithArgs.{u, v} {α : Sort u} (_args : α) (β : Sort v) : Sort v := β

/-- `armMark i vars` records that the `i`-th match alternative of a `deferred_def` was selected,
with its pattern variables taking the values `vars`. It only appears in auxiliary terms, which are
discarded. -/
def armMark.{u} {α : Sort u} (_i : Nat) (_vars : α) : Unit := ()

end Mathlib.Tactic.DeferredDef

end

public meta section

/-! ### `deferred_def` -/

namespace Mathlib.Tactic.DeferredDef
open Lean Elab Term Meta Tactic Command

/-- The `mdata` key under which `deferred_def` records the name of each entry of `WithArgs`. -/
def argNameKey : Name := `deferredDef.argName

/-- The `mdata` key under which `deferred_def` records its own name, on the last entry (`()`) of
`WithArgs`. -/
def declNameKey : Name := `deferredDef.declName

/-- The option that is set while the body of the `deferred_def` `declName` is being elaborated at
a call site. -/
def activeOption (declName : Name) : Name := `deferredDef.active ++ declName

/-- Configuration for `deferred_def`. -/
structure Config where
  /-- Whether to elaborate the body once at the definition, with generic arguments (see
  `deferred_def`). If not, the type of the definition must be given. -/
  check : Bool := true

/-- Elaborates the configuration of a `deferred_def`. -/
declare_command_config_elab elabDeferredDefConfig Config

/-- Elaborates the configuration of a `deferred_def`, as passed on to `deferred_type%`. -/
declare_term_config_elab elabDeferredDefConfigTerm Config

/-- Run `k`, downgrading the errors it logs to `severity`. If `k` throws, the exception is logged
(at `severity`) as well, and the result is `none`. Also returns whether there were any errors. -/
def withErrorsDowngraded {α : Type} (severity : MessageSeverity) (k : TermElabM α) :
    TermElabM (Option α × Bool) := do
  let saved ← Core.getMessageLog
  Core.resetMessageLog
  let k : TermElabM (Option α) := tryCatch (some <$> k) fun ex => do
    if ex.isInterrupt || ex.isRuntime then throw ex
    logException ex
    return none
  try
    return (← k, (← Core.getMessageLog).hasErrors)
  finally
    let new ← Core.getMessageLog
    Core.setMessageLog <| new.toList.foldl (init := saved) fun log msg =>
      log.add <| if msg.severity == .error then { msg with severity } else msg

/-- Attach to each identifier in `stx` its global resolutions here, so that elaborating `stx`
elsewhere does not depend on the namespaces and `open`s in effect there. Local variables still
take precedence over these resolutions. -/
def preresolve (stx : Syntax) : TermElabM Syntax :=
  stx.replaceM fun
    | .ident info raw n [] => do
      match ← resolveGlobalName n with
      | [] => return none
      | cs => return some (.ident info raw n (cs.map fun (c, fs) => .decl c fs))
    | _ => return none

/-- The section variables that a `deferred_def` body, `body`, elaborated (if successfully) to `e?`,
may refer to: those occurring in `e?` or named by an identifier of `body`, closed under
dependencies, together with the instance-implicit section variables whose dependencies are all
included. These must be passed to the body explicitly, because it is elaborated at call sites,
outside the section. -/
def usedSectionVars (body : Syntax) (e? : Option Expr) : TermElabM (Array Expr) := do
  let lctx ← getLCtx
  let vars := (← read).sectionFVars.valuesArray.filterMap (fun v =>
    if v.isFVar then lctx.find? v.fvarId! else none) |>.qsort (·.index < ·.index)
  let mut ids : NameSet := {}
  for s in body.topDown do
    if s.isIdent then ids := (ids.insert s.getId).insert s.getId.getRoot
  let mut used : FVarIdSet := {}
  for v in vars do
    -- a section variable is only named by `body` if no later binder shadows it
    let named := ids.contains v.userName &&
      (lctx.findFromUserName? v.userName).any (·.fvarId == v.fvarId)
    if named || e?.any (·.containsFVar v.fvarId) then used := used.insert v.fvarId
  for v in vars.reverse do
    if used.contains v.fvarId then
      for w in (collectFVars {} (← instantiateMVars v.type)).fvarIds do
        used := used.insert w
  for v in vars do
    if v.binderInfo.isInstImplicit then
      let deps := (collectFVars {} (← instantiateMVars v.type)).fvarIds
      if !deps.isEmpty && deps.all used.contains then used := used.insert v.fvarId
  return vars.filterMap fun v => if used.contains v.fvarId then some v.toExpr else none

/-- `deferred_type% f [v₁, …] [x₁, …] : T := body` is the type of the hidden autoParam argument
of the `deferred_def` `f` with arguments `vᵢ`, match arguments `xⱼ` (the arguments that its
match alternatives, if any, match on), type `T`, and body `body`. It

* peels one argument off `T` for each `xⱼ`, leaving the result type `T'`; if `T` is omitted,
  `T'` is inferred from `body`;
* elaborates `body : T'` once, with generic arguments and with errors downgraded to warnings,
  both to infer `T'` and to give early feedback (and hover information) on the body;
* elaborates to `WithArgs ⟨s₁, …, v₁, …, x₁, …, ()⟩ T'`, where the `sₖ` are the section variables
  that the body uses (see `usedSectionVars`), each entry is tagged with its name (under
  `argNameKey`), and the last entry is tagged with the name of `f` (under `declNameKey`).

It throws an error if `body` refers to `f` itself. With `-check` (see `Config`), `body` is not
elaborated, and `T` must be given. -/
syntax (name := deferredType) "deferred_type% " Parser.Term.optConfig ident " [" ident,* "]"
  " [" ident,* "]" (" : " term)? " := " term : term

@[term_elab deferredType, inherit_doc deferredType]
def elabDeferredType : TermElab := fun stx _ => do
  let `(deferred_type% $cfg:optConfig $self [$vs,*] [$xs,*] $[: $ty?]? := $body) := stx
    | throwUnsupportedSyntax
  let cfg ← elabDeferredDefConfigTerm cfg
  if !cfg.check && ty?.isNone then
    throwErrorAt self "`deferred_def (check := false)` requires the type to be given"
  let some declName ← getDeclName?
    | throwError "`deferred_type%` can only be used in the header of a declaration"
  let lctx ← getLCtx
  let toFVar (x : Ident) : TermElabM Expr := do
    let some d := lctx.findFromUserName? x.getId | throwErrorAt x "unknown variable `{x}`"
    return d.toExpr
  let vs ← vs.getElems.mapM toFVar
  let xs ← xs.getElems.mapM toFVar
  let mut type ← match ty? with
    | some ty => elabType ty
    | none => mkFreshTypeMVar
  for x in xs do
    match ← whnf type with
    | .forallE _ d b bi =>
      unless bi.isExplicit do
        throwError "`deferred_def` can only match on explicit arguments, but the type has \
          a non-explicit argument here:{indentExpr type}"
      unless ← isDefEq (← inferType x) d do
        throwError "`deferred_def`: failed to unify the type of a matched argument \
          with{indentExpr d}"
      type := b.instantiate1 x
    | t =>
      unless t.isMVar do
        throwError "`deferred_def`: the type{indentExpr type}\nhas fewer arguments than the \
          match alternatives have patterns"
      type ← mkFreshTypeMVar
      break
  -- elaborate the body generically, with a local `f` (as for a recursive `def`), so that
  -- recursive references are caught here rather than at call sites
  -- errors in the generic elaboration are not errors, but should not make it into Mathlib either,
  -- so they are reported at the same level as `linter.hashCommand` reports `#`-commands
  let severity : MessageSeverity :=
    if warningAsError.get (← getOptions) then .information else .warning
  let mut e? := none
  if cfg.check then
    let selfType ← mkForallFVars (vs ++ xs) type
    e? ← withoutAutoBoundImplicit <| withAuxDecl self.getId selfType declName fun selfFVar => do
      let (e?, hadErrors) ← withErrorsDowngraded severity do
        let e ← elabTermEnsuringType body type
        synthesizeSyntheticMVarsNoPostponing
        instantiateMVars e
      if hadErrors then
        logAt self (severity := severity) m!"the body of `{self}` has errors (shown above) when \
          elaborated with generic arguments. This is allowed, since the body of a `deferred_def` \
          may only make sense for concrete arguments, but it will break CI: either fix these \
          errors, or turn the check off with `deferred_def (check := false)`."
      if e?.any (·.containsFVar selfFVar.fvarId!) then
        throwErrorAt self "`{self}` refers to itself, but a `deferred_def` cannot be recursive. \
          Consider defining the recursive part as an ordinary `def`, and calling it from the body."
      return e?
  type ← instantiateMVars type
  if type.hasExprMVar then
    throwError "`deferred_def`: failed to infer the type of the body;{indentExpr type}\n\
      please provide it explicitly"
  let named (key n : Name) (e : Expr) := mkMData (KVMap.empty.insert key (.ofName n)) e
  let mut args := named declNameKey declName (mkConst ``Unit.unit)
  for a in (← usedSectionVars body e?) ++ vs ++ xs |>.reverse do
    args ← mkAppM ``PProd.mk #[named argNameKey (← a.fvarId!.getUserName) a, args]
  mkAppM ``WithArgs #[args, type]

/-- Run `k` with the `let`-variables `names[i] := vals[i]` in the local context. -/
def withLetDecls {m : Type → Type} [Monad m] [MonadControlT MetaM m] [MonadLiftT MetaM m]
    {α : Type} (names : Array Name) (vals : Array Expr) (k : Array Expr → m α) : m α :=
  go 0 #[]
where
  /-- Introduce the variables from the `i`-th on, given the variables `xs` introduced so far. -/
  go (i : Nat) (xs : Array Expr) : m α := do
    if h : i < names.size then
      withLetDecl names[i] (← inferType vals[i]!) vals[i]! fun x => go (i + 1) (xs.push x)
    else
      k xs

/-- `e`, elaborated with the `let`-variables `xs := vals` in context, as a term outside that
context. As with `letI`, the variables are replaced by their values, so that the term is clean,
unless `e` still has metavariables (which may depend on the variables), in which case the result
is `let xs := vals; e`. -/
def inlineLets (xs vals : Array Expr) (e : Expr) : MetaM Expr := do
  let e ← instantiateMVars e
  if e.hasExprMVar then mkLetFVars xs e else return e.replaceFVars xs vals

/-- `deferred_ret% out`, for `out : WithArgs args β` (possibly behind an `autoParam`), elaborates
to `β`. It is the result type of a `deferred_def` with hidden argument `out`. -/
syntax (name := deferredRet) "deferred_ret% " ident : term

@[term_elab deferredRet, inherit_doc deferredRet]
def elabDeferredRet : TermElab := fun stx _ => do
  let `(deferred_ret% $out) := stx | throwUnsupportedSyntax
  let type ← instantiateMVars (← inferType (← elabTerm out none))
  let_expr WithArgs _ _ β := type.cleanupAnnotations
    | throwError "`deferred_ret%`: expected a term of type `WithArgs args β`, got{indentExpr type}"
  return β

/-- `deferred_intro => tacs` is the tactic that a `deferred_def` runs at each call site. On a goal
`WithArgs ⟨a₁, …, aₙ, ()⟩ β`, as produced by `deferred_type%`, it introduces each `aᵢ` as
`xᵢ := aᵢ`, where `xᵢ` is the name recorded with `aᵢ`, and then runs `tacs` on the goal `β`.
As with `letI`, the `xᵢ` are then replaced by the `aᵢ` in the resulting term, rather than
remaining as `let`s.

It fails if the body of the same `deferred_def` is already being elaborated, which can only happen
through (possibly indirect) recursion, and would otherwise not terminate. -/
syntax (name := deferredIntro) "deferred_intro" " => " tacticSeq : tactic

@[tactic deferredIntro, inherit_doc deferredIntro]
def evalDeferredIntro : Tactic := fun stx => do
  let `(tactic| deferred_intro => $tacs) := stx | throwUnsupportedSyntax
  let goal ← getMainGoal
  goal.withContext do
  let_expr WithArgs _ args β ← (← instantiateMVars (← goal.getType)).cleanupAnnotations
    | throwError "`deferred_intro`: the goal is not of the form `WithArgs args β`"
  -- the body may only refer to its arguments and to global constants, so the locals of the call
  -- site are made inaccessible
  let lctx ← (← getLCtx).foldlM (init := ← getLCtx) fun lctx d =>
    return lctx.setUserName d.fvarId (← mkFreshUserName d.userName)
  let mut names := #[]
  let mut vals := #[]
  let mut args := args
  repeat
    let_expr PProd.mk _ _ a rest := args | break
    args := rest
    let .mdata d a := a | throwError "`deferred_intro`: argument without a name{indentExpr a}"
    names := names.push (d.getName argNameKey)
    vals := vals.push a
  let .mdata d _ := args
    | throwError "`deferred_intro`: unexpected end of arguments{indentExpr args}"
  let declName := d.getName declNameKey
  let active := activeOption declName
  withLCtx lctx (← getLocalInstances) <| withLetDecls names vals fun xs => do
    let body ← mkFreshExprSyntheticOpaqueMVar β (← goal.getTag)
    replaceMainGoal [body.mvarId!]
    -- report errors in the body directly, rather than as a failure to synthesize the hidden
    -- autoParam argument
    try
      if (← getOptions).getBool active then
        throwError "the body of the `deferred_def` `{.ofConstName declName}` refers back to \
          `{.ofConstName declName}`, possibly through other `deferred_def`s, but a \
          `deferred_def` cannot be recursive"
      withOptions (·.setBool active true) <| evalTactic tacs
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      logException ex
      for goal in ← getGoals do admitGoal goal
      replaceMainGoal []
    goal.assign (← inlineLets xs vals body)

/-- `deferred_match% match x₁, …, xₙ with alts` is `match x₁, …, xₙ with alts`, except that
when every `xᵢ` is a `let`-bound variable (as the arguments of a `deferred_def` are at its call
sites) and the match reduces on their values, only the selected alternative is elaborated, with
its pattern variables `let`-bound to their values; in particular, its right-hand side sees them.
As with `letI`, they are then replaced by their values in the resulting term.
-/
syntax (name := deferredMatch) "deferred_match% " term : term

/-- If `e` reduces to `armMark i ⟨v₁, …, vₙ, ()⟩` by `match` reduction, return `i` and the `vⱼ`. -/
partial def reduceToArmMark? (e : Expr) : MetaM (Option (Nat × Array Expr)) := do
  let e := e.consumeMData.headBeta
  if e.isAppOfArity ``armMark 3 then
    let some i := e.appFn!.appArg!.rawNatLit? | return none
    let mut vals := #[]
    let mut t := e.appArg!
    while t.isAppOfArity ``PProd.mk 4 do
      vals := vals.push t.appFn!.appArg!
      t := t.appArg!
    return some (i, vals)
  match ← reduceMatcher? e with
  | .reduced e => reduceToArmMark? e
  | _ => return none

/-- The selection step of `deferred_match%`: the selected alternative, elaborated with its
pattern variables `let`-bound to their values, or `none` if no alternative can be selected. -/
def selectAlt? (discrs : Array Term) (alts : TSyntax ``Parser.Term.matchAlts)
    (expectedType? : Option Expr) : TermElabM (Option Expr) := do
  for d in discrs do
    let some decl := (← getLCtx).findFromUserName? d.raw.getId | return none
    unless d.raw.isIdent && decl.isLet do return none
  -- each alternative (one per pattern group), with its right-hand side replaced by an `armMark`
  let mut markAlts := #[]
  let mut rhss := #[]
  for alt in alts.raw[0].getArgs do
    let `(Parser.Term.matchAltExpr| | $[$patss,*]|* => $rhs) := alt | return none
    for pats in patss do
      let vars ← getPatternsVars pats
      let tuple ← vars.foldrM (fun v acc => `(PProd.mk $(⟨v⟩) $acc)) (← `(()))
      let i := Syntax.mkNumLit (toString rhss.size)
      markAlts := markAlts.push (← `(Parser.Term.matchAltExpr|
        | $pats,* => armMark (nat_lit $i) $tuple)).raw
      rhss := rhss.push (vars, rhs)
  let markAltsStx : TSyntax ``Parser.Term.matchAlts :=
    ⟨mkNode ``Parser.Term.matchAlts #[mkNullNode markAlts]⟩
  let saved ← saveState
  let selected? ← try
      let e ← elabTermEnsuringType (← `(match $[$discrs:term],* with $markAltsStx:matchAlts))
        (mkConst ``Unit)
      synthesizeSyntheticMVarsNoPostponing
      reduceToArmMark? (← zetaReduce (← instantiateMVars e))
    catch ex =>
      if ex.isInterrupt || ex.isRuntime then throw ex
      pure none
    finally
      saved.restore (restoreInfo := true)
  let some (i, vals) := selected? | return none
  let some (vars, rhs) := rhss[i]? | return none
  if vars.size != vals.size || vals.any (·.hasMVar) then return none
  withLetDecls (vars.map (·.getId)) vals fun xs => do
    -- elaborate the right-hand side completely, so that the variables can be inlined
    let e ← withSynthesize (postpone := .no) <| elabTermEnsuringType rhs expectedType?
    some <$> inlineLets xs vals e

@[term_elab deferredMatch, inherit_doc deferredMatch]
def elabDeferredMatch : TermElab := fun stx expectedType? => do
  let `(deferred_match% $m) := stx | throwUnsupportedSyntax
  let `(match $[$discrs:term],* with $alts:matchAlts) := m | throwUnsupportedSyntax
  if let some e ← selectAlt? discrs alts expectedType? then return e
  elabTerm m expectedType?

open Parser.Command in
/-- A `deferred_def` delays the elaboration of its body until concrete arguments are available.

The primary intended use is for meta-adjacent code that needs to "actually evaluate" its body --
definitions that both have nontrivial mathematical content, and also need to present their output
in a readable way, e.g. defining `Fintype` instances so that `fin_cases` displays the *output*
of enumeration instead of merely showing the code that *would* generate the output if evaluated,
or providing computed outputs to meta-level code and notations that expect only literals and
concrete values.

At each call site, the body is elaborated afresh, with each argument `x` of the call in scope as
`let x := value`. The body can be a tactic block (`:= by tacs`), a term (`:= t`), a structure
instance (`where …`), or a list of match alternatives (`| pats => rhs …`). In the last case, the
alternative is selected at the call site, whenever the match reduces on the actual arguments, and
only it is elaborated, with its pattern variables `let`-bound to their values.

Since the point of `deferred_def` is to write code that only makes sense when concrete arguments
are provided, there is only so much meaning in attempting to e.g. typecheck the body in advance.
The body *is* elaborated once at the point of definition with generic arguments, to infer the
type if it is not given, to provide a useful infoview, and to give early warning of obvious
errors, but such errors cannot be considered 'canonical' or 'true errors' unless they appear at
the actual point of call. As such `deferred_def` downgrades all errors in the body at the point of
definition to warnings. (Naturally, any true error in the definition will still be detected when
the body is elaborated at a call site, and such errors are not downgraded.) When `warningAsError`
is set, as in Mathlib's CI, they are downgraded to infos instead, which still fail CI (as for
`#`-commands, see `linter.hashCommand`). If the body genuinely cannot be elaborated generically,
turn this check off with `deferred_def (check := false)` (or `deferred_def -check`); the type must
then be given.

Restrictions:
* A `deferred_def` cannot be recursive, even indirectly through other `deferred_def`s: its body
  is elaborated at every call, so recursion would elaborate it forever. Direct recursion is an
  error at the definition, and indirect recursion at the first call that would loop. For the
  same reason, termination hints are not supported.
* `where` clauses, and `deriving` clauses, are not supported.
* A `deferred_def` cannot itself be an instance (`@[instance]`): it takes a hidden autoParam
  argument, which instance synthesis does not fill in. Instead, call it from the body of an
  instance with a fixed type, e.g. `instance : Fintype X := deferredFintype x`, whose body is then
  elaborated (once) with concrete arguments. An instance that is polymorphic in a parameter, say
  `instance [Fintype α] : Fintype (F α) := deferredFintype α`, only sees a generic `α`; the body
  is not elaborated again for each `α` at which the instance is used.
* Identifiers in the body are resolved at the definition, but the body is otherwise elaborated in
  the context of the call site: the `open scoped` instances and the options in effect at the
  definition do not apply there, and private declarations of the defining module are not
  accessible from other modules. Section variables that the body uses become arguments.

Under the hood, `deferred_def` saves its body in an `autoParam` tactic, defines itself as the
output of the tactic, and runs the tactic at every call with concrete arguments. The command
```
deferred_def foo (x : T) : α := body
```
is essentially equivalent to
```
def foo (x : T) (out : WithArgs ⟨x, ()⟩ α := by deferred_intro => exact body) : α := out
```
-/
syntax (name := deferredDef)
  declModifiers "deferred_def " Parser.Term.optConfig declId ppIndent(optDeclSig) declVal :
    command

/-- A fresh (inaccessible) identifier named after `n`. -/
def mkFreshIdentFrom (ref : Syntax) (n : Name) : CommandElabM Ident :=
  withFreshMacroScope do return mkIdentFrom ref (← MonadQuotation.addMacroScope n)

/-- Throw an error at `stx` if it is not empty: `what` is not supported by `deferred_def`. -/
def throwIfPresent (stx : Syntax) (what : MessageData) : CommandElabM Unit := do
  if let some arg := stx.getArgs.find? (!·.isNone) then
    throwErrorAt arg "`deferred_def` does not support {what}"

open Parser.Command in
@[command_elab deferredDef, inherit_doc deferredDef]
def elabDeferredDef : CommandElab := fun stx => do
  let `($mods:declModifiers deferred_def $cfg:optConfig $id:declId $[$binders]* $[: $ty?]?
      $val:declVal) := stx
    | throwUnsupportedSyntax
  -- name the anonymous binders, so that they can be passed to the body
  let mut bs : Array (TSyntax ``Parser.Term.bracketedBinder) := #[]
  let mut vs : Array Ident := #[]
  for b in binders do
    let b := b.raw
    if b.isIdent then
      bs := bs.push (← `(bracketedBinder| ($(⟨b⟩))))
      vs := vs.push ⟨b⟩
    else if b.isOfKind ``Parser.Term.hole then
      let x ← mkFreshIdentFrom b `x
      bs := bs.push (← `(bracketedBinder| ($x)))
      vs := vs.push x
    else if b.isOfKind ``Parser.Term.instBinder then
      if b[1].isNone then
        let x ← mkFreshIdentFrom b `inst
        bs := bs.push ⟨b.setArg 1 (mkNullNode #[x, mkAtom " : "])⟩
        vs := vs.push x
      else
        bs := bs.push ⟨b⟩; vs := vs.push ⟨b[1][0]⟩
    else
      -- explicit, implicit and strict implicit binders: `b[1]` is the list of names
      let mut xs := #[]
      for x in b[1].getArgs do
        let x ← if x.isIdent then pure x else (·.raw) <$> mkFreshIdentFrom x `x
        xs := xs.push x; vs := vs.push ⟨x⟩
      bs := bs.push ⟨b.setArg 1 (mkNullNode xs)⟩
  -- turn the declaration body into a term, with one extra argument per pattern of a match
  let (body, xs) ← match val.raw.getKind with
    | ``Parser.Command.declValSimple =>
      throwIfPresent val.raw[2] "termination hints, since it cannot be recursive"
      throwIfPresent val.raw[3] "`where` clauses"
      pure (⟨val.raw[1]⟩, #[])
    | ``Parser.Command.declValEqns =>
      let val := val.raw[0]
      throwIfPresent val[1] "termination hints, since it cannot be recursive"
      throwIfPresent val[2] "`where` clauses"
      let alts : TSyntax ``Parser.Term.matchAlts := ⟨val[0]⟩
      let xs ← (Array.range (getMatchAltsNumPatterns alts)).mapM fun _ => mkFreshIdentFrom alts `x
      pure (← `(deferred_match% match $[$xs:term],* with $alts:matchAlts), xs)
    | ``Parser.Command.whereStructInst =>
      let `(Parser.Command.whereStructInst| where $[$fields];* $[$wh?:whereDecls]?) := val
        | throwUnsupportedSyntax
      if let some wh := wh? then throwIfPresent (mkNullNode #[wh]) "`where` clauses"
      pure (⟨(← `(Parser.Term.structInst| { $fields,* })).raw⟩, #[])
    | _ => throwErrorAt val "unexpected declaration body"
  let xBinders ← xs.mapM fun x => `(bracketedBinder| ($x : _))
  -- the copy of the body that is run at call sites: identifiers resolved here, and no source
  -- positions, so that errors at a call site are reported at the call site
  let tacs ← match body with
    | `(by $tacs) => pure tacs
    | _ => `(Parser.Tactic.tacticSeq| exact $body)
  let tacs : TSyntax ``Parser.Tactic.tacticSeq :=
    ⟨(← liftTermElabM <| preresolve tacs).rewriteBottomUp (·.setInfo .none)⟩
  let self : Ident := ⟨id.raw[0]⟩
  elabCommand <|← `($mods:declModifiers def $id:declId $bs* $xBinders*
    (out : deferred_type% $cfg:optConfig $self [$vs,*] [$xs,*] $[: $ty?]? := $body := by
      deferred_intro => $tacs) :
    deferred_ret% out := out)

end Mathlib.Tactic.DeferredDef
