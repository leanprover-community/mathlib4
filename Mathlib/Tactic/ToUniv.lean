/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public meta import Lean.Meta.Tactic.TryThis
public import Mathlib.Tactic.Attr.Register
public import Mathlib.Util.AddRelatedDecl

/-!
# The `@[to_univ]` attribute

Many lemmas about objects "restricted to a set" (`ContinuousOn f s`, `IsCompact s`,
`ContinuousWithinAt f s x`, ...) have versions for the whole space
(`Continuous f`, `CompactSpace X`, `ContinuousAt f x`, ...).
The attribute `@[to_univ newName]` generates the latter from the former:

* it specializes one (or several) arguments of type `Set _` to `Set.univ`;
* it simplifies the hypotheses mentioning `Set.univ`
  and the conclusion using the `univ_simps` simp set;
* hypotheses that simplify to `True` are dropped;
  the user has to list them in `(drop := ...)`,
  otherwise a warning with a "Try this" code action is emitted;
* hypotheses that simplify to a class (e.g., `IsCompact univ` simplifies to `CompactSpace X`)
  become instance-implicit, and they are moved to the left
  as far as dependencies (and other instance-implicit arguments) allow.

## Examples

```
@[to_univ _root_.isCompact_range]
theorem IsCompact.image_of_continuousOn (hs : IsCompact s) (hf : ContinuousOn f s) :
    IsCompact (f '' s) := ...
```
generates
```
theorem isCompact_range [CompactSpace X] (hf : Continuous f) : IsCompact (range f)
```
provided that `isCompact_univ_iff`, `continuousOn_univ`, and `Set.image_univ`
are tagged with `@[univ_simps]`.
-/

public meta section

open Lean Meta Elab

namespace Mathlib.Tactic.ToUniv

/-- `(sets := s t)`: the `Set`-valued arguments to specialize to `Set.univ`. -/
syntax setsArg := atomic(" (" &"sets") " := " ident+ ")"

/-- `(drop := h₁ h₂)`: the hypotheses that are expected to become `True` and get dropped. -/
syntax dropArg := atomic(" (" &"drop") " := " ident* ")"

/-- `(explicit := x y)`: the arguments of the new lemma that should be explicit. -/
syntax explicitArg := atomic(" (" &"explicit") " := " ident+ ")"

/-- `(ns := Foo)`: the namespace of the new lemma; `(ns := _root_)` means the root namespace. -/
syntax nsArg := atomic(" (" &"ns") " := " ident ")"

/-- Arguments of the `to_univ` attribute. -/
syntax toUnivArgs :=
  (nsArg)? (ppSpace ident)? (setsArg)? (dropArg)? (explicitArg)? optAttrArg
  (ppSpace docComment)?

/--
`@[to_univ newName]` generates a version `newName` of a lemma
with a `Set`-valued argument specialized to `Set.univ`.

* The hypotheses that mention the specialized set and the conclusion are simplified
  using lemmas tagged with `@[univ_simps]`.
* The hypotheses that simplify to `True` are dropped.
  They must be listed in `(drop := h₁ h₂ ...)`, otherwise a warning is emitted.
* If a hypothesis simplifies to a class (e.g., `CompactSpace X`), it becomes an instance argument.
  Conversely, an instance argument that simplifies to something that is not a class
  becomes an explicit argument.
* If the lemma has more than one `Set`-valued argument,
  the arguments to specialize must be given in `(sets := s t ...)`.
* `(explicit := x y ...)` makes the given arguments of the new lemma explicit.
* `(attr := simp, to_additive, ...)` applies the given attributes to both the original lemma
  and the new one (in this order), as in `@[reassoc]`. To tag only the new lemma,
  use `attribute [...] newName` after the declaration.

The name `newName` is resolved relative to the namespace `NS` of the original declaration
(e.g., `@[to_univ bar]` on `Foo.foo` generates `Foo.bar`); use `_root_.newName` to override this.
If a default replacement `NS'` for `NS` is registered (see below), then `NS'` is used instead
(e.g., `@[to_univ bar]` on `IsCompact.foo` generates `CompactSpace.bar`).

If `newName` is omitted, then the name of the original declaration `NS.thm`
is used with the namespace replaced by `NS'`
(e.g., `@[to_univ]` on `IsCompact.foo` generates `CompactSpace.foo`).
If there is no default replacement for `NS`, then an error is reported.
Default replacements are registered with `@[to_univ_ns]` on the `univ_simps` lemma
relating the two predicates (e.g., `isCompact_univ_iff : IsCompact univ ↔ CompactSpace X`
registers `IsCompact ↦ CompactSpace`), or with the command `to_univ_ns IsCompact => CompactSpace`.

`@[to_univ (ns := Foo) ...]` uses `Foo` instead of the namespace chosen above, both for an explicit
`newName` and for the default one; `(ns := _root_)` means the root namespace
(e.g., `@[to_univ (ns := _root_) bar]` on `IsCompact.foo` generates `bar`, and
`@[to_univ (ns := Foo)]` on `Bar.foo` generates `Foo.foo` even if `Bar` has no replacement).

A docstring for the new lemma can be given as the last argument, as in `@[to_additive]`:
`@[to_univ newName (drop := h) /-- The docstring. -/]`. Otherwise, the new lemma gets a docstring
saying that it is a specialization of the original one.

`@[to_univ? newName ...]` also prints the statement of the new lemma; this is useful in tests:
`/-- info: ... -/ #guard_msgs in @[to_univ? newName] theorem ...`.
-/
syntax (name := to_univ) "to_univ" "?"? toUnivArgs : attr

@[inherit_doc to_univ]
macro "to_univ?" rest:toUnivArgs : attr => `(attr| to_univ ? $rest)

/-- The environment extension storing the default namespaces of the new declarations:
`@[to_univ]` on `NS.thm` generates `NS'.thm` if `NS ↦ NS'` is in the map.
The entries are added by `@[to_univ_ns]` and `to_univ_ns NS => NS'`. -/
initialize namespaceExt : SimplePersistentEnvExtension (Name × Name) (NameMap Name) ←
  registerSimplePersistentEnvExtension {
    addEntryFn m p := m.insert p.1 p.2
    addImportedFn as := as.foldl (init := {}) fun m a => a.foldl (init := m) fun m p =>
      m.insert p.1 p.2
  }

/-- The default replacement for the namespace `ns`, if any. -/
def namespaceMap? (env : Environment) (ns : Name) : Option Name :=
  (namespaceExt.getState env).find? ns

/-- Register `ns ↦ ns'` as the default namespace replacement.
Registering the same entry twice is allowed; a conflicting entry is an error. -/
def addNamespaceEntry (ns ns' : Name) : CoreM Unit := do
  if let some old := namespaceMap? (← getEnv) ns then
    if old == ns' then return
    throwError "`to_univ_ns`: the namespace `{ns}` is already mapped to `{old}`"
  modifyEnv (namespaceExt.addEntry · (ns, ns'))

/--
`to_univ_ns NS => NS'` makes `@[to_univ]` on `NS.thm` generate `NS'.thm` by default.
Use `to_univ_ns NS => _root_` to map `NS` to the root namespace.
Prefer `@[to_univ_ns]` on the `univ_simps` lemma relating the two predicates when there is one.
-/
syntax (name := toUnivNsCmd) "to_univ_ns " ident " => " ident : command

elab_rules : command
  | `(to_univ_ns $ns => $ns') => Command.liftCoreM do
    addNamespaceEntry ns.getId (if ns'.getId == `_root_ then .anonymous else ns'.getId)

/--
`@[to_univ_ns]` on a lemma `P ... univ ... ↔ Q ...` (or `P ... univ ... = Q ...`)
makes `@[to_univ]` on `P.thm` generate `Q.thm` by default.
E.g., `@[univ_simps, to_univ_ns] theorem isCompact_univ_iff : IsCompact univ ↔ CompactSpace X`
maps `IsCompact` to `CompactSpace`.

Don't use it on lemmas like `Set.image_univ : f '' univ = range f`,
where the head symbols don't correspond to namespaces of lemmas.
-/
syntax (name := «to_univ_ns») "to_univ_ns" : attr

/-- The head constants of the two sides of the conclusion of `decl` (an `↔` or an `=`). -/
def namespaceEntryOf (decl : Name) : MetaM (Name × Name) := do
  let info ← getConstInfo decl
  forallTelescopeReducing info.type fun _ concl => do
    let concl ← whnfR concl
    let some (lhs, rhs) := concl.iff? <|> (concl.eq?.map fun (_, a, b) => (a, b))
      | throwError "`to_univ_ns`: the conclusion of `{.ofConstName decl}` is not an `↔` \
          or an `=`:{indentExpr concl}"
    unless lhs.containsConst (· == `Set.univ) do
      throwError "`to_univ_ns`: the left-hand side does not mention `Set.univ`:{indentExpr lhs}"
    let some l := lhs.getAppFn.constName?
      | throwError "`to_univ_ns`: the left-hand side is not an application of a constant:\
          {indentExpr lhs}"
    let some r := rhs.getAppFn.constName?
      | throwError "`to_univ_ns`: the right-hand side is not an application of a constant:\
          {indentExpr rhs}"
    return (privateToUserName l, privateToUserName r)

initialize registerBuiltinAttribute {
    name := `to_univ_ns
    descr := "Register the default namespace for `@[to_univ]` using an `↔` or `=` lemma"
    add := fun decl _ kind => do
      unless kind == .global do throwAttrMustBeGlobal `to_univ_ns kind
      let (ns, ns') ← (namespaceEntryOf decl).run'
      addNamespaceEntry ns ns'
  }

/-- The name of the generated declaration for `src = NS.thm`.
The namespace `NS` is replaced with `ns?` (where `_root_` means the root namespace) if it is given,
otherwise with the default replacement registered by `@[to_univ_ns]`, if any.
Then `tgt?` is resolved relative to the resulting namespace (unless it starts with `_root_`),
and `tgt? = none` means `thm` (this is an error if no replacement for `NS` is available).
The result is not mangled for privacy. -/
def targetName (src : Name) (ns? tgt? : Option Name) : CoreM Name := do
  let src := privateToUserName src
  let ns := src.getPrefix
  let env ← getEnv
  let ns' := match ns? with
    | some ns' => some (if ns' == `_root_ then .anonymous else ns')
    | none => namespaceMap? env ns
  match tgt? with
  | some tgt =>
    return if tgt.getRoot == `_root_ then tgt.replacePrefix `_root_ .anonymous
      else ns'.getD ns ++ tgt
  | none =>
    let .str _ last := src
      | throwError "`to_univ`: cannot generate a default name for {src}; provide a name"
    let some ns' := ns'
      | let what := if ns.isAnonymous then m!"the root namespace"
          else m!"the namespace `{ns}`"
        throwError "`to_univ`: {what} has no default replacement in \
          `@[to_univ_ns]`; provide a name: `@[to_univ newName]` \
          or a namespace: `@[to_univ (ns := Foo)]`"
    return .str ns' last

/-- Check whether `e` is syntactically of the form `Set α`; return `α`. -/
def setArg? (e : Expr) : Option Expr :=
  let e := e.cleanupAnnotations
  if e.isAppOfArity `Set 1 then some e.appArg! else none

/-- The user-facing name of a binder. -/
def userName (n : Name) : Name := n.eraseMacroScopes

/-- Simplify `e` using the `univ_simps` simp set. -/
def simpUniv (e : Expr) : MetaM Simp.Result := do
  let some ext ← getSimpExtension? `univ_simps
    | throwError "simp set `univ_simps` is not registered"
  let ctx ← Simp.mkContext (simpTheorems := #[← ext.getTheorems])
    (congrTheorems := ← getSimpCongrTheorems)
  return (← simp e ctx).1

/-- Data collected while transforming the binders of the source lemma. -/
structure State where
  /-- The new binders (free variables). -/
  newXs : Array Expr := #[]
  /-- New binders that became instance-implicit because they simplified to a class. -/
  promoted : Array Expr := #[]
  /-- The (user-facing) names of the dropped hypotheses. -/
  dropped : Array Name := #[]
  /-- The terms `Set.univ` that we substituted. -/
  univs : Array Expr := #[]

/-- Move the instance-implicit binders in `promoted` as far to the left as possible:
right after the last binder their type depends on and the instance-implicit binders following it.
If this produces an ill-typed result, the caller falls back to the original order. -/
def reorderBinders (xs promoted : Array Expr) : MetaM (Array Expr) := do
  let mut res := xs.filter (!promoted.contains ·)
  for x in promoted do
    let type ← instantiateMVars (← inferType x)
    let mut pos := 0
    for h : i in [0:res.size] do
      if type.containsFVar res[i].fvarId! then pos := i + 1
    -- skip over the following instance-implicit binders that do not depend on `x`
    while h : pos < res.size do
      let y := res[pos]
      let yDecl ← y.fvarId!.getDecl
      unless yDecl.binderInfo.isInstImplicit do break
      if (← instantiateMVars yDecl.type).containsFVar x.fvarId! then break
      pos := pos + 1
    -- don't move it past the binders that depend on it
    for h : i in [0:pos] do
      if (← instantiateMVars (← res[i]!.fvarId!.getType)).containsFVar x.fvarId! then
        pos := i
        break
    res := res.insertIdxIfInBounds pos x
  return res

/-- The main loop: walk through the binders of `type`, applying `prf` to new arguments. -/
partial def transform (setIdxs : Array Nat) (type prf : Expr) (i : Nat) (s : State) :
    MetaM (Expr × Expr × Array Name) := do
  match type with
  | .forallE n d b bi =>
    let d := d.headBeta
    if setIdxs.contains i then
      let some α := setArg? d
        | throwError "argument {n} has type{indentExpr d}\nwhich is not of the form `Set α`"
      let u ← mkAppOptM `Set.univ #[α]
      transform setIdxs (b.instantiate1 u) (mkApp prf u) (i + 1)
        { s with univs := s.univs.push u }
    else if (← isProp d) && s.univs.any (·.occurs d) then
      let r ← simpUniv d
      if r.expr.isTrue then
        let pf ← mkOfEqTrue (← r.getProof)
        transform setIdxs (b.instantiate1 pf) (mkApp prf pf) (i + 1)
          { s with dropped := s.dropped.push (userName n) }
      else
        let isCls := (← isClass? r.expr).isSome
        -- If the hypothesis simplifies to an instance that is already available, drop it.
        if isCls then
          if let some inst ← synthInstance? r.expr then
            let pf ← r.mkEqMPR inst
            return ← transform setIdxs (b.instantiate1 pf) (mkApp prf pf) (i + 1)
              { s with dropped := s.dropped.push (userName n) }
        let (n', bi') ←
          if isCls && !bi.isInstImplicit then pure (← mkFreshUserName `inst, .instImplicit)
          else if !isCls && bi.isInstImplicit then pure (n, .default)
          else pure (n, bi)
        withLocalDecl n' bi' r.expr fun h => do
          let pf ← r.mkEqMPR h
          let s := { s with newXs := s.newXs.push h }
          let s := if bi'.isInstImplicit && !bi.isInstImplicit then
            { s with promoted := s.promoted.push h } else s
          transform setIdxs (b.instantiate1 pf) (mkApp prf pf) (i + 1) s
    else
      withLocalDecl n bi d fun x =>
        transform setIdxs (b.instantiate1 x) (mkApp prf x) (i + 1)
          { s with newXs := s.newXs.push x }
  | _ =>
    let r ← simpUniv type
    if r.expr.isTrue then
      throwError "after specializing to `univ`, the conclusion simplifies to `True`"
    let prf ← r.mkEqMP prf
    let mkResult (xs : Array Expr) : MetaM (Expr × Expr) := do
      let newType ← mkForallFVars xs r.expr
      let newPrf ← mkLambdaFVars xs prf
      return (newType, newPrf)
    -- Try to move the new instance arguments to the left; fall back to the original order.
    let xs ← reorderBinders s.newXs s.promoted
    let (newType, newPrf) ← try
        let res ← mkResult xs
        Meta.check res.1
        Meta.check res.2
        pure res
      catch _ => mkResult s.newXs
    return (newType, newPrf, s.dropped)

/-- Find the indices of the binders of `type` that should be specialized to `Set.univ`. -/
def findSetArgs (type : Expr) (sets : Array Ident) : MetaM (Array Nat) :=
  forallTelescope type fun xs _ => do
    let mut candidates : Array (Nat × Name) := #[]
    for h : i in [0:xs.size] do
      let decl ← xs[i].fvarId!.getDecl
      if (setArg? decl.type).isSome then
        candidates := candidates.push (i, decl.userName)
    if sets.isEmpty then
      match candidates with
      | #[(i, _)] => return #[i]
      | #[] => throwError "`to_univ`: the declaration has no arguments of type `Set _`"
      | _ =>
        throwError "`to_univ`: the declaration has several arguments of type `Set _`: \
          {candidates.map (·.2)}; use `(sets := ...)` to choose some of them"
    sets.mapM fun id => do
      let some (i, _) := candidates.find? (userName ·.2 == id.getId)
        | throwErrorAt id "`to_univ`: {id} is not an argument of type `Set _`; \
            available arguments: {candidates.map (·.2)}"
      return i

/-- Format the expected `(drop := ...)` argument. -/
def dropArgString (names : Array Name) : String :=
  " (drop := " ++ " ".intercalate (names.toList.map toString) ++ ")"

/-- The original text of an optional argument, preceded by a space (empty if it is absent). -/
def reprintArg (stx : Syntax) : String :=
  match stx.reprint.map (·.trimAscii.toString) with
  | some s => if s.isEmpty then "" else " " ++ s
  | none => ""

/-- Make the binders named `names` explicit, both in the type `type` and in the proof `value`
(which abstracts over the same binders). Also return the names that were found.
Only the leading binders shared by `type` and `value` are considered. -/
def makeExplicit (names : Array Name) : Expr → Expr → Expr × Expr × Array Name
  | .forallE n d b bi, .lam n' d' b' bi' =>
    let (b, b', found) := makeExplicit names b b'
    if names.contains (userName n) then
      (.forallE n d b .default, .lam n' d' b' .default, found.push (userName n))
    else
      (.forallE n d b bi, .lam n' d' b' bi', found)
  | type, value => (type, value, #[])

/-- Implementation of the `to_univ` attribute. -/
def toUnivImpl (src : Name) (ref : Syntax) (kind : AttributeKind) : AttrM Name := do
  let `(attr| to_univ $[?%$verbose]? $args:toUnivArgs) := ref | throwUnsupportedSyntax
  let `(toUnivArgs| $[$ns?:nsArg]? $[$tgtId?]? $[$sets?:setsArg]? $[$drop?:dropArg]?
      $[$explicit?:explicitArg]?
      $optAttr $[$doc?]?) := args
    | throwUnsupportedSyntax
  unless kind == .global do throwAttrMustBeGlobal `to_univ kind
  let sets : Array Ident ← sets?.mapM (fun
    | `(setsArg| (sets := $ids*)) => pure ids
    | _ => throwUnsupportedSyntax) <&> (·.getD #[])
  let expected : Array Name ← drop?.mapM (fun
    | `(dropArg| (drop := $ids*)) => pure (ids.map (·.getId))
    | _ => throwUnsupportedSyntax) <&> (·.getD #[])
  let explicitIds : Array Ident ← explicit?.mapM (fun
    | `(explicitArg| (explicit := $ids*)) => pure ids
    | _ => throwUnsupportedSyntax) <&> (·.getD #[])
  -- The new declaration is private if and only if the original one is.
  let isPrivate := isPrivateName src
  let nsName? : Option Name ← ns?.mapM fun
    | `(nsArg| (ns := $id)) => pure id.getId
    | _ => throwUnsupportedSyntax
  let tgt ← targetName src nsName? (tgtId?.map (·.getId))
  let env ← getEnv
  let tgt := if isPrivate then mkPrivateName env tgt else tgt
  withExporting (isExporting := !isPrivate) <| MetaM.run' do
    checkNotAlreadyDeclared tgt
    let info ← withoutExporting <| getConstInfo src
    unless (← isProp info.type) do
      throwError "`to_univ` can only be used on theorems (proofs of propositions)"
    let setIdxs ← findSetArgs info.type sets
    let value := Expr.const src (info.levelParams.map mkLevelParam)
    -- The proof may use privately imported constants (e.g., the `_simp_1` lemmas generated by
    -- `simp`), since theorem bodies are never exposed. The statement is checked below.
    let (newType, newValue, dropped) ← withoutExporting <|
      transform setIdxs info.type value 0 {}
    let newType ← instantiateMVars newType
    for c in newType.getUsedConstants do
      unless (← getEnv).contains c do
        throwError "`to_univ`: the generated statement uses `{c}`, \
          which is not available in the public scope; consider importing it publicly\
          {indentExpr newType}"
    let newValue ← instantiateMVars newValue
    let (newType, newValue, found) := makeExplicit (explicitIds.map (·.getId)) newType newValue
    for id in explicitIds do
      unless found.contains id.getId do
        throwErrorAt id "`to_univ`: {id} is not an argument of the generated lemma\
          {indentExpr newType}"
    addDeclarationRangesFromSyntax tgt (← getRef) ((tgtId?.map (·.raw)).getD ref)
    warnIfImplicitIllTyped ref tgt newType
    -- Theorem bodies are never exposed.
    withoutExporting <| addDecl <| ← mkThmOrUnsafeDef
      { levelParams := info.levelParams, type := newType, name := tgt, value := newValue }
    if isProtected (← getEnv) src then
      setEnv <| addProtected (← getEnv) tgt
    if doc?.isNone then
      addDocStringCore tgt s!"Specialization of `{privateToUserName src}` to `Set.univ`, \
        generated by the `@[to_univ]` attribute."
    -- Check that the dropped hypotheses are exactly the ones listed by the user.
    unless dropped.all expected.contains && expected.all dropped.contains do
      let msg := m!"`to_univ` dropped the hypotheses {dropped}, \
        but `(drop := ...)` lists {expected}"
      -- Replace the `(drop := ...)` argument, or insert it after the name/`(sets := ...)`.
      let (span, text) := match drop?, sets? with
        | some stx, _ => (stx.raw, if dropped.isEmpty then "" else dropArgString dropped)
        | none, some stx => (stx.raw, "(sets := " ++
            " ".intercalate (sets.toList.map fun (s : Ident) => toString s.getId) ++ ")" ++
            dropArgString dropped)
        | none, none => match tgtId? with
          | some tgtId => (tgtId.raw, toString tgtId.getId ++ dropArgString dropped)
          -- No name: rewrite the whole attribute (`to_univ?` is a macro, so we can't insert
          -- the argument right after the keyword).
          | none => (ref, "to_univ" ++ (if verbose.isSome then "?" else "") ++
              ((ns?.map reprintArg).getD "") ++
              dropArgString dropped ++ ((explicit?.map reprintArg).getD "") ++
              reprintArg optAttr ++ ((doc?.map reprintArg).getD ""))
      logWarningAt ((drop?.map fun (s : TSyntax ``dropArg) => s.raw).getD ref) <| msg ++
        (← MessageData.hint m!"Update the list of dropped hypotheses:"
          #[{ suggestion := .string text, span? := span }] (ref? := span))
    Term.TermElabM.run' do
      let attrs ← elabOptAttrArg optAttr
      Term.applyAttributes src attrs
      Term.applyAttributes tgt attrs
      if let some tgtId := tgtId? then
        Term.addTermInfo' tgtId (← mkConstWithLevelParams tgt) (isBinder := true)
      -- TODO: `Syntax.missing` means we do not add binders to the context,
      -- so the docstring is going to have incomplete syntax highlighting.
      if let some doc := doc? then
        addDocString tgt Syntax.missing doc
    if verbose.isSome then
      logInfoAt ref (.signature tgt)
  return tgt

initialize registerBuiltinAttribute {
    name := `to_univ
    descr := "Generate a version of a lemma with a `Set` argument specialized to `Set.univ`"
    applicationTime := .afterCompilation
    add := (discard <| toUnivImpl · · ·)
  }

end Mathlib.Tactic.ToUniv

end

/-! Basic logic lemmas used to clean up the hypotheses after specializing to `Set.univ`. -/
attribute [univ_simps] true_implies implies_true forall_const and_true true_and eq_self iff_self
