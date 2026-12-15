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

/-- Arguments of the `to_univ` attribute. -/
syntax toUnivArgs := ppSpace ident (setsArg)? (dropArg)? optAttrArg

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
* `(attr := simp, to_additive, ...)` applies the given attributes to both the original lemma
  and the new one (in this order), as in `@[reassoc]`. To tag only the new lemma,
  use `attribute [...] newName` after the declaration.

The name `newName` is resolved relative to the namespace of the original declaration
(e.g., `@[to_univ bar]` on `Foo.foo` generates `Foo.bar`); use `_root_.newName` to override this.

`@[to_univ? newName ...]` also prints the statement of the new lemma; this is useful in tests:
`/-- info: ... -/ #guard_msgs in @[to_univ? newName] theorem ...`.
-/
syntax (name := to_univ) "to_univ" "?"? toUnivArgs : attr

@[inherit_doc to_univ]
macro "to_univ?" rest:toUnivArgs : attr => `(attr| to_univ ? $rest)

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

/-- Implementation of the `to_univ` attribute. -/
def toUnivImpl (src : Name) (ref : Syntax) (kind : AttributeKind) : AttrM Name := do
  let `(attr| to_univ $[?%$verbose]? $args:toUnivArgs) := ref | throwUnsupportedSyntax
  let `(toUnivArgs| $tgtId $[$sets?:setsArg]? $[$drop?:dropArg]? $optAttr) := args
    | throwUnsupportedSyntax
  unless kind == .global do throwAttrMustBeGlobal `to_univ kind
  let sets : Array Ident ← sets?.mapM (fun
    | `(setsArg| (sets := $ids*)) => pure ids
    | _ => throwUnsupportedSyntax) <&> (·.getD #[])
  let expected : Array Name ← drop?.mapM (fun
    | `(dropArg| (drop := $ids*)) => pure (ids.map (·.getId))
    | _ => throwUnsupportedSyntax) <&> (·.getD #[])
  -- The new declaration is private if and only if the original one is.
  let isPrivate := isPrivateName src
  let tgt := tgtId.getId
  let tgt := if tgt.getRoot == `_root_ then tgt.replacePrefix `_root_ .anonymous
    else (privateToUserName src).getPrefix ++ tgt
  let env ← getEnv
  let tgt := if isPrivate then mkPrivateName env tgt else tgt
  withExporting (isExporting := !isPrivate) <| MetaM.run' do
    checkNotAlreadyDeclared tgt
    let info ← withoutExporting <| getConstInfo src
    unless (← isProp info.type) do
      throwError "`to_univ` can only be used on theorems (proofs of propositions)"
    let setIdxs ← findSetArgs info.type sets
    let value := Expr.const src (info.levelParams.map mkLevelParam)
    let (newType, newValue, dropped) ← transform setIdxs info.type value 0 {}
    let newType ← instantiateMVars newType
    let newValue ← instantiateMVars newValue
    addDeclarationRangesFromSyntax tgt (← getRef) tgtId
    warnIfImplicitIllTyped ref tgt newType
    -- Theorem bodies are never exposed.
    withoutExporting <| addDecl <| ← mkThmOrUnsafeDef
      { levelParams := info.levelParams, type := newType, name := tgt, value := newValue }
    if isProtected (← getEnv) src then
      setEnv <| addProtected (← getEnv) tgt
    addDocStringCore tgt s!"Specialization of `{src}` to `Set.univ`, \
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
        | none, none => (tgtId.raw, toString tgtId.getId ++ dropArgString dropped)
      logWarningAt ((drop?.map fun (s : TSyntax ``dropArg) => s.raw).getD ref) <| msg ++
        (← MessageData.hint m!"Update the list of dropped hypotheses:"
          #[{ suggestion := .string text, span? := span }] (ref? := span))
    Term.TermElabM.run' do
      let attrs ← elabOptAttrArg optAttr
      Term.applyAttributes src attrs
      Term.applyAttributes tgt attrs
      Term.addTermInfo' tgtId (← mkConstWithLevelParams tgt) (isBinder := true)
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
