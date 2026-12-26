/-
Copyright (c) 2022 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro
-/
module

public meta import Lean.Elab.Tactic.Try  -- shake: keep (`register_try?_tactic` command dependency)
public meta import Lean.Meta.Tactic.Try.Collect
public meta import Mathlib.Lean.Expr.Rat
public meta import Mathlib.Util.Qq
public import Mathlib.Tactic.NormNum.Result

/-!
# `norm_num` core functionality

This file sets up the `norm_num` tactic and the `@[norm_num]` attribute,
which allow for plugging in new normalization functionality around a simp-based driver.
The actual behavior is in `@[norm_num]`-tagged definitions in `Tactic.NormNum.Basic`
and elsewhere.
-/

public meta section

open Lean
open Lean.Meta Qq Lean.Elab Term

/-- `@[norm_num e]`, where `e` is an expression (optionally with `_`s) adds the tagged definition,
of type `NormNumExt`, to the set of normalization procedures used by the `norm_num` tactic, such
that it will fire on expressions matching the form `e`. Use holes in `e` to indicate arbitrary
subexpressions, for example `@[norm_num _ + _]` will match any addition.

* `@[norm_num e1, e2, ...]` will match either `e1` or `e2` or ...

Example:
```code lean
@[norm_num -_] def evalNeg : NormNumExt where eval {u α} e := do
  let .app (f : Q($α → $α)) (a : Q($α)) ← whnfR e | failure
  let ra ← derive a
  let rα ← inferRing α
  ra.neg
```
-/
syntax (name := norm_num) "norm_num " term,+ : attr

namespace Mathlib
namespace Meta.NormNum

initialize registerTraceClass `Tactic.norm_num

/--
An extension for `norm_num`.
-/
structure NormNumExt where
  /-- The extension should be run in the `pre` phase when used as simp plugin. -/
  pre := true
  /-- The extension should be run in the `post` phase when used as simp plugin. -/
  post := true
  /-- Attempts to prove an expression is equal to some explicit number of the relevant type. -/
  eval {u : Level} {α : Q(Type u)} (e : Q($α)) : MetaM (Result e)
  /-- The name of the `norm_num` extension. -/
  name : Name := by exact decl_name%

variable {u : Level}

/-- Read a `norm_num` extension from a declaration of the right type. -/
def mkNormNumExt (n : Name) : ImportM NormNumExt := do
  let { env, opts, .. } ← read
  IO.ofExcept <| unsafe env.evalConstCheck NormNumExt opts ``NormNumExt n

/-- Each `norm_num` extension is labelled with a collection of patterns
which determine the expressions to which it should be applied. -/
abbrev Entry := Array (Array DiscrTree.Key) × Name

/-- The state of the `norm_num` extension environment -/
structure NormNums where
  /-- The tree of `norm_num` extensions. -/
  tree : DiscrTree NormNumExt := {}
  /-- Erased `norm_num`s. -/
  erased : PHashSet Name := {}
  deriving Inhabited

/-- Environment extensions for `norm_num` declarations -/
initialize normNumExt : ScopedEnvExtension Entry (Entry × NormNumExt) NormNums ←
  -- we only need this to deduplicate entries in the DiscrTree
  have : BEq NormNumExt := ⟨fun _ _ ↦ false⟩
  /- Insert `v : NormNumExt` into the tree `dt` on all key sequences given in `kss`. -/
  let insert kss v dt := kss.foldl (fun dt ks ↦ dt.insertKeyValue ks v) dt
  registerScopedEnvExtension {
    mkInitial := pure {}
    ofOLeanEntry := fun _ e@(_, n) ↦ return (e, ← mkNormNumExt n)
    toOLeanEntry := (·.1)
    addEntry := fun { tree, erased } ((kss, n), ext) ↦
      { tree := insert kss ext tree, erased := erased.erase n }
  }

/-- Run each registered `norm_num` extension on an expression, returning a `NormNum.Result`. -/
def derive {α : Q(Type u)} (e : Q($α)) (post := false) : MetaM (Result e) := do
  if e.isRawNatLit then
    let lit : Q(ℕ) := e
    return .isNat (q(Nat.instAddMonoidWithOne) : Q(AddMonoidWithOne ℕ))
      lit (q(IsNat.raw_refl $lit) : Expr)
  profileitM Exception "norm_num" (← getOptions) do
    let s ← saveState
    let normNums := normNumExt.getState (← getEnv)
    let arr ← normNums.tree.getMatch e
    for ext in arr do
      if (bif post then ext.post else ext.pre) && ! normNums.erased.contains ext.name then
        try
          let new ← withReducibleAndInstances <| ext.eval e
          trace[Tactic.norm_num] "{ext.name}:\n{e} ==> {new}"
          return new
        catch err =>
          trace[Tactic.norm_num] "{ext.name} failed {e}: {err.toMessageData}"
          s.restore
    throwError "{e}: no norm_nums apply"

/-- Run each registered `norm_num` extension on a typed expression `e : α`,
returning a typed expression `lit : ℕ`, and a proof of `isNat e lit`. -/
def deriveNat {α : Q(Type u)} (e : Q($α))
    (_inst : Q(AddMonoidWithOne $α) := by with_reducible assumption) :
    MetaM ((lit : Q(ℕ)) × Q(IsNat $e $lit)) := do
  let .isNat _ lit proof ← derive e | failure
  pure ⟨lit, proof⟩

/-- Run each registered `norm_num` extension on a typed expression `e : α`,
returning a typed expression `lit : ℤ`, and a proof of `IsInt e lit` in expression form. -/
def deriveInt {α : Q(Type u)} (e : Q($α))
    (_inst : Q(Ring $α) := by with_reducible assumption) :
    MetaM ((lit : Q(ℤ)) × Q(IsInt $e $lit)) := do
  let some ⟨_, lit, proof⟩ := (← derive e).toInt | failure
  pure ⟨lit, proof⟩

/-- Run each registered `norm_num` extension on a typed expression `e : α`,
returning a rational number, typed expressions `n : ℤ` and `d : ℕ` for the numerator and
denominator, and a proof of `IsRat e n d` in expression form. -/
def deriveRat {α : Q(Type u)} (e : Q($α))
    (_inst : Q(DivisionRing $α) := by with_reducible assumption) :
    MetaM (ℚ × (n : Q(ℤ)) × (d : Q(ℕ)) × Q(IsRat $e $n $d)) := do
  let some res := (← derive e).toRat' | failure
  pure res

/-- Run each registered `norm_num` extension on a typed expression `p : Prop`,
and returning the truth or falsity of `p' : Prop` from an equivalence `p ↔ p'`. -/
def deriveBool (p : Q(Prop)) : MetaM ((b : Bool) × BoolResult p b) := do
  let .isBool b prf ← derive q($p) | failure
  pure ⟨b, prf⟩

/-- Run each registered `norm_num` extension on a typed expression `p : Prop`,
and returning the truth or falsity of `p' : Prop` from an equivalence `p ↔ p'`. -/
def deriveBoolOfIff (p p' : Q(Prop)) (hp : Q($p ↔ $p')) :
    MetaM ((b : Bool) × BoolResult p' b) := do
  let ⟨b, pb⟩ ← deriveBool p
  match (dependent := true) b with
  | true  => return ⟨true, q(Iff.mp $hp $pb)⟩
  | false => return ⟨false, q((Iff.not $hp).mp $pb)⟩

/-- Run each registered `norm_num` extension on an expression,
returning a `Simp.Result`. -/
def eval (e : Expr) (post := false) : MetaM Simp.Result := do
  if e.isExplicitNumber then return { expr := e }
  let ⟨_, _, e⟩ ← inferTypeQ' e
  (← derive e post).toSimpResult

/-- Erases a name marked `norm_num` by adding it to the state's `erased` field and
  removing it from the state's list of `Entry`s. -/
def NormNums.eraseCore (d : NormNums) (declName : Name) : NormNums :=
  { d with erased := d.erased.insert declName }

/--
Erase a name marked as a `norm_num` attribute.

Check that it does in fact have the `norm_num` attribute by making sure it names a `NormNumExt`
found somewhere in the state's tree, and is not erased.
-/
def NormNums.erase {m : Type → Type} [Monad m] [MonadError m] (d : NormNums) (declName : Name) :
    m NormNums := do
  unless d.tree.values.any (·.name == declName) && ! d.erased.contains declName
  do
    throwError "'{declName}' does not have [norm_num] attribute"
  return d.eraseCore declName

initialize registerBuiltinAttribute {
  name := `norm_num
  descr := "adds a norm_num extension"
  applicationTime := .afterCompilation
  add := fun declName stx kind ↦ match stx with
    | `(attr| norm_num $es,*) => do
      let env ← getEnv
      ensureAttrDeclIsMeta `norm_num declName kind
      unless (env.getModuleIdxFor? declName).isNone do
        throwError "invalid attribute 'norm_num', declaration is in an imported module"
      if (IR.getSorryDep env declName).isSome then return -- ignore in progress definitions
      let ext ← mkNormNumExt declName
      let keys ← MetaM.run' <| es.getElems.mapM fun stx ↦ do
        let e ← TermElabM.run' <| withSaveInfoContext <| withAutoBoundImplicit <|
          withReader ({ · with ignoreTCFailures := true }) do
            let e ← elabTerm stx none
            let (_, _, e) ← lambdaMetaTelescope (← mkLambdaFVars (← getLCtx).getFVars e)
            return e
        DiscrTree.mkPath e
      normNumExt.add ((keys, declName), ext) kind
      -- TODO: track what `[norm_num]` decls are actually used at use sites
      recordExtraRevUseOfCurrentModule
    | _ => throwUnsupportedSyntax
  erase := fun declName => do
    let s := normNumExt.getState (← getEnv)
    let s ← s.erase declName
    modifyEnv fun env => normNumExt.modifyState env fun _ => s
}

/-- A simp plugin which calls `NormNum.eval`. -/
def tryNormNum (post := false) (e : Expr) : SimpM Simp.Step := do
  try
    return .done (← eval e post)
  catch _ =>
    return .continue

section simprocs

/-- Expose a `norm_num` extension as a simproc.

Note that the resulting simproc will recursively normalize subexpressions using `norm_num`
extensions before returning, since the wrapped `NormNumExt.eval` calls `derive` on subexpressions.
(As such, it returns `.done` on success.)

This safely reverts the `MetaM` state if the `norm_num` extension fails, in which case the
simproc returns `.continue`.

The extension's `pre` and `post` fields are not consulted here: they select the phases in which
`norm_num_simproc` registers the simproc. -/
def NormNumExt.toSimproc (ext : NormNumExt) : Simp.Simproc := fun e => do
  let eval : MetaM (Option Simp.Result) := observing? do
    let ⟨_, _, e⟩ ← inferTypeQ' e
    let r ← withReducibleAndInstances <| ext.eval e
    r.toSimpResult
  let some r ← eval | return .continue
  return .done r

/-- Declare a `norm_num` extension and register it as a simproc in the given simproc sets:
```
norm_num_simproc [simp, seval] evalNatFib (Nat.fib _) where
  eval {_ _} e := ...
```
This declares `evalNatFib : Simp.Simproc` and `evalNatFib.normNumExt : NormNumExt`, registers
the extension under `@[norm_num Nat.fib _]`, and registers the simproc under `[simp, seval]`.
Registering in `seval` makes the procedure available to `grind`.

If omitted, the simproc sets default to `[simp]`.

`simp` is *not* included in the simproc sets by default if any simproc sets are provided
explicitly. For example, `norm_num_simproc [seval]` will only register the simproc for `seval`.

Likewise, `norm_num_simproc []` registers a `norm_num` extension and produces a
user-accessible simproc (available through e.g. `simp only [evalNatFib]`) but does not activate it
in any simproc set. Note that the `norm_num` extension will be activated in `norm_num` in all cases.

A `local` or `scoped` modifier applies to both the `norm_num` registration and the selected simproc
sets.

The extension's `pre` and `post` fields (both `true` by default) choose the phases of `simp` in
which the simproc is registered, as they do for `norm_num`: `pre := false` registers it only as a
`post` simproc, and `post := false` only as a `pre` (`↓`) simproc. Setting both to `false` is an
error, since the simproc would never run.

Both declarations are generated as `public meta`, so the command does not need to be used inside a
`public meta section`. -/
syntax (docComment)? Parser.Term.attrKind "norm_num_simproc" (" [" ident,* "]")? ident
  " (" term ")" Parser.Command.declVal : command

open Command in
elab_rules : command
  | `($[$doc?:docComment]? $kind:attrKind norm_num_simproc%$tk
      $[[$sets:ident,*]]? $name:ident ($pat:term) $val:declVal) => withRef tk do
    let extName := mkIdentFrom name (name.getId ++ `normNumExt)
    elabCommand <| ← `(/-- The extension underlying the companion simproc. -/
      public meta def%$tk $extName : NormNumExt $val:declVal)
    -- Apply this outside the definition's namespace so `scoped` uses the user's namespace.
    elabCommand <| ← `(attribute%$tk [$kind norm_num $pat] $extName)
    let extDecl ← liftCoreM <| realizeGlobalConstNoOverload extName
    let ext ← liftCoreM do
      IO.ofExcept <| unsafe (← getEnv).evalConstCheck NormNumExt (← getOptions) ``NormNumExt extDecl
    unless ext.pre || ext.post do
      throwErrorAt name "`norm_num_simproc` needs an extension with `pre := true` or \
        `post := true`, since otherwise the simproc would never run."
    let simprocDeclVal ← withRef val `(Parser.Command.declVal| := NormNumExt.toSimproc $extName)
    elabCommand <| ← `($[$doc?:docComment]? public meta def%$tk $name : Simp.Simproc
      $simprocDeclVal:declVal)
    elabCommand <| ← `(simproc_pattern%%$tk $pat => $name)
    let sets := sets.elim #[mkIdentFrom tk `simp] (·.getElems)
    -- One registration per phase the extension runs in: `↓` for `pre`, nothing for `post`.
    let phases := (if ext.pre then #[true] else #[]) ++ (if ext.post then #[false] else #[])
    -- The following is patterned off of the private `mkAttributeCmds` in `Init.Simproc`.
    for id in sets do
      withRef id do
        let (attrName, attrKey) :=
          if id.getId == `simp then (`simprocAttr, "simproc")
          else if id.getId == `seval then (`sevalprocAttr, "sevalproc")
          else
            let procAttr := id.getId.appendAfter "_proc"
            (`Parser.Attr ++ procAttr, procAttr.toString)
        let hadErrors := (← get).messages.hasErrors
        for pre in phases do
          let pre? : Option Syntax ← if pre then some <$> `(Parser.Tactic.simpPre| ↓) else pure none
          let attr : TSyntax `attr :=
            ⟨mkNode attrName #[mkAtomFrom id attrKey, mkOptionalNode pre?]⟩
          elabCommand <| ← `(attribute [$kind $attr] $name)
          -- Report an unknown simproc set once, rather than once per phase.
          if !hadErrors && (← get).messages.hasErrors then break

end simprocs

/-- A `Methods` implementation which calls `norm_num`. -/
def methods (simprocs : Simp.SimprocsArray := #[]) (useSimp := true) : Simp.Methods :=
  if useSimp then {
    pre := Simp.preDefault simprocs >> tryNormNum
    post := Simp.postDefault simprocs >> tryNormNum (post := true)
    discharge? := Simp.dischargeGround
  } else {
    pre := tryNormNum
    post := tryNormNum (post := true)
    discharge? := Simp.dischargeGround
  }

/-- Traverses the given expression using simp and normalises any numbers it finds. -/
def deriveSimp (ctx : Simp.Context) (simprocs : Simp.SimprocsArray := #[]) (useSimp := true)
    (e : Expr) : MetaM Simp.Result :=
  (·.1) <$> Simp.main e ctx (methods := methods simprocs useSimp)

/-- A discharger which calls `norm_num`, for use in downstream tactics populating `Simp.Methods`. -/
def discharge (simprocs : Simp.SimprocsArray := #[]) (useSimp := true) (e : Expr) :
    SimpM (Option Expr) := do
  (← deriveSimp (← readThe Simp.Context) simprocs useSimp e).ofTrue

open Tactic in
/-- Constructs a simp context from the simp argument syntax. -/
def getSimpContext (cfg args : Syntax) (simpOnly := false) :
    TacticM (Simp.Context × Simp.SimprocsArray) := do
  let { config, userConfig } ← elabSimpConfigCore cfg
  let simpTheorems ←
    if simpOnly then simpOnlyBuiltins.foldlM (·.addConst ·) {} else getSimpTheorems
  let simprocs ← if simpOnly then pure {} else Simp.getSimprocs
  let { ctx, simprocs, .. } ←
    elabSimpArgs args[0] (eraseLocal := false) (kind := .simp) (simprocs := #[simprocs])
      (← Simp.mkContext config (simpTheorems := #[simpTheorems])
        (congrTheorems := ← getSimpCongrTheorems) (userConfig := userConfig))
  return (ctx, simprocs)

open Elab Tactic in
/--
Elaborates a call to `norm_num only? [args]` or `norm_num1`.

* `args`: the `(simpArgs)?` syntax for simp arguments
* `loc`: the `(location)?` syntax for the optional location argument
* `simpOnly`: true if `only` was used in `norm_num`
* `useSimp`: false if `norm_num1` was used, in which case only the structural parts
  of `simp` will be used, not any of the post-processing that `simp only` does without lemmas
-/
def elabNormNum (cfg args loc : Syntax) (simpOnly := false) (useSimp := true) :
    TacticM Unit := withMainContext do
  let (ctx, simprocs) ← getSimpContext cfg args (!useSimp || simpOnly)
  let loc := expandOptLocation loc
  transformAtNondepPropLocation (fun e ctx ↦ deriveSimp ctx simprocs useSimp e) "norm_num" loc
    (ifUnchanged := .silent) (mayCloseGoalFromHyp := true) ctx

end Meta.NormNum

namespace Tactic
open Lean.Parser.Tactic Meta.NormNum

/--
`norm_num` normalizes numerical expressions in the goal. By default, it supports the operations
`+` `-` `*` `/` `⁻¹` `^` and `%` over types with (at least) an `AddMonoidWithOne` instance, such as
`ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`. In addition to evaluating numerical expressions, `norm_num` will use `simp`
to simplify the goal. If the goal has the form `A = B`, `A ≠ B`, `A < B` or `A ≤ B`, where `A` and
`B` are numerical expressions, `norm_num` will try to close it. It also has a relatively simple
primality prover (available if you import `Mathlib.Tactic.NormNum.Prime`).

This tactic is extensible. Extensions can allow `norm_num` to evaluate more kinds of expressions, or
to prove more kinds of propositions (such as, primality of natural numbers). See the `@[norm_num]`
attribute for further information on extending `norm_num`.

* `norm_num at l` normalizes at location(s) `l`.
* `norm_num [h1, ...]` adds the arguments `h1, ...` to the `simp` set in addition to the default
  `simp` set. All options for `simp` arguments are supported, in particular `←`, `↑` and `↓`.
* `norm_num only` does not use the default `simp` set for simplification. `norm_num only [h1, ...]`
  uses only the arguments `h1, ...` in addition to the routines tagged `@[norm_num]`.
  `norm_num only` still performs post-processing steps, like `simp only`, use `norm_num1` if you
  exclusively want to normalize numerical expressions.
* `norm_num (config := cfg)` uses `cfg` as configuration for `simp` calls (see the `simp` tactic for
  further details).

Examples:
```code lean
example : 43 ≤ 74 + (33 : ℤ) := by norm_num
example : ¬ (7-2)/(2*3) ≥ (1:ℝ) + 2/(3^2) := by norm_num
```
-/
elab (name := normNum)
    "norm_num" cfg:optConfig only:&" only"? args:(simpArgs ?) loc:(location ?) : tactic =>
  elabNormNum cfg args loc (simpOnly := only.isSome) (useSimp := true)

/--
`norm_num1` normalizes numerical expressions in the goal. It is a basic version of `norm_num`
that does not call `simp`.

By default, it supports the operations `+` `-` `*` `/` `⁻¹` `^` and `%` over types with (at least)
an `AddMonoidWithOne` instance, such as `ℕ`, `ℤ`, `ℚ`, `ℝ`, `ℂ`. If the goal has the form `A = B`,
`A ≠ B`, `A < B` or `A ≤ B`, where `A` and `B` are numerical expressions, `norm_num1` will try to
close it. It also has a relatively simple primality prover.
:e
This tactic is extensible. Extensions can allow `norm_num1` to evaluate more kinds of expressions,
or to prove more kinds of propositions. See the `@[norm_num]` attribute for further information on
extending `norm_num1`.

* `norm_num1 at l` normalizes at location(s) `l`.

Examples:
```code lean
example : 43 ≤ 74 + (33 : ℤ) := by norm_num1
example : ¬ (7-2)/(2*3) ≥ (1:ℝ) + 2/(3^2) := by norm_num1
```
-/
elab (name := normNum1) "norm_num1" loc:(location ?) : tactic =>
  elabNormNum mkNullNode mkNullNode loc (simpOnly := true) (useSimp := false)

open Lean Elab Tactic

@[inherit_doc normNum1] syntax (name := normNum1Conv) "norm_num1" : conv

/-- Elaborator for `norm_num1` conv tactic. -/
@[tactic normNum1Conv] def elabNormNum1Conv : Tactic := fun _ ↦ withMainContext do
  let (ctx, simprocs) ← getSimpContext mkNullNode mkNullNode true
  Conv.applySimpResult
    (← deriveSimp ctx simprocs (useSimp := false) (← instantiateMVars (← Conv.getLhs)))

@[inherit_doc normNum] syntax (name := normNumConv)
    "norm_num" optConfig &" only"? (simpArgs)? : conv

/-- Elaborator for `norm_num` conv tactic. -/
@[tactic normNumConv] def elabNormNumConv : Tactic := fun stx ↦ withMainContext do
  let (ctx, simprocs) ← getSimpContext stx[1] stx[3] !stx[2].isNone
  Conv.applySimpResult
    (← deriveSimp ctx simprocs (useSimp := true) (← instantiateMVars (← Conv.getLhs)))

/--
`#norm_num e`, where `e` is an expression, will print the `norm_num` form of `e`.
Unlike `norm_num`, this command does not fail when no simplifications are made.
`#norm_num` understands local variables, so you can use them to introduce parameters.

(In the variants below, the `:` is optional but helpful for the parser.)

* `#norm_num [h1, ...] : e` adds the arguments `h1, ...` to the `simp` set in addition to the
  default `simp` set. All options for `simp` arguments are supported, in particular `←`, `↑`
  and `↓`.
* `#norm_num only : e` and `#norm_num only [h1, ...] : e` do not use the default `simp` set for
  simplification.
* `#norm_num (config := cfg) : e` uses `cfg` as configuration for `simp` calls (see the `simp`
  tactic for further details).
-/
macro (name := normNumCmd) "#norm_num" cfg:optConfig o:(&" only")?
    args:(Parser.Tactic.simpArgs)? " :"? ppSpace e:term : command =>
  `(command| #conv norm_num $cfg:optConfig $[only%$o]? $(args)? => $e)

end Mathlib.Tactic

/-!
We register `norm_num` with the `hint` tactic.
-/

register_hint 1000 norm_num
register_try?_tactic (priority := 1000) norm_num
