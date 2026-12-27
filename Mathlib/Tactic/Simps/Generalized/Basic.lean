/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public meta import Mathlib.Tactic.Simps.Basic
public meta import Mathlib.Tactic.Translate.ToDual

/-!
# `simps!!`: registering generalized projections

The syntax of `simps!!` and of its registration attributes and commands, the data of generalized
projections and η-rules, and their registration: `@[simps_proj]`, `@[simps_eta]` and
`initialize_simps_projections!!`. See `Mathlib.Tactic.Simps.Generalized` for how they are used.
-/

public meta section

open Lean Meta Elab Term

namespace Lean.Parser.Attr

/-- `(name := n)` option of `@[simps_proj]`. -/
syntax simpsProjName := atomic(" (" &"name" " := ") ident ")"
/-- `(rules := l₁, …)` option of `@[simps_proj]`. -/
syntax simpsProjRules := atomic(" (" &"rules" " := ") ident,+ ")"
/-- `(attr := …)` option of `@[simps_proj]`. -/
syntax simpsProjAttrs := atomic(" (" &"attr" " := ") Parser.Term.attrInstance,* ")"
/-- `(self := x)` option of `@[simps_proj]`: `x` is the name of an argument, or its position
(starting at `1`). -/
syntax simpsProjSelf := atomic(" (" &"self" " := ") (ident <|> num) ")"
/-- Flags of `@[simps_proj]`. -/
syntax simpsProjFlag :=
  &" comp" <|> &" precomp" <|> &" as_prefix" <|> &" noRecurse" <|> &" nonDefault"
/-- An option of `@[simps_proj]`. See `Mathlib.Tactic.Simps.Generalized` for their meanings. -/
syntax simpsProjOpt :=
  simpsProjName <|> simpsProjSelf <|> simpsProjRules <|> simpsProjAttrs <|> simpsProjFlag

/-- `@[simps_proj]` registers a function `p : ∀ params (x : S) extras, R` as a generalized
projection for `simps!!`: every definition (or field of a definition) of type `S` tagged
`@[simps!!]` gets a lemma `p params t extras = rhs`.

`@[simps_proj comp]` on a morphism `p : ∀ args, A ⟶ B` registers `fun h ↦ h ≫ p args` as a
generalized projection of morphisms `h : W ⟶ A`, and `@[simps_proj precomp]` registers
`fun h ↦ p args ≫ h` for morphisms `h : B ⟶ W`.

See the module documentation of `Mathlib.Tactic.Simps.Generalized` for details and options. -/
syntax (name := simpsProj) "simps_proj" (simpsProjOpt)* : attr

/-- `@[simps_eta]` registers a theorem `∀ params (x : T), x = c (p₁ x) … (pₙ x)` as an η-rule for
`simps!!`, which uses it to state the lemmas of `noRecurse` generalized projections whose result
has type `T`. See the module documentation of `Mathlib.Tactic.Simps.Generalized`. -/
syntax (name := simpsEta) "simps_eta" : attr

/-- `@[simps!!]` is `@[simps!]` with generalized projections, registered with `@[simps_proj]`.
See the module documentation of `Mathlib.Tactic.Simps.Generalized`. It takes the same arguments
as `@[simps]`; projection names may also be the names of generalized projections. -/
syntax (name := simpsGen) "simps!!" "?"? simpsArgsRest : attr

@[inherit_doc simpsGen] macro "simps!!?" rest:simpsArgsRest : attr => `(attr| simps!! ? $rest)

end Lean.Parser.Attr

namespace Lean.Parser.Command

/-- `(p → q₁ … qₙ)`: the generalized projections `qᵢ` replace the projection `p`. -/
syntax simpsGenReplace := " (" ident " → " ident+ ")"

/-- `initialize_simps_projections!! N (p → q₁ … qₙ)` declares that `simps!!` doesn't generate
lemmas for the (genuine) projection `p` of a structure when one of the generalized projections
`N.qᵢ` (registered with `@[simps_proj]`) applies. For instance,
```
initialize_simps_projections!! PullbackCone (π → fst snd)
```
gives definitions of pullback cones lemmas about `PullbackCone.fst` and `PullbackCone.snd`
instead of `Cone.π`.

If the `qᵢ` and `p` have `to_dual` translations, the same is declared for those. -/
syntax (name := initializeSimpsProjectionsGen)
  "initialize_simps_projections!!" ident (simpsGenReplace)* : command

end Lean.Parser.Command

namespace Simps.Gen

open Mathlib.Tactic

/-- Where the name of a generalized projection goes in the name of a generated lemma. -/
inductive NamePos where
  /-- At the end (the default). -/
  | suffix
  /-- At the start. -/
  | «prefix»
  /-- Before the last component. -/
  | precomp
  deriving Inhabited, BEq, Repr

/-- How a registered declaration `p` gives a generalized projection. -/
inductive ProjKind where
  /-- `p` itself is the generalized projection. -/
  | direct
  /-- `p` is a morphism, and the generalized projection is `fun h ↦ h ≫ p`. -/
  | comp
  /-- `p` is a morphism, and the generalized projection is `fun h ↦ p ≫ h`. -/
  | precomp
  deriving Inhabited, BEq, Repr

/-- The kind of the `to_dual` translation of a generalized projection. -/
def ProjKind.dual : ProjKind → ProjKind
  | .direct => .direct
  | .comp => .precomp
  | .precomp => .comp

/-- A generalized projection, registered with `@[simps_proj]`. -/
structure GenProj where
  /-- The registered declaration. -/
  declName : Name
  /-- The name of the projection, used in the names of generated lemmas. -/
  name : String
  /-- How `declName` gives the generalized projection. -/
  kind : ProjKind := .direct
  /-- The universe parameters of `type` and `value` (those of `declName`). -/
  levelParams : List Name
  /-- The type of the generalized projection, `∀ params (x : S) extras, R`. -/
  type : Expr
  /-- The generalized projection: `declName` itself, or a composition with it. -/
  value : Expr
  /-- The index of the self argument in `type`. -/
  selfIdx : Nat
  /-- The discrimination tree keys of the type of the self argument. -/
  keys : Array DiscrTree.Key
  /-- Where the name goes in generated lemma names. -/
  pos : NamePos := .suffix
  /-- Extra lemmas to simplify with when computing right-hand sides. -/
  rules : Array Name := #[]
  /-- Extra attributes for the generated lemmas (`attrInstance` syntax). -/
  attrs : Array Syntax := #[]
  /-- Whether to recurse into the result. -/
  recurse : Bool := true
  /-- Whether lemmas are generated for this projection by default. -/
  isDefault : Bool := true
  /-- The options of the `@[simps_proj]` attribute, to recognize its application by `to_dual` to
  the dual declaration. -/
  opts : Array Syntax := #[]
  deriving Inhabited

instance : BEq GenProj := ⟨(·.declName == ·.declName)⟩

/-- An η-rule, registered with `@[simps_eta]`. -/
structure EtaRule where
  /-- The registered theorem. -/
  declName : Name
  /-- The index of the self argument (the left-hand side of the equation). -/
  selfIdx : Nat
  /-- The discrimination tree keys of the type of the self argument. -/
  keys : Array DiscrTree.Key
  deriving Inhabited

instance : BEq EtaRule := ⟨(·.declName == ·.declName)⟩

/-- The generalized projections, keyed by the type of their self argument, and by the name of
the registered declaration. -/
initialize projExt : SimpleScopedEnvExtension GenProj (DiscrTree GenProj × NameMap GenProj) ←
  registerSimpleScopedEnvExtension {
    initial := ({}, {})
    addEntry := fun (d, m) e => (d.insertKeyValue e.keys e, m.insert e.declName e) }

/-- The η-rules, keyed by the type of their self argument, and the set of their names. -/
initialize etaExt : SimpleScopedEnvExtension EtaRule (DiscrTree EtaRule × NameSet) ←
  registerSimpleScopedEnvExtension {
    initial := ({}, {})
    addEntry := fun (d, s) e => (d.insertKeyValue e.keys e, s.insert e.declName) }

/-- For each generalized projection (by the name of its declaration), the genuine projections
that `simps!!` doesn't generate lemmas for when it applies, declared with
`initialize_simps_projections!!`. -/
initialize hideExt : SimpleScopedEnvExtension (Name × Name) (NameMap (Array Name)) ←
  registerSimpleScopedEnvExtension {
    initial := {}
    addEntry := fun m (g, p) =>
      let ps := m.getD g #[]
      if ps.contains p then m else m.insert g (ps.push p) }

initialize registerTraceClass `simps.gen

/-! ### Registration -/

/-- The free variables `e` depends on: those occurring in it, and (recursively) in their types. -/
partial def depClosure (e : Expr) : MetaM FVarIdSet := do
  let rec go (todo : List FVarId) (acc : FVarIdSet) : MetaM FVarIdSet := do
    match todo with
    | [] => return acc
    | x :: todo =>
      if acc.contains x then go todo acc else
      let ty ← instantiateMVars (← x.getType)
      go ((collectFVars {} ty).fvarIds.toList ++ todo) (acc.insert x)
  go (collectFVars {} (← instantiateMVars e)).fvarIds.toList {}

/-- The index of the self argument of a generalized projection of type `type`: the last argument
whose type depends on all the arguments before it. -/
def findSelfIdx (type : Expr) : MetaM Nat :=
  forallTelescope type fun xs _ => do
    let mut best := none
    for h : i in [:xs.size] do
      let deps ← depClosure (← inferType xs[i])
      if (xs.extract 0 i).all (deps.contains ·.fvarId!) then best := some i
    let some i := best | throwError "no self argument found in{indentExpr type}"
    return i

/-- The discrimination tree keys for the type of the `selfIdx`-th argument of `type`. -/
def selfKeys (type : Expr) (selfIdx : Nat) : MetaM (Array DiscrTree.Key) := do
  let (xs, _, _) ← forallMetaBoundedTelescope type (selfIdx + 1)
  let some x := xs[selfIdx]? | throwError "not enough arguments in{indentExpr type}"
  withReducible <| DiscrTree.mkPath (← instantiateMVars (← inferType x))

/-- The first atom of `stx`. -/
partial def firstAtom : Syntax → String
  | .atom _ v => v
  | .node _ _ args => (args.map firstAtom).find? (· != "") |>.getD ""
  | _ => ""

/-- The `to_dual` translation of the declaration `n`, if there is one. -/
def dualName? (n : Name) : CoreM (Option Name) :=
  return Translate.findTranslationName? (← getEnv) ToDual.data n

/-- The type and the value of the generalized projection given by the declaration `decl`,
of kind `.comp` or `.precomp`, and the index of its self argument.

For `p : ∀ args, A ⟶ B` and `.comp`, this is `fun params {W} (h : W ⟶ A) extras ↦ h ≫ p args`,
where `params` are the arguments that `A` depends on and `extras` are the others. -/
def mkCompProj (decl : Name) (kind : ProjKind) : MetaM (Expr × Expr × Nat) := do
  let info ← getConstInfo decl
  let lvls := info.levelParams.map Level.param
  forallTelescope info.type fun xs body => do
    let body ← whnfR body
    let .const `Quiver.Hom us := body.getAppFn | throwError "`simps_proj`: with `comp` or \
      `precomp`, {.ofConstName decl} must be a morphism, but its type is{indentExpr body}"
    let #[obj, q, a, b] := body.getAppArgs |
      throwError "`simps_proj`: unexpected type{indentExpr body}"
    -- the arguments that the type of the self argument depends on (apart from `W`)
    let deps ← depClosure (mkApp3 body.getAppFn obj q (if kind == .comp then a else b))
    let params := xs.filter (deps.contains ·.fvarId!)
    let extras := xs.filter (!deps.contains ·.fvarId!)
    withLocalDecl `W .implicit obj fun w => do
    let selfTy := mkAppN (.const `Quiver.Hom us) <|
      if kind == .comp then #[obj, q, w, a] else #[obj, q, b, w]
    withLocalDeclD `h selfTy fun h => do
    let p := mkAppN (.const decl lvls) xs
    let val ← mkAppM `CategoryTheory.CategoryStruct.comp <|
      if kind == .comp then #[h, p] else #[p, h]
    let binders := params ++ #[w, h] ++ extras
    return (← mkForallFVars binders (← inferType val), ← mkLambdaFVars binders val,
      params.size + 1)

/-- The type and the value of the generalized projection given by the declaration `decl` itself,
with self argument the `selfIdx`-th one, and the index of its self argument.

This is `decl`, unless some arguments before the self argument don't occur in its type (like `W`
in `BinaryFan.IsLimit.lift {W : C} {s : BinaryFan X Y} (h : IsLimit s) (f : W ⟶ X) …`): those
are moved after the self argument, as they can't be found by unifying its type. -/
def mkDirectProj (decl : Name) (selfIdx : Nat) : MetaM (Expr × Expr × Nat) := do
  let info ← getConstInfo decl
  let c := Expr.const decl (info.levelParams.map .param)
  forallTelescope info.type fun xs _ => do
    let some self := xs[selfIdx]? | throwError "`simps_proj`: not enough arguments"
    let deps ← depClosure (← inferType self)
    let params := (xs.extract 0 selfIdx).filter (deps.contains ·.fvarId!)
    if params.size == selfIdx then return (info.type, c, selfIdx)
    let extras := xs.filter fun x => x != self && !params.contains x
    let binders := params.push self ++ extras
    let val := mkAppN c xs
    return (← mkForallFVars binders (← inferType val), ← mkLambdaFVars binders val, params.size)

open Lean.Parser.Attr in
/-- The generalized projection registered by `@[simps_proj opts]` on `decl`. If `dual`, this is
the application of the attribute to the `to_dual` translation of a declaration registered with
the same options: then `comp` and `precomp` are exchanged, and the `rules` are translated. -/
def mkGenProj (decl : Name) (opts : Array Syntax) (dual : Option Name) : MetaM GenProj := do
  let info ← getConstInfo decl
  unless info.hasValue (allowOpaque := false) && !info.isTheorem do
    throwError "`simps_proj`: {.ofConstName decl} must be a definition"
  let mut name := decl.lastComponentAsString
  let mut kind := ProjKind.direct
  let mut asPrefix := false
  let mut self? : Option Syntax := none
  let mut rules := #[]
  let mut attrs := #[]
  let mut recurse := true
  let mut isDefault := true
  for opt in opts do
    let opt := opt[0]
    match opt with
    | `(simpsProjName| (name := $n:ident)) => name := n.getId.toString
    | `(simpsProjRules| (rules := $ns:ident,*)) =>
      rules := rules ++ (← ns.getElems.mapM fun n => realizeGlobalConstNoOverloadWithInfo n)
    | `(simpsProjAttrs| (attr := $as:attrInstance,*)) => attrs := attrs ++ as.getElems.map (·.raw)
    | _ =>
      if opt.getKind == ``simpsProjSelf then
        self? := opt.getArgs.find? fun a => a.isIdent || a.isNatLit?.isSome
      else match (firstAtom opt).trimAscii.toString with
        | "comp" => kind := .comp
        | "precomp" => kind := .precomp
        | "as_prefix" => asPrefix := true
        | "noRecurse" => recurse := false
        | "nonDefault" => isDefault := false
        | _ => throwErrorAt opt "unknown `simps_proj` option"
  if dual.isSome then
    kind := kind.dual
    rules ← rules.mapM fun r => do
      let some r' ← dualName? r | throwError "`simps_proj`: the rule {.ofConstName r} has no \
        `to_dual` translation. Register {.ofConstName decl} separately."
      pure r'
  let (type, value, selfIdx) ← match kind with
    | .direct =>
      let selfIdx ← match self? with
        | none => findSelfIdx info.type
        | some x => forallTelescope info.type fun xs _ => do
          if let some n := x.isNatLit? then
            unless 0 < n && n ≤ xs.size do
              throwErrorAt x "`simps_proj`: {.ofConstName decl} has {xs.size} arguments"
            return n - 1
          let some i ← xs.findIdxM? fun x' => return (← x'.fvarId!.getUserName) == x.getId |
            throwErrorAt x "`simps_proj`: {.ofConstName decl} has no argument {x.getId}"
          return i
      mkDirectProj decl selfIdx
    | _ =>
      if let some x := self? then
        throwErrorAt x "`simps_proj`: `self` can't be used with `comp` or `precomp`"
      mkCompProj decl kind
  let keys ← selfKeys type selfIdx
  let pos := if asPrefix then .prefix else if kind == .precomp then .precomp else .suffix
  return {
    declName := decl
    levelParams := info.levelParams
    name := name
    kind := kind
    type := type
    value := value
    selfIdx := selfIdx
    keys := keys
    pos := pos
    rules := rules
    attrs := attrs
    recurse := recurse
    isDefault := isDefault
    opts := opts }

initialize registerBuiltinAttribute {
  name := `simpsProj
  descr := "register a generalized projection for `simps!!`"
  applicationTime := .afterCompilation
  add := fun decl stx kind => do
    let opts := stx[1].getArgs
    let projs := (projExt.getState (← getEnv)).2
    if projs.contains decl then
      throwError "`simps_proj`: {.ofConstName decl} is already registered"
    -- `@[to_dual (attr := simps_proj opts)]` applies `simps_proj opts` to both declarations: the
    -- second application is to the dual of a declaration registered with the same options
    let dual ← do
      let some src ← dualName? decl | pure none
      let some g := projs.find? src | pure none
      let sameOpts := g.opts.size == opts.size && (g.opts.zip opts).all fun (a, b) => a.structEq b
      pure <| if sameOpts then some src else none
    let g ← MetaM.run' <| mkGenProj decl opts dual
    trace[simps.gen] "registering {decl} as a generalized projection {g.name} \
      (to_dual translation of: {dual}), keyed on {g.keys}"
    projExt.add g kind }

/-- The structure that the self argument of `g` is an instance of. -/
def selfStructure (g : GenProj) : MetaM Name := do
  let (xs, _, _) ← forallMetaBoundedTelescope
    (g.type.instantiateLevelParams g.levelParams (g.levelParams.map fun _ => Level.zero))
    (g.selfIdx + 1)
  let some x := xs[g.selfIdx]? | throwError "not enough arguments in{indentExpr g.type}"
  let tgt ← whnfD (← inferType x)
  let some str := tgt.getAppFn.constName? | throwError "{.ofConstName g.declName} is not a \
    generalized projection of a structure"
  unless isStructure (← getEnv) str do throwError "{.ofConstName g.declName} is not a \
    generalized projection of a structure"
  return str

/-- The names of the projections of the structure `str` that `simps` uses: its fields,
including those of its parents, and its custom projections. -/
def projNames (str : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let custom := (Simps.structureExt.find? env str).elim #[] (·.2.map (·.name))
  return (getStructureFieldsFlattened env str ++ custom).foldl
    (fun ns n => if ns.contains n then ns else ns.push n) #[]

open Lean.Parser.Command Command in
elab_rules : command
  | `(initialize_simps_projections!! $ns:ident $[$groups:simpsGenReplace]*) => liftTermElabM do
    for group in groups do
      let `(simpsGenReplace| ($p:ident → $qs:ident*)) := group | throwUnsupportedSyntax
      for q in qs do
        let decl ← try realizeGlobalConstNoOverloadWithInfo (mkIdentFrom q (ns.getId ++ q.getId))
          catch _ => realizeGlobalConstNoOverloadWithInfo q
        let some g := (projExt.getState (← getEnv)).2.find? decl | throwErrorAt q
          "{.ofConstName decl} is not a generalized projection (registered with `@[simps_proj]`)"
        let str ← withRef q <| selfStructure g
        let names ← projNames str
        unless names.contains p.getId do
          throwErrorAt p "{p.getId} is not a projection of the structure {.ofConstName str}, \
            which {.ofConstName decl} is a generalized projection of. Its projections are: \
            {", ".intercalate (names.map (·.toString)).toList}"
        hideExt.add (decl, p.getId)
        -- the `to_dual` translation
        let some decl' ← dualName? decl | continue
        let owner := (findField? (← getEnv) str p.getId).getD str
        let some pDecl' ← dualName? (owner ++ p.getId) | continue
        trace[simps.gen] "{decl'} replaces {pDecl'}"
        hideExt.add (decl', .mkSimple pDecl'.lastComponentAsString)

initialize registerBuiltinAttribute {
  name := `simpsEta
  descr := "register an η-rule for `simps!!`"
  add := fun decl _ kind => do
    if (etaExt.getState (← getEnv)).2.contains decl then
      throwError "`simps_eta`: {.ofConstName decl} is already registered"
    let info ← getConstInfo decl
    let (selfIdx, keys) ← MetaM.run' <| forallTelescope info.type fun xs concl => do
      let some (_, lhs, _) := concl.eq? |
        throwError "`simps_eta`: {.ofConstName decl} must be an equation `x = …`"
      let some selfIdx := xs.idxOf? lhs |
        throwError "`simps_eta`: the left-hand side of {.ofConstName decl} must be a variable"
      return (selfIdx, ← selfKeys info.type selfIdx)
    etaExt.add { declName := decl, selfIdx, keys } kind }

/-! ### Looking up registrations -/

/-- Instantiates the generalized projection `g` for a self argument of type `tgt`: returns
`g.value` applied to its parameters (a function of the self argument and the extra arguments), or
`none` if `g` doesn't apply. -/
def instGenProj (g : GenProj) (tgt : Expr) : MetaM (Option Expr) := do
  let lvls ← g.levelParams.mapM fun _ => mkFreshLevelMVar
  let (xs, bis, _) ← forallMetaBoundedTelescope (g.type.instantiateLevelParams g.levelParams lvls)
    (g.selfIdx + 1)
  let some x := xs[g.selfIdx]? | return none
  unless ← isDefEq (← inferType x) tgt do return none
  let params := xs.pop
  for p in params, bi in bis do
    if bi.isInstImplicit && !(← p.mvarId!.isAssigned) then
      let .some inst ← trySynthInstance (← inferType p) | return none
      unless ← isDefEq p inst do return none
  let params ← params.mapM instantiateMVars
  if params.any (·.hasMVar) then return none
  let lvls ← lvls.mapM instantiateLevelMVars
  return (g.value.instantiateLevelParams g.levelParams lvls).beta params

/-- How specific the discrimination tree keys `keys` are: the number of keys that aren't `*`. -/
def specificity (keys : Array DiscrTree.Key) : Nat :=
  keys.foldl (fun n k => if k matches .star then n else n + 1) 0

/-- One step of unfolding of `e` at `.implicit` transparency, or `none` if there is none. -/
def implicitStep? (e : Expr) : MetaM (Option Expr) := withImplicit do
  let e' ← whnfCore e
  if e' != e then return some e'
  let some e' ← unfoldDefinition? e | return none
  return some (← whnfCore e')

/-- The maximal number of unfolding steps in `typeReducts`. -/
def maxReducts : Nat := 16

/-- The type `tgt`, followed by its successive unfoldings at `.implicit` transparency: at each
step, all the arguments of `tgt` that are terms (not types, instances or proofs) are unfolded by
one step, and so is its head, if it is a definition.

Discrimination trees only see through reducible definitions, so these are what generalized
projections and η-rules are looked up with. For an `@[implicit_reducible]` definition `A` of a
bundled object with `A.X := coequalizer f g`, the unfoldings of `A.X ⟶ W` include
`coequalizer f g ⟶ W`. -/
partial def typeReducts (tgt : Expr) : MetaM (Array Expr) := do
  go #[] (← instantiateMVars tgt)
where
  /-- `typeReducts`, with the unfoldings found so far `acc`. -/
  go (acc : Array Expr) (t : Expr) : MetaM (Array Expr) := do
    let acc := acc.push t
    if acc.size > maxReducts then return acc
    let fn := t.getAppFn
    let .const c _ := fn | return acc
    if !(← isProjectionFn c) then
      if let some t' ← implicitStep? t then return ← go acc t'
    let args := t.getAppArgs
    let info ← getFunInfoNArgs fn args.size
    let mut args' := args
    for h : i in [:args.size] do
      let a := args[i]
      if (info.paramInfo[i]?.any (·.isInstImplicit)) || (← isType a) || (← isProof a) then continue
      if let some a' ← implicitStep? a then args' := args'.set! i a'
    if args' == args then return acc
    go acc (mkAppN fn args')

/-- The generalized projections registered for the type `tgt` itself (up to unfolding of reducible
and `@[implicit_reducible]` definitions, see `typeReducts`), each with the result of `instGenProj`.
Those that apply after less unfolding take precedence over others with the same name. If
`implicit` is false, only reducible definitions are unfolded.

Of the generalized projections with the same name, only the most specific ones are used: for
instance, a projection registered for `W ⟶ kernel f` takes precedence over one registered for
`W ⟶ equalizer f g`, which `kernel f` unfolds to. -/
def ownGenProjsFor (tgt : Expr) (implicit := true) : MetaM (Array (GenProj × Expr)) := do
  let mut res := #[]
  for t in ← if implicit then typeReducts tgt else pure #[tgt] do
    let cands ← withReducible <| (projExt.getState (← getEnv)).1.getMatch t
    let gens ← cands.filterMapM fun g => do
      if res.any fun (g', _) => g'.name == g.name || g'.declName == g.declName then return none
      -- `tgt` rather than `t` if possible, so that the lemma is stated with the types as written
      if let some f ← withImplicit <| instGenProj g tgt then return some (g, f)
      let some f ← instGenProj g t | return none
      return some (g, f)
    res := res ++ gens.filter fun (g, _) =>
      gens.all fun (g', _) => g'.name != g.name || specificity g'.keys ≤ specificity g.keys
  return res

/-- The ancestors of the structure `tgt`, each once, as a function of a term of type `tgt` to the
corresponding term of the ancestor: `fun x ↦ x.toB.toA`, say. These are made of the projection
functions to parents, which are what instance resolution finds for the parents of a class. The
nearest ancestors come first, and the first path found to an ancestor is used. -/
def parentsOf (tgt : Expr) : MetaM (Array Expr) := do
  let env ← getEnv
  withLocalDeclD `x tgt fun x => do
    let mut res := #[]
    let mut seen : NameSet := {}
    let mut level := #[x]
    while !level.isEmpty do
      let mut next := #[]
      for px in level do
        let ty ← whnfD (← inferType px)
        let .const str us := ty.getAppFn | continue
        unless isStructure env str do continue
        for p in getStructureParentInfo env str do
          if seen.contains p.structName then continue
          seen := seen.insert p.structName
          next := next.push (mkApp (mkAppN (.const p.projFn us) ty.getAppArgs) px)
      res := res ++ next
      level := next
    res.mapM (mkLambdaFVars #[x])

/-- The generalized projections that apply to terms of type `tgt`, each with the result of
`instGenProj`: those registered for `tgt`, and, if `tgt` is a structure, those registered for its
ancestors (see `parentsOf`), which apply to the corresponding parent `x.toA` of `x : tgt`.

Of the generalized projections with the same name, only the most specific ones are used (see
`ownGenProjsFor`), and one registered for `tgt` takes precedence over one registered for a parent
of `tgt`, and one for a nearer ancestor over one for a farther one. If `implicit` is false, only
reducible definitions are unfolded to find them. -/
def genProjsFor (tgt : Expr) (implicit := true) : MetaM (Array (GenProj × Expr)) := do
  let mut gens ← ownGenProjsFor tgt implicit
  for toParent in ← parentsOf tgt do
    let fromParent ← forallBoundedTelescope (← inferType toParent) (some 1) fun xs parent => do
      let some x := xs[0]? | return #[]
      let px := toParent.beta #[x]
      (← ownGenProjsFor parent implicit).mapM fun (g, f) =>
        return (g, ← mkLambdaFVars #[x] (f.beta #[px]))
    -- the nearest ancestors first
    for (g, f) in fromParent do
      unless gens.any fun (g', _) => g'.name == g.name || g'.declName == g.declName do
        gens := gens.push (g, f)
  return gens

/-- Applies an η-rule for the type of `x`, if there is one, the most specific one if there are
several: returns `x'` and a proof of `x = x'`. -/
def applyEta? (x : Expr) : MetaM (Option (Expr × Expr)) := do
  let tgt ← inferType x
  -- the rules that apply after the least unfolding first (see `typeReducts`), and then the most
  -- specific rule first (e.g. the one for `kernel f` rather than `equalizer f g`)
  let mut rules := #[]
  for t in ← typeReducts tgt do
    let new ← withReducible <| (etaExt.getState (← getEnv)).1.getMatch t
    let new := new.filter fun r => !rules.contains r
    rules := rules ++ new.qsort (specificity ·.keys > specificity ·.keys)
  for rule in rules do
    let info ← getConstInfo rule.declName
    let lvls ← mkFreshLevelMVarsFor info
    let (xs, bis, concl) ← forallMetaTelescope (info.instantiateTypeLevelParams lvls)
    let some self := xs[rule.selfIdx]? | continue
    unless ← isDefEq self x do continue
    for p in xs, bi in bis do
      if bi.isInstImplicit && !(← p.mvarId!.isAssigned) then
        if let .some inst ← trySynthInstance (← inferType p) then
          discard <| isDefEq p inst
    let prf ← instantiateMVars (mkAppN (.const rule.declName lvls) xs)
    let concl ← instantiateMVars concl
    if prf.hasMVar then continue
    let some (_, _, rhs) := concl.eq? | continue
    return some (rhs, prf)
  return none

end Simps.Gen
