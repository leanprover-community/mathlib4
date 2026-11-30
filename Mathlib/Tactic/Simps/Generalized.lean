/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public meta import Mathlib.Tactic.Simps.Basic
public meta import Mathlib.Tactic.Translate.ToDual

/-!
# `simps!!`: `simps` with generalized projections

`@[simps!!]` does everything `@[simps!]` does, and also generates lemmas for *generalized
projections*: arbitrary functions out of the type of the definition, registered with
`@[simps_proj]`. For example, after
```
attribute [simps_proj] PullbackCone.fst PullbackCone.snd
initialize_simps_projections!! PullbackCone (π → fst snd)
```
a definition `@[simps!!] def c : PullbackCone f g := PullbackCone.mk a b w` gets the lemmas
`c_pt : c.pt = W`, `c_fst : c.fst = a` and `c_snd : c.snd = b`, instead of `c_pt` and `c_π_app`.

A generalized projection need not be a function out of a structure: after
```
attribute [simps_proj comp (attr := reassoc (attr := simp))] pullback.fst
```
every morphism `h` into a pullback gets a lemma for `h ≫ pullback.fst f g`, wherever it appears:
as the definition itself, or as a field of it, like the `hom` of an isomorphism.

## Generalized projections

A generalized projection is a function `p : ∀ params (x : S) extras, R`. The `params` are found by
unifying `S` with the type of the definition (or of the field) at hand, and the `extras` become
arguments of the generated lemma. Generalized projections are looked up by the type `S`, up to
reducible unfolding, so a projection registered for `PullbackCone f g` also applies to a
definition of type `Cone (cospan f g)`.

`@[simps_proj]` on a declaration `p` registers:
* `p` itself, by default. Its *self argument* `x` is the last argument whose type depends
  (transitively) on all the arguments before it, unless the option `(self := x)` says otherwise.
* with `comp`, for a morphism `p : ∀ args, A ⟶ B`: `fun (h : W ⟶ A) ↦ h ≫ p args`. Here `S` is
  `W ⟶ A`, the `params` are the arguments that `A` depends on, and the `extras` are the other
  arguments of `p`. This is how `pullback.fst` is registered.
* with `precomp`, for a morphism `p : ∀ args, A ⟶ B`: `fun (h : B ⟶ W) ↦ p args ≫ h`, keyed on
  `B ⟶ W`. This is how `pushout.inl` is registered, and also `pullback.lift`, whose `extras` are
  then the two morphisms and the proof that they form a cone.

A declaration can only be registered once (and an η-rule too).

For a term `t` of type `S` with value `v`, the generated lemma is `p params t extras = rhs`, and
`rhs` is computed from `p params v extras`:
1. definitions applied to structure instances (`PullbackCone.fst ⟨W, π⟩`, say) are unfolded, as
   are class projections applied to them (`⇑(Equiv.mk f g l r) x`), and then projections of
   structure instances, `match`es on constructors and β-redexes are reduced. This is what makes
   generalized projections that are compositions of genuine projections (with arguments) work.
2. the result is simplified by `simp`, with the lemmas given by `(rules := ...)` (and their
   `_assoc` versions, if they exist) added to the simp set. This is what makes generalized
   projections that are characterized by lemmas, like `pullback.lift_fst`, work.

Before that, `simps!!` tries the same with `v` replaced by the body of the definition *as
written*, not unfolded to a constructor application, so that `simp` can use the lemmas about the
definitions it is made of: for `e := pullbackSymmetry f g`, `e.hom ≫ pullback.fst g f` is computed
from `(pullbackSymmetry f g).hom ≫ pullback.fst g f`, which simplifies to `pullback.snd f g` by a
lemma about `pullbackSymmetry`. If the generalized projection is still applied to something in
the result, that is unfolded by one step and `simp` tries again, and so on: this is the analogue
of `simps!` unfolding the body only until it finds a constructor application.
* What gets unfolded is the head of the value that the generalized projection is stuck on, or, if
  that is a projection (like `(pullbackSymmetry f g).hom`), the head of what it projects from,
  recursively.
* For `comp` projections, `(a ≫ b) ≫ p = a ≫ (b ≫ p)`, so the projection is stuck on the factor
  `b` next to it (dually for `precomp`). So for `m := h ≫ myMap`, where
  `myMap := pullback.lift a b w`, the lemma about `m ≫ pullback.fst _ _` is computed from
  `h ≫ pullback.lift a b w ≫ pullback.fst _ _`. Compositions themselves, and other class
  projections, are not unfolded.
* Reducible definitions are not unfolded (`simp` sees through them anyway), so the lemma for
  `m := pullback.fst p q` is about `pullback.fst p q ≫ pullback.fst f g`. Neither are
  definitions whose unfolding is stuck on a `match` or a recursor, like recursive definitions
  applied to variables.
* The option `notUnfold` of `simps` (`@[simps!! (notUnfold := [``foo])]`) prevents unfolding
  `foo` altogether.
* A lemma whose right-hand side is its left-hand side is not generated, with a warning. More
  generally, neither is a lemma whose right-hand side still contains its left-hand side, outside
  of proofs, and up to associativity and commutativity: of the operations `ac_rfl` knows about
  (with `Std.Associative` and `Std.Commutative` instances), and of `≫`. An example is the
  η-expansion `x = R.lift (x ≫ p₁) …` that an η-rule (see below) gives when the lemmas about the
  `x ≫ pᵢ` are tautologies: as a `simp` lemma, it would loop.

`simps!!` then recurses into the result, as `simps` does with the fields of a structure: both
into the genuine projections of its type, if it is a structure, and into the generalized
projections that apply to it.

Options of `@[simps_proj]`:
* `comp`, `precomp`: see above. The name of a `precomp` projection is added *before* the last
  component of the lemma name: the lemma for `pullback.lift a b w ≫ e.hom` is `e_lift_hom`.
* `(name := n)`: the name used for this projection in generated lemma names. The default is the
  last component of the name of the declaration.
* `(self := x)`: the self argument is the argument named `x`, or the `x`-th argument if `x` is a
  number. This is needed when an extra argument also depends on all the arguments before it, as
  `i` does in `RelCWComplex.openCell [RelCWComplex C D] (n : ℕ) (i : cell C n)`.
* `(rules := l₁, …)`: lemmas to simplify with when computing right-hand sides.
* `(attr := …)`: attributes to add to the lemmas generated for this projection.
* `as_prefix`: the name of the projection is added at the start of the lemma name.
* `noRecurse`: don't recurse into the result. The right-hand side is instead expanded by an
  η-rule of its type, if one is registered (see below). Such projections only apply to the
  declaration and its genuine projections, not to the results of other generalized projections:
  `pullback.lift a b w ≫ (e.hom ≫ pullback.fst _ _)` would follow from the lemma for
  `e.hom ≫ pullback.fst _ _`.
* `nonDefault`: only generate lemmas for this projection if it is asked for explicitly.

## Asking for specific lemmas

As with `simps`, `@[simps!! x₁ … xₙ]` generates only the lemmas `decl_x₁`, …, `decl_xₙ`, where
the `xᵢ` may also be the names of generalized projections: `@[simps!! hom_fst]` on an isomorphism
`e` generates only `e_hom_fst`, and `@[simps!! hom]` generates `e_hom`, computed as by `simps!`.
* The names of `precomp` and `as_prefix` projections aren't in the order of application: the lemma
  `e_lift_hom` about `pullback.lift … ≫ e.hom` can be asked for as `lift_hom` (the order of the
  name) or as `hom_lift` (the order of application).
* Projections replaced by generalized projections (see below) can be asked for.
* The lemmas that the right-hand sides of η-rules are computed with (see below), like `e_hom_fst`
  and `e_hom_snd` for `e_lift_hom`, are computed even if they aren't generated.

## Replacing genuine projections

`initialize_simps_projections!! N (p → q₁ … qₙ)` declares that the generalized projections
`N.q₁`, …, `N.qₙ` replace the genuine projection `p` of a structure: when one of them applies,
`simps!!` generates no lemmas for `p`. For instance, `PullbackCone.fst` and `PullbackCone.snd`
replace `Cone.π`, and `PullbackCone.IsLimit.lift` replaces `IsLimit.lift`:
```
initialize_simps_projections!! PullbackCone (π → fst snd)
initialize_simps_projections!! PullbackCone.IsLimit (lift → lift)
```

## η-rules

An η-rule is a theorem `∀ params (x : T), x = c (p₁ x) … (pₙ x)`, registered with
`@[simps_eta]`, that expresses a term of `T` by its generalized projections. After a `noRecurse`
generalized projection, the lemma is stated as `p t extras = c rhs₁ … rhsₙ` instead, where the
`rhsᵢ` are computed by `simp` from `pᵢ (p t extras)`, using the lemmas generated so far. This is
how `simps!!` states the universal property of a limit `L` in terms of a limit `R`, for an
isomorphism `e : L ≅ R`:
`pullback.lift a b w ≫ e.hom = R.lift (…) (…)`.

## `to_dual`

* `@[to_dual (attr := simps_proj opts)]` registers both the declaration and its dual: for the
  dual, `comp` and `precomp` are exchanged, and the `rules` are replaced by their duals. So
  `@[to_dual (attr := simps_proj comp)]` on `pullback.fst` registers `pushout.inl` with
  `precomp`.
* `@[to_dual (attr := simps_eta)]` registers both η-rules.
* `initialize_simps_projections!!` also declares the dual replacements, when the generalized
  projections and the projection `p` have `to_dual` translations: after
  `initialize_simps_projections!! PullbackCone (π → fst snd)`, `PushoutCocone.inl` and
  `PushoutCocone.inr` replace `Cocone.ι`.
* `@[to_dual (attr := simps!!)]` generates the lemmas of the declaration and of its dual, and
  adds the translations between them. Their `reassoc` versions get `to_dual none`, as with
  `@[to_dual (attr := reassoc)]`.
  * The lemmas are paired by the (translated) projections they are about, so the lemmas asked for
    with `@[to_dual (attr := simps!! x₁ … xₙ)]` are those of the declaration, and the dual gets
    their translations: `simps!! hom_fst` on an isomorphism of pullbacks gives `e_hom_fst` and
    `e'_inl_inv`. The declarations in the options `notUnfold` and `notRecursive` are translated
    too.
  * When a lemma is only generated for one of the two declarations (typically because it is a
    tautology for the other, as a `simp` lemma without a dual folds it back), the `to_dual`
    translation of that lemma is added as the other lemma.
  * When two lemmas aren't translations of each other, typically because the translation of
    `a ≫ b ≫ c` is `(c' ≫ b') ≫ a'`, which isn't in `simp` normal form, both get `to_dual none`,
    as `reassoc` lemmas do.

## Overlapping registrations

Generalized projections and η-rules are found by matching types up to reducible unfolding, so a
registration for `W ⟶ equalizer f g` also applies to `W ⟶ kernel f`, which unfolds to
`W ⟶ equalizer f 0`. When several generalized projections with the same name apply, only the most
specific ones are used (those whose discrimination tree keys have the fewest `*`s), and so is the
most specific η-rule: once kernels have their own registrations, morphisms into kernels get
lemmas about `kernel.ι` and `kernel.lift` only.

## Registrations in Mathlib

Generalized projections are registered on the declarations themselves, in their `to_dual`
attributes where they have one, so that the duals are registered too:
* for pullbacks (`pullback.fst`, `pullback.snd`, `pullback.lift`, `pullback.Simps.eta`),
  equalizers (`equalizer.ι`, …), kernels (`kernel.ι`, …), binary products (`prod.fst`, …) and
  products (`Pi.π`, `Pi.lift`, `Pi.Simps.eta`), and dually for colimits;
* `fst` and `snd` instead of `π` for pullback cones and binary fans, `ι` for forks, and the `lift`
  specific to each shape for proofs that these are limits (`PullbackCone.IsLimit.lift`, …), and
  dually for colimits;
* the cells of CW complexes (`RelCWComplex.openCell`, …).

## Limitations

* Only fully applied lemmas are generated (`-fullyApplied` is ignored for generalized
  projections).
* `comp` and `precomp` are for morphisms in a category (`CategoryTheory.CategoryStruct.comp`).
* Generalized projections that are definitions applied to structure instances are unfolded to
  compute right-hand sides, so their bodies must be exposed (e.g. be `abbrev`s or `@[expose]`) to
  be unfolded in other modules.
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

/-- The names of the projections of the structure `str` that `simps` uses: its fields, and its
custom projections. -/
def projNames (str : Name) : CoreM (Array Name) := do
  let env ← getEnv
  let custom := (Simps.structureExt.find? env str).elim #[] (·.2.map (·.name))
  return getStructureFields env str ++ custom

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
        unless (← projNames str).contains p.getId do
          throwErrorAt p "{p.getId} is not a projection of the structure {.ofConstName str}"
        hideExt.add (decl, p.getId)
        -- the `to_dual` translation
        let some decl' ← dualName? decl | continue
        let some pDecl' ← dualName? (str ++ p.getId) | continue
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

/-! ### Computing right-hand sides -/

/-- Whether `e` is an application of a structure constructor. -/
def isStructCtorApp (e : Expr) : MetaM Bool := do
  let .const c _ := e.getAppFn | return false
  let env ← getEnv
  let some (.ctorInfo ci) := env.find? c | return false
  return isStructure env ci.induct

/-- Whether `normalize` may unfold applications of `c`. -/
def canUnfold (c : Name) : MetaM Bool := do
  let some (.defnInfo _) := (← getEnv).find? c | return false
  if (← isProjectionFn c) || (← isInstance c) || (← isMatcher c) then return false
  return true

/-- Reduces `t` if it is a projection (or projection function) applied to a structure instance. -/
def reduceProjOfCtor? (t : Expr) : MetaM (Option Expr) := do
  match t with
  | .proj _ i s =>
    unless ← isStructCtorApp s do return none
    let some (.ctorInfo ci) := (← getEnv).find? s.getAppFn.constName! | return none
    return s.getAppArgs[ci.numParams + i]?
  | _ =>
    let .const c _ := t.getAppFn | return none
    let some info ← getProjectionFnInfo? c | return none
    let args := t.getAppArgs
    let some s := args[info.numParams]? | return none
    unless ← isStructCtorApp s do return none
    let some field := s.getAppArgs[info.numParams + info.i]? | return none
    return some <| mkAppN field (args.extract (info.numParams + 1)) |>.headBeta

/-- Unfolds the definitions that are applied to structure instances, and then reduces projections
of structure instances, `match`es on constructors and β-redexes, repeatedly. Projections of
structure instances are also reduced in implicit and instance arguments (including types), which
`dsimp` doesn't visit, so that the result is not stuck on mismatched types. -/
def normalize (e : Expr) : MetaM Expr := do
  let ctx ← Simp.mkContext {} (simpTheorems := #[]) (congrTheorems := ← getSimpCongrTheorems)
  let mut e := e
  for _ in [:16] do
    let e' ← Meta.transform e (pre := fun t => do
      let .const c _ := t.getAppFn | return .continue
      unless ← t.getAppArgs.anyM isStructCtorApp do return .continue
      -- a class projection, like the coercion `⇑(Equiv.mk f g l r) x`: unfold the instance
      if let some t' ← unfoldProjInst? t then
        trace[simps.gen] "unfolding the instance of {c}"
        return .visit t'
      unless ← canUnfold c do return .continue
      let some t' ← unfoldDefinition? t | return .continue
      trace[simps.gen] "unfolding {c}"
      return .visit t'.headBeta)
      (post := fun t => do
        let some t' ← reduceProjOfCtor? t | return .done t
        return .visit t')
    let (e', _) ← Meta.dsimp e' ctx
    if e' == e then return e
    e := e'
  return e

/-- The simp context of `simps!!`: the default simp set, together with `rules` and their `_assoc`
versions (if they exist). -/
def simpCtx (rules : Array Name) (extra : SimpTheorems := {}) : MetaM Simp.Context := do
  let mut thms ← getSimpTheorems
  let env ← getEnv
  for r in rules do
    thms ← thms.addConst r
    let r' := r.appendAfter "_assoc"
    if env.contains r' then thms ← thms.addConst r'
  Simp.mkContext {} (simpTheorems := #[thms, extra]) (congrTheorems := ← getSimpCongrTheorems)

/-- Simplifies `e` with `simpCtx rules extra`. Returns the result and a proof that `e` equals it, or
`none` if it is definitionally equal to `e`.

Unlike `simps!`, this doesn't call `dsimp` first: `dsimp` rewrites implicit arguments, but not
instance arguments, which can leave terms like `@DFunLike.coe (α ≃ β') (EquivLike.toFunLike …β…)`
on which `simp` lemmas no longer unify. -/
def simpRhs (e : Expr) (rules : Array Name) (extra : SimpTheorems := {}) :
    MetaM (Expr × Option Expr) := do
  let ctx ← simpCtx rules extra
  let simprocs := #[← Simp.getSimprocs]
  let (r, _) ← Meta.simp e ctx simprocs
  return (r.expr, r.proof?)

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

/-- The generalized projections that apply to terms of type `tgt`, each with the result of
`instGenProj`.

Of the generalized projections with the same name, only the most specific ones are used: for
instance, a projection registered for `W ⟶ kernel f` takes precedence over one registered for
`W ⟶ equalizer f g`, which `kernel f` unfolds to. -/
def genProjsFor (tgt : Expr) : MetaM (Array (GenProj × Expr)) := do
  let cands ← withReducible <| (projExt.getState (← getEnv)).1.getMatch tgt
  let gens ← cands.filterMapM fun g => do
    let some f ← instGenProj g tgt | return none
    return some (g, f)
  return gens.filter fun (g, _) =>
    gens.all fun (g', _) => g'.name != g.name || specificity g'.keys ≤ specificity g.keys

/-- Applies an η-rule for the type of `x`, if there is one, the most specific one if there are
several: returns `x'` and a proof of `x = x'`. -/
def applyEta? (x : Expr) : MetaM (Option (Expr × Expr)) := do
  let tgt ← inferType x
  let rules ← withReducible <| (etaExt.getState (← getEnv)).1.getMatch tgt
  -- the most specific rule first (e.g. the one for `kernel f` rather than `equalizer f g`)
  for rule in rules.qsort (specificity ·.keys > specificity ·.keys) do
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

/-! ### Generating the lemmas -/

/-- The name of a generated lemma, as a list of components joined by `_`. -/
structure LemmaName where
  /-- The namespace of the lemma. -/
  parent : Name
  /-- The components of the last part of the name. -/
  components : List String

/-- The name of the lemma. -/
def LemmaName.toName (n : LemmaName) : Name :=
  .str n.parent <| match n.components with
    | [] => ""
    | [x] => s!"{x}_def"
    | e => "_".intercalate e

/-- Adds the projection name `s` to `n`, at position `pos`. -/
def LemmaName.update (n : LemmaName) (s : String) (pos : NamePos) : LemmaName :=
  { n with components := match pos, n.components.getLast? with
    | .suffix, _ | .precomp, none => n.components ++ [s]
    | .prefix, _ => s :: n.components
    | .precomp, some l => n.components.dropLast ++ [s, l] }

/-- Whether the name components `cs` occur in this order in the name `x`, as `_`-separated parts.
The components of the name of a lemma also occur in the names of the lemmas derived from it. -/
partial def occursIn (cs : List String) (x : String) : Bool :=
  go cs (x.splitOn "_")
where
  /-- `occursIn` on the parts `ts` of `x`. -/
  go : List String → List String → Bool
    | [], _ => true
    | c :: cs, ts =>
      let c := c.splitOn "_"
      let rec find : List String → Bool
        | [] => false
        | ts@(_ :: ts') => (ts.take c.length == c && go cs (ts.drop c.length)) || find ts'
      find ts

/-- A variant of `String.dropPrefix?` that doesn't consider `toFoo` to be a prefix of `toFoo_1`. -/
def dropPrefixIfNotNumber? (s pre : String) : Option String := do
  let ret ← s.dropPrefix? pre
  if ret.toString.toList.head?.elim false Char.isDigit then none else some ret.toString

/-- A lemma asked for in `@[simps!! x₁ … xₙ]`. -/
structure Req where
  /-- The lemma, as asked for: the suffix of its name after the name of the declaration. -/
  name : String
  /-- The syntax it was asked for with. -/
  stx : Syntax
  /-- For the dual declaration of `to_dual (attr := simps!! …)`, the projections of the lemma
  (see `LemmaRec.key`), translated from those of the lemma generated for the original
  declaration: the names asked for are those of the original declaration's lemmas. -/
  key? : Option (List Name) := none

/-- A lemma that `simps!!` generated, or didn't generate because its right-hand side is its
left-hand side. Used to pair the lemmas of `to_dual (attr := simps!!)`. -/
structure LemmaRec where
  /-- The projections applied, in the order of application: the projection functions of genuine
  projections (several for a composite one), and the declarations of generalized projections. -/
  key : List Name
  /-- The name of the lemma. -/
  name : Name
  /-- Whether the lemma was generated. -/
  added : Bool
  /-- If the lemma wasn't generated, the warning saying so, where to log it. -/
  warning? : Option (Syntax × MessageData) := none
  /-- The extra attributes for the lemma (those of the last generalized projection). -/
  attrs : Array Syntax
  /-- The names of the lemmas asked for that this is the lemma for. -/
  reqs : List String

/-- The state shared by the recursive calls of `addLemmas`. -/
structure Ctx where
  /-- The syntax of the attribute. -/
  ref : Syntax
  /-- The universe parameters of the declaration. -/
  univs : List Name
  /-- The configuration. -/
  cfg : Simps.Config
  /-- The head constant of the body of the declaration, if it is a definition (not a
  constructor). -/
  rootHead? : Option Name
  /-- The equations computed so far, as simp lemmas: the generated lemmas, and the equations
  computed but not generated (see `Node.add`). The right-hand sides of η-rules are simplified with
  them, so that they don't depend on which lemmas are asked for or are `simp` lemmas. -/
  eqns : IO.Ref SimpTheorems
  /-- The projections asked for that a lemma was generated (or deliberately not generated) for. -/
  done : IO.Ref (Array String)
  /-- For projections asked for, why they can't be derived from some lemma (reported if no lemma
  is generated for them). -/
  fails : IO.Ref (Array (String × MessageData))
  /-- The lemmas generated, or not generated because they are tautologies. -/
  recs : IO.Ref (Array LemmaRec)
  /-- Whether to record the warnings about tautologies in `recs` rather than logging them. -/
  deferWarnings : Bool := false

/-- Adds the lemma `lhs = rhs` (with proof `prf`, or `rfl` if `none`), universally quantified
over `args`, under the name `nm`. -/
def addLemma (c : Ctx) (ref : Syntax) (nm : Name) (lhs rhs : Expr) (prf? : Option Expr)
    (args : Array Expr) (attrs : Array Syntax) : MetaM Unit :=
  withOptions (fun opts => backward.defeqAttrib.useBackward.set opts true) do
  let type ← inferType lhs
  let lvl ← getLevel type
  let prf := prf?.getD (mkApp2 (.const ``Eq.refl [lvl]) type lhs)
  let declType ← instantiateMVars <| ← mkForallFVars args (mkApp3 (.const ``Eq [lvl]) type lhs rhs)
  let declValue ← instantiateMVars <| ← mkLambdaFVars args prf
  if declType.hasMVar || declValue.hasMVar then
    throwError "`simps!!` failed to generate {nm}: the statement{indentExpr declType}\n\
      contains metavariables"
  if (← getEnv).contains nm then
    throwError "`simps!!` tried to add lemma{indentD m!"{.ofConstName nm} : {declType}"}\n\
      to the environment, but it already exists."
  Mathlib.Tactic.warnIfImplicitIllTyped ref nm declType
  prependError "Failed to add projection lemma {nm}:" do
    addDecl <| .thmDecl { name := nm, levelParams := c.univs, type := declType, value := declValue }
  trace[simps] "Adding `{.ofConstName nm}` :{indentExpr declType}"
  inferDefEqAttr nm
  addDeclarationRangesFromSyntax nm (← getRef) ref
  addTermInfo' ref (← mkConstWithLevelParams nm) (isBinder := true) |>.run'
  if c.cfg.isSimp then
    addSimpTheorem simpExtension nm true false .global <| eval_prio default
  TermElabM.run' do
    Term.applyAttributes nm c.cfg.attrs
    Term.applyAttributes nm (← elabAttrs attrs)

/-- The maximal nesting of generalized projections. -/
def maxDepth : Nat := 8

/-- A node of the tree of projections explored by `addLemmas`: the equation `lhs = rhs`, where
both sides have type `type` and contain the variables `args`. -/
structure Node where
  /-- The name of the lemma for this node. -/
  nm : LemmaName
  /-- The type of both sides. -/
  type : Expr
  /-- The left-hand side: (generalized) projections applied to the declaration. -/
  lhs : Expr
  /-- The right-hand side, computed from the body of the declaration, unfolded to constructor
  applications as needed. -/
  rhs : Expr
  /-- The same (generalized) projections applied to the body of the declaration, without
  unfolding it. Simplifying this often gives better results, by using the lemmas about the
  definitions the body is made of. -/
  folded : Expr
  /-- The variables in `lhs` and `rhs`. -/
  args : Array Expr
  /-- Whether this is the declaration itself, for which (generalized) projections must exist. -/
  mustBeStr : Bool := false
  /-- The lemmas asked for that may be this one or derived from it, by the suffixes of their names
  after the name of the declaration (see `rel` and `app`), with their syntax. Empty if all default
  lemmas are asked for. -/
  todo : List Req
  /-- The projections applied so far (see `LemmaRec.key`). -/
  key : List Name := []
  /-- The suffix of the name of the lemma for this node after the name of the declaration, in the
  order of the name (with `precomp` and `as_prefix` projections out of order). -/
  rel : LemmaName := ⟨.anonymous, []⟩
  /-- The projections applied, in the order of application. -/
  app : List String := []
  /-- Whether to add the lemmas to the environment, or only compute them (see `Ctx.eqns`). -/
  add : Bool := true
  /-- The remaining indices of a custom composite projection. -/
  toApply : List Nat := []
  /-- The extra lemmas to simplify the right-hand side with. -/
  rules : Array Name := #[]
  /-- Whether `rhs` and `folded` are a generalized projection applied to a value, to be
  normalized. -/
  pending : Bool := false
  /-- Whether we got here through a `noRecurse` generalized projection. -/
  eta : Bool := false
  /-- Whether we got here through a generalized projection. -/
  viaGen : Bool := false
  /-- The number of generalized projections applied. -/
  depth : Nat := 0
  /-- The extra attributes for the lemma (those of the last generalized projection). -/
  attrs : Array Syntax := #[]
  /-- If we got here through a generalized projection `f` of kind `k`, `(v, f, k)`, where `v` is
  the value `f` was applied to, so that `folded` is `f v`: `unfoldingRhs?` unfolds `v` as needed
  to compute the right-hand side. -/
  self? : Option (Expr × Expr × ProjKind) := none

/-- The maximal number of unfolding steps in `unfoldingRhs?`. -/
def maxUnfold : Nat := 8

/-- If `v` is an application of a projection, genuine or generalized, the index of the argument
it projects from, and that argument. Class projections are not included (they would include
`CategoryStruct.comp` and `HAdd.hAdd`), except for the coercion `DFunLike.coe`. -/
def projArg? (v : Expr) : MetaM (Option (Nat × Expr)) := do
  let .const c _ := v.getAppFn | return none
  let args := v.getAppArgs
  if c == `DFunLike.coe then return (4, ·) <$> args[4]?
  if let some info ← getProjectionFnInfo? c then
    if info.fromClass then return none
    return (info.numParams, ·) <$> args[info.numParams]?
  let some g := (projExt.getState (← getEnv)).2.find? c | return none
  unless g.kind == .direct do return none
  -- the position of the self argument among the arguments of `g.declName`
  let idx ← if g.value.isConst then pure (some g.selfIdx) else
    lambdaTelescope g.value fun xs body => do
      let some self := xs[g.selfIdx]? | return none
      return body.getAppArgs.idxOf? self
  let some idx := idx | return none
  return (idx, ·) <$> args[idx]?

/-- Whether `e` is a composition `a ≫ b`. -/
def isComp (e : Expr) : Bool := e.isAppOfArity `CategoryTheory.CategoryStruct.comp 7

/-- Replaces the `i`-th argument of the application `e`. -/
def setArg (e : Expr) (i : Nat) (a : Expr) : Expr := mkAppN e.getAppFn (e.getAppArgs.set! i a)

/-- One step of unfolding of a value `v` that a projection is stuck on: unfolds the head of `v`,
or, if `v` is itself a projection (genuine, or a direct generalized one) of some `s`, recursively
the head of `s`. If `v` is a composition, the factor next to the projection is unfolded instead:
the right one if `right` (for `comp` projections), and the left one otherwise (for `precomp`
projections). Projections of structure instances on the way are reduced.

Reducible definitions are not unfolded (`simp` sees through them anyway), and neither are
definitions whose unfolding is stuck on a `match` or a recursor (like a recursive definition
applied to a variable). -/
partial def unfoldVal? (v : Expr) (right : Bool) : MetaM (Option Expr) := do
  let v := v.headBeta
  if isComp v then
    let i := if right then 6 else 5
    return (← unfoldVal? v.getAppArgs[i]! right).map (setArg v i ·)
  if let .proj n i s := v then
    return (← unfoldVal? s right).map (.proj n i ·)
  if let some v' ← reduceProjOfCtor? v then return ← unfoldVal? v' right
  if let some (i, s) ← projArg? v then
    if let some s' ← unfoldVal? s right then return some (setArg v i s')
  let .const c _ := v.getAppFn | return none
  let some (.defnInfo _) := (← getEnv).find? c | return none
  if (← isProjectionFn c) || (← isMatcher c) then return none
  if (← getReducibilityStatus c) == .reducible then return none
  let some v' ← unfoldDefinition? v | return none
  let v' := v'.headBeta
  -- a `match` or a recursor that doesn't reduce
  let w ← whnfCore v'
  if let .const h _ := w.getAppFn then
    if (← isMatcher h) || isRecCore (← getEnv) h || isAuxRecursor (← getEnv) h then
      return none
  trace[simps.gen] "unfolding {c}"
  return some v'

/-- Where the generalized projection `f`, of kind `kind`, is still applied in `r`, if it is: the
value `x` it is applied to, and a function `ctx` with `ctx x = r`. `pat x` is `f` applied to `x`.

For `comp` and `precomp` projections `· ≫ p` and `p ≫ ·`, the composition `p` is looked for along
the composites `a₁ ≫ a₂ ≫ …` of `r`: in `a ≫ (b ≫ p)`, the projection is applied to `b`. -/
partial def findProj? (kind : ProjKind) (pat : Expr → Expr) (v r : Expr) :
    MetaM (Option (Expr × (Expr → Expr))) := do
  match kind with
  | .direct =>
    let m ← mkFreshExprMVar (← inferType v)
    unless ← withReducible <| isDefEq r (pat m) do return none
    let x ← instantiateMVars m
    if x.hasMVar then return none
    return some (x, pat)
  | _ =>
    let p0 := pat v
    unless isComp p0 do return none
    let p := p0.getAppArgs[if kind == .comp then 6 else 5]!
    let rec go (r : Expr) : MetaM (Option (Expr × (Expr → Expr))) := do
      unless isComp r do return none
      let a := r.getAppArgs[5]!
      let b := r.getAppArgs[6]!
      if kind == .comp then
        if ← withReducible <| isDefEq b p then return some (a, (setArg r 5 ·))
      else
        if ← withReducible <| isDefEq a p then return some (b, (setArg r 6 ·))
      return (← go b).map fun (x, ctx) => (x, fun y => setArg r 6 (ctx y))
    go r

/-- The right-hand side after the generalized projection `f` of kind `kind`, applied to the value
`v`: the simp normal form of `f v`, where, for as long as `f` is still applied to something
(see `findProj?`), that is unfolded by one step (see `unfoldVal?`) and the result simplified again.
Returns `none` if this doesn't stop within `maxUnfold` steps. -/
def unfoldingRhs? (rules : Array Name) (extra : SimpTheorems) (kind : ProjKind) (f : Expr)
    (typeArgs : Array Expr) (v : Expr) : MetaM (Option (Expr × Option Expr)) := do
  let pat (x : Expr) := (f.beta #[x]).instantiateLambdasOrApps typeArgs
  let mut t ← normalize (pat v)
  let mut prf? : Option Expr := none
  for _ in [:maxUnfold] do
    let (r, p?) ← simpRhs t rules extra
    -- `t` is definitionally equal to the previous right-hand side
    prf? ← match prf?, p? with
      | some a, some b => some <$> mkEqTrans a b
      | a, none => pure a
      | none, b => pure b
    let some (x, ctx) ← findProj? kind pat v r | return some (r, prf?)
    let some x' ← unfoldVal? x (kind != .precomp) | return some (r, prf?)
    trace[simps.gen] "the right-hand side{indentExpr r}\nis stuck on{indentExpr x}"
    t ← normalize (ctx x')
  return none

/-- The right-hand side of a lemma, with its proof (`none` for `rfl`): the simp normal form of
`folded`, if it no longer contains the head of the body of the declaration, and that of `rhs`
otherwise. -/
def finalRhs (c : Ctx) (rules : Array Name) (rhs folded : Expr) : MetaM (Expr × Option Expr) := do
  if !c.cfg.simpRhs then return (rhs, none)
  let extra ← c.eqns.get
  if let some h := c.rootHead? then
    let (r, prf?) ← simpRhs folded rules extra
    if !r.containsConst (· == h) then return (r, prf?)
    trace[simps.gen] "the folded right-hand side simplifies to{indentExpr r}\nwhich contains {h}"
  simpRhs rhs rules extra

/-- The suffix `cs` of the name of a lemma, as the lemma is asked for in `@[simps!! …]`. -/
def joinName (cs : List String) : String := "_".intercalate cs

/-- Whether the lemma asked for as `x` may be derived from (or be) the lemma whose name has the
suffix `rel`, and whose projections are `app` in the order of application. Lemmas may be asked for
both ways: `lift_hom` and `hom_lift` both ask for the lemma `e_lift_hom` about
`pullback.lift … ≫ e.hom`. -/
def mayLeadTo (rel app : List String) (x : String) : Bool :=
  x == joinName app || (dropPrefixIfNotNumber? x (joinName app ++ "_")).isSome || occursIn rel x

/-- Whether `r` asks for the lemma whose name has the suffix `rel`, whose projections are `app` in
the order of application, and whose key is `key`. -/
def Req.isAt (r : Req) (rel app : List String) (key : List Name) : Bool :=
  match r.key? with
  | some k => k == key
  | none => r.name == joinName rel || r.name == joinName app

/-- `mayLeadTo`, for the lemma asked for by `r`. -/
def Req.mayLeadTo (r : Req) (rel app : List String) (key : List Name) : Bool :=
  match r.key? with
  | some k => key.isPrefixOf k
  | none => Gen.mayLeadTo rel app r.name

/-- The projection functions applied to `x` in `e`, from the innermost: `[Cone.π, NatTrans.app]`
for `(x.π).app j`. -/
partial def projChain (x e : Expr) : MetaM (List Name) :=
  go e []
where
  /-- `projChain`, with the projection functions found so far `acc`. -/
  go (e : Expr) (acc : List Name) : MetaM (List Name) := do
    if e == x then return acc
    match e.consumeMData with
    | .proj s i b =>
      let some f := (getStructureFields (← getEnv) s)[i]? | return acc
      go b ((s ++ f) :: acc)
    | e =>
      let .const c _ := e.getAppFn | return acc
      match e.getAppArgs.findRev? (·.find? (· == x) |>.isSome) with
      | some a => go a (c :: acc)
      | none => return acc

/-- If `e` is an application `op ps a b` of a binary operation, its head constant and its
parameters `ps`: the arguments up to the last instance argument, so that the objects aren't
parameters in `@CategoryStruct.comp C inst X Y Z f g`, and compositions with different objects are
applications of the same operation. -/
def binOp? (e : Expr) : MetaM (Option (Name × Array Expr)) := do
  let .const c _ := e.getAppFn | return none
  let n := e.getAppNumArgs
  if n < 2 then return none
  let info ← getFunInfoNArgs e.getAppFn n
  unless info.paramInfo.size == n &&
      (info.paramInfo.extract (n - 2) n).all (·.binderInfo.isExplicit) do
    return none
  let mut k := 0
  for i in [0:n - 2] do
    if info.paramInfo[i]!.binderInfo.isInstImplicit then k := i + 1
  return some (c, e.getAppArgs.extract 0 k)

/-- If `e` is an application `op ps a b` of an associative binary operation, `binOp? e`, and
whether it is commutative. These are the operations that `ac_rfl` knows about (with
`Std.Associative` and `Std.Commutative` instances), and compositions `≫` (which can't have such
instances, as they are dependently typed). -/
def assocOp? (e : Expr) : MetaM (Option (Name × Array Expr × Bool)) := do
  let some (c, ps) ← binOp? e | return none
  if c == `CategoryTheory.CategoryStruct.comp then return some (c, ps, false)
  let op := mkAppN e.getAppFn (e.getAppArgs.extract 0 (e.getAppNumArgs - 2))
  let hasInst (cls : Name) : MetaM Bool := do
    try return (← synthInstance? (← mkAppOptM cls #[none, op])).isSome
    catch _ => return false
  unless ← hasInst ``Std.Associative do return none
  return some (c, ps, ← hasInst ``Std.Commutative)

/-- The factors `a₁, …, aₙ` of `e = a₁ * … * aₙ` (up to associativity), where `*` is the binary
operation with head `c` and parameters `ps` (see `binOp?`). -/
partial def factors (c : Name) (ps : Array Expr) (e : Expr) : MetaM (Array Expr) := do
  if let some (c', ps') ← binOp? e then
    if c' == c && ps' == ps then
      let args := e.getAppArgs
      return (← factors c ps args[args.size - 2]!) ++ (← factors c ps args[args.size - 1]!)
  return #[e]

/-- Whether `xs` occurs in `ys` as a contiguous subarray. -/
def isInfix (xs ys : Array Expr) : Bool :=
  (List.range (ys.size + 1 - xs.size)).any fun i => xs == ys.extract i (i + xs.size)

/-- Whether `xs` is a sub-multiset of `ys`. -/
def isSubMultiset (xs ys : Array Expr) : Bool :=
  xs.toList.foldl (init := some ys.toList) (fun ys? x => ys?.bind fun ys =>
    if ys.contains x then some (ys.erase x) else none) |>.isSome

/-- Whether `x` occurs in `e` outside of proofs, up to associativity (and commutativity) of
associative operations (see `assocOp?`): either as a subterm, or, if `x = a₁ * … * aₙ`, as some of
the factors of a product (consecutive ones, if `*` isn't commutative). -/
partial def occursOutsideProofs (x e : Expr) : MetaM Bool := do
  let (xs, p) ← match ← assocOp? x with
    | some (c, ps, comm) =>
      let xs ← factors c ps x
      pure (xs, fun s : Expr => do
        if s == x then return true
        let some (c', ps') ← binOp? s | return false
        unless c' == c && ps' == ps do return false
        let ys ← factors c ps s
        return if comm then isSubMultiset xs ys else isInfix xs ys)
    | none => pure (#[x], fun s : Expr => pure (s == x))
  go xs p e
where
  /-- `occursOutsideProofs`, with the factors `xs` of `x`, and the test `p` for an occurrence. -/
  go (xs : Array Expr) (p : Expr → MetaM Bool) (e : Expr) : MetaM Bool := do
    if !xs.all (fun x => (e.find? (· == x)).isSome) || (← isProof e) then return false
    if ← p e then return true
    match e with
    | .app f a => go xs p f <||> go xs p a
    | .mdata _ b | .proj _ _ b => go xs p b
    | .lam n t b bi | .forallE n t b bi =>
      go xs p t <||> withLocalDecl n bi t fun y => go xs p (b.instantiate1 y)
    | .letE n t v b _ =>
      go xs p t <||> go xs p v <||> withLetDecl n t v fun y => go xs p (b.instantiate1 y)
    | _ => return false

/-- Records the equation `lhs = rhs` (with proof `prf?`, or `rfl`), universally quantified over
`args`, in `c.eqns`, without adding it to the environment. -/
def recordEqn (c : Ctx) (nm : Name) (lhs rhs : Expr) (prf? : Option Expr) (args : Array Expr) :
    MetaM Unit := do
  let type ← inferType lhs
  let lvl ← getLevel type
  let eq := mkApp3 (.const ``Eq [lvl]) type lhs rhs
  let prf := prf?.getD (mkApp2 (.const ``Eq.refl [lvl]) type lhs)
  let val ← instantiateMVars <| ← mkExpectedTypeHint (← mkLambdaFVars args prf)
    (← mkForallFVars args eq)
  if val.hasMVar then return
  c.eqns.set (← (← c.eqns.get).add (.other nm) c.univs.toArray val)

/-- Derives the lemmas for the node `n`, by applying projections and generalized projections to
both sides, recursively. This follows `Simps.addProjections`. -/
partial def addLemmas (c : Ctx) (n : Node) : MetaM (Array Name) := do
  let cfg := c.cfg
  withTransparency cfg.typeMd <| forallTelescopeReducing n.type fun typeArgs tgt ↦ withDefault do
  let tgtWhnf ← whnfD tgt
  let nm := n.nm
  let newArgs := n.args ++ typeArgs
  let lhsAp := n.lhs.instantiateLambdasOrApps typeArgs
  let mut rhsAp := n.rhs.instantiateLambdasOrApps typeArgs
  let mut foldedAp := n.folded.instantiateLambdasOrApps typeArgs
  if n.pending then
    rhsAp ← normalize rhsAp
    foldedAp ← normalize foldedAp
  trace[simps.gen] "{nm.toName}, before simplification: {lhsAp} = {rhsAp}"
  -- the lemmas asked for: this one, and the others
  let restricted := !n.todo.isEmpty
  let here := n.todo.filter (·.isAt n.rel.components n.app n.key)
  let below := n.todo.filter fun r => !here.any (·.name == r.name)
  let stxProj := (here.head?.map (·.stx)).getD c.ref[0]
  -- the lemmas asked for below the child with name suffix `rel`, projections `app` and key `key`,
  -- and whether to visit it
  let wanted (rel : LemmaName) (app : List String) (key : List Name) (isDefault : Bool) :
      List Req × Bool :=
    if !restricted then ([], isDefault) else
      let t := below.filter (·.mayLeadTo rel.components app key)
      (t, !t.isEmpty)
  let rhsOf (rhsAp : Expr) : MetaM (Expr × Option Expr) := do
    -- after a generalized projection, unfold the value it is applied to as needed (after a
    -- genuine projection, `rhs` is already unfolded to a constructor application, as in `simps!`)
    if cfg.simpRhs && n.pending then
      if let some (v, f, kind) := n.self? then
        if let some r ← unfoldingRhs? n.rules (← c.eqns.get) kind f typeArgs v then return r
    finalRhs c n.rules rhsAp foldedAp
  let leaf (rhsAp : Expr) : MetaM (Array Name) := do
    let (rhs, prf?) ← do
      if n.eta then
        if let some (e, pe) ← applyEta? lhsAp then
          let (r, pr?) ← simpRhs e n.rules (← c.eqns.get)
          pure (r, some <| ← match pr? with
            | some pr => mkEqTrans pe pr
            | none => pure pe)
        else rhsOf rhsAp
      else rhsOf rhsAp
    c.done.modify (· ++ here.map (·.name))
    let record (added : Bool) (warning? : Option (Syntax × MessageData) := none) :=
      c.recs.modify (·.push
        { key := n.key, name := nm.toName, added, warning?, attrs := n.attrs,
          reqs := here.map (·.name) })
    -- generalized tautologies: the right-hand side still contains the left-hand side (up to
    -- associativity and commutativity), like the η-expansion `x ≫ y = R.lift (x ≫ y ≫ p₁) …`
    -- when the lemmas about `y ≫ pᵢ` are tautologies. As `simp` lemmas, they would loop (with
    -- their `reassoc` versions).
    let rhs ← instantiateMVars rhs
    let lhs ← instantiateMVars lhsAp
    let why? ← if rhs == lhs then
        pure <| some m!"the right-hand side is the left-hand side{indentExpr lhs}"
      else if ← occursOutsideProofs lhs rhs then
        pure <| some m!"the right-hand side{indentExpr rhs}\ncontains the left-hand side\
          {indentExpr lhs}"
      else pure none
    if let some why := why? then
      if n.add then
        let msg ← addMessageContext m!"`simps!!` did not generate {nm.toName}: {why}"
        if c.deferWarnings then record false (stxProj, msg) else
          logWarningAt stxProj msg
          record false
      return #[]
    unless n.add do
      recordEqn c nm.toName lhsAp rhs prf? newArgs
      return #[]
    addLemma c stxProj nm.toName lhsAp rhs prf? newArgs n.attrs
    c.eqns.set (← (← c.eqns.get).addConst nm.toName)
    record true
    return #[nm.toName]
  -- the generalized projections
  let gensAll ← if n.toApply.isEmpty && !n.eta && n.depth < maxDepth then genProjsFor tgt
    else pure #[]
  -- projections that don't recurse state a universal property of the object itself, which after
  -- a generalized projection would be redundant
  let gensAll := gensAll.filter fun (g, _) => g.recurse || !n.viaGen
  let gens := gensAll.filter fun (g, _) =>
    (wanted (n.rel.update g.name g.pos) (n.app ++ [g.name]) (n.key ++ [g.declName]) g.isDefault).2
  -- the lemmas for projections that don't recurse are computed with the lemmas for those that do,
  -- so these are computed (but not generated) if they aren't asked for
  let dryGens := if restricted && gens.any (!·.1.recurse) then
      gensAll.filter fun (g, _) => g.recurse && g.isDefault && !gens.any (·.1 == g)
    else #[]
  let hideMap := hideExt.getState (← getEnv)
  let hides := gens.flatMap fun (g, _) => hideMap.getD g.declName #[]
  -- the genuine projections
  let str := tgtWhnf.getAppFn.constName?.getD .anonymous
  let env ← getEnv
  let isStr := (getStructureInfo? env str).isSome && !n.eta &&
    !(!restricted && str ∈ cfg.notRecursive && !n.mustBeStr && n.toApply.isEmpty)
  let rhsEta ← Simps.headStructureEtaReduce rhsAp
  let rhsWhnf? ← if isStr then do
      let rhsWhnf ← withTransparency cfg.rhsMd <| whnf rhsEta
      if rhsWhnf.getAppFn.isConstOf (getStructureCtor env str).name then pure (some rhsWhnf)
      else pure none
    else pure none
  let projInfo ← match rhsWhnf? with
    | some rhsWhnf => Simps.getProjectionExprs c.ref tgtWhnf rhsWhnf cfg
    | none => pure #[]
  -- with the keys of the children
  let projInfo ← projInfo.mapM fun (newRhs, p) => do
    return (newRhs, p, n.key ++ (← projChain lhsAp (p.expr.instantiateLambdasOrApps #[lhsAp])))
  -- in the middle of a custom composite projection
  if let idx :: rest := n.toApply then
    let some (newRhs, _) := projInfo[idx]? |
      throwError "Invalid simp lemma {nm.toName}.\nThe given definition is not a constructor \
        application:{indentExpr rhsAp}"
    return ← addLemmas c { n with
      type := ← inferType newRhs, lhs := lhsAp, rhs := newRhs, folded := foldedAp, args := newArgs,
      mustBeStr := false, toApply := rest, pending := false, self? := none }
  let projRel (p : String) (isPrefix : Bool) :=
    n.rel.update p (if isPrefix then .prefix else .suffix)
  -- projections replaced by generalized projections are skipped, unless they are asked for
  let projInfo := projInfo.filter fun (_, p, key) => !hides.contains p.name ||
    (restricted && (wanted (projRel p.name.lastComponentAsString p.isPrefix)
      (n.app ++ [p.name.lastComponentAsString]) key true).2)
  -- check that the lemmas asked for can be derived from a projection
  let children := projInfo.map (fun (_, p, key) => (projRel p.name.lastComponentAsString p.isPrefix,
      n.app ++ [p.name.lastComponentAsString], key)) ++
    gensAll.map fun (g, _) => (n.rel.update g.name g.pos, n.app ++ [g.name], n.key ++ [g.declName])
  -- (if not, this is reported only if no lemma is generated for them: `mayLeadTo` may lead us
  -- here by mistake, and then the lemma is generated from another node)
  for r in below do
    let x := r.name
    unless children.any fun (rel, app, key) => r.mayLeadTo rel.components app key do
      let names := projInfo.map (·.2.1.name.lastComponentAsString) ++ gensAll.map (·.1.name)
      -- formatted now, as `tgt` contains local variables
      let msg := m!"There is no projection or generalized projection of{indentD (← ppExpr tgt)}\n\
        leading to it. {if names.isEmpty then m!"There are none." else
          m!"The known ones are:{indentD <| toMessageData names}"}"
      -- the most precise reasons: those from nodes whose projections start `x`
      let precise := r.key?.isSome || (dropPrefixIfNotNumber? x (joinName n.app ++ "_")).isSome
      c.fails.modify fun fs =>
        if precise || !fs.any (·.1 == x) then fs.push (x, msg) else fs
  if projInfo.isEmpty && gens.isEmpty then
    if n.mustBeStr then
      throwError "Invalid `simps!!` attribute: neither projections nor generalized projections \
        apply to{indentExpr tgt}"
    if restricted && here.isEmpty then return #[]
    return ← leaf rhsEta
  let mut nms := #[]
  if !here.isEmpty then nms := nms ++ (← leaf rhsEta)
  if restricted && below.isEmpty then return nms
  for (newRhs, ⟨proj, projExpr, projNrs, isDefault, isPrefix⟩, key) in projInfo do
    let p := proj.lastComponentAsString
    let rel := projRel p isPrefix
    let (todo, visit) := wanted rel (n.app ++ [p]) key isDefault
    unless visit do continue
    let newLhs := projExpr.instantiateLambdasOrApps #[lhsAp]
    -- the type of the left-hand side is the one written by the user, which is the one that
    -- generalized projections are keyed on (unlike the type of the value); in the middle of a
    -- composite projection, it is that of the value, the intermediate structure
    let type ← if projNrs.isEmpty then inferType newLhs else inferType newRhs
    nms := nms ++ (← addLemmas c { n with
      nm := nm.update p (if isPrefix then .prefix else .suffix), rel, app := n.app ++ [p], type,
      lhs := newLhs, rhs := newRhs, folded := projExpr.instantiateLambdasOrApps #[foldedAp],
      args := newArgs, mustBeStr := false, todo, key, toApply := projNrs,
      pending := false, eta := false, attrs := #[], self? := none })
  -- recursive generalized projections first, so that the lemmas they generate can be used by
  -- the others
  let visits := dryGens.map (·, false) ++ (gens.filter (·.1.recurse)).map (·, true) ++
    (gens.filter (!·.1.recurse)).map (·, true)
  for ((g, f), live) in visits do
    let newLhs := f.beta #[lhsAp]
    let newType ← inferType newLhs
    if ← isProp newType then continue
    let rel := n.rel.update g.name g.pos
    let app := n.app ++ [g.name]
    let key := n.key ++ [g.declName]
    nms := nms ++ (← addLemmas c {
      nm := nm.update g.name g.pos, rel, app, type := newType, lhs := newLhs,
      rhs := f.beta #[rhsWhnf?.getD rhsAp], folded := f.beta #[foldedAp], args := newArgs,
      todo := if live then (wanted rel app key g.isDefault).1 else [], key, add := n.add && live,
      rules := n.rules ++ g.rules, pending := true, eta := !g.recurse, viaGen := true,
      depth := n.depth + 1, attrs := g.attrs, self? := some (foldedAp, f, g.kind) })
  return nms

/-- `simps!!` applied to the declaration `declName`: returns the generated lemmas, and the records
of the lemmas generated or not generated as tautologies. If `deferWarnings`, the warnings about
those aren't logged, but recorded. -/
def simpsGenTac (ref : Syntax) (declName : Name) (cfg : Simps.Config)
    (todo : List Req) (trc : Bool) (deferWarnings := false) :
    AttrM (Array Name × Array LemmaRec) :=
  withOptions (fun o => if trc then o.set `trace.simps true else o) do
  let env ← withoutExporting getEnv
  let some d := env.find? declName | throwError "Declaration {declName} doesn't exist."
  let lhs : Expr := .const d.name <| d.levelParams.map .param
  let nm : LemmaName :=
    { parent := declName.getPrefix
      components :=
        if let some n := cfg.nameStem then
          if n == "" then [] else [n]
        else
          let s := declName.lastComponentAsString
          if (← isInstance declName) ∧ s.startsWith "inst" then [] else [s] }
  let body := d.value! (allowOpaque := true)
  let rootHead? := match body.getLambdaBody.getAppFn with
    | .const h _ => if (env.find? h matches some (.ctorInfo _)) then none else some h
    | _ => none
  let eqns ← IO.mkRef {}
  let done ← IO.mkRef #[]
  let fails ← IO.mkRef #[]
  let recs ← IO.mkRef #[]
  let lemmas ← withoutExporting <| MetaM.run' <| Simps.withoutUnfolding cfg.notUnfold <|
    addLemmas
      { ref, univs := d.levelParams, cfg, rootHead?, eqns, done, fails, recs, deferWarnings }
      { nm, type := d.type, lhs, rhs := body, folded := body, args := #[], mustBeStr := true, todo }
  -- every lemma asked for was generated
  let done ← done.get
  let fails ← fails.get
  for r in todo do
    unless done.contains r.name do
      let why := match fails.findRev? (·.1 == r.name) with
        | some (_, msg) => m!"\n{msg}"
        | none => m!""
      let x := { nm with components := nm.components ++ [r.name] }.toName
      if r.key?.isSome then
        throwErrorAt r.stx "Invalid simp lemma: `simps!!` can't generate the `to_dual` translation \
          of the lemma {x} asked for.{why}"
      throwErrorAt r.stx "Invalid simp lemma {x}.{why}"
  return (lemmas, ← recs.get)

/-- The implementation of the `simps!!` attribute: returns the generated lemmas, the records of
the lemmas (see `simpsGenTac`), and the configuration.

If `src?` is the records of the lemmas generated for the `to_dual` translation of `decl`, the
lemmas asked for are their translations, and the declarations in the options `notUnfold` and
`notRecursive` are translated. -/
def simpsGenImpl (decl : Name) (stx : Syntax) (src? : Option (Array LemmaRec) := none)
    (deferWarnings := false) : AttrM (Array Name × Array LemmaRec × Simps.Config) := do
  match stx with
  | `(attr| simps!! $[?%$trc]? $c:simpsConfig $[$ids]*) =>
    let cfg ← Simps.elabSimpsConfig c
    let mut cfg := { cfg with rhsMd := .default, simpRhs := true }
    let mut todo : List Req := []
    for x in ids do
      let name := x.getId.eraseMacroScopes.lastComponentAsString
      unless todo.any (·.name == name) do todo := todo ++ [{ name, stx := x.raw }]
    if let some recs := src? then
      let tr (n : Name) : CoreM Name := return (← dualName? n).getD n
      cfg := { cfg with
        notUnfold := ← cfg.notUnfold.mapM tr, notRecursive := ← cfg.notRecursive.mapM tr }
      todo ← todo.mapM fun r => do
        let some rec := recs.find? (r.name ∈ ·.reqs) | return r
        return { r with key? := some (← rec.key.mapM tr) }
    let (lemmas, recs) ← simpsGenTac stx decl cfg todo trc.isSome deferWarnings
    return (lemmas, recs, cfg)
  | _ => throwUnsupportedSyntax

initialize registerBuiltinAttribute {
  name := `simpsGen
  descr := "`simps!` with generalized projections"
  applicationTime := .afterCompilation
  add := fun decl stx _ => discard <| simpsGenImpl decl stx }

/-- The records of the lemmas generated by `to_dual (attr := simps!!)` for the declarations it was
applied to first (`simps!!` is applied to a declaration first, and then to its dual), with the
syntax of the attribute. -/
initialize toDualRecsRef : IO.Ref (NameMap (Syntax × Array LemmaRec)) ← IO.mkRef {}

/-- Adds the `to_dual` translation of the lemma `src`, named `tgt` (or the name `to_dual` guesses,
if `tgt` is anonymous), with the attributes of the lemmas generated by `simps!!` with the
configuration `cfg`, and the extra attributes `attrs`. Returns the error if `to_dual` fails.

If `none`, the translation is an auxiliary declaration (`to_dual none`), without attributes. -/
def translateLemma (ref : Syntax) (cfg : Simps.Config) (src tgt : Name) (attrs : Array Syntax)
    (none := false) : AttrM (Except MessageData Name) := do
  let env ← getEnv
  let tgt ← try
      -- `src` is a `simp` lemma: `to_dual` would suggest `to_dual (attr := simp)`
      withOptions (Translate.linter.existingAttributeWarning.set · false) do
        let tgts ← Translate.addTranslationAttr ToDual.data src
          { ref, none, target := if tgt.isAnonymous then tgt else rootNamespace ++ tgt }
        pure tgts.back!
    catch e =>
      -- `to_dual` may fail after adding the declaration
      setEnv env
      return .error e.toMessageData
  trace[simps] "Adding `{.ofConstName tgt}`, the `to_dual` translation of `{.ofConstName src}`"
  if none then return .ok tgt
  MetaM.run' <| TermElabM.run' do
    if cfg.isSimp then
      addSimpTheorem simpExtension tgt true false .global <| eval_prio default
    Term.applyAttributes tgt cfg.attrs
    Term.applyAttributes tgt (← elabAttrs attrs)
  return .ok tgt

/- With `@[to_dual (attr := simps!!)]`, the lemmas generated for the declaration and for its dual
are translations of each other.

The lemmas are paired by their keys (see `LemmaRec.key`), translated. When a lemma is generated for
one of the declarations only, its `to_dual` translation is added instead. This happens when a
lemma is a tautology for one declaration only (for instance because a `simp` lemma folds a
definition back for one of them, but has no dual): the translation of the other lemma is not a
tautology. The returned lemmas are the translations of the lemmas generated for the original
declaration, in the same number, as `to_dual` expects.

The `reassoc` versions of the lemmas (added by the attributes of generalized projections) aren't
translations of each other: as `reassoc` does for lemmas with a `to_dual` translation, we tag them
`to_dual none`. This needs the translations of the lemmas themselves, so we add those here, when
`simps!!` is applied to the dual declaration, rather than leaving them to `to_dual`. -/
initialize registerGeneratingAttr `simpsGen fun decl stx _ => do
  let some src ← dualName? decl | return (← simpsGenImpl decl stx).1
  let some (srcStx, srcRecs) := (← toDualRecsRef.get).find? src |
    let (lemmas, recs, _) ← simpsGenImpl decl stx (deferWarnings := true)
    toDualRecsRef.modify (·.insert decl (stx, recs))
    return lemmas
  toDualRecsRef.modify (·.erase src)
  unless srcStx.getPos? == stx.getPos? do return (← simpsGenImpl decl stx).1
  let (_, recs, cfg) ← simpsGenImpl decl stx srcRecs (deferWarnings := true)
  let srcRecs ← srcRecs.mapM fun r => return { r with key := ← r.key.mapM fun n =>
    return (← dualName? n).getD n }
  let logSkipped (r : LemmaRec) : AttrM Unit := do
    if let some (ref, msg) := r.warning? then logWarningAt ref msg
  -- translates the lemma `r` (to `tgt`, or a guessed name if `tgt` is anonymous); if `to_dual`
  -- fails, logs the warning about `skipped`, and returns `none`
  let translate (r : LemmaRec) (tgt : Name) (attrs : Array Syntax) (skipped? : Option LemmaRec) :
      AttrM (Option Name) := do
    match ← translateLemma stx cfg r.name tgt attrs with
    | .ok tgt => return some tgt
    | .error err =>
      let msg := m!"`to_dual` failed to translate {.ofConstName r.name}:{indentD err}"
      match skipped?.bind (·.warning?) with
      | some (ref, w) => logWarningAt ref m!"{w}\nand {msg}"
      | none => logWarningAt stx m!"`simps!!` generated no lemma for the same projections as \
          {.ofConstName r.name}, and {msg}"
      return none
  -- the `reassoc` versions of the lemmas `s` and `d`, which are translations of each other, get
  -- `to_dual none` (as soon as possible: translating the next lemmas may need it)
  let tagAssoc (s d : Name) : AttrM Unit := do
    for nm in [s, d] do
      let nmAssoc := nm.appendAfter "_assoc"
      if (← getEnv).contains nmAssoc &&
          (Translate.findTranslation? (← getEnv) ToDual.data nmAssoc).isNone then
        liftCommandElabM <| Command.elabCommand <| ←
          `(command| attribute [to_dual none] $(mkIdent nmAssoc))
  -- for each lemma generated for `src`, its translation
  let mut ret := #[]
  for s in srcRecs do
    match recs.find? (·.key == s.key) with
    | some d =>
      match s.added, d.added with
      | true, true =>
        try
          Translate.insertTranslationChecked ToDual.data s.name d.name { ref := stx }
            (isMainTranslation := false)
          tagAssoc s.name d.name
          ret := ret.push d.name
        catch e =>
          -- typically, the translation of a composition `a ≫ b ≫ c` is `(c' ≫ b') ≫ a'`, not in
          -- `simp` normal form: as for `reassoc` lemmas, both get auxiliary translations
          trace[simps] "{.ofConstName d.name} is not the `to_dual` translation of \
            {.ofConstName s.name}:{indentD e.toMessageData}"
          let .ok s' ← translateLemma stx cfg s.name .anonymous #[] (none := true) |
            -- `to_dual` warns about it, as `d.name` is returned
            ret := ret.push d.name
          if let .ok d' ← translateLemma stx cfg d.name .anonymous #[] (none := true) then
            tagAssoc d' d.name
          tagAssoc s.name s'
          ret := ret.push s'
      | true, false =>
        if (← translate s d.name d.attrs d).isSome then tagAssoc s.name d.name
        ret := ret.push d.name
      | false, true =>
        if (← translate d s.name s.attrs s).isSome then tagAssoc s.name d.name
      | false, false => logSkipped s; logSkipped d
    | none =>
      if s.added then
        let t ← translate s .anonymous s.attrs none
        if let some t := t then tagAssoc s.name t
        ret := ret.push (t.getD s.name)
      else logSkipped s
  for d in recs do
    unless srcRecs.any (·.key == d.key) do
      if d.added then
        if let some t ← translate d .anonymous d.attrs none then tagAssoc t d.name
      else logSkipped d
  return ret

end Simps.Gen
