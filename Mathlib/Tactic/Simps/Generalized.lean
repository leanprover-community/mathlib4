/-
Copyright (c) 2026 Robert Maxton. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Maxton
-/
module

public meta import Mathlib.Tactic.Simps.Generalized.RightHandSide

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
unfolding of reducible and `@[implicit_reducible]` definitions, so a projection registered for
`PullbackCone f g` also applies to a definition of type `Cone (cospan f g)`, and one registered for
`coequalizer f g ⟶ W` to a morphism `A.X ⟶ W`, for an `@[implicit_reducible]` definition `A` of a
bundled object with `A.X := coequalizer f g`. Generalized projections registered for a parent `A`
of a structure `S` also apply to terms `x : S`, as functions of `x.toA`: this supports declaring a
class `FooStruct` with the data, then generalized projections of it (and notation for them), then
the class `Foo extends FooStruct` with axioms stated with them. A generalized projection registered
for `S` takes precedence over one with the same name registered for a parent of `S`.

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
`simps!!` generates no lemmas for `p`. The projection `p` is one of the structure that the
generalized projection is a function of, and may be a field of one of its parents. For instance,
`PullbackCone.fst` and `PullbackCone.snd` replace `Cone.π`, and `PullbackCone.IsLimit.lift`
replaces `IsLimit.lift`:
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

## Implementation

The syntax, the data of generalized projections and η-rules, and their registration are in
`Mathlib.Tactic.Simps.Generalized.Basic`; the computation of right-hand sides (normalizing,
simplifying, unfolding stuck values, recognizing tautologies) is in
`Mathlib.Tactic.Simps.Generalized.RightHandSide`. This file explores the tree of projections and
generates the lemmas, and implements the `simps!!` attribute and its interaction with `to_dual`.
-/

public meta section

open Lean Meta Elab Term

namespace Simps.Gen

open Mathlib.Tactic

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
  -- the generalized projections. After a direct one, the type is computed from the structure
  -- projected from, like `W ⟶ (BinaryFan.mk a b).pt` for `BinaryFan.IsLimit.lift`, rather than
  -- given by the declaration, so `@[implicit_reducible]` definitions in it are not unfolded
  let implicit := !(n.self? matches some (_, _, .direct))
  let gensAll ← if n.toApply.isEmpty && !n.eta && n.depth < maxDepth then genProjsFor tgt implicit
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
