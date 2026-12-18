/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public meta import Lean.PrettyPrinter.Delaborator.Builtins
public import Mathlib.Init

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Notation for bundling types and maps into a concrete category

Concrete categories in Mathlib come with a bundling map called `of`, turning a type equipped with
the relevant typeclasses into an object of the category: `CommRingCat.of R`, `TopCat.of X`,
`ModuleCat.of R M`, ... Similarly, they come with a bundling map called `ofHom`, turning a
bundled morphism into a morphism in the category: `CommRingCat.ofHom f`, `TopCat.ofHom f`,
`ModuleCat.ofHom f`, ...

This file introduces the notation `↧X` for `FooCat.of X` and `⇓f` for `FooCat.ofHom f`, where the
category `FooCat` is read off from the expected type. The names `FooCat.of` and `FooCat.ofHom` are
looked up in the environment rather than through a typeclass, so `↧X` and `⇓f` are syntactically
the same as `FooCat.of X` and `FooCat.ofHom f`. It also provides corresponding delaborators
`CategoryTheory.delabOf` and `CategoryTheory.delabOfHom` that must be manually registered for every
concrete category.

## Implementation notes

A typeclass cannot mediate this notation while keeping the elaborated term syntactically
`FooCat.of`: the typeclass assumptions of `of` vary between categories (`[CommRing R]` for
`CommRingCat`, but `[AddCommGroup M] [Module R M]` for `ModuleCat R`, etc...), so they cannot be
abstracted away. Instead, `↧` guesses the relevant `of` function from the expected type `FooCat ..`,
and in particular assumes it is named `FooCat.of`.

We further assume of `FooCat.of` that the carrier is its **last explicit argument**. This
covers both categories whose `of` is the structure constructor (`CommRingCat.of R`) and
parameterised categories, where the parameters come first (`ModuleCat.of R M`): in the latter case
the leading explicit arguments are elaborated as `_` and solved by unification with the expected
type.

The same goes for `⇓`, which reads off `FooCat` from an expected type of the form `X ⟶ Y` with
`X Y : FooCat ..`, and assumes that the morphism is the last explicit argument of `FooCat.ofHom`
(e.g. `CompHausLike.ofHom P f`).
-/

public meta section

namespace CategoryTheory
open Lean Elab Term Meta PrettyPrinter Delaborator SubExpr

namespace OfNotation

/-- The number of explicit arguments of a declaration of type `ty`, together with the index of the
last one among _all_ of its arguments.

Metadata is ignored. Returns `none` if `ty` takes no explicit argument. -/
def explicitArgs? (ty : Expr) : Option (Nat × Nat) := go ty 0 0 none where
  /-- Walk down the binders of `ty`, where `idx` is the index of the current argument, `num` the
  number of explicit arguments seen so far and `lastIdx?` the index of the last one. -/
  go : Expr → Nat → Nat → Option Nat → Option (Nat × Nat)
    | .mdata _ ty, idx, num, lastIdx? => go ty idx num lastIdx?
    | .forallE _ _ body bi, idx, num, lastIdx? =>
      if bi.isExplicit then go body (idx + 1) (num + 1) (some idx)
      else go body (idx + 1) num lastIdx?
    | _, _, num, lastIdx? => lastIdx?.map (num, ·)

/-- Find the bundling map `FooCat.suffix` (where `suffix` is `of` or `ofHom`) to use for the
category `ty`, along with its number of explicit arguments.

Before unfolding `ty`, we check its head constant `FooCat`, since a category can be reducibly
defined in terms of another one while still having its own `of`: `Profinite` reduces to
`CompHausLike _`, yet `↧X : Profinite` should be `Profinite.of X`, not `CompHausLike.of _ X`.
If no `FooCat.suffix` is found for the non-unfolded `ty`, we unfold it and try again. -/
partial def findBundlingMap? (suffix : Name) (ty : Expr) : MetaM (Option (Name × Nat)) := do
  let ty ← whnfCore ty
  if let .const declName _ := ty.getAppFn then
    let ofName := declName ++ suffix
    -- `FooCat.suffix` is allowed not to exist, in which case we move on to unfolding `ty`.
    if let some info := (← getEnv).find? ofName then
      if let some (num, _) := explicitArgs? info.type then return some (ofName, num)
  match ← unfoldDefinition? ty with
  | some ty => findBundlingMap? suffix ty
  | none => return none

/-- Delaborate an application of `FooCat.of` or `FooCat.ofHom` by applying `mk` to its last
explicit argument, failing if the notation does not apply. -/
def delabLastExplicitArg (mk : Term → DelabM Term) : Delab :=
  whenNotPPOption getPPExplicit <| whenPPOption getPPNotation do
    let e ← getExpr
    let .const declName _ := e.getAppFn | failure
    let some (_, lastIdx) := explicitArgs? (← getConstInfo declName).type | failure
    guard <| lastIdx < e.getAppNumArgs
    withNaryArg lastIdx do mk (← delab)

end OfNotation

open OfNotation

/-- `↧X` is the object of a concrete category corresponding to the type `X`, i.e. `FooCat.of X`
where the category `FooCat` is determined by the expected type.

`↧X` elaborates to a literal application of `FooCat.of`.
* `(↧R : CommRingCat)` is `CommRingCat.of R`,
* `(↧M : ModuleCat R)` is `ModuleCat.of R M`,
* `(↧A : CommAlgCat R)` is `CommAlgCat.of R A`.

The expected type must be known. -/
syntax:max "↧" term:max : term

elab_rules : term <= expectedType
  | `(↧$x) => do
    let ty ← instantiateMVars expectedType
    if ty.getAppFn.isMVar then
      throwError "`↧` failed: the expected type must be known, but it is{indentExpr ty}"
    let some (ofName, num) ← findBundlingMap? `of ty |
      throwError "`↧` failed: no bundling map found for the expected type{indentExpr ty}\n\
        Expected a type whose head constant `FooCat` has an associated declaration `FooCat.of`."
    let holes ← (Array.range (num - 1)).mapM fun _ => `(_)
    elabTerm (← `($(mkCIdent ofName) $holes* $x)) expectedType

/-- Delaborate `FooCat.of … X` to `↧X`.

Tag `FooCat.of` with this to make it print using the `↧` notation:
```
@[app_delab FooCat.of] meta def FooCat.delabOf := CategoryTheory.delabOf
```
This falls back to `delabApp`, so that `FooCat.of X` doesn't get printed as `{ carrier := X, … }`
by `delabStructureInstance` even if delaboration fails in case `FooCat.of` is the constructor of
`structure FooCat`. -/
def delabOf : Delab := delabLastExplicitArg (fun x => `(↧$x)) <|> delabApp

/-- `⇓f` is the morphism of a concrete category corresponding to the bundled morphism `f`, i.e.
`FooCat.ofHom f` where the category `FooCat` is determined by the expected type `X ⟶ Y`.

`⇓f` elaborates to a literal application of `FooCat.ofHom`.
* `(⇓f : (↧R : CommRingCat) ⟶ ↧S)` is `CommRingCat.ofHom f`,
* `(⇓f : (↧M : ModuleCat R) ⟶ ↧N)` is `ModuleCat.ofHom f`,
* `(⇓f : (↧A : CommAlgCat R) ⟶ ↧B)` is `CommAlgCat.ofHom f`.

The expected type must be known, and its category must be determined. -/
syntax:max "⇓" term:max : term

elab_rules : term <= expectedType
  | `(⇓$f) => do
    let ty ← instantiateMVars expectedType
    let some (C, _, _, _) := ty.consumeMData.app4? `Quiver.Hom | do
      tryPostponeIfMVar ty
      throwError "`⇓` failed: the expected type must be a morphism type `X ⟶ Y`, but it is\
        {indentExpr ty}"
    if C.getAppFn.isMVar then
      tryPostpone
      throwError "`⇓` failed: the category of the expected type must be known, but it is\
        {indentExpr C}"
    let some (ofHomName, num) ← findBundlingMap? `ofHom C |
      throwError "`⇓` failed: no bundling map found for the category{indentExpr C}\n\
        Expected a category whose head constant `FooCat` has an associated declaration \
        `FooCat.ofHom`."
    let holes ← (Array.range (num - 1)).mapM fun _ => `(_)
    elabTerm (← `($(mkCIdent ofHomName) $holes* $f)) expectedType

/-- Delaborate `FooCat.ofHom … f` to `⇓f`.

Tag `FooCat.ofHom` with this to make it print using the `⇓` notation:
```
@[app_delab FooCat.ofHom] meta def FooCat.delabOfHom := CategoryTheory.delabOfHom
```
This falls back to `delabApp` if delaboration fails. -/
def delabOfHom : Delab := delabLastExplicitArg (fun f => `(⇓$f)) <|> delabApp

end CategoryTheory
