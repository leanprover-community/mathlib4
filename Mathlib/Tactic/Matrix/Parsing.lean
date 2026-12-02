/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.LinearAlgebra.Matrix.Notation -- shake: keep (!![] elaboration)
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Data.Matrix.Reflection -- shake: keep (Qq dependency)

import Mathlib.LinearAlgebra.Matrix.Defs
import Mathlib.Tactic.Bound.Init
import Mathlib.Tactic.ContinuousFunctionalCalculus
import Mathlib.Tactic.SetLike

/-!
# Parsing matrix literals

Parsers matching `!![…]` matrix literal expressions into their dimensions, element type,
and entry expressions, for tactics evaluating functions of a concrete matrix.

The tactics using this parser compute with literals of the form `Matrix.of ![![…], …]`, built from
`Matrix.vecCons` chains, since the kernel can check facts about their entries by reduction. The
`!![…]` notation elaborates to an array-backed `Matrix.ofArray` term instead, whose entries do not
reduce definitionally. `ofArrayLitsToVecCons?` rewrites such literals into the `vecCons` form, and
`withVecConsLits` adapts a simproc to perform this rewrite first.

TODO: read the array-backed form directly, rather than converting it to the `vecCons` form.

## Main definitions

- `matchMatrixLit?`: match a matrix literal, closed by default.
- `ofArrayLitToVecCons?`: rewrite an array-backed matrix literal into the `vecCons` form.
- `ofArrayLitsToVecCons?`: rewrite the array-backed matrix literals among the arguments of an
  application into the `vecCons` form.
- `withVecConsLits`: adapt a simproc computing with `vecCons` literals to array-backed literals.
-/

public meta section

open Lean Meta

namespace Mathlib.Tactic.Matrix

/-- Match a `Fin`-indexed matrix literal: its dimensions, element type, and rows of entries;
with `closed := true`, only a literal without free variables or metavariables. -/
def matchMatrixLit? (A : Expr) (closed := true) :
    MetaM (Option (Nat × Nat × Expr × Array (Array Expr))) := do
  -- A literal with free variables (hypothesis- or let-bound) or metavariables is not evaluable
  -- by a tactic computing with its entries; unfold or substitute such variables before calling it.
  if closed && (A.hasFVar || A.hasMVar) then return none
  let_expr Matrix finM finN R := ← inferType A | return none
  let_expr Fin mE := finM | return none
  let_expr Fin nE := finN | return none
  let some m ← getNatValue? mE | return none
  let some n ← getNatValue? nE | return none
  let_expr DFunLike.coe _ _ _ _ f v := A | return none
  let_expr Matrix.of _ _ _ := f | return none
  let (rows, _, _) ← Matrix.matchVecConsPrefix mE v
  unless rows.length == m do return none
  let entries ← rows.toArray.mapM fun row => do
    let (es, _, _) ← Matrix.matchVecConsPrefix nE row
    return es.toArray
  unless entries.all (·.size == n) do return none
  return some (m, n, R, entries)

/-- The elements of a list literal, unfolding the `let`s that the elaborator inserts into long
list literals. -/
partial def listLitElems? (e : Expr) : Option (List Expr) :=
  match e.consumeMData with
  | .letE _ _ v b _ => listLitElems? (b.instantiate1 v)
  | e =>
    if e.isAppOfArity ``List.nil 1 then some []
    else if e.isAppOfArity ``List.cons 3 then
      (listLitElems? e.appArg!).map (e.appFn!.appArg! :: ·)
    else none

open Qq in
/-- If `A` is an array-backed matrix literal `Matrix.ofArray #[…] h`, as produced by the `!![…]`
notation, return the same matrix written as `Matrix.of ![![…], …]` together with a proof that the
two are equal. -/
def ofArrayLitToVecCons? (A : Expr) : MetaM (Option (Expr × Expr)) := do
  let A ← instantiateMVars A
  let_expr Matrix.ofArray R mE nE arr h := A | return none
  let some m ← getNatValue? mE | return none
  let some n ← getNatValue? nE | return none
  let_expr List.toArray _ l := arr.consumeMData | return none
  let some elems := listLitElems? l | return none
  unless elems.length == m * n do return none
  let u ← getDecLevel R
  have α : Q(Type u) := R
  let .some _ ← trySynthInstanceQ q(Zero $α) | return none
  have arr : Q(Array $α) := arr
  have h : Q(Array.size $arr = $m * $n) := h
  let elems := elems.toArray
  let rows : Q(Fin $m → Fin $n → $α) :=
    PiFin.mkLiteralQ (α := q(Fin $n → $α)) fun i =>
      PiFin.mkLiteralQ fun j => elems[i.val * n + j.val]!
  let A' : Q(Matrix (Fin $m) (Fin $n) $α) := q(Matrix.of $rows)
  -- The kernel checks the hint by unfolding `Matrix.etaExpand` and computing the entries of the
  -- array with `Array.getD`, without unfolding `Matrix.ofArray`.
  let pf := mkExpectedPropHint
    q((Matrix.ofArray_eq_of_getD $arr $h).trans (Matrix.etaExpand_eq _).symm) (← mkEq A A')
  return some (A', pf)

/-- Rewrite the array-backed matrix literals among the arguments of the application `e` into the
`vecCons` form, or return `none` if there are none.

Simprocs computing with matrix literals should use it through `withVecConsLits`. -/
def ofArrayLitsToVecCons? (e : Expr) : MetaM (Option Simp.Result) := do
  let f := e.getAppFn
  let args := e.getAppArgs
  let mut changed := false
  let mut lhs := f
  let mut rhs := f
  let mut pf ← mkEqRefl f
  for a in args do
    match ← ofArrayLitToVecCons? a with
    | some (a', pfa) =>
      changed := true
      pf ← mkCongr pf pfa
      lhs := mkApp lhs a
      rhs := mkApp rhs a'
    | none =>
      pf ← mkCongrFun pf a
      lhs := mkApp lhs a
      rhs := mkApp rhs a
  unless changed do return none
  return some { expr := rhs, proof? := pf }

/-- Adapt a simproc computing with matrix literals in the `vecCons` form so that it also applies to
array-backed `!![…]` literals: these are rewritten into the `vecCons` form using
`ofArrayLitsToVecCons?` before running `core`. The rewrite is discarded unless `core` makes
progress, so that a tactic which cannot evaluate a literal leaves the goal unchanged. -/
def withVecConsLits (core : Simp.Simproc) : Simp.Simproc := fun e => do
  let some r ← ofArrayLitsToVecCons? e | core e
  match ← core r.expr with
  | .done r' => return .done (← r.mkEqTrans r')
  | .visit r' => return .visit (← r.mkEqTrans r')
  | .continue none => return .continue
  | .continue (some r') => return .continue (some (← r.mkEqTrans r'))

end Mathlib.Tactic.Matrix
