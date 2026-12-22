/-
Copyright (c) 2020 Anne Baanen. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anne Baanen, Eric Wieser
-/
module

public meta import Mathlib.LinearAlgebra.Matrix.Defs
public meta import Qq
public import Mathlib.LinearAlgebra.Matrix.Array

/-!
# Matrix notation

This file defines `!![a, b; c, d]` notation for finite matrices. Matrix literals are represented
by a row-major `Array` and constructed using `Matrix.ofArray`.

The notation also supports empty matrices: `!![,,,] : Matrix (Fin 0) (Fin 3) α` and
`!![;;;] : Matrix (Fin 3) (Fin 0) α`.
-/

public section

namespace Matrix

universe u uₘ uₙ

variable {α : Type u} {m n : ℕ} {m' : Type uₘ} {n' : Type uₙ}

section ToExpr

open Lean Qq

/-- Construct a quoted array literal from quoted elements. -/
private meta def mkArrayLiteralQ {u : Level} {α : Q(Type u)} (elems : Array Q($α)) :
    Q(Array $α) :=
  let elemsList : Q(List $α) :=
    elems.foldr (init := q(List.nil)) fun e acc => q(List.cons $e $acc)
  q(List.toArray $elemsList)

/-- `Matrix.mkLiteralQ !![a, b; c, d]` produces the term `q(!![$a, $b; $c, $d])`. -/
meta def mkLiteralQ {u : Level} {α : Q(Type u)} {m n : Nat}
    (elems : Matrix (Fin m) (Fin n) Q($α)) : Q(Matrix (Fin $m) (Fin $n) $α) :=
  let elems : Array Q($α) := (List.finRange m).toArray.flatMap fun i =>
    (List.finRange n).toArray.map fun j => elems i j
  have elemsArray : Q(Array $α) := mkArrayLiteralQ elems
  have hSize : Q(Array.size $elemsArray = $m * $n) :=
    mkApp2 (mkConst ``Eq.refl [Level.succ Level.zero]) (mkConst ``Nat) (mkNatLit (m * n))
  q(Matrix.ofArray $elemsArray $hSize)

/-- Matrices can be reflected whenever their entries can. We insert a `Matrix.of` to prevent
immediate decay to a function. -/
protected meta instance toExpr [ToLevel.{u}] [ToLevel.{uₘ}] [ToLevel.{uₙ}]
    [Lean.ToExpr α] [Lean.ToExpr m'] [Lean.ToExpr n'] [Lean.ToExpr (m' → n' → α)] :
    Lean.ToExpr (Matrix m' n' α) :=
  have eα : Q(Type $(toLevel.{u})) := toTypeExpr α
  have em' : Q(Type $(toLevel.{uₘ})) := toTypeExpr m'
  have en' : Q(Type $(toLevel.{uₙ})) := toTypeExpr n'
  { toTypeExpr :=
    q(Matrix $eα $em' $en')
    toExpr := fun M =>
      have eM : Q($em' → $en' → $eα) := toExpr (show m' → n' → α from M)
      q(Matrix.of $eM) }

/-- `Fin`-indexed matrices are reflected as `!![...]` literals. This instance is declared after
`Matrix.toExpr`, so it takes precedence for such matrices. -/
protected meta instance toExprFin [ToLevel.{u}] [Lean.ToExpr α] :
    Lean.ToExpr (Matrix (Fin m) (Fin n) α) :=
  have eα : Q(Type $(toLevel.{u})) := toTypeExpr α
  { toTypeExpr := q(Matrix (Fin $m) (Fin $n) $eα)
    toExpr := fun M => mkLiteralQ (α := eα) fun i j => (toExpr (M i j) : Q($eα)) }

end ToExpr

section Parser

open Lean Meta Elab Term Macro TSyntax PrettyPrinter.Delaborator SubExpr

/-- Notation for m×n matrices, aka `Matrix (Fin m) (Fin n) α`.

For instance:

* `!![a, b, c; d, e, f]` is the matrix with two rows and three columns, of type
  `Matrix (Fin 2) (Fin 3) α`
* `!![a, b, c]` is a row vector of type `Matrix (Fin 1) (Fin 3) α` (see also `Matrix.row`).
* `!![a; b; c]` is a column vector of type `Matrix (Fin 3) (Fin 1) α` (see also `Matrix.col`).

This notation implements some special cases:

* `!![,,]`, with `n` `,`s, is a term of type `Matrix (Fin 0) (Fin n) α`
* `!![;;]`, with `m` `;`s, is a term of type `Matrix (Fin m) (Fin 0) α`
* `!![]` is the 0×0 matrix

Under the hood, `!![a, b, c; d, e, f]` is syntax for
`Matrix.ofArray #[a, b, c, d, e, f] array_lit_size_eq%`, where `array_lit_size_eq%` proves that the
array has size `2 * 3`.
-/
syntax (name := matrixNotation)
  "!![" ppRealGroup(sepBy1(ppGroup(term,+,?), ";", "; ", allowTrailingSep)) "]" : term

@[inherit_doc matrixNotation]
syntax (name := matrixNotationRx0) "!![" ";"+ "]" : term

@[inherit_doc matrixNotation]
syntax (name := matrixNotation0xC) "!![" ","* "]" : term

/-- The elements of a list literal, unfolding the `let`s that the elaborator inserts into list
literals with more than 32 elements. -/
meta partial def listLitElems? (e : Expr) : Option (List Expr) :=
  match e.consumeMData with
  | .letE _ _ v b _ => listLitElems? (b.instantiate1 v)
  | e =>
    if e.isAppOfArity ``List.nil 1 then some []
    else if e.isAppOfArity ``List.cons 3 then
      (listLitElems? e.appArg!).map (e.appFn!.appArg! :: ·)
    else none

/-- `array_lit_size_eq%` proves a goal of the form `#[a₁, …, aₖ].size = e`, where `e` is a closed
natural number expression which evaluates to `k`, such as `m * n` for numerals `m` and `n`. The
`!![...]` notation uses it to prove that its array of entries has the right size.

Proving such a goal by `rfl` makes the elaborator unfold `List.length` one entry at a time, which
exceeds the default maximum recursion depth once the array has more than 250 entries. Instead,
`array_lit_size_eq%` counts the entries directly, and returns `Eq.refl e` with the goal as a type
hint: the elaborator does not check this proof, but the kernel does. For goals of any other form, it
falls back to `rfl`. -/
syntax (name := arrayLitSizeEq) "array_lit_size_eq%" : term

/-- Elaborator for `array_lit_size_eq%`. -/
@[term_elab arrayLitSizeEq]
meta def elabArrayLitSizeEq : TermElab := fun _ expectedType? => do
  let fallback := elabTerm (mkIdent ``rfl) expectedType?
  let some expectedType := expectedType? | fallback
  let expectedType ← instantiateMVars expectedType
  let_expr Eq _ lhs rhs := expectedType | fallback
  let_expr Array.size _ arr := lhs.consumeMData | fallback
  let_expr List.toArray _ l := arr.consumeMData | fallback
  let some elems := listLitElems? l | fallback
  let some k ← (evalNat rhs).run | fallback
  unless elems.length = k do
    throwError "array literal has {elems.length} entries, but should have {k}"
  mkExpectedTypeHint (← mkEqRefl rhs) expectedType

macro_rules
  | `(!![$[$[$rows],*];*]) => do
    let m := rows.size
    let n := if h : 0 < m then rows[0].size else 0
    for row in rows do
      unless row.size = n do
        Macro.throwErrorAt (mkNullNode row) s!"\
          Rows must be of equal length; this row has {row.size} items, \
          the previous rows have {n}"
    let elems := rows.flatten
    `(@Matrix.ofArray _ $(quote m) $(quote n) #[$elems,*] array_lit_size_eq%)
  | `(!![$[;%$semicolons]*]) =>
    `(@Matrix.ofArray _ $(quote semicolons.size) 0 #[] array_lit_size_eq%)
  | `(!![$[,%$commas]*]) =>
    `(@Matrix.ofArray _ 0 $(quote commas.size) #[] array_lit_size_eq%)

/-- Delaborate entries supplied in row-major ordering into the `!![]` notation. -/
private meta def delabArrayMatrixNotation (m n : Nat) (elems : Array Term) : DelabM Term := do
  unless elems.size = m * n do
    failure
  if m = 0 then
    let commas := Array.replicate n (mkAtom ",")
    `(!![$[,%$commas]*])
  else if n = 0 then
    let semicolons := Array.replicate m (mkAtom ";")
    `(!![$[;%$semicolons]*])
  else
    let rows : Array (Array Term) := (List.finRange m).toArray.map fun i =>
      (List.finRange n).toArray.map fun j => elems[i.val * n + j.val]!
    `(!![$[$[$rows],*];*])

/-- Delaborate the elements of the current array literal one at a time. This handles literals with
more than 32 elements: these contain `let`s, and are too deep to delaborate as `#[...]`. -/
private meta def delabArrayLitElems : DelabM (Array Term) := do
  let_expr List.toArray _ l := (← getExpr).consumeMData | failure
  let some elems := listLitElems? l | failure
  elems.toArray.mapM fun e => withTheReader SubExpr ({ · with expr := e }) delab

/-- Delaborator for the `!![]` notation. -/
@[app_delab Matrix.ofArray]
meta def delabMatrixNotation : Delab := whenNotPPOption getPPExplicit <|
  whenPPOption getPPNotation <|
  withOverApp 5 do
    let (_, args) := (← getExpr).getAppFnArgs
    let #[_, em, en, _, _] := args | failure
    let some m ← withNatValue em (pure ∘ some) | failure
    let some n ← withNatValue en (pure ∘ some) | failure
    let elems ← match ← withNaryArg 3 delab with
      | `(#[$[$elems],*]) => pure elems
      | _ => withNaryArg 3 delabArrayLitElems
    delabArrayMatrixNotation m n elems

end Parser

/--
Use `!![...]` notation for displaying a `Fin`-indexed matrix, for example:

```
#eval !![1, 2; 3, 4] + !![3, 4; 5, 6]  -- !![4, 6; 8, 10]
```
-/
instance repr [Repr α] : Repr (Matrix (Fin m) (Fin n) α) where
  reprPrec f _p :=
    (Std.Format.bracket "!![" · "]") <|
      (Std.Format.joinSep · (";" ++ Std.Format.line)) <|
        (List.finRange m).map fun i =>
          Std.Format.fill <|
            (Std.Format.joinSep · ("," ++ Std.Format.line)) <|
            (List.finRange n).map fun j => _root_.repr (f i j)

end Matrix
