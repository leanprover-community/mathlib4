/-
Copyright (c) 2026 Aditya Menon. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aditya Menon
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.Term
public meta import Lean.Parser.Extension
public meta import Lean.PrettyPrinter.Parenthesizer
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public import Mathlib.Tactic.Linter.Header  -- shake: keep

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Chained relations

`a < b = c ≤ d > e` means `a < b ∧ b = c ∧ c ≤ d ∧ d > e`.

A single comparison is unchanged. Parentheses select one comparison, as in `(a < b) < c`.

## Notation

* `a < b ≤ c` : `a < b ∧ b ≤ c`, and likewise for longer chains.
  The built-in symbols are `<`, `≤` (`<=`), `>`, `≥` (`>=`), and `=`.
* `register_chain_rel "⊆"` : register an existing binary notation so that
  `a ⊆ b ⊆ c` means `a ⊆ b ∧ b ⊆ c`.
* `register_chain_rel "∈" (priority := default + 1)` : use a higher priority when the existing
  notation already consumes a following relation, as `∈` does.

## Implementation notes

The chain is assembled by the parser, before types are known.
New symbols are therefore added with `register_chain_rel`.
Each link is rebuilt with that symbol's existing notation, so coercions still apply per comparison.
The shared endpoint is duplicated and elaborated on each side.
The conjunction is right-nested, matching the associativity of `And`.

## Tags

relation, inequality, notation, chain
-/

public meta section

open Lean Elab Term Command Parser

/-- A relation symbol that may appear in a chain such as `a < b ≤ c`. -/
declare_syntax_cat chainRelOp

/-- `<` may appear in a relation chain. -/
syntax " < " : chainRelOp
/-- `≤` may appear in a relation chain. -/
syntax " ≤ " : chainRelOp
/-- `>` may appear in a relation chain. -/
syntax " > " : chainRelOp
/-- `≥` may appear in a relation chain. -/
syntax " ≥ " : chainRelOp
/-- `=` may appear in a relation chain. -/
syntax " = " : chainRelOp
/-- `<=` may appear in a relation chain. -/
syntax " <= " : chainRelOp
/-- `>=` may appear in a relation chain. -/
syntax " >= " : chainRelOp

/-- Parse a syntax category, skipping the antiquotation parser.
Inside a quotation, `$x` would otherwise be accepted as any category. -/
def categoryParserNoAntiquot (catName : Name) : Parser where
  fn := fun c s =>
    let categories := (parserExtension.getState c.env).categories
    match getCategory categories catName with
    | some cat => leadingParserAux catName cat.tables cat.behavior c s
    | none => s.mkUnexpectedError s!"unknown parser category '{catName}'"

@[combinator_formatter categoryParserNoAntiquot]
def categoryParserNoAntiquot.formatter (catName : Name) : PrettyPrinter.Formatter :=
  PrettyPrinter.Formatter.categoryParser.formatter catName

@[combinator_parenthesizer categoryParserNoAntiquot]
def categoryParserNoAntiquot.parenthesizer (catName : Name) : PrettyPrinter.Parenthesizer :=
  PrettyPrinter.Parenthesizer.categoryParser.parenthesizer catName 0

/-- A chain operator. Antiquotations are not operators. -/
def chainRelToken : Parser :=
  categoryParserNoAntiquot `chainRelOp

/-- `a < b ≤ c`, and longer mixes of chainable relations, expands to a conjunction.
This parser requires at least two relations. -/
-- `atomic` fails without consuming tokens when there is no second relation, so that error does not
-- outrun a successful one-relation parse. Low priority yields to notations of the same span,
-- such as `a < m > b`.
syntax:50 (name := chainRel) (priority := low)
  term:51 atomic(chainRelToken term:51 (chainRelToken term:51)+) : term

namespace Mathlib.Util.ChainRel

/-- Expand a chain into a right-nested conjunction, matching `And`'s associativity. -/
def expandChain (stx : Syntax) : TermElabM Term := do
  unless stx.getNumArgs == 4 do
    throwError "internal error: unexpected chain syntax{indentD stx}"
  let mut prev : Syntax := stx[2]!
  let mut pieces : Array Term := #[⟨← mkLink stx[0]! stx[1]! prev⟩]
  for g in stx[3]!.getArgs do
    unless g.getNumArgs == 2 do
      throwError "internal error: unexpected chain link{indentD g}"
    let rhs := g[1]!
    pieces := pieces.push ⟨← mkLink prev g[0]! rhs⟩
    prev := rhs
  let mut acc := pieces.back!
  for piece in pieces.pop.reverse do
    acc ← `($piece ∧ $acc)
  return acc
where
  /-- The notation token stored in a `chainRelOp` node. -/
  firstAtom? (stx : Syntax) : Option String := Id.run do
    let mut stack : Array Syntax := #[stx]
    repeat
      if stack.isEmpty then
        return none
      let cur := stack.back!
      stack := stack.pop
      match cur with
      | .atom _ v => return some v
      | .node _ _ args => stack := stack ++ args
      | _ => pure ()
  /-- Replace the dummy endpoints in a reparsed `x < y` template. -/
  substEnds (lhs rhs tmpl : Syntax) : Syntax :=
    match tmpl with
    | .ident _ _ n _ => if n == `x then lhs else if n == `y then rhs else tmpl
    | .node info k args => .node info k (args.map (substEnds lhs rhs))
    | stx => stx
  /-- Rebuild one link using the symbol's existing notation. -/
  mkLink (lhs op rhs : Syntax) : TermElabM Syntax := do
    -- `MacroM` has no environment, so the link is rebuilt during elaboration.
    let some atom := firstAtom? op | throwError "internal error: chain operator has no token"
    let atom := atom.trimAscii.toString
    match runParserCategory (← getEnv) `term s!"(x {atom} y)" with
    | .ok stx => return substEnds lhs rhs stx
    | .error err =>
      throwError "chained relation `{atom}` is not a binary notation:{indentD err}"

/-- Elaborate a relation chain as a right-nested conjunction of its links. -/
@[term_elab chainRel]
def elabChainRel : TermElab := fun stx expectedType? => do
  let expanded ← expandChain stx
  withMacroExpansion stx expanded <| elabTerm expanded expectedType?

end Mathlib.Util.ChainRel

/-- Priority clause of `register_chain_rel`.
`priority` is non-reserved, so it can still be an identifier. -/
syntax registerChainRelPrio := " (" &"priority" " := " prio ")"

/-- `register_chain_rel "⊆"` registers `⊆` as a chainable relation.
`a ⊆ b ⊆ c` then means `a ⊆ b ∧ b ⊆ c`.

The argument is the notation symbol. That symbol must already be a binary notation, usually of
precedence 50, so a tighter operator is not absorbed into the chain.
`(priority := p)` also installs a parser at priority `p` that starts with this symbol.
Use it when the existing notation already consumes a following relation.
The default priority is `low`.
-/
syntax (name := registerChainRel)
  "register_chain_rel " str (ppSpace registerChainRelPrio)? : command

/-- Install `atom` as a chain operator, and at `prio?` when that priority is not the default. -/
private def registerChainRelImpl (atomStx : TSyntax `str) (prio? : Option Nat) :
    CommandElabM Unit := do
  let atom := atomStx.getString.trimAscii.toString
  if atom.isEmpty then
    throwError "register_chain_rel expects a notation symbol, for example `⊆`"
  match runParserCategory (← getEnv) `chainRelOp atom with
  | .ok _ => throwError "`{atom}` is already a chainable relation."
  | .error _ => pure ()
  -- No code spans here: the docstring is elaborated at the call site, and Verso would otherwise
  -- treat the whole `register_chain_rel` command as the code element.
  elabCommand (← `(command|
    /-- This symbol may appear in a relation chain. -/
    syntax $(Syntax.mkStrLit atom):str : chainRelOp))
  let some prio := prio? | return
  -- A fresh syntax kind: `syntax (name := …)` cannot reuse `chainRel`.
  -- No underscore: `defsWithUnderscore` rejects the generated syntax kind.
  let kind := `chainRel |>.str s!"prio{prio}h{atom.hash}"
  let kindId := mkIdent kind
  elabCommand (← `(command|
    /-- This symbol starts a relation chain at a custom priority. -/
    syntax:50 (name := $kindId) (priority := $(Syntax.mkNumLit (toString prio)):num)
      term:51 atomic($(Syntax.mkStrLit atom):str term:51 (chainRelToken term:51)+) : term))
  elabCommand (← `(command|
    attribute [term_elab $kindId] Mathlib.Util.ChainRel.elabChainRel))

elab_rules : command
| `(command| register_chain_rel $atom:str) => registerChainRelImpl atom none
| `(command| register_chain_rel $atom:str (priority := $p:prio)) => do
  registerChainRelImpl atom (some (← liftMacroM <| evalPrio p))

register_chain_rel "∈" (priority := default + 1)
