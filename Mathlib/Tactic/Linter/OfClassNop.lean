/-
Copyright (c) 2026 Michael Rothgang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Rothgang
-/
module

public meta import Lean.Elab.Command
public meta import Lean.Elab.InfoTree.Util
public meta import Lean.Linter.Basic
-- Import this linter explicitly to ensure that
-- this file has a valid copyright header and module docstring.
public meta import Mathlib.Tactic.Linter.Header  -- shake: keep

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The `superfluous ofClass` linter

TODO: the declaration is not called RingHom.ofClass yet; the docs pretend it is already

This linter warns about redundant `.ofClass` calls on a concrete bundled morphisms.
If `f : FooHom`, then `FooHom.ofClass` applied to `f` is superfluous.
Proof using it are needlessly complicated; lemmas using it may be unergonomic, as they are
syntactically different from just writing `f`.

```
example (f : ℤ →+* ℚ) : ℤ →+* ℚ := RingHom.ofClass f      -- linted: write `f`
example (e : ℤ ≃+* ℚ) : ℤ →+* ℚ := RingHom.ofClass e      -- fine: a real conversion
example (f : A ≃ₐ[R] B) : A ≃ₐ[R] B := AlgEquiv.ofClass f  -- linted
example (f : A ≃ₐ[R] B) : A →ₐ[R] B := AlgHom.ofClass f    -- fine
```

This syntax linter inspects info trees, thus is aware of dot notation and macros.

TODO: audit implementation, which is all slopped out!

TODO: add tests for e.g. AlgHom.ofClass applied to an AlgEquiv
-/

open Lean Elab Command Meta

namespace Mathlib.Linter

public meta section

/-- The `superfluousOfClass` linter flags `RingHom.ofClass f` when `f` is already a `RingHom`. -/
register_option linter.superfluousOfClass : Bool := {
  defValue := true
  descr := "flag `C.ofClass f` (e.g. `AlgHom.ofClass`) where `f` already has the resulting type"
}

namespace SuperfluousOfClass

def bundledTypes : Array Name := #[
  `MonoidHom, `AddMonoidHom, `RingHom, `RingEquiv,
  `LinearMap, `LinearEquiv, `AlgHom, `AlgEquiv]

/-- The functions this linter checks: `S.ofClass` for each `S` in `bundledTypes`. -/
def ofClassFns : NameSet :=
  bundledTypes.foldl (fun fns S => fns.insert (.str S "ofClass")) {}

/-- Whether `n` is one of the `ofClass` functions this linter checks. -/
def isOfClass (n : Name) : Bool :=
  ofClassFns.contains n

/-- If `e` is a fully applied `S.ofClass f` (for `S` in `bundledTypes`) whose type agrees with
the type of `f`, return `f` and its type. -/
def redundantArg? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  let fn@(.const n _) := e.getAppFn | return none
  unless isOfClass n do return none
  let args := e.getAppArgs
  let params := (← getFunInfo fn).paramInfo
  unless args.size == params.size do return none
  let some i := (List.range params.size).reverse.find? (params[·]!.binderInfo.isExplicit)
    | return none
  let f := args[i]!
  let ty ← instantiateMVars (← inferType f)
  let redundant ← withNewMCtxDepth <| withReducible <| isDefEq ty (← inferType e)
  return if redundant then some (f, ty) else none

/-- A redundant `S.ofClass f`: where it was written, the whole term and the message. -/
structure Hit where
  stx : Syntax
  range : Syntax.Range
  term : Expr
  msg : MessageData

/-- Whether `r` lies within `s`. -/
def within (r s : Syntax.Range) : Bool :=
  s.start ≤ r.start && r.stop ≤ s.stop

/-- The length of a range, in bytes. -/
def length (r : Syntax.Range) : Nat :=
  r.stop.byteIdx - r.start.byteIdx

/-- Collect the redundant uses of `ofClass` functions recorded in an info tree. -/
def hits (t : InfoTree) : CommandElabM (Array Hit) := do
  -- Cheap syntactic pre-filter (compiled `foldInfo`); the type check then runs in `MetaM`.
  let candidates := t.foldInfo (init := #[]) fun ctx info acc =>
    match info with
    | .ofTermInfo ti =>
      match ti.expr.cleanupAnnotations.getAppFn with
      | .const n _ => if isOfClass n then acc.push (ctx, ti) else acc
      | _ => acc
    | _ => acc
  candidates.filterMapM fun (ctx, ti) => do
    -- Only report on syntax the user wrote.
    let some range := ti.stx.getRange? (canonicalOnly := true) | return none
    ctx.runMetaM ti.lctx do
      let term := (← instantiateMVars ti.expr).cleanupAnnotations
      let some (f, ty) ← redundantArg? term | return none
      -- Print the call as `S.ofClass f`, never as `f.ofClass`.
      let msg ← withOptions (pp.fieldNotation.set · false) <| addMessageContext
        m!"`{term}` is redundant: its argument already has type{indentExpr ty}\n\
          Use `{f}` directly."
      return some { stx := ti.stx, range, term, msg }

/-- The `superfluousOfClass` linter. -/
def superfluousOfClassLinter : Linter where run := withSetOptionIn fun _ ↦ do
  unless Linter.getLinterValue linter.superfluousOfClass (← Linter.getLinterOptions) do return
  if (← get).messages.hasErrors then return
  for t in ← getInfoTrees do
    -- A term is often recorded at several nested syntax nodes: in `(RingHom.ofClass f)` at
    -- both the parentheses and the application. Report each term at its innermost node only.
    let sorted := (← hits t).qsort fun a b => length a.range < length b.range
    let mut reported : Array Hit := #[]
    for h in sorted do
      unless reported.any (fun r => r.term == h.term && within r.range h.range) do
        reported := reported.push h
    for h in reported.qsort (·.range.start.byteIdx < ·.range.start.byteIdx) do
      Linter.logLint linter.superfluousOfClass h.stx h.msg

initialize addLinter superfluousOfClassLinter

end SuperfluousOfClass

end

end Mathlib.Linter
