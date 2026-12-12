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
# The `no-op ofClass` linter

TODO: the declaration is not called RingHom.ofClass yet; the docs pretend it is already

TODO: generalise to other bundled morphism projections!


`RingHom.ofClass f` turns `f : F` with `[RingHomClass F α β]` into a bundled `α →+* β`.
If `f` already is a `RingHom`, the call does nothing except clutter the term
(and it can stop `simp` and `rw` from firing, since the result is not syntactically `f`).

This linter flags every elaborated term `RingHom.ofClass f` where the type of `f` is,
up to reducible unfolding, `_ →+* _`:
```
example (f : ℤ →+* ℚ) : ℤ →+* ℚ := RingHom.ofClass f  -- write `f` instead
example (e : ℤ ≃+* ℚ) : ℤ →+* ℚ := RingHom.ofClass e  -- allowed
```
Since the linter inspects the info trees rather than the syntax, it sees through
dot notation (`.ofClass f`) and macros.
-/

open Lean Elab Command Meta

namespace Mathlib.Linter

public meta section

/-- The `ringHomOfClass` linter flags `RingHom.ofClass f` when `f` is already a `RingHom`. -/
register_option linter.ringHomOfClass : Bool := {
  defValue := true
  descr := "flag `RingHom.ofClass f` where `f` is already a `RingHom`"
}

namespace RingHomOfClass

/-- If `e` is `RingHom.ofClass f` with `f : _ →+* _`, return `f` and its type.

`f` is the last argument of `RingHom.ofClass`. In a partial application the last argument
is an instance, whose type is never `RingHom`, so partial applications are never reported. -/
def redundantArg? (e : Expr) : MetaM (Option (Expr × Expr)) := do
  unless e.isAppOf `RingHomClass.toRingHom do return none
  let some f := e.getAppArgs.back? | return none
  let ty ← instantiateMVars (← inferType f)
  return if (← whnfR ty).isAppOf `RingHom then some (f, ty) else none

/-- A redundant `RingHom.ofClass f`: where it was written, the whole term and the message. -/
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

/-- Collect the redundant uses of `RingHom.ofClass` recorded in an info tree. -/
def hits (t : InfoTree) : CommandElabM (Array Hit) := do
  -- Cheap syntactic pre-filter (compiled `foldInfo`); the type check then runs in `MetaM`.
  let candidates := t.foldInfo (init := #[]) fun ctx info acc =>
    match info with
    | .ofTermInfo ti =>
      if ti.expr.cleanupAnnotations.isAppOf `RingHomClass.toRingHom then acc.push (ctx, ti) else acc
    | _ => acc
  candidates.filterMapM fun (ctx, ti) => do
    -- Only report on syntax the user wrote.
    let some range := ti.stx.getRange? (canonicalOnly := true) | return none
    ctx.runMetaM ti.lctx do
      let term := (← instantiateMVars ti.expr).cleanupAnnotations
      let some (f, ty) ← redundantArg? term | return none
      let msg ← addMessageContext
        m!"`{term}` is redundant: its argument already has type{indentExpr ty}\n\
          Use `{f}` directly."
      return some { stx := ti.stx, range, term, msg }

/-- The `ringHomOfClass` linter. -/
def ringHomOfClassLinter : Linter where
  run := withSetOptionIn fun _ => do
    unless Linter.getLinterValue linter.ringHomOfClass (← Linter.getLinterOptions) do return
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
        Linter.logLint linter.ringHomOfClass h.stx h.msg

initialize addLinter ringHomOfClassLinter

end RingHomOfClass

end

end Mathlib.Linter
