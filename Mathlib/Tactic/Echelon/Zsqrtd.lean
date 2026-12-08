/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.NumberTheory.Zsqrtd.Basic
public import Mathlib.Tactic.Echelon.Core

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The `ℤ√d` model for the Bareiss elimination

The computable model of the quadratic extensions `ℤ√d`. The elimination runs on `ℤ√d` values.
Accepted entries are `⟨a, b⟩` literals, `√d`, or integers evaluated from `norm_num`.
-/

public meta section

open Lean Meta Qq

namespace Mathlib.Tactic.Echelon

/-- Evaluate an entry or component of the `ℤ√d` model to an integer, via `norm_num`. -/
def evalInt (e : Expr) : MetaM Int := do
  let ⟨_, _, eQ⟩ ← inferTypeQ' e
  let r ← try some <$> Meta.NormNum.derive eQ catch _ => pure none
  if let some v := r.bind (·.toRat) then
    if v.den == 1 then
      return v.num
  throwError "the following entry cannot be simplified to an integer numeral{indentExpr e}"

/-- Evaluate a `ℤ√d` entry to its value. The entry is a `⟨re, im⟩` literal, `√d` itself, or
an entry without `√d` content, which `norm_num` evaluates. -/
def evalZsqrtdEntry (d : ℤ) (e : Expr) : MetaM (ℤ√d) := do
  -- unfold reducible aliases such as `Zsqrtd.sqrtd` before matching
  match_expr ← whnfR e with
  | QuadraticAlgebra.mk _ _ _ re im => return ⟨← evalInt re, ← evalInt im⟩
  | QuadraticAlgebra.omega _ _ _ _ _ => return QuadraticAlgebra.omega
  | _ => return ⟨← evalInt e, 0⟩

/-- The arithmetic of `ℤ√d`, with exact division by conjugation. -/
def zsqrtdOps (d : ℤ) : RingOps (ℤ√d) where
  zero := 0
  one := 1
  mul := (· * ·)
  sub := (· - ·)
  divExact := fun x y =>
    let z := x * star y
    let n := y.norm
    ⟨z.re / n, z.im / n⟩
  isZero := (· == 0)

/-- The `ℤ√d` model of the ring `α`, which reduces to `Zsqrtd dQ`.
The elimination runs on `ℤ√d` values. `d` is the value of the integer literal `dQ`. -/
def zsqrtdModel {u : Level} (α : Q(Type u)) (dQ : Q(ℤ)) (d : ℤ) : Model α := .mk (ℤ√d) {
  ops := zsqrtdOps d
  evalEntry e := return (← evalZsqrtdEntry d e, none)
  -- The entries are rebuilt in the numeral form instead of returned as the carrier's shape
  -- since the raw literals display as `Int.ofNat 3`, and `simp` does not normalise them.
  mkEntry v := do
    -- An integer value is emitted as an integer numeral.
    if v.im = 0 then
      let n : Q(Zsqrtd $dQ) ← mkNumeral q(Zsqrtd $dQ) v.re.natAbs
      let entry : Q(Zsqrtd $dQ) := if v.re < 0 then q(-$n) else n
      return entry
    let entry : Q(Zsqrtd $dQ) := q(⟨$(mkIntLitQ v.re), $(mkIntLitQ v.im)⟩)
    return entry
}

/-- The `ℤ√d` model registration: handles `Zsqrtd d` for an integer literal `d`. -/
@[bareiss_ext] def zsqrtdExt : BareissExt where
  model? α := do
    -- unfold reducible aliases such as `GaussianInt` and `Zsqrtd` before matching
    let R ← whnfR α
    let_expr QuadraticAlgebra S dE bE := R | return none
    unless S.isConstOf ``Int do return none
    let some d ← getIntValue? dE | return none
    unless (← getIntValue? bE) == some 0 do return none
    have dQ : Q(ℤ) := dE
    return zsqrtdModel α dQ d

end Mathlib.Tactic.Echelon
