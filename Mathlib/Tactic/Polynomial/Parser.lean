/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman
-/
module

public meta import Mathlib.Algebra.Ring.Rat
public meta import Mathlib.Tactic.Polynomial.CoeffList
public meta import Mathlib.Util.Qq
public import Mathlib.Algebra.Polynomial.Basic
public import Mathlib.Tactic.NormNum.Core

/-!
# Reading the coefficients of an explicit polynomial

`coeffsOf` reads a polynomial expression into the list of its coefficients, constant term first.
-/

public meta section

open Lean Meta Qq

namespace Mathlib.Tactic.Polynomial

/-- The rational value of `e`, by `norm_num`. -/
def ratOf (e : Expr) : MetaM ℚ := do
  let ⟨u, α, e⟩ ← inferTypeQ' e
  let some q := (← observing? (Mathlib.Meta.NormNum.derive (u := u) (α := α) e)).bind (·.toRat)
    | throwError "unsupported term{indentExpr e}\nin an explicit polynomial"
  return q

/-- The coefficients of a polynomial expression, constant term first. -/
partial def coeffsOf (e : Expr) : MetaM (List ℚ) := do
  match_expr e with
  | HAdd.hAdd _ _ _ _ p q => return coeffAddSmul 1 (← coeffsOf p) (← coeffsOf q)
  | HSub.hSub _ _ _ _ p q => return coeffAddSmul (-1) (← coeffsOf q) (← coeffsOf p)
  | Neg.neg _ _ p => return coeffAddSmul (-1) (← coeffsOf p) []
  | HMul.hMul _ _ _ _ p q => return coeffMul (← coeffsOf p) (← coeffsOf q)
  | HPow.hPow _ _ _ _ p k =>
    return (List.replicate (← ratOf k).num.toNat (← coeffsOf p)).foldl coeffMul [1]
  | Polynomial.X _ _ => return [0, 1]
  | DFunLike.coe _ _ _ _ f c =>
    match_expr f with
    | Polynomial.C _ _ => return [← ratOf c]
    | _ => return [← ratOf e]
  | _ => return [← ratOf e]

end Mathlib.Tactic.Polynomial
