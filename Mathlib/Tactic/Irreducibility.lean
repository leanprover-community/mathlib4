/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.Irreducibility.Rabin
public meta import Mathlib.Tactic.RealRootCount.SturmCertificate
public import Mathlib.Tactic.Irreducibility.Rabin  -- shake: keep (Qq dependency)
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.Primality

/-!
# `irreducibility`

The `irreducibility` tactic proves `Irreducible f` for an explicit monic `f : ℤ[X]` from a
certificate given by the user. The kinds of certificates are the constructors of `Cert` other than
`missing`.
-/

public meta section

open Lean Meta Elab Tactic Qq Polynomial
open Mathlib.Tactic.RealRootCount (coeffAddSmul coeffMul)

namespace Mathlib.Tactic.Irreducibility

/-- A certificate for the irreducibility of a polynomial. -/
inductive Cert where
  /-- The polynomial is irreducible modulo the prime `p`, by Rabin's test. -/
  | rabin (p : ℕ)
  /-- No certificate (the default of `Config.cert`), which raises an error asking for one. -/
  | missing

/-- Proves `Irreducible (ofCoeffList lQ)` from the certificate `cert`, where `lQ` is the literal of
`l`. It computes the data that `cert` determines and proves the primes in it prime. -/
def proveIrreducible (l : List ℤ) (lQ : Q(List ℤ)) (cert : Cert) :
    MetaM Q(Irreducible (ofCoeffList $lQ)) :=
  match cert with
  | .rabin p => do
    unless l.getLast? == some 1 do
      throwError "the polynomial is not monic"
    let hp ← (Primality.provePrime p).run' {}
    let b := rabinInverse p l
    unless rabinCheck p l b do
      throwError "the polynomial is not irreducible modulo {p}"
    return certifyRabin p hp lQ b
  | .missing => throwError "provide a certificate, such as `irreducibility (cert := .rabin p)` for \
      a prime `p` modulo which the polynomial is irreducible"

-- TODO: share `ratOf` and `coeffsOf` with `Mathlib.Tactic.RealRootCount` once #46276 lands.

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

/-- The integer coefficients of the explicit polynomial `f`, constant term first and without
trailing zeros (`norm_num` evaluates the coefficients of a polynomial in `ℤ[X]` to integers). -/
def intCoeffsOf (f : Expr) : MetaM (List ℤ) :=
  return ((← coeffsOf f).reverse.dropWhile (· == 0)).reverse.map (·.num)

/-- Proves `f = ofCoeffList l` with the `polynomial` tactic, for the coefficients `l` of `f`. -/
def proveEqOfCoeffList (f : Q(ℤ[X])) (l : Q(List ℤ)) : MetaM Q($f = ofCoeffList $l) := do
  let g ← mkFreshExprMVarQ q($f = ofCoeffList $l)
  let thms ← [``ofCoeffList_cons, ``ofCoeffList_nil].foldlM (·.addConst ·) {}
  let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
  if let (some g', _) ← simpTarget g.mvarId! ctx then AtomM.run .reducible (Polynomial.proveEq g')
  instantiateMVars g

/-- Configuration for `irreducibility`. -/
structure Config where
  /-- The certificate. -/
  cert : Cert := .missing

/-- Function elaborating `Config`. -/
declare_config_elab elabIrreducibilityConfig Config

/-- `irreducibility (cert := c)` proves a goal `Irreducible f` for an explicit monic `f : ℤ[X]`
from the certificate `c`. With `.rabin p`, Rabin's test checks that `f` is irreducible modulo the
prime `p`, which implies that the monic `f` is irreducible. For example:

```lean
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by
  irreducibility (cert := .rabin 2)
```

The polynomial is written with `+`, `-`, `*`, `^` by a numeral, `X`, `C c` and numerals. Some
irreducible polynomials, such as `X ^ 4 + 1`, are reducible modulo every prime and have no such
certificate. The kernel check takes time cubic in the degree (about 5 seconds at degree `32`).

See `MathlibTest/Tactic/Irreducibility.lean` for more examples. -/
syntax (name := irreducibility) "irreducibility" optConfig : tactic

elab_rules : tactic
  | `(tactic| irreducibility $cfg:optConfig) => do
    let cert := (← elabIrreducibilityConfig cfg).cert
    liftMetaFinishingTactic fun g ↦ do
      let_expr Irreducible M _ f := ← whnfR (← instantiateMVars (← g.getType)) |
        throwError "the goal is not of the form `Irreducible f`"
      unless ← isDefEq M q(ℤ[X]) do
        throwError "the polynomial is not in `ℤ[X]`"
      have f : Q(ℤ[X]) := f
      let l ← intCoeffsOf f
      have lQ : Q(List ℤ) := toExpr l
      let h ← proveIrreducible l lQ cert
      let heq ← proveEqOfCoeffList f lQ
      g.assign q(Eq.mpr (congrArg Irreducible $heq) $h)

end Mathlib.Tactic.Irreducibility
