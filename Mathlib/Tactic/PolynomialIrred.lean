/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.PolynomialIrred.Rabin
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.PolynomialIrred.Rabin

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic

/-!
# `polynomial_irred`

The `polynomial_irred` tactic proves `Irreducible f` for an explicit `f : ℤ[X]` from a certificate,
which it searches for or takes from the user. The kinds of certificates are the constructors of
`Cert`.
-/

public meta section

open Lean Meta Elab Tactic Qq Polynomial Mathlib.Tactic.Polynomial

namespace Mathlib.Tactic.PolynomialIrred

/-- A certificate for the irreducibility of a polynomial. -/
inductive Cert where
  /-- The polynomial is irreducible modulo the prime `p` by Rabin's test, and `p` does not divide
  its leading coefficient. -/
  | rabin (p : ℕ)

/-- The search tries the primes below this bound. -/
def rabinSearchBound : ℕ := 200

theorem irreducible_ofCoeffList_of_length_le_one {f : List ℤ} (hp : (f.getD 0 0).natAbs.Prime)
    (hn : f.length ≤ 1) : Irreducible (ofCoeffList f) := by
  match f with
  | [] => simp [Nat.not_prime_zero] at hp
  | [a] =>
    simpa [ofCoeffList_cons] using (prime_C_iff.mpr (Int.prime_iff_natAbs_prime.mpr hp)).irreducible

theorem irreducible_ofCoeffList_of_length_eq_two {f : List ℤ} (hprim : coeffGcd f = 1)
    (hlc : f.getD 1 0 ≠ 0) (hn : f.length = 2) : Irreducible (ofCoeffList f) := by
  obtain ⟨b, a, rfl⟩ := List.length_eq_two.mp hn
  have hab : IsCoprime a b := by
    simpa [Int.isCoprime_iff_gcd_eq_one, coeffGcd, Int.gcd_eq_natAbs, Nat.gcd_comm] using hprim
  simpa [ofCoeffList_cons, mul_comm, add_comm] using
    irreducible_C_mul_X_add_C (by simpa using hlc) hab.isRelPrime

/-- Proves `Irreducible (ofCoeffList l)` from the certificate `cert` (or from the first Rabin
cert found when `cert` is `none`, up to `rabinSearchBound`). -/
def proveIrreducible (l : List ℤ) (cert : Option Cert) :
    MetaM Q(Irreducible (ofCoeffList $l)) := do
  if l.length ≤ 1 then
    -- A constant is irreducible when its absolute value is prime.
    let hp ←
      try (Primality.provePrime (l.getD 0 0).natAbs).run' {}
      catch e => throwError "{e.toMessageData} (a constant is irreducible exactly when its \
        absolute value is prime)"
    let hn ← mkDecideProofQ q(List.length $l ≤ 1)
    return q(irreducible_ofCoeffList_of_length_le_one $hp $hn)
  let hprim : Q(coeffGcd $l = 1) ←
    if coeffGcd l == 1 then pure (q(Eq.refl 1) : Expr)
    else throwError "the polynomial is not primitive"
  if l.length == 2 then
    -- A primitive polynomial of degree `1` is irreducible, so it needs no certificate.
    have hn : Q(List.length $l = 2) := (q(Eq.refl 2) : Expr)
    let hlc ← mkDecideProofQ q(List.getD $l 1 0 ≠ 0)
    return q(irreducible_ofCoeffList_of_length_eq_two $hprim $hlc $hn)
  match cert with
  | some (.rabin p) => ofExcept (← proveRabin p l hprim)
  | none =>
    -- TODO: a prime that does not work can take all `n` rounds of Rabin's test to be rejected,
    -- where `n` is the degree. Testing coprimality in every round up to `n / 2` would reject it
    -- sooner, but would add unneeded tests for a prime that works.
    for p in Primality.smallPrimes rabinSearchBound do
      if let .ok pf ← proveRabin p l hprim then return pf
    throwError "the polynomial is not irreducible modulo any prime below {rabinSearchBound} \
      that does not divide its leading coefficient"

section CoeffList

-- TODO: share this section with `Mathlib.Tactic.RealRootCount` once #46276 lands.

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
  return ((← coeffsOf f).rdropWhile (· == 0)).map (·.num)

theorem eq_ofCoeffList_cons {p : ℤ[X]} {l : List ℤ} (a : ℤ) (h : p = ofCoeffList l) :
    C a + X * p = ofCoeffList (a :: l) := by
  rw [ofCoeffList_cons, h]

/-- The Horner form `p` of `ofCoeffList l`, with a proof of `p = ofCoeffList l`. -/
def certifyHorner (l : List ℤ) : (p : Q(ℤ[X])) × Q($p = ofCoeffList $l) :=
  match l with
  | [] => ⟨q(0), q(ofCoeffList_nil.symm)⟩
  | a :: t =>
    let ⟨p, h⟩ := certifyHorner t
    ⟨q(C $a + X * $p), q(eq_ofCoeffList_cons $a $h)⟩

/-- Proves `f = ofCoeffList l` with the `polynomial` tactic, for the coefficients `l` of `f`. -/
def proveEqOfCoeffList (f : Q(ℤ[X])) (l : List ℤ) : MetaM Q($f = ofCoeffList $l) := do
  let ⟨p, h⟩ := certifyHorner l
  let g ← mkFreshExprMVarQ q($f = $p)
  AtomM.run .reducible (Polynomial.proveEq g.mvarId!)
  let hf : Q($f = $p) ← instantiateMVars g
  return q(($hf).trans $h)

end CoeffList

/-- Configuration for `polynomial_irred`. -/
structure Config where
  /-- The certificate (searched for by default). -/
  cert : Option Cert := none

/-- Function elaborating `Config`. -/
declare_config_elab elabPolynomialIrredConfig Config

/-- `polynomial_irred` proves a goal `Irreducible f` for polynomials `f : ℤ[X]`. -/
syntax (name := polynomialIrred) "polynomial_irred" optConfig : tactic

elab_rules : tactic
  | `(tactic| polynomial_irred $cfg:optConfig) => do
    let cert := (← elabPolynomialIrredConfig cfg).cert
    liftMetaFinishingTactic fun g ↦ do
      let_expr Irreducible M _ f := ← whnfR (← instantiateMVars (← g.getType)) |
        throwError "the goal is not of the form `Irreducible f`"
      unless ← isDefEq M q(ℤ[X]) do
        throwError "`polynomial_irred` does not currently support polynomials outside `ℤ[X]`"
      have f : Q(ℤ[X]) := f
      let l : List ℤ ← intCoeffsOf f
      let h ← proveIrreducible l cert
      let heq ← proveEqOfCoeffList f l
      g.assign q(Eq.mpr (congrArg Irreducible $heq) $h)

end Mathlib.Tactic.PolynomialIrred
