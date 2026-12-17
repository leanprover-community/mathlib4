/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public meta import Mathlib.Tactic.PolynomialIrred.Rabin
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.Polynomial.Parser
public import Mathlib.Tactic.PolynomialIrred.Rabin

import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.Int.Basic
import Mathlib.RingTheory.Polynomial.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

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

theorem irreducible_of_length_le_one {f : List ℤ} (hp : (f.getD 0 0).natAbs.Prime)
    (hlen : f.length ≤ 1) : Irreducible (ofCoeffList f) := by
  match f with
  | [] => simp [Nat.not_prime_zero] at hp
  | [a] =>
    simpa [ofCoeffList_cons] using (prime_C_iff.mpr (Int.prime_iff_natAbs_prime.mpr hp)).irreducible

theorem irreducible_of_length_eq_two {f : List ℤ} (hprim : coeffGcd f = 1)
    (hlc : f.getD 1 0 ≠ 0) (hlen : f.length = 2) : Irreducible (ofCoeffList f) := by
  obtain ⟨b, a, rfl⟩ := List.length_eq_two.mp hlen
  have hab : IsCoprime a b := by
    simpa [Int.isCoprime_iff_gcd_eq_one, coeffGcd, Int.gcd_eq_natAbs, Nat.gcd_comm] using hprim
  simpa [ofCoeffList_cons, mul_comm, add_comm] using
    irreducible_C_mul_X_add_C (by simpa using hlc) hab.isRelPrime

/-- Proves `Irreducible (ofCoeffList l)` from the certificate `cert` (or from the first Rabin
cert found when `cert` is `none`, up to `rabinSearchBound`). Degree 0 and 1 polynomials are
handled separately, without using `cert`. -/
def proveIrreducible (l : List ℤ) (cert : Option Cert) :
    MetaM Q(Irreducible (ofCoeffList $l)) := do
  if l.length ≤ 1 then
    let hp ←
      try (Primality.provePrime (l.getD 0 0).natAbs).run' {}
      catch e => throwError "{e.toMessageData} (a constant is irreducible exactly when its \
        absolute value is prime)"
    let hlen ← mkDecideProofQ q(List.length $l ≤ 1)
    return q(irreducible_of_length_le_one $hp $hlen)
  let hprim : Q(coeffGcd $l = 1) ←
    if coeffGcd l == 1 then pure (q(Eq.refl 1) : Expr)
    else throwError "the polynomial is not primitive, so it is reducible in `ℤ[X]`"
  if l.length == 2 then
    -- A primitive polynomial of degree `1` is irreducible, so it needs no certificate.
    have hlen : Q(List.length $l = 2) := (q(Eq.refl 2) : Expr)
    let hlc ← mkDecideProofQ q(List.getD $l 1 0 ≠ 0)
    return q(irreducible_of_length_eq_two $hprim $hlc $hlen)
  match cert with
  | some (.rabin p) => ofExcept (← proveRabin p l hprim)
  | none =>
    -- TODO: a prime that does not work can take all `n` rounds of Rabin's test to be rejected,
    -- where `n` is the degree. Testing coprimality in every round up to `n / 2` would reject it
    -- sooner, but would add unneeded tests for a prime that works.
    for p in Primality.smallPrimes rabinSearchBound do
      if let .ok pf ← proveRabin p l hprim then return pf
    throwError "the polynomial is not irreducible modulo any prime below {rabinSearchBound} \
      that does not divide its leading coefficient. If you know a large prime `p` which works you \
      can supply it manually using `(cert := .rabin p)`."

/-- Configuration for `polynomial_irred`. -/
structure Config where
  /-- The certificate (searched for by default). -/
  cert : Option Cert := none

/-- Function elaborating `Config`. -/
declare_config_elab elabPolynomialIrredConfig Config

/--
`polynomial_irred` proves a goal `Irreducible f` for an explicit polynomial `f : ℤ[X]`.

```
example : Irreducible (X ^ 4 + X + 1 : ℤ[X]) := by polynomial_irred
example : Irreducible (X ^ 20 - X - 1 : ℤ[X]) := by polynomial_irred (cert := .rabin 229)
```

The polynomial must be built from `X`, `C`, numerals, `+`, `-`, `*` and `^`, where `norm_num` can
evaluate each exponent and each argument of `C` to a number.
-/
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
      let coeffs ←
        try coeffsOf f
        catch e => throwError "{e.toMessageData} (the polynomial must carry explicit integer \
          coefficients)"
      -- `norm_num` evaluates the coefficients of a polynomial in `ℤ[X]` to integers.
      have l : List ℤ := coeffs.map (·.num)
      let h ← proveIrreducible l cert
      if cert.isSome && l.length ≤ 2 then
        logWarning "the certificate is unused, since polynomials of degree at most 1 need none"
      let heq ← mkFreshExprMVarQ q($f = ofCoeffList $l)
      AtomM.run .reducible (Polynomial.proveEq heq.mvarId!)
      g.assign q(Eq.mpr (congrArg Irreducible $heq) $h)

end Mathlib.Tactic.PolynomialIrred
