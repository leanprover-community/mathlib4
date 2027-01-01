/-
Copyright (c) 2026 Michail Karatarakis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michail Karatarakis
-/
module

public import Mathlib.Algebra.Polynomial.AlgebraMap
public import Mathlib.Tactic.NormNum
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.Ring.RingNF

/-!
# The `poly_dvd_cert` tactic

`poly_dvd_cert` proves goals `p ∣ q` where `p q : R[X]` and `R` is a commutative ring.

It reads `p` and `q` as lists of coefficients and computes a quotient `Q` by pseudo-division. This
is long division of polynomials, except that before each step the dividend is multiplied by the
leading coefficient `d` of `p`, so that no coefficient has to be divided. After
`k = deg q - deg p + 1` steps this gives `d ^ k * q = p * Q + r` with `deg r < deg p`.

If `r` is not zero, the tactic fails and reports `r`. Otherwise it proves `C (d ^ k) * q = p * Q`
with `polynomial` and concludes `p ∣ q`, using that `C (d ^ k)` is a unit when `d` is. When `d = 1`
the factor `C (d ^ k)` is left out.
-/

public meta section

open Lean Elab Tactic Meta Qq Mathlib.Tactic Mathlib.Meta

namespace Polynomial.DvdCert

variable {u : Level} {R : Q(Type u)}

/-! ## Arithmetic on coefficients

Coefficients are expressions of type `R`, simplified by `normalize`. So a coefficient is the literal
`0` exactly when `ring` can prove it is zero. -/

/-- Simplify a coefficient. If `norm_num` can evaluate it, the result is a number. Otherwise the
coefficient contains variables, and it is put in `ring_nf` normal form, so that for example
`a * b - b * a` becomes `0`. -/
private def normalize (e : Q($R)) : AtomM Q($R) := do
  try
    return (← (← NormNum.derive e).toSimpResult).expr
  catch _ =>
    match ← RingNF.evalExpr? e with
    | none => return e
    | some r => return (← RingNF.cleanup {} r).expr

private def isZero (e : Q($R)) : Bool := e.nat? == some 0

private def isOne (e : Q($R)) : Bool := e.nat? == some 1

private def coeffAdd (rR : Q(CommRing $R)) (a b : Q($R)) : AtomM Q($R) :=
  if isZero a then return b else if isZero b then return a else normalize q($a + $b)

private def coeffSub (rR : Q(CommRing $R)) (a b : Q($R)) : AtomM Q($R) :=
  if isZero b then return a else normalize q($a - $b)

private def coeffMul (rR : Q(CommRing $R)) (a b : Q($R)) : AtomM Q($R) :=
  if isZero a || isOne b then return a else if isZero b || isOne a then return b
  else normalize q($a * $b)

private def coeffNeg (rR : Q(CommRing $R)) (a : Q($R)) : AtomM Q($R) := normalize q(-$a)

/-! ## Arithmetic on polynomials

A polynomial is stored as the array `#[a₀, a₁, ..., aₙ]`, where `aᵢ` is the coefficient of `X ^ i`.
Zero coefficients are stored too. The array may end with zeros, which `trimZeros` removes. -/

/-- Combine two coefficient arrays entry by entry, treating missing entries as `0`. -/
private def zipWithZero (rR : Q(CommRing $R)) (op : Q($R) → Q($R) → AtomM Q($R))
    (a b : Array Q($R)) : AtomM (Array Q($R)) :=
  (Array.range (max a.size b.size)).mapM fun i => op (a.getD i q(0)) (b.getD i q(0))

private def polyAdd (rR : Q(CommRing $R)) (a b : Array Q($R)) : AtomM (Array Q($R)) :=
  zipWithZero rR (coeffAdd rR) a b

private def polySub (rR : Q(CommRing $R)) (a b : Array Q($R)) : AtomM (Array Q($R)) :=
  zipWithZero rR (coeffSub rR) a b

private def polyNeg (rR : Q(CommRing $R)) (a : Array Q($R)) : AtomM (Array Q($R)) :=
  a.mapM (coeffNeg rR)

/-- Multiply every coefficient by `c`. -/
private def polyScale (rR : Q(CommRing $R)) (c : Q($R)) (a : Array Q($R)) :
    AtomM (Array Q($R)) :=
  a.mapM (coeffMul rR c)

/-- Multiply by `X ^ n`, that is, put `n` zeros in front. -/
private def polyShift (rR : Q(CommRing $R)) (n : ℕ) (a : Array Q($R)) : Array Q($R) :=
  Array.replicate n (q(0) : Q($R)) ++ a

/-- The product of two polynomials: the coefficient of `X ^ k` is the sum of `a i * b j` over
`i + j = k`. -/
private def polyMul (rR : Q(CommRing $R)) (a b : Array Q($R)) : AtomM (Array Q($R)) := do
  if a.isEmpty || b.isEmpty then return #[]
  let mut r : Array Q($R) := Array.replicate (a.size + b.size - 1) q(0)
  for h : i in [0:a.size] do
    for h' : j in [0:b.size] do
      r := r.set! (i + j) (← coeffAdd rR r[i + j]! (← coeffMul rR a[i] b[j]))
  return r

private def polyPow (rR : Q(CommRing $R)) (a : Array Q($R)) : ℕ → AtomM (Array Q($R))
  | 0 => pure #[q(1)]
  | n + 1 => do polyMul rR a (← polyPow rR a n)

/-- Drop the zero coefficients at the end of the array. -/
private def trimZeros (a : Array Q($R)) : Array Q($R) :=
  a.popWhile isZero

/-- Read a polynomial `e : R[X]` as its array of coefficients. -/
private partial def toCoeffs (rR : Q(CommRing $R)) (e : Expr) : AtomM (Array Q($R)) := do
  match e.getAppFnArgs with
  | (``HAdd.hAdd, #[_, _, _, _, a, b]) => polyAdd rR (← toCoeffs rR a) (← toCoeffs rR b)
  | (``HSub.hSub, #[_, _, _, _, a, b]) => polySub rR (← toCoeffs rR a) (← toCoeffs rR b)
  | (``HMul.hMul, #[_, _, _, _, a, b]) => polyMul rR (← toCoeffs rR a) (← toCoeffs rR b)
  | (``HPow.hPow, #[_, _, _, _, a, n]) =>
    let some n := n.nat? | throwError "poly_dvd_cert: the exponent {n} is not a numeral"
    polyPow rR (← toCoeffs rR a) n
  | (``Neg.neg, #[_, _, a]) => polyNeg rR (← toCoeffs rR a)
  | (``Polynomial.X, _) => pure #[q(0), q(1)]
  | (``DFunLike.coe, #[_, _, _, _, f, c]) =>
    match f.getAppFnArgs with
    -- `C c` and `algebraMap R R[X] c` are the constant polynomial `c`
    | (``Polynomial.C, _) | (``algebraMap, _) => pure #[← normalize (R := R) c]
    -- `monomial n c` is `c * X ^ n`
    | (``Polynomial.monomial, #[_, _, n]) =>
      let some n := n.nat? | throwError "poly_dvd_cert: the degree {n} is not a numeral"
      pure (polyShift rR n #[← normalize (R := R) c])
    | _ => throwError "poly_dvd_cert: cannot read {e} as a polynomial"
  | (``OfNat.ofNat, #[_, n, _]) =>
    have n : Q(ℕ) := n
    pure #[← normalize q(($n : $R))]
  | (``Nat.cast, #[_, _, n]) =>
    have n : Q(ℕ) := n
    pure #[← normalize q(($n : $R))]
  | (``Int.cast, #[_, _, n]) =>
    have n : Q(ℤ) := n
    pure #[← normalize q(($n : $R))]
  | _ => throwError "poly_dvd_cert: cannot read {e} as a polynomial"

/-- Pseudo-division of `q` by `p`, where `p` has no zero coefficients at the end and is not empty.

Let `d` be the leading coefficient of `p` and `k = deg q - deg p + 1` (or `0` if `deg q < deg p`).
Returns `(Q, r)` with `d ^ k * q = p * Q + r` and `deg r < deg p`; the remainder `r` is trimmed. -/
private def pseudoDivide (rR : Q(CommRing $R)) (p q : Array Q($R)) :
    AtomM (Array Q($R) × Array Q($R)) := do
  let degP := p.size - 1
  let d := p[degP]!
  let k := q.size - degP
  let mut quot : Array Q($R) := #[]
  let mut rem := q
  -- Before step `i` we have `d ^ i * q = p * quot + rem`. Let `c` be the coefficient of
  -- `X ^ (deg q - i)` in `rem` and `s = deg q - i - deg p`. Replacing `quot` by
  -- `d * quot + c * X ^ s` and `rem` by `d * rem - c * X ^ s * p` makes that coefficient zero.
  for i in [0:k] do
    let s := q.size - 1 - i - degP
    let c := rem.getD (s + degP) q(0)
    quot ← polyAdd rR (← polyScale rR d quot) (polyShift rR s #[c])
    rem ← polySub rR (← polyScale rR d rem) (polyShift rR s (← polyScale rR c p))
  return (quot, trimZeros rem)

/-- The polynomial `C a₀ + C a₁ * X + ... + C aₙ * X ^ n`, leaving out the zero terms. -/
private def ofCoeffs (rR : Q(CommRing $R)) (a : Array Q($R)) : Q(Polynomial $R) := Id.run do
  let mut terms : Array Q(Polynomial $R) := #[]
  for h : i in [0:a.size] do
    let c := a[i]
    if isZero c then continue
    have n : Q(ℕ) := mkNatLit i
    terms := terms.push <|
      if i = 0 then q(Polynomial.C ($c))
      else if i = 1 then q(Polynomial.C ($c) * Polynomial.X)
      else q(Polynomial.C ($c) * Polynomial.X ^ $n)
  if h : 0 < terms.size then
    return terms[1:].foldl (fun s t => q($s + $t)) terms[0]
  return q(0)

/--
`poly_dvd_cert` proves a goal `p ∣ q`, where `p q : R[X]` and `R` is a commutative ring.

The polynomials `p` and `q` must be built from `X`, `C a`, `algebraMap R R[X] a`, `monomial n a`,
numerals, casts of natural numbers and integers, `+`, `-`, `*`, negation and powers with numeral
exponents. The coefficients `a` can be any terms of `R`.

The tactic divides `q` by `p` and checks the quotient with `polynomial`. It fails if the goal does
not have this form, if `p` is zero, or if there is a remainder, which the error then shows. A
remainder counts as zero only if `ring` can prove it, so `2` is a nonzero remainder over `ZMod 2`.

If the leading coefficient `d` of `p` is not `1`, it has to be a unit. The tactic tries to prove
this with `grind`, which can use hypotheses such as `IsUnit d` or `d ≠ 0`, and with `norm_num`. If
this fails, the goal `IsUnit d` is left to the user, or `d ≠ 0` if `R` is a field. For example,
`2 * X - 2 ∣ 2 * X ^ 2 - 2` over `ℤ` leaves the goal `IsUnit 2`, which is false.

Examples:

```
example : (X - 1 : ℤ[X]) ∣ X ^ 2 - 1 := by poly_dvd_cert
```

```
example (a : ℚ) (ha : a ≠ 0) : (C a * X - C a) ∣ X ^ 2 - 1 := by poly_dvd_cert
```
-/
elab (name := polyDvdCert) "poly_dvd_cert" : tactic => withMainContext do
  let tgt ← whnfR (← getMainTarget)
  let (``Dvd.dvd, #[ty, _, p, q]) := tgt.getAppFnArgs
    | throwError "poly_dvd_cert: the goal is not of the form `p ∣ q`"
  let (``Polynomial, #[R, _]) := ty.getAppFnArgs
    | throwError "poly_dvd_cert: the goal is not a divisibility of polynomials"
  let .sort (.succ u) ← whnf (← inferType R) | throwError "poly_dvd_cert: {R} is not a type"
  have R : Q(Type u) := R
  let some rR ← synthInstanceQ? q(CommRing $R)
    | throwError "poly_dvd_cert: {R} is not a commutative ring"
  let (pc, qc, quot, rem) ← AtomM.run .reducible do
    let pc := trimZeros (← toCoeffs rR p)
    let qc := trimZeros (← toCoeffs rR q)
    if pc.isEmpty then throwError "poly_dvd_cert: the divisor {p} is zero"
    let (quot, rem) ← pseudoDivide rR pc qc
    return (pc, qc, quot, rem)
  let d := pc[pc.size - 1]!
  let k := qc.size - (pc.size - 1)
  let scaled := k ≠ 0 && !isOne (R := R) d
  unless rem.isEmpty do
    if scaled then
      throwError "poly_dvd_cert failed: dividing {d} ^ {k} * ({q}) by {p} leaves the \
        remainder{indentExpr (ofCoeffs rR rem)}"
    else
      throwError "poly_dvd_cert failed: dividing {q} by {p} leaves the \
        remainder{indentExpr (ofCoeffs rR rem)}"
  let quotStx ← Term.exprToSyntax (ofCoeffs rR quot)
  let g :: rest ← getUnsolvedGoals | throwError "poly_dvd_cert: no goals"
  setGoals [g]
  if scaled then
    have d : Q($R) := d
    have k : Q(ℕ) := mkNatLit k
    let unitStx ← Term.exprToSyntax q(Polynomial.C ($d ^ $k))
    evalTactic (← `(tactic|
      refine (?_ : IsUnit $unitStx).dvd_mul_left.mp ⟨$quotStx, ?_⟩))
  else
    evalTactic (← `(tactic| refine ⟨$quotStx, ?_⟩))
  let newGoals ← getGoals
  -- The new goals are the identity `C (d ^ k) * q = p * Q` (or `q = p * Q`) and possibly
  -- `IsUnit (C (d ^ k))`.
  let isEq (g : MVarId) : MetaM Bool := return (← instantiateMVars (← g.getType)).isAppOf ``Eq
  let certGoals ← newGoals.filterM fun g => isEq g
  let unitGoals ← newGoals.filterM fun g => return !(← isEq g)
  setGoals certGoals
  try
    withoutRecover <| evalTactic (← `(tactic| polynomial))
  catch e =>
    throwError "poly_dvd_cert failed to check the quotient{indentExpr (ofCoeffs rR quot)}\n\
      with `polynomial`: {e.toMessageData}"
  -- Reduce `IsUnit (C (d ^ k))` to `IsUnit d` and try to prove it. If that fails, it is left
  -- to the user.
  setGoals unitGoals
  for _ in unitGoals do
    evalTactic (← `(tactic| (
      apply Polynomial.isUnit_C.mpr
      apply IsUnit.pow
      first
        | assumption
        | exact isUnit_one.neg
        | grind
        | (rw [isUnit_iff_ne_zero]
           first | grind | (norm_num; done) | skip)
        | skip)))
  setGoals ((← getGoals) ++ rest)

end Polynomial.DvdCert
