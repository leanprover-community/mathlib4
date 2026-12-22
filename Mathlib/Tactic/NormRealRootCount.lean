/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman
-/
module

public meta import Mathlib.Tactic.NormNum.Core
public meta import Mathlib.Tactic.Polynomial.Parser
public meta import Mathlib.Tactic.RealRootCount.SturmCertificate
public import Mathlib.Algebra.Algebra.Rat
public import Mathlib.Tactic.Polynomial.Basic
public import Mathlib.Tactic.RealRootCount.Reflection

/-!
# `eval_real_root_count`: real roots of polynomials by Sturm sequences

This module defines the `norm_real_root_count` and `norm_real_root_count_Ioo` simprocs and the
`eval_real_root_count` tactic. They compute the number of distinct real roots of an explicit
polynomial with rational coefficients on the whole real line or in an open interval with rational
endpoints through a `SturmCertificate` checked by the kernel.

## Implementation notes

To count the roots of a polynomial `f`, the tactic:

1. reads the coefficients of `f` (`coeffsOf`)
2. computes the Sturm sequence of `f` and produces a `SturmCertificate` for it, in untrusted code
   (`SturmCertificate.fromCoeffList`)
3. proves that the certificate is for `f` using the `polynomial` tactic (`proveEq`)
4. uses the kernel to check the certificate and count the roots, by evaluating `realRootCount?` or
   `realRootCountIoo?`
-/

meta section

namespace Mathlib.Tactic.RealRootCount

open Lean Meta Qq Mathlib.Tactic.Polynomial

-- `toExpr` is used to translate the computed certificate into the term that the kernel evaluates
deriving instance ToExpr for SturmStep
deriving instance ToExpr for SturmCertificate

/-- Prove the goal `k * f = (ofCoeffList s).map (Int.castRingHom R)` for an explicit polynomial `f`
over `R` and the coefficient list `s` of `k * f`. -/
def proveEq (goal : Q(Prop)) : MetaM Expr := do
  let g ← mkFreshExprMVar goal
  try
    let thms ← [``Polynomial.ofCoeffList_cons, ``Polynomial.ofCoeffList_nil, ``Polynomial.map_add,
        ``Polynomial.map_mul, ``Polynomial.map_X, ``Polynomial.map_C, ``Polynomial.map_zero,
        ``Int.coe_castRingHom].foldlM (·.addConst ·) (← NormCast.pushCastExt.getTheorems)
    let ctx ← Simp.mkContext (simpTheorems := #[thms]) (congrTheorems := ← getSimpCongrTheorems)
    if let (some g', _) ← simpTarget g.mvarId! ctx then AtomM.run .reducible (Polynomial.proveEq g')
  catch _ => throwError "could not match the polynomial with its coefficients"
  instantiateMVars g

/-- Compute `k > 0` and the Sturm certificate `d` of `k * f`, for an explicit nonzero polynomial `f`
over `R`, and construct a proof that `d.p` is the coefficient list of `k * f`. -/
def certificateOf {u : Level} {R : Q(Type u)} (_ : Q(CommRing $R)) (f : Q(Polynomial $R)) :
    MetaM (SturmCertificate ℤ × ((kE : Q(ℕ)) × (dE : Q(SturmCertificate ℤ)) ×
      Q(($kE : Polynomial $R) * $f =
        (Polynomial.ofCoeffList ($dE).p).map (Int.castRingHom $R)))) := do
  let p ← try coeffsOf f catch _ => throwError
    "could not parse{indentExpr f}\nas an explicit polynomial with rational coefficients"
  let (k, d) := SturmCertificate.fromCoeffList p
  if d.p.isEmpty then throwError "expected a nonzero polynomial"
  have p : List ℤ := d.p
  return ⟨d, q($k), toExpr d, ← proveEq
    q(($k : Polynomial $R) * $f = (Polynomial.ofCoeffList $p).map (Int.castRingHom $R))⟩

/-- Core of the `norm_real_root_count` simproc. -/
def proveCardRootSet (e : Q(ℕ)) : MetaM (Q(ℕ) × Expr) := do
  let ~q(@Fintype.card (@Polynomial.rootSet $R $iR $f ℝ _ _ $iA) $inst) := e
    | throwError "expected `Fintype.card (f.rootSet ℝ)`"
  let ⟨d, _, dE, hf⟩ ← certificateOf iR f
  let some n := realRootCount? d
    | throwError "the computed Sturm sequence is invalid"
  -- the kernel checks `h` by evaluating `realRootCount?`
  have h : Q(realRootCount? $dE = some $n) := (q(Eq.refl (some $n)) : Expr)
  return (q($n), q(card_rootSet_of_realRootCount? $hf $h))

/-- Prove `p`, an equation between literal numerical expressions using `norm_num`.

It is used in the tactic to prove that an interval endpoint is equal to the fraction that's passed
to the kernel.
For example `(-1.6 : ℝ) = ((-8 : ℤ) : ℝ) / ((5 : ℤ) : ℝ)`.
-/
def proveNum (p : Q(Prop)) : MetaM Q($p) := do
  let r ← Mathlib.Meta.NormNum.deriveSimp (← Simp.mkContext) (useSimp := false) (e := p)
  unless r.expr.isConstOf ``True do throwError "could not prove{indentExpr p}"
  mkOfEqTrue (← r.getProof)

/-- Extract the polynomial `f` and a proof of `s = f.aroots ℝ`, when the input expression `s`
matches `f.aroots ℝ` or `p.roots` for a polynomial `p` over `ℝ`. -/
def arootsOf (s : Q(Multiset ℝ)) :
    MetaM ((u : Level) × (R : Q(Type u)) × (_ : Q(CommRing $R)) × (_ : Q(Algebra $R ℝ)) ×
      (f : Q(Polynomial $R)) × Q($s = Polynomial.aroots $f ℝ)) := do
  match s with
  | ~q(@Polynomial.aroots $R $iR $f ℝ _ _ $iA) => return ⟨_, R, iR, iA, f, q(rfl)⟩
  | ~q(Polynomial.roots $p) =>
    return ⟨0, q(ℝ), q(Real.commRing), q(Algebra.id ℝ), p, q((Polynomial.aroots_self $p).symm)⟩
  | _ => throwError "expected `p.roots` for a polynomial `p` over `ℝ`, or `f.aroots ℝ`, \
      not{indentExpr s}"

/-- Core of the `norm_real_root_count_Ioo` simproc. -/
def proveCardRootsIoo (e : Q(ℕ)) : MetaM (Q(ℕ) × Expr) := do
  let ~q(Finset.card (Finset.filter (fun x : ℝ => $a < x ∧ x < $b) (Multiset.toFinset $s))) := e
    | throwError "expected `#\{x ∈ p.roots.toFinset | a < x ∧ x < b}`"
  let ⟨_, _, iR, _, f, hs⟩ ← arootsOf s
  let endpoint (x : Expr) : MetaM ℚ := do
    try ratOf x
    catch _ => throwError "expected a rational endpoint, not{indentExpr x}"
  let qa ← endpoint a
  let qb ← endpoint b
  let ⟨d, _, dE, hf⟩ ← certificateOf iR f
  let (an, ad, bn, bd) : ℤ × ℤ × ℤ × ℤ := (qa.num, qa.den, qb.num, qb.den)
  let some n := realRootCountIoo? d an ad bn bd
    | do
      unless qa < qb do
        throwError "expected an interval from `a` to `b` with `a < b`"
      for (x, q) in [(a, qa), (b, qb)] do
        if evalScaled q.num q.den d.p == 0 then
          throwError "the endpoint {x} is a root of the polynomial"
      throwError "the computed Sturm sequence is invalid"
  -- the kernel checks `h` by evaluating `realRootCountIoo?`
  have h : Q(realRootCountIoo? $dE $an $ad $bn $bd = some $n) := (q(Eq.refl (some $n)) : Expr)
  have ha : Q($a = ($an : ℝ) / ($ad : ℝ)) := ← proveNum q($a = ($an : ℝ) / ($ad : ℝ))
  have hb : Q($b = ($bn : ℝ) / ($bd : ℝ)) := ← proveNum q($b = ($bn : ℝ) / ($bd : ℝ))
  return (q($n), q((congrArg (fun t : Multiset ℝ =>
      Finset.card (Finset.filter (fun x : ℝ => $a < x ∧ x < $b) (Multiset.toFinset t))) $hs).trans
    (card_aroots_Ioo_of_realRootCountIoo? $ha $hb $hf $h)))

end Mathlib.Tactic.RealRootCount

end

public meta section

open Lean Meta Mathlib.Tactic.RealRootCount

initialize registerTraceClass `Tactic.evalRealRootCount

/-- The `norm_real_root_count` simproc rewrites `Fintype.card (f.rootSet ℝ)` to the number of
distinct real roots of `f`, for an explicit polynomial `f` with rational coefficients over `ℤ`,
`ℚ`, `ℝ` or any commutative ring `R` with an `Algebra R ℝ` instance. Terms that it cannot rewrite
are skipped. -/
simproc_decl norm_real_root_count (Fintype.card (Polynomial.rootSet _ ℝ)) := fun e => do
  try
    let (n, pf) ← proveCardRootSet e
    return .done { expr := n, proof? := some pf }
  catch ex =>
    trace[Tactic.evalRealRootCount] "{ex.toMessageData}"
    return .continue

/-- The `norm_real_root_count_Ioo` simproc rewrites `#{x ∈ p.roots.toFinset | a < x ∧ x < b}` to the
number of distinct real roots of `p` in the open interval from `a` to `b`, for an explicit
polynomial `p` over `ℝ` with rational coefficients, when `a < b` are rational numerals that are not
roots of `p`.

The simproc also matches `#{x ∈ (f.aroots ℝ).toFinset | a < x ∧ x < b}`, for an explicit polynomial
`f` with rational coefficients over `ℤ`, `ℚ` or any commutative ring `R` with an `Algebra R ℝ`
instance. Terms that it cannot rewrite are skipped. -/
simproc_decl norm_real_root_count_Ioo
    (Finset.card (@Finset.filter ℝ _ _ (Multiset.toFinset _))) := fun e => do
  try
    let (n, pf) ← proveCardRootsIoo e
    return .done { expr := n, proof? := some pf }
  catch ex =>
    trace[Tactic.evalRealRootCount] "{ex.toMessageData}"
    return .continue

/--
`eval_real_root_count` rewrites `Fintype.card (f.rootSet ℝ)` to the number of distinct real roots
of `f`, for an explicit polynomial `f` with rational coefficients over `ℤ`, `ℚ`, `ℝ` or any
commutative ring `R` with an `Algebra R ℝ` instance.

It also rewrites `#{x ∈ p.roots.toFinset | a < x ∧ x < b}` to the number of distinct real roots of
`p` in the open interval from `a` to `b`, for an explicit polynomial `p` over `ℝ` with rational
coefficients, when `a < b` are rational numerals that are not roots of `p`. The tactic also matches
`#{x ∈ (f.aroots ℝ).toFinset | a < x ∧ x < b}`, for an explicit polynomial `f` with rational
coefficients over `ℤ`, `ℚ` or any commutative ring `R` with an `Algebra R ℝ` instance.

Examples:

```code lean
example : Fintype.card ((X ^ 5 - 4 * X + 2 : ℚ[X]).rootSet ℝ) = 3 := by
  eval_real_root_count

-- the roots between `0` and `3 / 2`
example : #{x ∈ (X ^ 5 - 4 * X + 2 : ℝ[X]).roots.toFinset | 0 < x ∧ x < 3 / 2} = 2 := by
  eval_real_root_count

-- the real roots between `0` and `3 / 2` of a polynomial over `ℚ`
example : #{x ∈ ((X ^ 5 - 4 * X + 2 : ℚ[X]).aroots ℝ).toFinset | 0 < x ∧ x < 3 / 2} = 2 := by
  eval_real_root_count
```

Terms skipped can be viewed by using `set_option trace.Tactic.evalRealRootCount true`.
-/
elab (name := evalRealRootCount) "eval_real_root_count" : tactic => do
  try
    Elab.Tactic.evalTactic (← `(tactic| simp only [norm_real_root_count, norm_real_root_count_Ioo]))
  catch _ =>
    throwError "`eval_real_root_count` made no progress.\n\
      Additional information may be available using \
      `set_option trace.Tactic.evalRealRootCount true`."
  Elab.Tactic.evalTactic (← `(tactic| try lia))
