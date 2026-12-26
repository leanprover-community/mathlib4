/-
Copyright (c) 2025 Arend Mellendijk. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Arend Mellendijk
-/
module

public meta import Mathlib.Tactic.Algebra.Basic
public import Mathlib.Tactic.Algebra.Basic

/-! # The `algebra_nf` tactic

This file contains helper functions for the (currently unimplemented) `algebra_nf` tactic.

The definitions in this file are currently only used by `polynomial_nf`.
-/

public meta section

open Lean Meta Qq Mathlib.Tactic.Ring

namespace Mathlib.Tactic.Algebra

/-- Clean up the normal form into a more human-friendly format. This does everything
  `RingNF.cleanup` does and also pulls the scalar multiplication from the end of each term to
  the start, i.e. `x * y * (r • 1) → r • (x * y)`.
  Used by `cleanup`. -/
def cleanupSMul (cfg : RingNF.Config) (r : Simp.Result) : MetaM Simp.Result := do
  let thms : SimpTheorems := {}
  let thms ← [``add_zero, ``RingNF.add_assoc_rev, ``_root_.mul_one, ``RingNF.mul_assoc_rev,
    ``_root_.pow_one, ``RingNF.mul_neg, ``RingNF.add_neg, ``one_smul, ``mul_smul_comm,
    ``Algebra.algebraMap_eq_smul_one].foldlM (·.addConst ·) thms
  let thms ← [``RingNF.add_zero_cs, ``RingNF.mul_one_cs, ``RingNF.pow_one_cs
    ].foldlM (·.addConst · (prio := 2000)) thms
  let thms ← [``RingNF.pow_rawCast_1, ``RingNF.nat_rawCast_0, ``RingNF.nat_rawCast_1,
    ``RingNF.nat_rawCast_2, ``RingNF.int_rawCast_neg, ``RingNF.nnrat_rawCast,
    ``RingNF.rat_rawCast_neg].foldlM (·.addConst · (post := false)) thms
  let ctx ← Simp.mkContext { zetaDelta := cfg.zetaDelta }
    (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  let methods := { Lean.Meta.Simp.mkDefaultMethodsCore {} with
    pre := Simp.andThen RingNF.rawCastNat2Simproc (Simp.preDefault #[]) }
  pure <| ←
    r.mkEqTrans (← Simp.main r.expr ctx (methods := methods)).1

/--
Turn scalar multiplication by an explicit constant in `R` into multiplication in `A`.

e.g. `(4 : ℚ) • x` becomes `4 * x` but `↑n • x` stays `↑n • x`.
-/
def cleanupConsts (cfg : RingNF.Config) (r : Simp.Result) : MetaM Simp.Result := do
  let thms : SimpTheorems := {}
  let thms ← [``add_zero, ``_root_.one_mul, ``_root_.mul_one,
    ``neg_mul, ``add_neg].foldlM (·.addConst ·) thms
  let thms ← [``ofNat_smul, ``neg_ofNat_smul, ``neg_1_smul, ``nnRat_ofNat_smul_1,
    ``nnRat_ofNat_smul_2, ``rat_ofNat_smul_1, ``rat_ofNat_smul_2
    ].foldlM (·.addConst · (post := false)) thms
  let ctx ← Simp.mkContext { zetaDelta := cfg.zetaDelta }
    (simpTheorems := #[thms])
    (congrTheorems := ← getSimpCongrTheorems)
  pure <| ←
    r.mkEqTrans (← Simp.main r.expr ctx (methods := Lean.Meta.Simp.mkDefaultMethodsCore {})).1

/-- The core of `algebra_nf with R` - normalize the expression `e` over the base ring `R`
Also used internally in `polynomial_nf`. -/
meta def evalExpr {u : Lean.Level} (R : Q(Type u)) (e : Expr) : AtomM Simp.Result := do
  let e ← withReducible <| whnf e
  guard e.isApp -- all interesting ring expressions are applications
  let ⟨v, A, e⟩ ← inferTypeQ' e
  let sA ← synthInstanceQ q(CommSemiring $A)
  let sR ← synthInstanceQ q(CommSemiring $R)
  let sAlg ← synthInstanceQ q(Algebra $R $A)
  let cr ← Algebra.mkCache sR
  let ca ← Algebra.mkCache sA
  assumeInstancesCommute
  let ⟨a, _, pa⟩ ← match
    ← Common.isAtomOrDerivable (Algebra.ringCompute q($sAlg) cr ca) ca.toCache q($e) with
    -- `none` indicates that `eval` will find something algebraic.
  | none => Common.eval rcℕ (Algebra.ringCompute sAlg cr ca) ca.toCache e
  | some none => failure -- No point rewriting atoms
  | some (some r) => pure r -- Nothing algebraic for `eval` to use, but `norm_num` simplifies.
  pure { expr := a, proof? := pa }

end Mathlib.Tactic.Algebra
