/-
Copyright (c) 2026 Paul Cadman. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Paul Cadman
-/
module

public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic  -- shake: keep (Matrix.det, Qq dependency)
public import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Correctness  -- shake: keep (BirdDet.det_eq_birdDet, Qq dependency)
public import Mathlib.Tactic.Determinant.Bird.Cert
public import Mathlib.Tactic.Determinant.Echelon.Cert
public import Mathlib.Tactic.Matrix.Parsing

/-!
# `norm_det` simproc and `eval_det` tactic

This module defines the `norm_det` simproc and the `eval_det` tactic for
normalizing determinants of matrix literals over a commutative ring.

The simproc tries an echelon decomposition of the literal before falling back to Bird's
division-free algorithm.
-/

public meta section

open Lean Meta Qq
open Mathlib.Tactic.Determinant

/-- reify a `BirdDet` call and normalize it using the certificate-chain evaluator -/
private def normalizeBirdDet (e : Expr) : MetaM Simp.Result := do
  let ⟨rα, ctx⟩ ← reifyBirdDet e
  let detNorm ← certBirdDet (rα := rα) |>.run' {} |>.run ctx |>.run .reducible
  Mathlib.Tactic.RingNF.cleanup {} {expr := detNorm.norm, proof? := some detNorm.proof}

/-- Normalize the determinant of `A` from its `entries` in row-major order -/
private def normalizeDetFromEntries {u : Level} {α : Q(Type u)} {n : Q(ℕ)} (rα : Q(CommRing $α))
  (A : Q(Matrix (Fin $n) (Fin $n) $α)) (entries : Array Q($α)) :
    MetaM Simp.Result := do
  let xs : Q(List $α) ← mkListLit α entries.toList
  let arrayExpr : Q(Array $α) := q(List.toArray $xs)
  -- `List.ofFn` is exposed (unlike `Array.ofFn`) and so this reduction can be
  -- checked by the kernel
  have : (List.ofFn fun k : Fin ($n * $n) ↦ $A k.divNat k.modNat) =Q $xs := ⟨⟩
  let hlist : Q(List.ofFn (fun k : Fin ($n * $n) ↦ $A k.divNat k.modNat) = $xs) := q(rfl)
  let hArray := q($hlist ▸ List.toArray_ofFn)
  let birdDet := q(BirdDet.birdDet $n $arrayExpr)
  let detEqBirdDet := q($hArray ▸ Matrix.ofArray_ofFn $A ▸ BirdDet.det_eq_birdDet
    (Array.ofFn fun k : Fin ($n * $n) ↦ $A k.divNat k.modNat) Array.size_ofFn)
  let birdDetNorm ← normalizeBirdDet birdDet
  let detEqBirdDetRes : Simp.Result := ⟨birdDet, some detEqBirdDet, true⟩
  detEqBirdDetRes.mkEqTrans birdDetNorm

/-- Extract the entries of a square `!![...]` matrix literal in row-major order.
Returns `none` if `A` is not an `n × n` matrix literal. -/
private def entriesOfMatrixLiteral? {u : Level} {α : Q(Type u)} {n : Q(ℕ)}
    (A : Q(Matrix (Fin $n) (Fin $n) $α)) :
    MetaM (Option (Array Q($α))) := do
  let some dim ← getNatValue? n | return none
  let ~q(Matrix.of $rows) := A | return none
  let (matrixRows, _, _) ← Matrix.matchVecConsPrefix n rows
  unless matrixRows.length == dim do return none
  let entriesByRow ← matrixRows.mapM fun row => do
    let (entries, _, _) ← Matrix.matchVecConsPrefix n row
    return entries
  unless entriesByRow.all (·.length == dim) do return none
  let entries ← entriesByRow.flatten.mapM fun entry => do
    let some entry ← checkTypeQ entry α | throwError "expected matrix entry to have type {α}"
    return entry
  return some entries.toArray

/-- A fast path of determinant evaluation when an echelon form is available. -/
private def normalizeDetByEchelon? {u : Level} {α : Q(Type u)} {n : Q(Nat)} (rα : Q(CommRing $α))
    (A : Q(Matrix (Fin $n) (Fin $n) $α)) (entries : Array Q($α)) :
    MetaM (Option Simp.Result) := do
  if A.hasFVar || A.hasMVar then return none
  let some m ← getNatValue? n | return none
  let some iα ← synthInstanceQ? q(IsDomain $α) | return none
  have A : Q(Matrix (Fin $m) (Fin $m) $α) := A
  -- The entries come flattened from the parser shared with Bird's path. Regrouping them here
  -- avoids parsing the literal twice.
  let rows := Array.ofFn (n := m) fun i ↦ entries.extract ((i : Nat) * m) ((i : Nat) * m + m)
  let some ⟨v, pf⟩ ← proveEchelonDet rα iα m A rows | return none
  return some { expr := v, proof? := some pf }

/-- The `norm_det` simproc normalizes determinants of matrices written using `!![...]`
notation over a commutative ring. -/
simproc_decl norm_det (Matrix.det _) := Mathlib.Tactic.Matrix.withVecConsLits fun e => do
  let e ← instantiateMVars e
  let ⟨_, _, e⟩ ← inferTypeQ' e
  let ~q(@Matrix.det (Fin $n) _ _ _ $rα $matrix) := e | return .continue
  let some entries ← entriesOfMatrixLiteral? matrix | return .continue
  -- Entry types without a registered model fall back to the rational model, which throws on an
  -- entry it cannot evaluate to a rational number (such as `Real.pi`). Bird then takes over.
  if let some r ← try normalizeDetByEchelon? rα matrix entries catch _ => pure none then
    return .done r
  return .done (← normalizeDetFromEntries rα matrix entries)

/--
`eval_det` normalizes determinants of matrices written using `!![...]` notation
over a commutative ring.

Examples:

```code lean
example : Matrix.det (R := ℤ) !![1, 2; 3, 4] = -2 := by
  eval_det

example {R : Type*} [CommRing R] (a b c d : R) :
    Matrix.det !![a, b; c, d] = a * d - b * c := by
  eval_det
  ring
```
-/
macro (name := evalDet) "eval_det" : tactic => `(tactic| simp only [norm_det])

end
