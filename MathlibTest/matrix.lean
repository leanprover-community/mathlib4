module

/-
manually ported from
https://github.com/leanprover-community/mathlib/blob/4f4a1c875d0baa92ab5d92f3fb1bb258ad9f3e5b/test/matrix.lean
-/

public import Lean
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormDet
meta import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Matrix.Basic
meta import Qq

open Qq

namespace Matrix

/-! Test that the dimensions are inferred correctly, even for empty matrices -/
section dimensions

-- set_option pp.universes true
-- set_option pp.all true

section elaborators
open Lean Meta Elab Command

/-- `dims% e` elaborates `e` as a Matrix and returns its dimensions as a `Nat × Nat`. -/
elab "dims% " e:term : term => do
  let elem_t ← mkFreshTypeMVar
  let m ← mkFreshExprMVar (mkConst ``Nat)
  let n ← mkFreshExprMVar (mkConst ``Nat)
  let matrix_t := mkAppN (← mkConstWithFreshMVarLevels ``Matrix)
                    #[mkApp (mkConst ``Fin) m, mkApp (mkConst ``Fin) n, elem_t]
  let _ ← Term.elabTermEnsuringType e (some matrix_t)
  let m ← instantiateMVars m
  let n ← instantiateMVars n
  mkAppM ``Prod.mk #[m, n]

end elaborators

-- we test equality of expressions here to ensure that we have `2` and not `1.succ` in the type
#guard_expr dims% !![]        =ₛ (0, 0)
#guard_expr dims% !![;]       =ₛ (1, 0)
#guard_expr dims% !![;;]      =ₛ (2, 0)
#guard_expr dims% !![,]       =ₛ (0, 1)
#guard_expr dims% !![,,]      =ₛ (0, 2)
#guard_expr dims% !![1]       =ₛ (1, 1)
#guard_expr dims% !![1,]      =ₛ (1, 1)
#guard_expr dims% !![1;]      =ₛ (1, 1)
#guard_expr dims% !![1,2;3,4] =ₛ (2, 2)

end dimensions

section safety
open Lean Meta Elab Command

def mkMatrix (rows : Array (Array Term)) : Term := Unhygienic.run `(!![$[$[$rows],*];*])

def mkColumnVector (elems : Array Term) : Term := Unhygienic.run `(!![$[$elems];*])

-- Check that the `!![$[$[$rows],*];*]` case can deal with empty arrays even though it uses sepBy1
run_elab do
  let e ← Term.elabTerm (mkMatrix #[]) q(Matrix (Fin 0) (Fin 0) Nat)
  Term.synthesizeSyntheticMVarsUsingDefault
  let e ← instantiateMVars e
  guard <| e == q(!![] : Matrix (Fin 0) (Fin 0) Nat)

run_elab do
  let e ← Term.elabTerm (mkColumnVector #[]) q(Matrix (Fin 0) (Fin 0) Nat)
  Term.synthesizeSyntheticMVarsUsingDefault
  let e ← instantiateMVars e
  guard <| e == q(!![] : Matrix (Fin 0) (Fin 0) Nat)

end safety

#guard !![1;2]       = of ![![1], ![2]]
#guard !![1,3]       = of ![![1,3]]
#guard !![1,2;3,4]   = of ![![1,2], ![3,4]]
#guard !![1,2;3,4;]  = of ![![1,2], ![3,4]]
#guard !![1,2,;3,4,] = of ![![1,2], ![3,4]]

section to_expr

open Lean Meta

/-- info: !![1 + 1, 1 + 2; 2 + 1, 2 + 2] : Matrix (Fin 2) (Fin 2) ℕ -/
#guard_msgs in
#check by_elab return Matrix.mkLiteralQ !![q(1 + 1), q(1 + 2); q(2 + 1), q(2 + 2)]

run_elab do
  let x := !![1, 2; 3, 4]
  guard (← withReducible <| isDefEq (toExpr x) q(!![1, 2; 3, 4]))

end to_expr

section delaborators

/-- info: !![0, 1, 2; 3, 4, 5] : Matrix (Fin 2) (Fin 3) ℕ -/
#guard_msgs in #check (!![0, 1, 2; 3, 4, 5] : Matrix (Fin 2) (Fin 3) ℕ)

/-- info: !![0, 1, 2; 3, 4, 5] 1 1 : ℕ -/
#guard_msgs in #check (!![0, 1, 2; 3, 4, 5] : Matrix (Fin 2) (Fin 3) ℕ) 1 1

/-- info: !![,,,] : Matrix (Fin 0) (Fin 3) ℕ -/
#guard_msgs in #check (!![,,,] : Matrix (Fin 0) (Fin 3) ℕ)

/-- info: !![;;;] : Matrix (Fin 3) (Fin 0) ℕ -/
#guard_msgs in #check (!![;;;] : Matrix (Fin 3) (Fin 0) ℕ)

/-- info: !![] : Matrix (Fin 0) (Fin 0) ℕ -/
#guard_msgs in #check (!![] : Matrix (Fin 0) (Fin 0) ℕ)

end delaborators

variable {α β : Type} [Semiring α] [Ring β]

example {a a' b b' c c' d d' : α} :
  !![a, b; c, d] + !![a', b'; c', d'] = !![a + a', b + b'; c + c', d + d'] := by
  simp

example {a a' b b' c c' d d' : β} :
  !![a, b; c, d] - !![a', b'; c', d'] = !![a - a', b - b'; c - c', d - d'] := by
  simp

example {a a' b b' c c' d d' : α} :
  !![a, b; c, d] * !![a', b'; c', d'] =
    !![a * a' + b * c', a * b' + b * d'; c * a' + d * c', c * b' + d * d'] := by
  simp [mul_fin_two]

example {a b c d x y : α} :
  !![a, b; c, d] *ᵥ ![x, y] = ![a * x + b * y, c * x + d * y] := by
  simp

/-!
TODO: the below lemmas rely on simp lemmas assuming the indexing numerals are assembled from
`bit0` and `bit1`, so no longer work in Lean 4
-/
/-
example {a b c d : α} : submatrix !![a, b; c, d] ![1, 0] ![0] = !![c; a] := by
  ext; simp
-/
example {α : Type _} [CommRing α] {a b c d : α} :
    Matrix.det !![a, b; c, d] = a * d - b * c := by
  simp? [Matrix.det_succ_row_zero, Fin.sum_univ_succ] says
    simp only [det_succ_row_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ofArray_apply,
      Nat.reduceMul, Fin.getElem_fin, Fin.coe_mkDivMod, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.zero_mkDivMod, List.getElem_toArray, submatrix_ofArray, submatrixArray_def,
      literalDivNat_def, Fin.val_eq_zero, Nat.div_one, Fin.zero_eta, Fin.succ_zero_eq_one,
      literalModNat_def, Nat.mod_succ, literalArrayOfFn_succ, literalArrayOfFn_zero,
      List.push_toArray, List.nil_append, det_unique, Fin.default_eq_zero, Fin.mkDivMod_ofNat,
      mul_zero, add_zero, List.getElem_cons_zero, Fin.sum_univ_succ, pow_zero, one_mul,
      Fin.zero_succAbove, Nat.mkDivMod_ofNat, mul_one, List.getElem_cons_succ, Finset.univ_unique,
      Fin.val_succ, zero_add, pow_one, neg_mul, ne_eq, Fin.succ_ne_zero, not_false_eq_true,
      Fin.succAbove_ne_zero_zero, Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton,
      one_smul]
  ring

example {α : Type _} [CommRing α] {a b c d e f g h i : α} :
    Matrix.det !![a, b, c; d, e, f; g, h, i] =
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g := by
  simp? [Matrix.det_succ_row_zero, Fin.sum_univ_succ] says
    simp only [det_succ_row_zero, Nat.succ_eq_add_one, Nat.reduceAdd, Fin.isValue, ofArray_apply,
      Nat.reduceMul, Fin.getElem_fin, Fin.coe_mkDivMod, Fin.coe_ofNat_eq_mod, Nat.zero_mod,
      Nat.zero_mkDivMod, List.getElem_toArray, submatrix_ofArray, submatrixArray_def,
      literalDivNat_def, literalModNat_def, Fin.val_succ, literalArrayOfFn_succ, Fin.val_castSucc,
      Fin.val_eq_zero, Nat.zero_div, zero_add, Fin.zero_eta, literalArrayOfFn_zero,
      List.push_toArray, List.nil_append, Fin.reduceLast, Nat.mod_succ, Nat.reduceDiv, Fin.mk_one,
      List.cons_append, Order.lt_two_iff, zero_le, Nat.div_self, Nat.mod_self, Nat.reduceMod,
      Nat.div_one, Fin.succ_zero_eq_one, det_unique, Fin.default_eq_zero, Fin.mkDivMod_ofNat,
      mul_zero, add_zero, List.getElem_cons_zero, Fin.sum_univ_succ, pow_zero, one_mul,
      Fin.zero_succAbove, Nat.mkDivMod_ofNat, mul_one, List.getElem_cons_succ, Finset.univ_unique,
      pow_one, neg_mul, ne_eq, Fin.succ_ne_zero, not_false_eq_true, Fin.succAbove_ne_zero_zero,
      Finset.sum_neg_distrib, Finset.sum_const, Finset.card_singleton, one_smul, Nat.one_mod,
      Fin.succ_one_eq_two, Fin.succ_succAbove_one, even_two, Even.neg_pow, one_pow]
  ring

example {R : Type*} [Semiring R] {a b c d : R} :
    !![a, b] * (transpose !![c, d]) = !![a * c + b * d] := by
  ext i j
  fin_cases i
  fin_cases j
  simp

/- Check that matrix notation works with `row` and `col` -/
example : Matrix.replicateRow _ ![1, 1] = !![1, 1] := by
  ext i j
  fin_cases j <;> simp

example : Matrix.replicateCol _ ![1, 1] = !![1; 1] := by
  ext i j
  fin_cases i <;> simp

example (ι : Type*) [Inhabited ι] : Matrix.replicateRow ι (fun (_ : Fin 3) => 0) = 0 := by
  simp_all
  rfl

example (ι : Type*) [Inhabited ι] : Matrix.replicateCol ι (fun (_ : Fin 3) => 0) = 0 := by
  simp_all
  rfl

section NormDet

variable
  {R : Type*}
  [CommRing R]

example : Matrix.det !![] = (1 : ℤ) := by
  eval_det

example : Matrix.det !![-1] = -1 := by
  eval_det

example : Matrix.det !![1, 2; 3, 4] = -2 := by
  eval_det

example : Matrix.det (let A := !![1, 2; 3, 4]; A) = -2 := by
  eval_det

example (a b c d : R) : Matrix.det !![a, b; c, d] = a * d - b * c := by
  eval_det
  ring

example (a b c d : R) : Matrix.det !![a, b; c, d] = a * d - b * c := by
  simp only [norm_det]
  ring

example : Matrix.det !![1, 2; 2, 4] + Matrix.det !![2, 3; 4, 5] = -2 := by
  eval_det
  norm_num

example : Matrix.det !![Matrix.det !![2, 3; 4, 5], 2; 2, 4] = -12 := by
  eval_det

example : Matrix.det
    !![ 2,  0, -1,  0,  0,  0,  0,  0;
        0,  2,  0, -1,  0,  0,  0,  0;
       -1,  0,  2, -1,  0,  0,  0,  0;
        0, -1, -1,  2, -1,  0,  0,  0;
        0,  0,  0, -1,  2, -1,  0,  0;
        0,  0,  0,  0, -1,  2, -1,  0;
        0,  0,  0,  0,  0, -1,  2, -1;
        0,  0,  0,  0,  0,  0, -1,  2] = 1 := by
  eval_det

open MvPolynomial in
example : Matrix.det (R := MvPolynomial (Fin 3) R)
    !![1 , X 0, (X 0) ^ 2;
       1 , X 1, (X 1) ^ 2;
       1 , X 2, (X 2) ^ 2] = (X 0 - X 1) * (X 1 - X 2) * (X 2 - X 0) := by
  eval_det
  ring

example {K : Type*} [Field K] (x i j k : K) (hx : x ≠ 0) : Matrix.det
    !![x ^ 3, 0, 0; i, 1 / x, 0; j, k, 1 / x ^ 2] = 1 := by
  eval_det
  field_simp [hx]

example : Matrix.det !![0, 1; 1, 0] = (-1 : Polynomial ℚ) := by
  eval_det

example : Matrix.det
    !![1 / 2, 3 / 4,  5 / 6;
       2 / 3, 1 / 6,  4 / 9;
       3 / 4, 7 / 10, 1 / 6] = (223 / 720 : ℚ) := by
  eval_det

example : Matrix.det !![1, 2; 3, 4] = (-2 : ℤ × ℤ) := by
  eval_det

-- Through the registered `ℤ√d` model, an integer value comes back as a numeral.
example : Matrix.det (!![1, 2; 3, 4] : Matrix (Fin 2) (Fin 2) GaussianInt) = -2 := by
  eval_det

end NormDet

end Matrix
