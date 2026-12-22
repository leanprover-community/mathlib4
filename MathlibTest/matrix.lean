module

/-
manually ported from
https://github.com/leanprover-community/mathlib/blob/4f4a1c875d0baa92ab5d92f3fb1bb258ad9f3e5b/test/matrix.lean
-/

public import Lean
import Mathlib.GroupTheory.Perm.Fin
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.Determinant.Bird.Defs
import Mathlib.LinearAlgebra.Matrix.Notation.Lemmas
import Mathlib.NumberTheory.Zsqrtd.GaussianInt
import Mathlib.RingTheory.Polynomial.Basic
import Mathlib.Tactic.Echelon.Zsqrtd
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormDet
meta import Mathlib.Data.Fin.VecNotation
meta import Mathlib.Data.Matrix.Basic
meta import Qq

set_option doc.verso true
set_option doc.verso.suggestions false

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

-- Literals with more than 32 entries are elaborated with `let`s, which the delaborator unfolds.
/--
info: !![1, 2, 3, 4, 5, 6;
  7, 8, 9, 10, 11, 12;
  13, 14, 15, 16, 17, 18;
  19, 20, 21, 22, 23, 24;
  25, 26, 27, 28, 29, 30;
  31, 32, 33, 34, 35, 36] : Matrix (Fin 6) (Fin 6) ℕ
-/
#guard_msgs in
#check (!![ 1,  2,  3,  4,  5,  6;
            7,  8,  9, 10, 11, 12;
           13, 14, 15, 16, 17, 18;
           19, 20, 21, 22, 23, 24;
           25, 26, 27, 28, 29, 30;
           31, 32, 33, 34, 35, 36] : Matrix (Fin 6) (Fin 6) ℕ)

end delaborators

section large_literals

-- Proving by `rfl` that the array of entries of a `!![...]` literal has the right size exceeds the
-- default maximum recursion depth once the literal has more than 250 entries.
example : Matrix (Fin 20) (Fin 20) ℕ := !![
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9;
    1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0;
    2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1;
    3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2;
    4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3;
    5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4;
    6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5;
    7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6;
    8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7;
    9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8;
    0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9;
    1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0;
    2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1;
    3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2;
    4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3;
    5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4;
    6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5;
    7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6;
    8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7;
    9, 0, 1, 2, 3, 4, 5, 6, 7, 8, 9, 0, 1, 2, 3, 4, 5, 6, 7, 8]

example : #[1, 2, 3].size = 1 * 3 := array_lit_size_eq%

-- For goals of any other form, `array_lit_size_eq%` falls back to `rfl`.
example : (#[1, 2] ++ #[3]).size = 3 := array_lit_size_eq%

/-- error: array literal has 3 entries, but should have 4 -/
#guard_msgs in
example : #[1, 2, 3].size = 4 := array_lit_size_eq%

end large_literals

/-! Test that `simp` rewrites `of ![![…], …]` to `!![…]`. -/
section ofVecConsToOfArray

variable (a b c d e f g h i : ℤ)

-- the simproc alone produces exactly the term that `!![…]` elaborates to
example : of ![![a, b], ![c, d]] = !![a, b; c, d] := by simp only [ofVecConsToOfArray]

example : of ![![a, b], ![c, d]] = !![a, b; c, d] := by simp
example : of ![![a, b, c], ![d, e, f], ![g, h, i]] = !![a, b, c; d, e, f; g, h, i] := by simp
example : of ![![a, b, c]] = !![a, b, c] := by simp
example : of ![![a], ![b], ![c]] = !![a; b; c] := by simp
example : (of ![![], ![]] : Matrix (Fin 2) (Fin 0) ℤ) = !![;;] := by simp

-- lemmas about `!![…]` apply after `simp`, or after `simp only` with the simproc and then `rw`
example : det (of ![![a, b], ![c, d]]) = a * d - b * c := by simp [det_fin_two_of]
example : det (of ![![a, b], ![c, d]]) = a * d - b * c := by
  simp only [ofVecConsToOfArray]
  rw [det_fin_two_of]

example : of ![![a, b], ![c, d]] * of ![![a, b], ![c, d]] = !![a, b; c, d] * !![a, b; c, d] := by
  simp

-- `of` applied to anything other than a literal of literal rows is left alone
example (A : Fin 2 → Fin 2 → ℤ) (P : Matrix (Fin 2) (Fin 2) ℤ → Prop) (hP : P (of A)) :
    P (of A) := by
  fail_if_success simp only [ofVecConsToOfArray]
  exact hP
example (r : Fin 2 → ℤ) (rs : Fin 1 → Fin 2 → ℤ) (P : Matrix (Fin 2) (Fin 2) ℤ → Prop)
    (hP : P (of (vecCons r rs))) : P (of (vecCons r rs)) := by
  fail_if_success simp only [ofVecConsToOfArray]
  exact hP
example (cd : Fin 2 → ℤ) (P : Matrix (Fin 2) (Fin 2) ℤ → Prop) (hP : P (of ![![a, b], cd])) :
    P (of ![![a, b], cd]) := by
  fail_if_success simp only [ofVecConsToOfArray]
  exact hP

-- entries are still computed, including those of a row which is not a literal
example : of ![![a, b], ![c, d]] 1 0 = c := by simp
example (cd : Fin 2 → ℤ) (j : Fin 2) : let A := of ![![a, b], cd]; A 1 j = cd j := by
  intro A
  simp [A]

end ofVecConsToOfArray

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

example {a b c d x y : α} :
  ![x, y] ᵥ* !![a, b; c, d] = ![x * a + y * c, x * b + y * d] := by
  simp

example {a b c d : α} : submatrix !![a, b; c, d] ![1, 0] ![0] = !![c; a] := by
  simp

example {a b c d e f : α} : !![a, b, c; d, e, f]ᵀ = !![a, d; b, e; c, f] := by
  simp

example {α : Type _} [CommRing α] {a b c d : α} :
    Matrix.det !![a, b; c, d] = a * d - b * c := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
  ring

example {α : Type _} [CommRing α] {a b c d e f g h i : α} :
    Matrix.det !![a, b, c; d, e, f; g, h, i] =
      a * e * i - a * f * h - b * d * i + b * f * g + c * d * h - c * e * g := by
  simp [Matrix.det_succ_row_zero, Fin.sum_univ_succ]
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
