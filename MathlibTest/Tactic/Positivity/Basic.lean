module

public import Mathlib.Analysis.Complex.Order
public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Analysis.Complex.UpperHalfPlane.Basic
public import Mathlib.Analysis.Normed.Group.Basic
public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Arctan
public import Mathlib.Basic.ENNReal.Basic
public import Mathlib.Combinatorics.Enumerative.DyckWord
public import Mathlib.Combinatorics.SimpleGraph.Regularity.Bound
public import Mathlib.Data.Nat.Choose.Multinomial
public import Mathlib.Data.Nat.Factorial.DoubleFactorial
public import Mathlib.Data.Nat.Totient
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Geometry.Euclidean.Volume.Basic
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.NumberTheory.ArithmeticFunction.Misc
public import Mathlib.NumberTheory.Chebyshev
public import Mathlib.NumberTheory.Height.NumberField
public import Mathlib.NumberTheory.LucasLehmer
public import Mathlib.NumberTheory.NumberField.Basic
public import Mathlib.Tactic.Positivity
public import Mathlib.Tactic.Positivity.Finset
public import Mathlib.Topology.Algebra.InfiniteSum.Order

/-! # Tests for the `positivity` tactic

This tactic proves goals of the form `0 ≤ a` and `0 < a`.
-/

set_option autoImplicit true

open Finset Function Nat NNReal ENNReal

variable {ι α β E : Type*}

/- ## Numeric goals -/

example : 0 ≤ 0 := by positivity

example : 0 ≤ 3 := by positivity

example : 0 < 3 := by positivity
example : (0 : EReal) < 2 := by positivity
example : 0 < (2 : EReal) := by positivity
example : (0 : EReal) < 2 := by positivity

example : (0 : ℝ≥0∞) ≤ 1 := by positivity
example : (0 : ℝ≥0∞) ≤ 0 := by positivity
example : (0 : EReal) ≤ 0 := by positivity
example : 0 ≤ (2 : EReal) := by positivity

example : (2 : ℂ) ≠ 0 := by positivity
example : (-3 : ℂ) ≠ 0 := by positivity
example : (0.5 : ℂ) ≠ 0 := by positivity
example : (-0.5 : ℂ) ≠ 0 := by positivity

/- ## Goals working directly from a hypothesis -/

section FromHypothesis

-- set_option trace.Meta.debug true
-- sudo set_option trace.Tactic.positivity true
example {a : ℤ} (ha : 0 < a) : 0 < a := by positivity
example {a : ℤ} (ha : 0 < a) : 0 ≤ a := by positivity
example {a : ℤ} (ha : 0 < a) : a ≠ 0 := by positivity
example {a : ℤ} (ha : 0 ≤ a) : 0 ≤ a := by positivity
example {a : ℤ} (ha : a ≠ 0) : a ≠ 0 := by positivity
example {a : ℤ} (ha : a = 0) : 0 ≤ a := by positivity

section

variable [Zero α] [PartialOrder α] {a : α}

example (ha : 0 < a) : 0 < a := by positivity
example (ha : 0 < a) : 0 ≤ a := by positivity
example (ha : 0 < a) : a ≠ 0 := by positivity
example (ha : 0 ≤ a) : 0 ≤ a := by positivity
example (ha : a ≠ 0) : a ≠ 0 := by positivity
example (ha : a = 0) : 0 ≤ a := by positivity

end

/- ### Reversing hypotheses -/

example {a : ℤ} (ha : a > 0) : 0 < a := by positivity
example {a : ℤ} (ha : a > 0) : 0 ≤ a := by positivity
example {a : ℤ} (ha : a > 0) : a ≥ 0 := by positivity
example {a : ℤ} (ha : a > 0) : a ≠ 0 := by positivity
example {a : ℤ} (ha : a ≥ 0) : 0 ≤ a := by positivity
example {a : ℤ} (ha : 0 ≠ a) : a ≠ 0 := by positivity
example {a : ℤ} (ha : 0 < a) : a > 0 := by positivity
example {a : ℤ} (ha : 0 < a) : a ≥ 0 := by positivity
example {a : ℤ} (ha : 0 < a) : 0 ≠ a := by positivity
example {a : ℤ} (ha : 0 ≤ a) : a ≥ 0 := by positivity
example {a : ℤ} (ha : a ≠ 0) : 0 ≠ a := by positivity
example {a : ℤ} (ha : a = 0) : a ≥ 0 := by positivity
example {a : ℤ} (ha : 0 = a) : 0 ≤ a := by positivity
example {a : ℤ} (ha : 0 = a) : a ≥ 0 := by positivity

end FromHypothesis

/- ### Calling `norm_num` -/

example {a : ℤ} (ha : 3 = a) : 0 ≤ a := by positivity
example {a : ℤ} (ha : 3 = a) : a ≠ 0 := by positivity
example {a : ℤ} (ha : 3 = a) : 0 < a := by positivity
example {a : ℤ} (ha : a = -1) : a ≠ 0 := by positivity

example {a : ℤ} (ha : 3 ≤ a) : 0 ≤ a := by positivity
example {a : ℤ} (ha : 3 ≤ a) : a ≠ 0 := by positivity
example {a : ℤ} (ha : 3 ≤ a) : 0 < a := by positivity

example {a : ℤ} (ha : 3 < a) : 0 ≤ a := by positivity
example {a : ℤ} (ha : 3 < a) : a ≠ 0 := by positivity
example {a : ℤ} (ha : 3 < a) : 0 < a := by positivity

example {a b : ℤ} (h : 0 ≤ a + b) : 0 ≤ a + b := by positivity

example {a : ℤ} (hlt : 0 ≤ a) (hne : a ≠ 0) : 0 < a := by positivity

example {a b c d : ℤ} (ha : c < a) (hb : d < b) : 0 < (a - c) * (b - d) := by
  positivity

section

variable [Field α] [LinearOrder α] [IsStrictOrderedRing α]

example : (1/4 - 2/3 : ℚ) ≠ 0 := by positivity
example : (1/4 - 2/3 : α) ≠ 0 := by positivity

end

/- ### `ArithmeticFunction.sigma` and `ArithmeticFunction.zeta` -/

example (a b : ℕ) (hb : 0 < b) : 0 < ArithmeticFunction.sigma a b := by positivity
example (a : ℕ) (ha : 0 < a) : 0 < ArithmeticFunction.zeta a := by positivity

/-
## Test for meta-variable instantiation

Reported on
https://leanprover.zulipchat.com/#narrow/stream/239415-metaprogramming-.2F-tactics/topic/New.20tactic.3A.20.60positivity.60/near/300639970
-/

example : 0 ≤ 0 := by apply le_trans _ (le_refl _); positivity

-- Test for a bug in the Nat.cast extension: if a natural number is positive
-- and applying `cast_pos'` fails (e.g., because our ring could be trivial),
-- we still prove non-negativity.
example [Ring α] [PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α] (b : ℕ) (_hb : 0 < b) :
    (0 : α) ≤ ↑b := by
  positivity

/- ## Tests of the @[positivity] plugin tactics (addition, multiplication, division) -/

-- example [Nonempty ι] [Zero α] {a : α} (ha : a ≠ 0) : const ι a ≠ 0 := by positivity
-- example [Zero α] [PartialOrder α] {a : α} (ha : 0 < a) : 0 ≤ const ι a := by positivity
-- example [Zero α] [PartialOrder α] {a : α} (ha : 0 ≤ a) : 0 ≤ const ι a := by positivity
-- example [Nonempty ι] [Zero α] [PartialOrder α] {a : α} (ha : 0 < a) : 0 < const ι a := by
--  positivity

section ite
variable {p : Prop} [Decidable p] {a b : ℤ}

example (ha : 0 < a) (hb : 0 < b) : 0 < ite p a b := by positivity
example (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ ite p a b := by positivity
example (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ ite p a b := by positivity
example (ha : 0 < a) (hb : b ≠ 0) : ite p a b ≠ 0 := by positivity
example (ha : a ≠ 0) (hb : 0 < b) : ite p a b ≠ 0 := by positivity
example (ha : a ≠ 0) (hb : b ≠ 0) : ite p a b ≠ 0 := by positivity

end ite

section MinMax

example {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : 0 < min a b := by positivity
example {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ min a b := by positivity
example {a b : ℚ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ min a b := by positivity
example {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ min a b := by positivity
example {a b : ℚ} (ha : 0 < a) (hb : b ≠ 0) : min a b ≠ 0 := by positivity
example {a b : ℚ} (ha : a ≠ 0) (hb : 0 < b) : min a b ≠ 0 := by positivity
example {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : min a b ≠ 0 := by positivity

example {a b : ℚ} (ha : 0 < a) : 0 < max a b := by positivity
example {a b : ℚ} (hb : 0 < b) : 0 < max a b := by positivity
example {a b : ℚ} (ha : 0 ≤ a) : 0 ≤ max a b := by positivity
example {a b : ℚ} (hb : 0 ≤ b) : 0 ≤ max a b := by positivity
example {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : max a b ≠ 0 := by positivity

example : 0 ≤ max 3 4 := by positivity
example : 0 ≤ max (0 : ℤ) (-3) := by positivity
example : 0 ≤ max (-3 : ℤ) 5 := by positivity

end MinMax

/- ## Negativity and nonpositivity -/

section Negative

example : (-3 : ℤ) < 0 := by positivity
example : (-3 : ℤ) ≤ 0 := by positivity
example : (-1/2 : ℚ) < 0 := by positivity
example : (-3 : ℝ) ≠ 0 := by positivity
example : 0 < (-3 : ℤ) ^ 2 := by positivity
example : (-3 : ℤ) ^ 3 < 0 := by positivity

/- ### From hypotheses -/

example {a : ℤ} (ha : a < 0) : a < 0 := by positivity
example {a : ℤ} (ha : a < 0) : a ≤ 0 := by positivity
example {a : ℤ} (ha : a < 0) : a ≠ 0 := by positivity
example {a : ℤ} (ha : a ≤ 0) : a ≤ 0 := by positivity
example {a : ℤ} (ha : 0 > a) : a < 0 := by positivity
example {a : ℤ} (ha : a < -2) : a < 0 := by positivity
example {a : ℤ} (ha : a ≤ -2) : a < 0 := by positivity
example {a : ℤ} (ha : a = -2) : a < 0 := by positivity
example {a : ℤ} (ha : a ≤ 0) (ha' : a ≠ 0) : a < 0 := by positivity

/- ### Negation -/

example {a : ℤ} (ha : 0 < a) : -a < 0 := by positivity
example {a : ℤ} (ha : 0 ≤ a) : -a ≤ 0 := by positivity
example {a : ℤ} (ha : a < 0) : 0 < -a := by positivity
example {a : ℤ} (ha : a ≤ 0) : 0 ≤ -a := by positivity
example {a : ℤ} (ha : a ≠ 0) : -a ≠ 0 := by positivity
example {a : ℤ} (ha : 0 < a) : 0 < -(-a) := by positivity
example {a : ℤ} : -(a ^ 2) ≤ 0 := by positivity
example {a : ℝ} (ha : a ≠ 0) : -(a ^ 2) < 0 := by positivity
example {a : ℂ} (ha : a ≠ 0) : -a ≠ 0 := by positivity

/- ### Addition and subtraction -/

example {a b : ℤ} (ha : a < 0) (hb : b < 0) : a + b < 0 := by positivity
example {a b : ℤ} (ha : a < 0) (hb : b ≤ 0) : a + b < 0 := by positivity
example {a b : ℤ} (ha : a ≤ 0) (hb : b < 0) : a + b < 0 := by positivity
example {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) : a + b ≤ 0 := by positivity
example {a b : ℤ} (ha : a < 0) (hb : b < 0) : a + b ≠ 0 := by positivity
example {a b : ℤ} (ha : 0 < a) : -a - b ^ 2 < 0 := by positivity
example {a b : ℤ} (ha : 0 < a) (hb : b ≤ 0) : 0 < a - b := by positivity
example {a b : ℤ} (ha : 0 ≤ a) (hb : b < 0) : 0 < a - b := by positivity
example {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) : a - b ≤ 0 := by positivity
example {a b : ℤ} (hab : a < b) : a - b < 0 := by positivity
example {a b : ℤ} (hab : a ≤ b) : a - b ≤ 0 := by positivity

/- ### Multiplication and division -/

example {a b : ℤ} (ha : a < 0) (hb : b < 0) : 0 < a * b := by positivity
example {a b : ℤ} (ha : 0 < a) (hb : b < 0) : a * b < 0 := by positivity
example {a b : ℤ} (ha : a < 0) (hb : 0 < b) : a * b < 0 := by positivity
example {a b : ℤ} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a * b := by positivity
example {a b : ℤ} (ha : 0 ≤ a) (hb : b ≤ 0) : a * b ≤ 0 := by positivity
example {a b : ℤ} (ha : a ≤ 0) (hb : 0 ≤ b) : a * b ≤ 0 := by positivity
example {a b : ℤ} (ha : a < 0) (hb : b ≠ 0) : a * b ≠ 0 := by positivity
example {a b : ℝ} (ha : a < 0) (hb : b < 0) : 0 < a / b := by positivity
example {a b : ℝ} (ha : 0 < a) (hb : b < 0) : a / b < 0 := by positivity
example {a b : ℝ} (ha : a < 0) (hb : 0 < b) : a / b < 0 := by positivity
example {a b : ℝ} (ha : a ≤ 0) (hb : b ≤ 0) : 0 ≤ a / b := by positivity
example {a b : ℝ} (ha : 0 ≤ a) (hb : b ≤ 0) : a / b ≤ 0 := by positivity
example {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b) : a / b ≤ 0 := by positivity
example {a : ℝ} (ha : a < 0) : a⁻¹ < 0 := by positivity
example {a : ℝ} (ha : a ≤ 0) : a⁻¹ ≤ 0 := by positivity
example {a : ℝ} (ha : 0 < a) : -a / (2 * Real.pi) < 0 := by positivity
example {a : ℝ} (ha : 0 < a) : -Real.pi * a < 0 := by positivity

/- ### Powers -/

example {a : ℤ} (ha : a < 0) : a ^ 3 < 0 := by positivity
example {a : ℤ} (ha : a ≤ 0) : a ^ 3 ≤ 0 := by positivity
example {a : ℤ} (ha : a < 0) : 0 < a ^ 2 := by positivity
example {a : ℤ} (ha : a < 0) (n : ℕ) : a ^ n ≠ 0 := by positivity
example {a : ℝ} (ha : a < 0) (n : ℤ) : a ^ n ≠ 0 := by positivity

/- ### Other operations -/

example {a b : ℤ} (ha : a < 0) : min a b < 0 := by positivity
example {a b : ℤ} (hb : b ≤ 0) : min a b ≤ 0 := by positivity
example {a b : ℤ} (ha : a < 0) (hb : b < 0) : max a b < 0 := by positivity
example {a b : ℤ} (ha : a ≤ 0) (hb : b < 0) : max a b ≤ 0 := by positivity
example {p : Prop} [Decidable p] {a b : ℤ} (ha : a < 0) (hb : b < 0) : ite p a b < 0 := by
  positivity
example {a : ℤ} (ha : a < 0) : 0 < |a| := by positivity
example {a : ℤ} (ha : a < 0) : 0 < a.natAbs := by positivity
example {a : ℤ} (ha : a < 0) : (a : ℝ) < 0 := by positivity
example {a : ℤ} (ha : a ≤ 0) : (a : ℝ) ≤ 0 := by positivity
example {a : ℚ} (ha : a < 0) : (a : ℝ) < 0 := by positivity
example {a : ℚ} (ha : a < 0) : a.num < 0 := by positivity
example {a : ℝ} (ha : a < 0) : Real.arctan a < 0 := by positivity

/- ### Error messages -/

/-- error: failed to prove strict negativity, but it would be possible to prove nonpositivity if
desired -/
#guard_msgs in
example {a : ℤ} (ha : a ≤ 0) : a < 0 := by positivity

/-- error: failed to prove strict negativity, but it would be possible to prove strict positivity
if desired -/
#guard_msgs in
example {a : ℤ} (ha : 0 < a) : a < 0 := by positivity

/-- error: failed to prove negativity/nonpositivity/nonzeroness -/
#guard_msgs in
example {a : ℤ} : a < 0 := by positivity

end Negative


/- ## `1 ≤ x` in types where it is equivalent to `0 < x` -/

example {n : ℕ} (hn : n ≠ 0) : 1 ≤ n := by positivity
example {n m : ℕ} (hn : n ≠ 0) : 1 ≤ n * (m + 1) := by positivity
example {n m : ℕ} : 1 ≤ n ! * 2 ^ m := by positivity
example {n m : ℤ} (hn : n ≠ 0) : 1 ≤ n ^ 2 + m ^ 2 := by positivity
example {n : ℤ} (hn : n < 0) : 1 ≤ -n := by positivity
example {n : ℕ∞} (hn : n ≠ 0) : 1 ≤ n := by positivity

/-- error: failed to prove strict positivity, but it would be possible to prove nonnegativity if
desired -/
#guard_msgs in
example {n : ℕ} : 1 ≤ n := by positivity

/-- error: not a positivity goal: `1 ≤ x` is not known to be equivalent to `0 < x` -/
#guard_msgs in
example {x : ℚ} (hx : 1 ≤ x) : 1 ≤ x := by positivity

/- ## Nonnegativity from `IsBotZeroClass` -/

example (c : Cardinal) : 0 ≤ c := by positivity
example (o : Ordinal) : 0 ≤ o := by positivity
example (x : WithZero (Multiplicative ℤ)) : 0 ≤ x := by positivity

/- ## Truncated subtraction -/

example {a b : ℕ} (h : a < b) : 0 < b - a := by positivity
example {a b : ℕ} (h : a < b) : b - a ≠ 0 := by positivity
example {a b : ℕ} (h : b > a) : 1 ≤ b - a := by positivity
example {a b : ℝ≥0} (h : a < b) : 0 < b - a := by positivity
example {a b c : ℕ} (h : a < b) (hc : 0 < c) : 0 < (b - a) * c := by positivity

example {a b : ℚ} (ha : a ≤ b) : 0 ≤ b - a := by positivity
example {a b : ℚ} (ha : a ≠ b) : 0 ≠ b - a := by positivity
example {a b : ℚ} (ha : a ≠ b) : 0 ≠ a - b := by positivity
example {a b : ℚ} (ha : a < b) : 0 < b - a := by positivity
example {a b : ℚ} (ha : a < b) : 0 ≤ b - a := by positivity
example {a b : ℚ} (ha : a < b) : 0 ≠ b - a := by positivity

example {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by positivity
example {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a * b := by positivity
example {a b : ℚ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a * b := by positivity
example {a b : ℚ} (ha : 0 < a) (hb : b ≠ 0) : a * b ≠ 0 := by positivity
example {a b : ℚ} (ha : a ≠ 0) (hb : 0 < b) : a * b ≠ 0 := by positivity
example {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : a * b ≠ 0 := by positivity

example {a b : ℚ} (ha : 0 < a) (hb : 0 < b) : 0 < a / b := by positivity
example {a b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a / b := by positivity
example {a b : ℚ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by positivity
example {a b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by positivity
example {a b : ℚ} (ha : 0 < a) (hb : b ≠ 0) : a / b ≠ 0 := by positivity
example {a b : ℚ} (ha : a ≠ 0) (hb : 0 < b) : a / b ≠ 0 := by positivity
example {a b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : a / b ≠ 0 := by positivity

example {a b : ℤ} (ha : 0 < a) (hb : 0 < b) : 0 ≤ a / b := by positivity
example {a : ℤ} (ha : 0 < a) : 0 < a / a := by positivity
example {a b : ℤ} (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a / b := by positivity
example {a b : ℤ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a / b := by positivity
example {a b : ℤ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a / b := by positivity

example {a : ℚ} (ha : 0 < a) : 0 < a⁻¹ := by positivity
example {a : ℚ} (ha : 0 ≤ a) : 0 ≤ a⁻¹ := by positivity
example {a : ℚ} (ha : a ≠ 0) : a⁻¹ ≠ 0 := by positivity

example {a : ℚ} (n : ℕ) (ha : 0 < a) : 0 < a ^ n := by positivity
example {a : ℚ} (n : ℕ) (ha : 0 ≤ a) : 0 ≤ a ^ n := by positivity
example {a : ℚ} (n : ℕ) (ha : a ≠ 0) : a ^ n ≠ 0 := by positivity
example {a : ℚ} : 0 ≤ a ^ 18 := by positivity
example {a : ℚ} (ha : a ≠ 0) : 0 < a ^ 18 := by positivity

example {a : ℚ} (ha : 0 < a) : 0 < |a| := by positivity
example {a : ℚ} (ha : a ≠ 0) : 0 < |a| := by positivity
example (a : ℚ) : 0 ≤ |a| := by positivity

example {a : ℤ} {b : ℚ} (ha : 0 < a) (hb : 0 < b) : 0 < a • b := by positivity
example {a : ℤ} {b : ℚ} (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a • b := by positivity
example {a : ℤ} {b : ℚ} (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a • b := by positivity
example {a : ℤ} {b : ℚ} (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a • b := by positivity
example {a : ℤ} {b : ℚ} (ha : 0 < a) (hb : b ≠ 0) : a • b ≠ 0 := by positivity
example {a : ℤ} {b : ℚ} (ha : a ≠ 0) (hb : 0 < b) : a • b ≠ 0 := by positivity
example {a : ℤ} {b : ℚ} (ha : a ≠ 0) (hb : b ≠ 0) : a • b ≠ 0 := by positivity

-- Test that the positivity extension for `a • b` can handle universe polymorphism.
example {R M : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
    [Semiring M] [PartialOrder M] [IsStrictOrderedRing M]
    [SMulWithZero R M] [PosSMulStrictMono R M] {a : R} {b : M} (ha : 0 < a) (hb : 0 < b) :
    0 < a • b := by positivity

example {a : ℤ} (ha : 3 < a) : 0 ≤ a + a := by positivity

example {a b : ℤ} (ha : 3 < a) (hb : 4 ≤ b) : 0 ≤ 3 + a + b + b + 14 := by positivity

example {H : Type*} [AddCommGroup H] [LinearOrder H] [IsOrderedAddMonoid H]
    {a b : H} (ha : 0 < a) (hb : 0 ≤ b) :
    0 ≤ a + a + b := by
  positivity

example {a : ℤ} (ha : 3 < a) : 0 < a + a := by positivity

example {a b : ℚ} (ha : 3 < a) (hb : 4 ≤ b) : 0 < 3 + a * b / 7 + b + 7 + 14 := by positivity

example {a b : ℤ} (ha : 3 < a) (hb : 4 ≤ b) : 0 < 3 + a * b / 7 + b + 7 + 14 := by positivity

section
variable {q : ℚ}

example (hq : q ≠ 0) : q.num ≠ 0 := by positivity
example : 0 < q.den := by positivity
example (hq : 0 < q) : 0 < q := by positivity
example (hq : 0 ≤ q) : 0 ≤ q.num := by positivity

end

example (a b : ℕ) (ha : a ≠ 0) : 0 < a.gcd b := by positivity
example (a b : ℤ) (ha : a ≠ 0) : 0 < a.gcd b := by positivity
example (a b : ℕ) (hb : b ≠ 0) : 0 < a.gcd b := by positivity
example (a b : ℤ) (hb : b ≠ 0) : 0 < a.gcd b := by positivity
example (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a.lcm b := by positivity
example (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a.lcm b := by positivity
example (a : ℕ) (ha : a ≠ 0) : 0 < a.sqrt := by positivity
example (a : ℕ) (ha : a ≠ 0) : 0 < a.totient := by positivity

section NNReal

example (a : ℝ) (ha : 0 < a) : 0 < a.toNNReal := by positivity
example (a : ℝ) : 0 ≤ a.toNNReal := by positivity
example (a : ℝ) : 0 ≤ a.nnabs := by positivity
example (a : ℝ) (ha : 0 < a) : 0 < a.nnabs := by positivity
example (a : ℝ) (ha : a ≠ 0) : 0 < a.nnabs := by positivity
example (a : ℝ≥0) (ha : 0 < a) : 0 < (a : ℝ) := by positivity
example (a : ℝ≥0) (ha : a ≠ 0) : 0 < (a : ℝ) := by positivity
example (a : ℝ≥0) : 0 ≤ (a : ℝ) := by positivity

end NNReal

section ENNReal

variable {a b : ℝ≥0∞}

example : (0 : ℝ≥0∞) < 1 := by positivity
example : (0 : ℝ≥0∞) < 2 := by positivity

example : 0 ≤ a := by positivity
example (ha : a ≠ 0) : 0 < a := by positivity
example : 0 ≤ a + b := by positivity
example (ha : a ≠ 0) : 0 < a + b := by positivity
example : 0 < a + 5 := by positivity
example : 0 < 2 * a + 3 := by positivity
example (ha : 0 < a) : 0 < a + b := by positivity

example : 0 ≤ a * b := by positivity
example (ha : a ≠ 0) : 0 < 2 * a := by positivity
example (ha : a ≠ 0) : 0 < a * 37 := by positivity
example (ha : a ≠ 0) (hb : b ≠ 0) : 0 < a * b := by positivity
example (_ha : a ≠ 0) : 0 ≤ a * b := by positivity

example : 0 ≤ a.toReal := by positivity
example {a' : ℝ≥0} : 0 ≤ ENNReal.ofNNReal a' := by positivity

/- https://leanprover.zulipchat.com/#narrow/channel/287929-mathlib4/topic/Adding.20superfluous.20hypotheses.20makes.20positivity.20fail/with/568774307 -/
example {x y : ℝ≥0∞} : x + y + 1 ≠ 0 := by positivity
example {x y : ℝ≥0∞} (hx : x ≠ 0) : x + y + 1 ≠ 0 := by positivity

end ENNReal

section EReal

variable {a b : EReal}

example (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a + b := by positivity
example (ha : 0 < a) (hb : 0 ≤ b) : 0 < a + b := by positivity
example (ha : 0 ≤ a) (hb : 0 < b) : 0 < a + b := by positivity
example (ha : 0 < a) (hb : 0 < b) : 0 < a + b := by positivity
example (ha : 0 ≤ a) : 0 ≤ 2 + a := by positivity
example (ha : 0 < a) : 0 < a + 2 := by positivity

example (ha : 0 ≤ a) (hb : 0 ≤ b) : 0 ≤ a * b := by positivity
example (ha : 0 < a) (hb : 0 ≤ b) : 0 ≤ a * b := by positivity
example (ha : 0 ≤ a) (hb : 0 < b) : 0 ≤ a * b := by positivity
example (ha : 0 < a) (hb : 0 < b) : 0 < a * b := by positivity
example (ha : 0 ≤ a) : 0 ≤ 2 * a := by positivity
example (ha : 0 < a) : 0 < a * 2 := by positivity

example : 0 < (5 : EReal) := by positivity
example (_ha : 0 ≤ a) : 0 < a + 5 := by positivity
example (_ha : 0 ≤ a) : 0 < 2 * a + 3 := by positivity

end EReal

/-! ### Powers -/

section Powers

example [Semiring α] [PartialOrder α] [IsOrderedRing α] [Nontrivial α]
    (a : α) : 0 < a ^ 0 := by positivity
example [Ring α] [LinearOrder α] [IsStrictOrderedRing α]
    (a : α) : 0 ≤ a ^ 18 := by positivity
example [Semiring α] [PartialOrder α] [IsOrderedRing α]
    {a : α} {n : ℕ} (ha : 0 ≤ a) : 0 ≤ a ^ n := by positivity
example [Semiring α] [PartialOrder α] [IsStrictOrderedRing α]
    {a : α} {n : ℕ} (ha : 0 < a) : 0 < a ^ n := by positivity

example [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    (a : α) : 0 < a ^ (0 : ℤ) := by positivity
example [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (a : α) : 0 ≤ a ^ (18 : ℤ) := by positivity
example [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    (a : α) : 0 ≤ a ^ (-34 : ℤ) := by positivity
example [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {a : α} {n : ℤ} (ha : 0 ≤ a) : 0 ≤ a ^ n := by positivity
example [Semifield α] [LinearOrder α] [IsStrictOrderedRing α]
    {a : α} {n : ℤ} (ha : 0 < a) : 0 < a ^ n := by positivity

-- example {a b : Cardinal.{u}} (ha : 0 < a) : 0 < a ^ b := by positivity
-- example {a b : Ordinal.{u}} (ha : 0 < a) : 0 < a ^ b := by positivity

example {a b : ℝ} (ha : 0 ≤ a) : 0 ≤ a ^ b := by positivity
example {a b : ℝ} (ha : 0 < a) : 0 < a ^ b := by positivity
example {a : ℝ≥0} {b : ℝ} : 0 ≤ a ^ b := by positivity
example {a : ℝ≥0} {b : ℝ} (ha : 0 < a) : 0 < a ^ b := by positivity
example {a : ℝ≥0∞} {b : ℝ} : 0 ≤ a ^ b := by positivity
example {a : ℝ≥0∞} {b : ℝ} (ha : 0 < a) (hb : 0 ≤ b) : 0 < a ^ b := by positivity
example {a : ℝ≥0∞} {b : ℝ} (ha : 0 < a) (hb : 0 < b) : 0 < a ^ b := by positivity
example {a : ℝ≥0∞} : 0 < a ^ 0 := by positivity
example {a : ℝ≥0∞} {b : ℝ} (ha : 0 < a) (hat : a ≠ ⊤) : 0 < a ^ b := by positivity
example {a : ℝ} : 0 < a ^ 0 := by positivity

example {a : ℝ≥0∞} {b : ℝ} (ha : 0 < a) (hat : a ≠ ⊤) : 0 < a ^ b := by positivity []
example {a b c d : ℝ} (hab : 0 < a * b) (hb : 0 ≤ b) (hcd : c < d) :
    0 < a ^ c + 1 / (d - c) := by
  positivity [pos_of_mul_pos_left hab hb]

example {a : ℤ} (ha : 3 < a) : 0 ≤ a ^ 2 + a := by positivity
example {a : ℤ} (ha : 3 < a) : 0 ≤ a ^ 3 + a := by positivity
example {a : ℤ} (ha : 3 < a) : 0 < a ^ 2 + a := by positivity

example {a b : ℤ} (_ha : 3 < a) (hb : b ≥ 4) : 0 ≤ 3 * a ^ 2 * b + b * 7 + 14 := by positivity

example {a b : ℤ} (ha : 3 < a) (hb : b ≥ 4) : 0 < 3 * a ^ 2 * b + b * 7 + 14 := by positivity

example {a b : ℤ} (ha : 3 < a) : 0 ≤ min a (b ^ 2) := by positivity
example {b : ℤ} : 0 ≤ max (-3) (b ^ 2) := by positivity
example {b : ℤ} : 0 ≤ max (b ^ 2) 0 := by positivity

end Powers

section FloorCeil

example {a : ℝ} (ha : 0 < a) : 0 ≤ ⌊a⌋ := by positivity
example {a : ℝ} (ha : 0 ≤ a) : 0 ≤ ⌊a⌋ := by positivity

example {a : ℝ} (ha : 0 < a) : 0 < ⌈a⌉₊ := by positivity
example {a : ℝ} (ha : 0 < a) : 0 < ⌈a⌉ := by positivity
example {a : ℝ} (ha : 0 ≤ a) : 0 ≤ ⌈a⌉ := by positivity

example (a : ℝ) : 0 ≤ Int.fract a := by positivity

end FloorCeil

section Abs

example {a : ℤ} : 0 ≤ |a| := by positivity

example {a : ℤ} : 0 < |a| + 3 := by positivity

example {n : ℤ} (hn : 0 < n) : 0 < n.natAbs := by positivity
example {n : ℤ} (hn : n ≠ 0) : 0 < n.natAbs := by positivity
example {n : ℤ} : 0 ≤ n.natAbs := by positivity

example {a : ℤ} (ha : 1 < a) : 0 < |(3:ℤ) + a| := by positivity

example (a : ℤ) : 0 ≤ a⁺ := by positivity
example (a : ℤ) (ha : 0 < a) : 0 < a⁺ := by positivity
example (a : ℤ) : 0 ≤ a⁻ := by positivity

end Abs

-- -- test that the tactic can ignore arithmetic operations whose associated extension tactic
-- -- requires more typeclass assumptions than are available
example {R : Type*} [Zero R] [Div R] [LinearOrder R] {a b c : R} (_h1 : 0 < a) (_h2 : 0 < b)
  (h3 : 0 < c) :
  0 < max (a / b) c := by positivity

example
    [Semiring α] [PartialOrder α] [IsOrderedRing α]
    [AddCommMonoid β] [PartialOrder β] [IsOrderedAddMonoid β] [SMulWithZero α β]
    [PosSMulMono α β] {a : α} (ha : 0 < a) {b : β} (hb : 0 < b) : 0 ≤ a • b := by
  positivity

example (n : ℕ) : 0 < n.succ := by positivity
example (n : ℕ+) : 0 < (↑n : ℕ) := by positivity
example (n : ℕ) : 0 < n ! := by positivity
example (n k : ℕ) : 0 < (n + 1).ascFactorial k := by positivity

example {α : Type*} (s : Finset α) (hs : s.Nonempty) : 0 < #s := by positivity
example {α : Type*} [Fintype α] [Nonempty α] : 0 < Fintype.card α := by positivity

section Norms

example [SeminormedGroup E] {a : E} (_ha : a ≠ 1) : 0 ≤ ‖a‖ := by positivity
example [NormedGroup E] {a : E} : 0 ≤ ‖a‖ := by positivity
example [NormedGroup E] {a : E} (ha : a ≠ 1) : 0 < ‖a‖ := by positivity

example [SeminormedAddGroup E] {a : E} (_ha : a ≠ 0) : 0 ≤ ‖a‖ := by positivity
example [NormedAddGroup E] {a : E} : 0 ≤ ‖a‖ := by positivity
example [NormedAddGroup E] {a : E} (ha : a ≠ 0) : 0 < ‖a‖ := by positivity

example [MetricSpace α] (x y : α) : 0 ≤ dist x y := by positivity
example [MetricSpace α] {s : Set α} : 0 ≤ Metric.diam s := by positivity

example {E : Type*} [AddGroup E] {p : AddGroupSeminorm E} {x : E} : 0 ≤ p x := by positivity
example {E : Type*} [Group E] {p : GroupSeminorm E} {x : E} : 0 ≤ p x := by positivity

end Norms

-- example {r : α → β → Prop} [∀ a, DecidablePred (r a)] {s : Finset α} {t : Finset β} :
--   0 ≤ Rel.edgeDensity r s t := by positivity
-- example {G : SimpleGraph α} [DecidableRel G.adj] {s t : finset α} :
--   0 ≤ G.edgeDensity s t := by positivity

/-! ### Special functions -/

section SpecialFunctions

example {r : ℝ} : 0 < Real.exp r := by positivity

example {n : ℕ} : 0 ≤ Real.log n := by positivity
example {n : ℤ} : 0 ≤ Real.log n := by positivity
example : 0 < Real.log 2 := by positivity
example : 0 < Real.log 1.01 := by positivity
example : 0 ≠ Real.log 0.99 := by positivity
example : 0 < Real.log (-2) := by positivity
example : 0 < Real.log (-1.01) := by positivity
example : 0 ≠ Real.log (-0.99) := by positivity
example : 0 ≤ Real.log 1 := by positivity
example : 0 ≤ Real.log 0 := by positivity
example : 0 ≤ Real.log (-1) := by positivity

example : 0 < Real.arctan 1.1 := by positivity
example {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Real.arctan r := by positivity
example {r : ℝ} (hr : r ≠ 0) : Real.arctan r ≠ 0 := by positivity
example (r : ℝ) : 0 < Real.cos (Real.arctan r) := by positivity
example {r : ℝ} (hr : 0 < r) : 0 < Real.sin (Real.arctan r) := by positivity
example {r : ℝ} (hr : r ≠ 0) : Real.sin (Real.arctan r) ≠ 0 := by positivity
example {r : ℝ} (hr : 0 ≤ r) : 0 ≤ Real.sin (Real.arctan r) := by positivity

example (n : ℕ) : 0 ≤ ArithmeticFunction.vonMangoldt n := by positivity
example (x : ℝ) : 0 ≤ Chebyshev.theta x := by positivity
example (x : ℝ) : 0 ≤ Chebyshev.psi x := by positivity

end SpecialFunctions

/-! ### `sqrt` on `ℝ` and `ℝ≥0` -/

section Sqrt

example : 0 < NNReal.sqrt 5 := by positivity
example : 0 ≤ Real.sqrt (-5) := by positivity
example (x : ℝ) : 0 ≤ Real.sqrt x := by positivity
example : 0 < Real.sqrt 5 := by positivity

example {a : ℝ} (_ha : 0 ≤ a) : 0 ≤ Real.sqrt a := by positivity

example {a : ℝ} (ha : 0 ≤ a) : 0 < Real.sqrt (a + 3) := by positivity

end Sqrt

/- ### Canonical orders -/

example {a : ℕ} : 0 ≤ a := by positivity
example {a : ℚ≥0} : 0 ≤ a := by positivity
example {a : ℝ≥0} : 0 ≤ a := by positivity
example {a : ℝ≥0∞} : 0 ≤ a := by positivity

/- ### Coercions -/

section Coercions

example {a : ℕ} : (0 : ℤ) ≤ a := by positivity
example {a : ℕ} : (0 : ℚ) ≤ a := by positivity
example {a : ℕ} : (0 : EReal) ≤ a := by positivity
example {a : ℕ} (ha : 0 < a) : (0 : ℤ) < a := by positivity
example {a : ℕ} (ha : 0 < a) : (0 : ℚ) < a := by positivity
example {a : ℕ} (ha : 0 < a) : (0 : EReal) < a := by positivity
example {a : ℤ} (ha : a ≠ 0) : (a : ℚ) ≠ 0 := by positivity
example {a : ℤ} (ha : 0 ≤ a) : (0 : ℚ) ≤ a := by positivity
example {a : ℤ} (ha : 0 < a) : (0 : ℚ) < a := by positivity
example {a : ℚ} (ha : a ≠ 0) : (a : ℝ) ≠ 0 := by positivity
example {a : ℚ} (ha : 0 ≤ a) : (0 : ℝ) ≤ a := by positivity
example {a : ℚ} (ha : 0 < a) : (0 : ℝ) < a := by positivity
example {a : ℚ≥0} (ha : a ≠ 0) : (a : ℝ≥0) ≠ 0 := by positivity
example {a : ℚ≥0} : (0 : ℝ≥0) ≤ a := by positivity
example {a : ℚ≥0} (ha : 0 < a) : (0 : ℝ≥0) < a := by positivity
example {r : ℝ≥0} : (0 : ℝ) ≤ r := by positivity
example {r : ℝ≥0} (hr : 0 < r) : (0 : ℝ) < r := by positivity

example : (0 : ℝ) < ↑(3 : ℝ≥0) := by positivity

example {r : ℝ≥0} (hr : 0 < r) : (0 : ℝ≥0∞) < r := by positivity
example {r : ℝ≥0} : (0 : EReal) ≤ r := by positivity -- TODO: Handle `coe_trans`
example {r : ℝ≥0} (hr : 0 < r) : (0 : EReal) < r := by positivity
example {r : ℝ} (hr : 0 ≤ r) : (0 : EReal) ≤ r := by positivity
example {r : ℝ} (hr : 0 < r) : (0 : EReal) < r := by positivity
-- example {r : ℝ} (hr : 0 ≤ r) : (0 : Hyperreal) ≤ r := by positivity
-- example {r : ℝ} (hr : 0 < r) : (0 : Hyperreal) < r := by positivity
example {r : ℝ≥0∞} : (0 : EReal) ≤ r := by positivity
example {r : ℝ≥0∞} (hr : 0 < r) : (0 : EReal) < r := by positivity

-- example {R : Type*} [Ring R] [PartialOrder R] [IsOrderedRing R] {n : ℤ} :
--     0 ≤ ((n ^ 2 : ℤ) : R) := by positivity
example {r : ℝ≥0} : 0 ≤ ((r : ℝ) : EReal) := by positivity
example {r : ℝ≥0} : 0 < ((r + 1 : ℝ) : EReal) := by positivity

example {x : ℝ} (hx : x ≠ 0) : (x : ℂ) ≠ 0 := by positivity
example : (Real.pi : ℂ) ≠ 0 := by positivity
example (z : UpperHalfPlane) : (z : ℂ) ≠ 0 := by positivity

end Coercions

/- ## Integrals -/

section Integral

open MeasureTheory

variable {D : Type*} [NormedAddCommGroup D] [NormedSpace ℝ D]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [MeasurableSpace D] [BorelSpace D]
  (μ : Measure D)

example (f : D → E) : 0 ≤ ∫ x, ‖f x‖ ∂μ := by positivity
example (f g : D → E) : 0 ≤ ∫ x, ‖f x‖ + ‖g x‖ ∂μ := by positivity
example (f : D → E) (c : ℝ) (hc : 0 < c): 0 ≤ ∫ x, c * ‖f x‖ ∂μ := by positivity

end Integral

/-! ## Infinite Sums -/

example (f : ℕ → ℝ) : 0 ≤ ∑' n, f n ^ 2 := by positivity
example (f : ℕ → ℝ≥0) (c : ℝ) (hc : 0 < c) : 0 ≤ ∑' n, c * f n := by positivity
example [Field α] [LinearOrder α] [IsStrictOrderedRing α]
    [TopologicalSpace α] [OrderClosedTopology α] (f : ℚ → α) :
    0 ≤ ∑' q, (f q)^2 := by
  positivity

-- Make sure that the extension doesn't produce an invalid term by accidentally unifying `?n` with
-- `0` because of the `hf` assumption
set_option linter.unusedVariables false in
example (f : ℕ → ℕ) (hf : 0 ≤ f 0) : 0 ≤ ∑' n, f n := by positivity

/-! ## Big operators -/

section BigOperators

example (n : ℕ) (f : ℕ → ℤ) : 0 ≤ ∑ j ∈ range n, f j ^ 2 := by positivity
example (f : ULift.{2} ℕ → ℤ) (s : Finset (ULift.{2} ℕ)) : 0 ≤ ∑ j ∈ s, f j ^ 2 := by positivity
example (n : ℕ) (f : ℕ → ℤ) : 0 ≤ ∑ j : Fin 8, ∑ i ∈ range n, (f j ^ 2 + i ^ 2) := by positivity
example (n : ℕ) (f : ℕ → ℤ) : 0 < ∑ j : Fin (n + 1), (f j ^ 2 + 1) := by positivity
example (f : Empty → ℤ) : 0 ≤ ∑ j : Empty, f j ^ 2 := by positivity
example (f : ℕ → ℤ) : 0 < ∑ j ∈ ({1} : Finset ℕ), (f j ^ 2 + 1) := by positivity
example (s : Finset ℕ) : 0 ≤ ∑ j ∈ s, j := by positivity
example (s : Finset ℕ) : 0 ≤ s.sum id := by positivity
example (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) : 0 ≤ s.sum (f a) := by positivity

-- Make sure that the extension doesn't produce an invalid term by accidentally unifying `?n` with
-- `0` because of the `hf` assumption
set_option linter.unusedVariables false in
example (f : ℕ → ℕ) (hf : 0 ≤ f 0) : 0 ≤ ∑ n ∈ Finset.range 10, f n := by positivity

set_option linter.unusedVariables false in
example (n : ℕ) : ∏ j ∈ range n, (-1) ≠ 0 := by positivity
example (n : ℕ) (a : ℕ → ℤ) : 0 ≤ ∏ j ∈ range n, a j^2 := by positivity
example (a : ULift.{2} ℕ → ℤ) (s : Finset (ULift.{2} ℕ)) : 0 ≤ ∏ j ∈ s, a j^2 := by positivity
example (n : ℕ) (a : ℕ → ℤ) : 0 ≤ ∏ j : Fin 8, ∏ i ∈ range n, (a j^2 + i ^ 2) := by positivity
example (n : ℕ) (a : ℕ → ℤ) : 0 < ∏ j : Fin (n + 1), (a j^2 + 1) := by positivity
example (a : ℕ → ℤ) : 0 < ∏ j ∈ ({1} : Finset ℕ), (a j^2 + 1) := by positivity
example (s : Finset ℕ) : 0 ≤ ∏ j ∈ s, j := by positivity
example (s : Finset ℕ) : 0 ≤ s.sum id := by positivity
example (s : Finset ℕ) (f : ℕ → ℕ) (a : ℕ) : 0 ≤ s.sum (f a) := by positivity

-- Make sure that the extension doesn't produce an invalid term by accidentally unifying `?n` with
-- `0` because of the `hf` assumption
set_option linter.unusedVariables false in
example (f : ℕ → ℕ) (hf : 0 ≤ f 0) : 0 ≤ ∏ n ∈ Finset.range 10, f n := by positivity

-- Make sure that `positivity` isn't too greedy by trying to prove that a product is positive
-- because its body is even if multiplication isn't strictly monotone
example [CommSemiring α] [PartialOrder α] [IsOrderedRing α]
    {a : α} (ha : 0 < a) : 0 ≤ ∏ _i ∈ {(0 : α)}, a := by positivity

end BigOperators

/- ## Other extensions -/

example [Zero β] [PartialOrder β] [FunLike F α β] [NonnegHomClass F α β]
    (f : F) (x : α) : 0 ≤ f x := by positivity

example [Semiring S] [PartialOrder S] [IsOrderedRing S] [Semiring R]
    (abv : R → S) [IsAbsoluteValue abv] (x : R) :
    0 ≤ abv x := by
  positivity

/- ## Nonzeroness -/

example {α : Type*} [Zero α] {a : α} (ha : a ≠ 0) : a ≠ 0 := by positivity
example {α : Type*} [Zero α] {a : α} (ha : a ≠ 0) : 0 ≠ a := by positivity
example {α : Type*} [Zero α] {a : α} (ha : 0 ≠ a) : a ≠ 0 := by positivity

example {α : Type*} [Semifield α] {x : α} (hx : x ≠ 0) : x⁻¹ ≠ 0 := by positivity
example {α : Type*} [Semifield α] {x y : α} (hx : x ≠ 0) (hy : y ≠ 0) : x / y ≠ 0 := by positivity

example {α : Type*} [MonoidWithZero α] [NoZeroDivisors α] {x : α} (hx : x ≠ 0) (n : ℕ) :
    x ^ n ≠ 0 := by positivity

example {α : Type*} [MonoidWithZero α] [NoZeroDivisors α] {x y : α}
    (hx : x ≠ 0) (hy : y ≠ 0) : x * y ≠ 0 := by positivity

example {α : Type*} [AddMonoidWithOne α] [CharZero α] {n : ℕ} (hn : n ≠ 0) :
    (n : α) ≠ 0 := by positivity
example {α : Type*} [AddGroupWithOne α] [CharZero α] {z : ℤ} (hz : z ≠ 0) :
    (z : α) ≠ 0 := by positivity
example {α : Type*} [DivisionRing α] [CharZero α] {q : ℚ} (hq : q ≠ 0) :
    (q : α) ≠ 0 := by positivity

example {α : Type*} [Semiring α] [Nontrivial α] (a : α) : a ^ 0 ≠ 0 := by positivity

example {α : Type*} [AddGroup α] {a b : α} (ha : a ≠ b) : 0 ≠ b - a := by positivity
example {α : Type*} [AddGroup α] {a b : α} (ha : a ≠ b) : 0 ≠ a - b := by positivity

/- ## `Convexity.StdSimplex.weights` -/

section Convexity
variable {R M : Type*} [PartialOrder R] [Semiring R]

example (w : Convexity.StdSimplex R M) : 0 ≤ w.weights := by positivity

example [Nontrivial R] (w : Convexity.StdSimplex R M) : 0 < w.weights := by positivity

example [Nontrivial R] (w : Convexity.StdSimplex R M) : w.weights ≠ 0 := by positivity

example (w : Convexity.StdSimplex R M) (i : M) : 0 ≤ w.weights i := by positivity

example [IsOrderedRing R] (w : Convexity.StdSimplex R M) (i j : M) : 0 ≤ w.weights i * w.weights j := by positivity

end Convexity

/- ## `ℕ`-valued expressions cast to an unordered type

The `Nat.cast` extension proves `(↑a : F) ≠ 0` for an unordered field `F` of characteristic zero by
running `positivity` on `a : ℕ` *without* an order. Hence every `ℕ`-valued extension must be able
to prove `a ≠ 0` without an order being available. There is one test per such extension. -/

section UnorderedCast

variable {F : Type*} [Field F] [CharZero F]

example (n : ℕ) : ((n.succ : ℕ) : F) ≠ 0 := by positivity
example (p : ℕ+) : ((p : ℕ) : F) ≠ 0 := by positivity
example (n : ℕ) : ((n ! : ℕ) : F) ≠ 0 := by positivity
example (n k : ℕ) : (((n + 1).ascFactorial k : ℕ) : F) ≠ 0 := by positivity
example (a b : ℕ) (ha : a ≠ 0) : ((a.gcd b : ℕ) : F) ≠ 0 := by positivity
example (a b : ℕ) (ha : a ≠ 0) (hb : b ≠ 0) : ((a.lcm b : ℕ) : F) ≠ 0 := by positivity
example (n : ℕ) (hn : n ≠ 0) : ((n.sqrt : ℕ) : F) ≠ 0 := by positivity
example (a b : ℤ) (ha : a ≠ 0) : ((a.gcd b : ℕ) : F) ≠ 0 := by positivity
example (a b : ℤ) (ha : a ≠ 0) (hb : b ≠ 0) : ((a.lcm b : ℕ) : F) ≠ 0 := by positivity
example (q : ℚ≥0) (hq : q ≠ 0) : ((q.num : ℕ) : F) ≠ 0 := by positivity
example (q : ℚ≥0) : ((q.den : ℕ) : F) ≠ 0 := by positivity
example (q : ℚ) : ((q.den : ℕ) : F) ≠ 0 := by positivity
example (s : Multiset ℕ) : ((s.multinomial : ℕ) : F) ≠ 0 := by positivity
example (n : ℕ) (hn : n ≠ 0) : ((n.totient : ℕ) : F) ≠ 0 := by positivity
example (n : ℕ) : ((n‼ : ℕ) : F) ≠ 0 := by positivity
example (p : ℕ) (hp : p ≠ 0) : ((mersenne p : ℕ) : F) ≠ 0 := by positivity
example (p : DyckWord) (hp : p ≠ 0) : ((p.firstReturn : ℕ) : F) ≠ 0 := by positivity
example (ε : ℝ) (l : ℕ) : ((SzemerediRegularity.initialBound ε l : ℕ) : F) ≠ 0 := by positivity
example (ε : ℝ) (l : ℕ) : ((SzemerediRegularity.bound ε l : ℕ) : F) ≠ 0 := by positivity
example (K : Type*) [Field K] [NumberField K] : ((Height.totalWeight K : ℕ) : F) ≠ 0 := by
  positivity
example (x : ℝ) (hx : 0 < x) : ((⌈x⌉₊ : ℕ) : F) ≠ 0 := by positivity
example (s : Finset ℕ) (hs : s.Nonempty) : ((#s : ℕ) : F) ≠ 0 := by positivity
example (X : Type*) [Fintype X] [Nonempty X] : ((Fintype.card X : ℕ) : F) ≠ 0 := by positivity

/- The casts use the order on `ℕ` and `ℤ`, even though `F` has none. -/
example (n : ℕ) : ((n + 1 : ℕ) : F) ≠ 0 := by positivity
example (n : ℕ) (hn : 0 < n) : (n : F) ≠ 0 := by positivity
example (a : ℤ) (ha : 0 < a) : (a : F) ≠ 0 := by positivity
example (n : ℕ) : ((n + 1 : ℤ) : F) ≠ 0 := by positivity
example (a : ℤ) : ((a ^ 2 + 1 : ℤ) : F) ≠ 0 := by positivity

/- `ℂ` is not ordered unless `ComplexOrder` is open. -/
example (x : ℝ) (hx : x ≠ 0) : (x : ℂ) ≠ 0 := by positivity
example (z : UpperHalfPlane) : (z : ℂ) ≠ 0 := by positivity

end UnorderedCast

/- ## Geometry -/

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MetricSpace P] [NormedAddTorsor V P]

example {n : ℕ} [NeZero n] (s : Affine.Simplex ℝ P n) (i : Fin (n + 1)) : 0 < s.height i := by
  positivity
example {n : ℕ} (s : Affine.Simplex ℝ P n) : 0 < s.volume := by positivity
