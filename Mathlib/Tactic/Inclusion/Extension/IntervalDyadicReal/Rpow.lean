/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# `Real.rpow` extension for tactic `dyadic_interval`

This file implements a `Real.rpow` extension for the `dyadic_interval` tactic.

No enclosure is computed for a negative base: if the base may be negative, the result is
unbounded.
-/

public section

open Inclusion.IntervalDyadicReal.Dyadic Real

namespace Inclusion.IntervalDyadicReal

/-- A natural-number upper bound on `|log₂ |x||` over the finite nonzero endpoints of `I`.

For a nonzero dyadic `x = n * 2 ^ (-p)` with `n` odd, `|log₂ |x|| < |log₂ |n| - p| + 1`.
Both `I.lb` and `I.ub` are inspected so that both small `x` in `(0, 1)` and half-unbounded
intervals are accounted for. -/
@[expose]
def absLog2Bound (I : Interval Dyadic) : ℕ :=
  max (match I.lb with | .some (.ofOdd n p _) => (n.natAbs.log2 - p).natAbs + 1 | _ => 0)
      (match I.ub with | .some (.ofOdd n p _) => (n.natAbs.log2 - p).natAbs + 1 | _ => 0)

/-- A natural-number upper bound on `|x|` over the finite endpoints of `I`, using `|⌊I.lb⌋|` and
`|⌈I.ub⌉|`.

Inspecting both endpoints ensures that half-unbounded intervals still contribute their finite bound.
-/
@[expose]
def natAbsBound (I : Interval Dyadic) : ℕ :=
  max (match I.lb with | .some lb => lb.toRat.floor.natAbs | _ => 0)
      (match I.ub with | .some ub => ub.toRat.ceil.natAbs | _ => 0)

/-- Computes an enclosure of `(0 : ℝ) ^ y` for `y ∈ J`. -/
@[expose]
def zeroRpow (J : Interval Dyadic) : Interval Dyadic :=
  J.splitZero (.singleton 1) (.singleton 0)

/-- Computes an enclosure of `x ^ y = exp (log x * y)` at precision `prec` for `x ∈ I` with
`0 < x` and `y ∈ J`.

The working precision `wp` for `logPos` is chosen as
`prec + 3 + absLog2Bound J + natAbsBound J * absLog2Bound I`:
- `absLog2Bound J` compensates for multiplying the error of `logPos` by `|y|` for `y ∈ J`.
- `natAbsBound J * absLog2Bound I` compensates for the outer `exp`, which scales an error in
  `y * log x` by `x ^ y = 2 ^ (y * log₂ x) ≤ 2 ^ (|y| * |log₂ x|)`.
- The `3` guard bits absorb two-sided endpoint rounding together with the `prec + 1` error of `exp`.
-/
@[expose]
def posRpow (I J : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  let wp : ℕ := prec + 3 + absLog2Bound J + natAbsBound J * absLog2Bound I
  exp (logPos I wp |>.mul J) (prec + 1)

/-- Computes an enclosure of `x ^ y` for `x ∈ I` and `y ∈ J` with precision `prec`.

If `I` contains negative numbers, the result is unbounded. -/
@[expose]
def rpow (I J : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  letI neg := if I.lb < 0 then some (.univ Dyadic) else none
  letI zero := if I.lb ≤ 0 ∧ 0 ≤ I.ub then some (zeroRpow J) else none
  letI pos := if 0 < I.ub then some (posRpow (I.inter <| .Ici 0) J prec) else none
  ((neg.merge .hull zero).merge .hull pos).getD (.univ Dyadic)

theorem rpow_mem_zeroRpow {y : ℝ} {J : Interval Dyadic} (hy : y ∈ J) : 0 ^ y ∈ zeroRpow J := by
  rcases eq_or_ne y 0 with rfl | hy₀
  · exact Interval.mem_map_splitZero_left toRealOrderEmbedding toReal_zero hy <|
      mem_iff_mem_map.mp <| by simpa using natCast_mem 1
  · exact Interval.mem_map_splitZero_right toRealOrderEmbedding toReal_zero hy hy₀ <|
      mem_iff_mem_map.mp <| by simpa [zero_rpow hy₀] using natCast_mem 0

theorem rpow_mem_posRpow {x y : ℝ} {I J : Interval Dyadic}
    (hx : x ∈ I) (hx₀ : 0 < x) (hy : y ∈ J) (prec : ℕ) : x ^ y ∈ posRpow I J prec := by
  rw [rpow_def_of_pos hx₀]
  exact exp_mem (mul_mem (log_mem_logPos hx hx₀ _) hy) _

@[inclusion_op interval_dyadic_real]
theorem rpow_mem {x y : ℝ} {I J : Interval Dyadic} (hx : x ∈ I) (hy : y ∈ J) (prec : ℕ) :
    x ^ y ∈ rpow I J prec := by
  set f : Dyadic ↪o ℝ := Dyadic.toRealOrderEmbedding
  have fzero : f 0 = 0 := toReal_zero
  unfold rpow
  rcases lt_trichotomy x 0 with hx₀ | rfl | hx₀
  · have hIlb : I.lb < 0 := Interval.lb_lt_of_mem_map f hx (by simpa [fzero])
    apply Interval.mem_map_getD_merge_left f (by simp [hIlb]) <|
      Interval.mem_map_getD_merge_left f (by simp [hIlb]) ?_
    simp only [hIlb, ↓reduceIte, Option.getD_some]
    exact Interval.mem_map_univ f _
  · have hIlb : I.lb ≤ 0 := Interval.lb_le_of_mem_map f hx (by simp [fzero])
    have hIub : 0 ≤ I.ub := Interval.le_ub_of_mem_map f hx (by simp [fzero])
    apply Interval.mem_map_getD_merge_left f (by simp [hIlb, hIub]) <|
      Interval.mem_map_getD_merge_right f (by simp [hIlb, hIub]) ?_
    simp only [hIlb, hIub, and_self, ↓reduceIte, Option.getD_some]
    exact rpow_mem_zeroRpow hy
  · have hIub : 0 < I.ub := Interval.lt_ub_of_mem_map f hx (by simpa [fzero])
    apply Interval.mem_map_getD_merge_right f (by simp [hIub])
    simp only [hIub, ↓reduceIte, Option.getD_some]
    replace hx : x ∈ I.inter (.Ici (0 : Dyadic)) :=
      Interval.inter_mem f hx (mem_Ici_coe x 0 |>.mpr <| by simpa using hx₀.le)
    exact rpow_mem_posRpow hx hx₀ hy prec

end Inclusion.IntervalDyadicReal
