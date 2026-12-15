/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public import Mathlib.Analysis.Complex.Trigonometric
public import Mathlib.Data.Nat.Log
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Rational
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Series

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Series

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Cosine enclosures for interval\_dyadic\_real

This file defines an inclusion operation for the `interval_dyadic_real` inclusion family that
encloses `Real.cos` of an interval.

## Implementation notes

The argument is reduced by repeated halving, which the double-angle formula for `cos` then undoes
(rounding outward at each step so that the bits do not accumulate). The formula is applied to the
whole interval instead of the endpoints, so that the extrema of `cos` inside the interval do not
need case analysis. Monotonicity is used only on the halved interval, where `cos` is antitone and
the Taylor series is evaluated at the two endpoints.

We do not use reduction modulo `π` since that requires high precision of `π` itself, while halving
is exact on dyadic numbers.

The number of halvings beyond the size of the argument is `⌊√prec⌋`, which is not tuned. A smaller
number is faster for an argument with few bits and slower for an argument with many bits at high
precision.

This file is opt-in so that `dyadic_interval` doesn't import unnecessary theories.
-/

public section

open scoped Nat

namespace Inclusion

namespace IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- An enclosure of `cos x` by the first `n` terms of its Taylor series and the remainder bound of
`Real.abs_cos_sub_sum_range_le`, rounded outward to precision `prec`. Intended for use when
`|x| ≤ 1`. -/
@[expose]
def cosTaylor (x : Dyadic) (n prec : ℕ) : Interval Dyadic :=
  let X := hypergeomPartialSum (fun _ ↦ -x.toRat.num ^ 2)
    (fun j ↦ x.toRat.den ^ 2 * ((2 * j + 1) * (2 * j + 2))) 0 n
  ratBall X.sumNum |X.termNum| X.den prec

theorem cosTaylor_mem {x : Dyadic} (hx : |x.toReal| ≤ 1) (n prec : ℕ) :
    Real.cos x.toReal ∈ cosTaylor x n prec := by
  obtain ⟨hterm, hsum⟩ := hypergeomPartialSum_spec (Int.castRingHom ℝ) (fun _ ↦ -x.toRat.num ^ 2)
    (fun j ↦ x.toRat.den ^ 2 * ((2 * j + 1) * (2 * j + 2))) (fun j ↦ by positivity) 0
    (fun m ↦ (-1) ^ m * x.toReal ^ (2 * m) / (2 * m)!) (fun j ↦ by
      push_cast [Dyadic.toReal, Rat.cast_def, eq_intCast, mul_add_one, Nat.factorial_succ, pow_add]
      field) n
  refine ratBall_mem ?_ prec
  convert Real.abs_cos_sub_sum_range_le hx n using 1
  · simp [← hsum]
  · simpa [abs_div] using congrArg abs hterm

/-- Apply the double-angle formula `cos (2 * x) = 2 * cos x ^ 2 - 1` `k` times to an enclosure `I`
of `cos x`, rounding outward after each step. -/
@[expose]
def cosDoubling (k : ℕ) (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  match k with
  | 0 => I
  | m + 1 =>
    cosDoubling m
      (roundOut (((Interval.singleton 2).mul (I.pow 2)).sub (Interval.singleton 1)) prec) prec

theorem cosDoubling_mem {x : ℝ} {I : Interval Dyadic} {k : ℕ} (hx : Real.cos (x / 2 ^ k) ∈ I)
    (prec : ℕ) : Real.cos x ∈ cosDoubling k I prec := by
  induction k generalizing I with
  | zero => simpa [cosDoubling] using hx
  | succ k ih =>
    have h : Real.cos (x / 2 ^ k) = 2 * Real.cos (x / 2 ^ (k + 1)) ^ 2 - 1 := by
      rw [← Real.cos_two_mul]
      congr
      ring
    exact ih (h ▸ roundOut_mem (sub_mem (mul_mem (ofNat_mem 2) (pow_mem 2 hx)) (ofNat_mem 1)) prec)

/--
The cosine of an interval `I`. As a shortcut, this is `[-1, 1]` when `I.abs` is wider than
`7 > 2π` (so that no enclosure of `π` is needed); this is only an optimisation. Otherwise,
`cos I` is computed by halving `I.abs = [a, b]` `k` times to a small enough interval so that `cos`
is antitone on it.
The constants are chosen as follows:

* `k` is chosen so that `b / 2 ^ k ≤ 2 ^ (-⌊√prec⌋)`. Each term of the series is then smaller than
  the previous one by at least `2 * ⌊√prec⌋ + 1` bits (`2 * ⌊√prec⌋` from the square of the
  argument and `1` from the factorial), so `p / (2 * ⌊√prec⌋ + 1) + 1` terms bring the remainder
  below `2 ^ (-p)`.
* `p` adds to `prec` two bits for each doubling, which multiplies an error by at most `4`, and `8`
  guard bits, so that the resulting interval is at most `2 ^ (-prec)` wider than the true
  range of `Real.cos I` at either end.
-/
@[expose]
def cos (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  match I.abs with
  | ⟨some a, some b⟩ =>
    if a + 7 < b then Interval.Icc (-1 : Dyadic) 1 else
      let k := Nat.clog 2 ⌈b.toRat⌉₊ + Nat.sqrt prec
      let p := prec + 2 * k + 8
      let taylor (x : Dyadic) := cosTaylor (x >>> k) (p / (2 * Nat.sqrt prec + 1) + 1) p
      roundOut (cosDoubling k (Interval.Icc (taylor b).lb (taylor a).ub) p) (prec + 1)
  | _ => Interval.Icc (-1 : Dyadic) 1

@[inclusion_op interval_dyadic_real]
theorem cos_mem {x : ℝ} {I : Interval Dyadic} (hx : x ∈ I) (prec : ℕ) :
    Real.cos x ∈ cos I prec := by
  have h1 : Real.cos x ∈ (Interval.Icc (-1 : Dyadic) 1 : Interval Dyadic) :=
    (mem_mk_coe _ (-1) 1).2 (by simpa [Dyadic.toReal] using Real.cos_mem_Icc x)
  unfold cos
  split
  next a b hJ =>
    split
    · exact h1
    extract_lets k p taylor
    obtain ⟨h0a, hay, hyb, hb1⟩ : 0 ≤ (a >>> k).toReal ∧ (a >>> k).toReal ≤ |x| / 2 ^ k ∧
        |x| / 2 ^ k ≤ (b >>> k).toReal ∧ (b >>> k).toReal ≤ 1 := by
      obtain ⟨hax, hxb⟩ := (mem_mk_coe |x| a b).mp (hJ ▸ abs_mem hx)
      have ha : 0 ≤ a.toReal := by simpa [Dyadic.toReal, WithBot.optionSome_eq_some] using
        (Interval.abs_lb_nonneg _).trans_eq (congrArg Interval.lb hJ)
      have hb : b.toReal ≤ 2 ^ k := by
        rw [Dyadic.toReal]
        exact_mod_cast Nat.ceil_le.mp ((Nat.clog_le_iff_le_pow one_lt_two).mp le_self_add)
      rw [Dyadic.toReal_shiftRight_nat, Dyadic.toReal_shiftRight_nat]
      exact ⟨by positivity, by gcongr, by gcongr, div_le_one_of_le₀ hb (by positivity)⟩
    have hy : Real.cos (|x| / 2 ^ k) ∈ Interval.Icc (taylor b).lb (taylor a).ub := by
      have htb : Real.cos (b >>> k).toReal ∈ taylor b := cosTaylor_mem (by grind) _ _
      have hta : Real.cos (a >>> k).toReal ∈ taylor a := cosTaylor_mem (by grind) _ _
      refine Interval.mem_Icc_of_le htb ?_ ?_ hta <;>
        apply Real.cos_le_cos_of_nonneg_of_le_pi <;> linarith [Real.two_le_pi]
    rw [← Real.cos_abs]
    exact roundOut_mem (cosDoubling_mem hy _) _
  · exact h1

end IntervalDyadicReal

end Inclusion
