/-
Copyright (c) 2026 Emlis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Emlis
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Exp
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Log

/-!
# `Real.rpow` extension for tactic `dyadic_interval`

This file implements a `Real.rpow` extension for the `dyadic_interval` tactic.
-/

public section

open Inclusion.IntervalDyadicReal.Dyadic Real

namespace Inclusion.IntervalDyadicReal

/-- An integer upper bound on `|log₂ |x||` over the finite nonzero endpoints of `I`.

For a nonzero dyadic `x = n * 2 ^ (-p)` with `n` odd, `|log₂ |x|| < |log₂ |n| - p| + 1`.
Both `I.lb` and `I.ub` are inspected so that both small `x` in `(0, 1)` and half-unbounded
intervals are accounted for. -/
@[expose]
def log2Bound (I : Interval Dyadic) : ℕ :=
  max (match I.lb with | some (.ofOdd n p _) => (n.natAbs.log2 - p).natAbs + 1 | _ => 0)
      (match I.ub with | some (.ofOdd n p _) => (n.natAbs.log2 - p).natAbs + 1 | _ => 0)

/-- An integer upper bound on `|x|` over the finite endpoints of `I`, using `|⌊I.lb⌋|` and
`|⌈I.ub⌉|`.

Inspecting both endpoints ensures that half-unbounded intervals still contribute their finite bound.
-/
@[expose]
def intBound (I : Interval Dyadic) : ℕ :=
  max (match I.lb with | some lb => lb.toRat.floor.natAbs | _ => 0)
      (match I.ub with | some ub => ub.toRat.ceil.natAbs | _ => 0)

/-- Reserved for an enclosure of `x ^ y` for `x < 0`. -/
@[expose]
def negRpow (_I _J : Interval Dyadic) (_prec : ℕ) : Interval Dyadic := .univ Dyadic

/-- Computes an enclosure of `(0 : ℝ) ^ y` for `y ∈ J`. -/
@[expose]
def zeroRpow (J : Interval Dyadic) : Interval Dyadic :=
  let zero := if J.lb ≤ 0 ∧ 0 ≤ J.ub then some (.singleton 1) else none
  let nonzero := if J.lb < 0 ∨ 0 < J.ub then some (.singleton 0) else none
  (zero.merge .hull nonzero).getD (.univ Dyadic)

/-- Computes an enclosure of `x ^ y = exp (log x * y)` at precision `prec` for `x ∈ I` with
`0 < x` and `y ∈ J`.

The working precision `wp` for `logPos` is chosen as
`prec + 3 + log2Bound J + intBound J * log2Bound I`:
- `log2Bound J` compensates for multiplying the error of `logPos` by `|y|` for `y ∈ J`.
- `bits J * log2Bound I` compensates for the outer `exp`, which scales an error in `y * log x` by
  `x ^ y = 2 ^ (y * log₂ x) ≤ 2 ^ (|y| * |log₂ x|)`.
- The `3` guard bits absorb two-sided endpoint rounding together with the `prec + 1` error of `exp`.
-/
@[expose]
def posRpow (I J : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  let wp : ℕ := prec + 3 + log2Bound J + intBound J * log2Bound I
  exp (logPos I wp |>.mul J) (prec + 1)

/-- Computes an enclosure of `x ^ y` for `x ∈ I` and `y ∈ J` with precision `prec`. -/
@[expose]
def rpow (I J : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  let neg := if I.lb < 0 then some (negRpow (I.inter <| .Iic 0) J prec) else none
  let zero := if I.lb ≤ 0 ∧ 0 ≤ I.ub then some (zeroRpow J) else none
  let pos := if 0 < I.ub then some (posRpow (I.inter <| .Ici 0) J prec) else none
  ((neg.merge .hull zero).merge .hull pos).getD (.univ Dyadic)

theorem rpow_mem_negRpow {x y : ℝ} {I J : Interval Dyadic}
    (_hx : x ∈ I) (_hx₀ : x < 0) (_hy : y ∈ J) (prec : ℕ) :
    x ^ y ∈ negRpow I J prec := Interval.mem_map_univ Dyadic.toReal _

theorem rpow_mem_zeroRpow {y : ℝ} {J : Interval Dyadic} (hy : y ∈ J) : 0 ^ y ∈ zeroRpow J := by
  set f : Dyadic ↪o ℝ := Dyadic.toRealOrderEmbedding
  have fzero : f 0 = 0 := toReal_zero
  unfold zeroRpow
  extract_lets zero nonzero
  by_cases hy₀ : y = 0
  · subst y
    have hJlb : J.lb ≤ 0 := Interval.lb_le_of_mem_map f hy (by simp [fzero])
    have hJub : 0 ≤ J.ub := Interval.le_ub_of_mem_map f hy (by simp [fzero])
    apply Interval.mem_map_getD_merge_left f (by simp [zero, hJlb, hJub])
    simp only [hJlb, hJub, and_self, ↓reduceIte, Option.getD_some, rpow_zero, zero]
    rw [← Rat.cast_one, ← Dyadic.toRat_one]
    exact Interval.mem_map_singleton 1 f
  · have hJ : J.lb < 0 ∨ 0 < J.ub := by
      rcases lt_or_gt_of_ne hy₀ with hx₀ | hx₀
      · exact Or.inl <| Interval.lb_lt_of_mem_map f hy (by simpa [fzero])
      · exact Or.inr <| Interval.lt_ub_of_mem_map f hy (by simpa [fzero])
    apply Interval.mem_map_getD_merge_right f (by simp [nonzero, hJ])
    simp only [hJ, ↓reduceIte, Option.getD_some, nonzero]
    rw [zero_rpow_eq_iff (a := 0) |>.mpr (by simpa), ← fzero]
    exact Interval.mem_map_singleton 0 f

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
  extract_lets neg zero pos
  rcases lt_trichotomy x 0 with hx₀ | rfl | hx₀
  · have hIlb : I.lb < 0 := Interval.lb_lt_of_mem_map f hx (by simpa [fzero])
    apply Interval.mem_map_getD_merge_left f (by simp [neg, hIlb]) <|
      Interval.mem_map_getD_merge_left f (by simp [neg, hIlb]) ?_
    simp only [hIlb, ↓reduceIte, Option.getD_some, neg]
    replace hx : x ∈ I.inter (.Iic (0 : Dyadic)) :=
      Interval.inter_mem f hx (mem_Iic_coe x 0 |>.mpr <| by simpa using hx₀.le)
    exact rpow_mem_negRpow hx hx₀ hy prec
  · have hIlb : I.lb ≤ 0 := Interval.lb_le_of_mem_map f hx (by simp [fzero])
    have hIub : 0 ≤ I.ub := Interval.le_ub_of_mem_map f hx (by simp [fzero])
    apply Interval.mem_map_getD_merge_left f (by simp [zero, hIlb, hIub]) <|
      Interval.mem_map_getD_merge_right f (by simp [zero, hIlb, hIub]) ?_
    simp only [hIlb, hIub, and_self, ↓reduceIte, Option.getD_some, zero]
    exact rpow_mem_zeroRpow hy
  · have hIub : 0 < I.ub := Interval.lt_ub_of_mem_map f hx (by simpa [fzero])
    apply Interval.mem_map_getD_merge_right f (by simp [pos, hIub])
    simp only [hIub, ↓reduceIte, Option.getD_some, pos]
    replace hx : x ∈ I.inter (.Ici (0 : Dyadic)) :=
      Interval.inter_mem f hx (mem_Ici_coe x 0 |>.mpr <| by simpa using hx₀.le)
    exact rpow_mem_posRpow hx hx₀ hy prec

end Inclusion.IntervalDyadicReal
