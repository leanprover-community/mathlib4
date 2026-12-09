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

/-- Computes an enclosure of `log x` at precision `prec` for `x ∈ I` with `0 < x`. -/
@[expose]
def logPos (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic where
  lb := if 0 < I.lb then I.lb.map (lowerLog · prec) else ⊥
  ub := I.ub.map (lowerLog · prec + step prec)

theorem log_mem_logPos {x : ℝ} {I : Interval Dyadic}
    (hx : x ∈ I) (hx₀ : 0 < x) (prec : ℕ) :
    x.log ∈ logPos I prec := by
  obtain ⟨hxl, hxu⟩ := (Interval.mem_map_iff Dyadic.toReal).mp (mem_iff_mem_map.mp hx)
  rw [logPos]
  refine mem_iff_mem_map.mpr <| Interval.mem_map_iff Dyadic.toReal |>.mpr
    ⟨fun lb hlb => ?_, fun ub hub => ?_⟩
  · split_ifs at hlb with hl
    case neg => cases hlb
    rw [WithBot.map_eq_some_iff] at hlb
    obtain ⟨lb, hlb, rfl⟩ : ∃ lb' : Dyadic, I.lb = lb' ∧ lowerLog lb' prec = lb := hlb
    have hlb₀ : 0 < Dyadic.toReal lb := by
      rw [← Dyadic.toReal_zero, Dyadic.toReal_lt_toReal]
      aesop
    simpa [Dyadic.toReal] using lowerLog_spec lb prec |>.left.trans (log_le_log hlb₀ (hxl lb hlb))
  · rw [WithTop.map_eq_some_iff] at hub
    obtain ⟨ub, hub, rfl⟩ : ∃ ub' : Dyadic, I.ub = ub' ∧ lowerLog ub' prec + step prec = ub := hub
    simpa [Dyadic.toReal] using (log_le_log hx₀ (hxu ub hub)).trans (lowerLog_spec ub prec).right

/-- Reserved for an enclosure of `x ^ y` for `x < 0`. -/
@[expose]
def negRpow (_I _J : Interval Dyadic) (_prec : ℕ) : Interval Dyadic := .univ Dyadic

/-- Computes an enclosure of `(0 : ℝ) ^ y` for `y ∈ J`. -/
@[expose]
def zeroRpow (J : Interval Dyadic) : Interval Dyadic :=
  if J.lb = 0 ∧ J.ub = 0 then
    .singleton 1
  else if 0 < J.lb ∨ J.ub < 0 then
    .singleton 0
  else
    .Icc 0 1

/-- Computes an enclosure of `x ^ y` at precision `prec` for `x ∈ I` with `0 < x`. -/
@[expose]
def posRpow (I J : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  let wp : ℕ := prec + 1 + max
    (match J.lb with | some (.ofOdd n p _) => (n.natAbs.log2 - p + 1).toNat | _ => 0)
    (match J.ub with | some (.ofOdd n p _) => (n.natAbs.log2 - p + 1).toNat | _ => 0)
  exp (logPos I wp |>.mul J) (prec + 1)

/-- Computes an enclosure of `x ^ y` for `x ∈ I` and `y ∈ J` with precision `prec`. -/
@[expose]
def rpow (I J : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  let neg := if I.lb < 0 then some (negRpow (I.inter <| .Iic 0) J prec) else none
  let zero := if I.lb ≤ 0 ∧ 0 ≤ I.ub then some (zeroRpow J) else none
  let pos := if 0 < I.ub then some (posRpow (I.inter <| .Ici 0) J prec) else none
  ((neg.merge Interval.hull zero).merge Interval.hull pos).getD (.univ Dyadic)

theorem rpow_mem_negRpow {x y : ℝ} {I J : Interval Dyadic}
    (_hx : x ∈ I) (_hx₀ : x < 0) (_hy : y ∈ J) (prec : ℕ) :
    x ^ y ∈ negRpow I J prec := Interval.mem_map_univ Dyadic.toReal _

theorem rpow_mem_zeroRpow {y : ℝ} {J : Interval Dyadic} (hy : y ∈ J) :
    0 ^ y ∈ zeroRpow J := by
  by_cases hJ1 : J.lb = 0 ∧ J.ub = 0
  · have hy : WithBot.some (Dyadic.toReal 0) ≤ y ∧ y ≤ WithTop.some (Dyadic.toReal 0) :=
      ⟨hy.left.trans_eq' <| congrArg (WithBot.map Dyadic.toReal) hJ1.left,
        hy.right.trans_eq <| congrArg (WithTop.map Dyadic.toReal) hJ1.right⟩
    cases le_antisymm (a := 0) (b := y) (by simpa using hy.left) (by simpa using hy.right)
    simp only [zeroRpow, hJ1, and_self, ↓reduceIte]
    rw [rpow_zero, ← Rat.cast_one, ← Dyadic.toRat_one]
    exact Interval.mem_map_singleton 1 Dyadic.toReal
  by_cases hJ2 : 0 < J.lb ∨ J.ub < 0
  · simp only [zeroRpow, hJ1, hJ2, ↓reduceIte]
    rcases hJ2 with hJ2 | hJ2
    on_goal 1 =>
      have : WithBot.some (Dyadic.toReal 0) < y :=
        hy.left.trans_lt' <| Dyadic.toRealOrderEmbedding.withBotMap.lt_iff_lt.mpr hJ2
    on_goal 2 =>
      have : y < WithTop.some (Dyadic.toReal 0) :=
        hy.right.trans_lt <| Dyadic.toRealOrderEmbedding.withTopMap.lt_iff_lt.mpr hJ2
    all_goals
      rw [zero_rpow (by grind [toReal_zero]), ← Dyadic.toReal_zero]
      exact Interval.mem_map_singleton 0 Dyadic.toReal
  · simp only [zeroRpow, hJ1, hJ2, ↓reduceIte]
    apply Interval.mem_map_Icc
    · simpa using zero_rpow_nonneg y
    · simpa [Dyadic.toReal] using zero_rpow_le_one y

theorem rpow_mem_posRpow {x y : ℝ} {I J : Interval Dyadic}
    (hx : x ∈ I) (hx₀ : 0 < x) (hy : y ∈ J) (prec : ℕ) :
    x ^ y ∈ posRpow I J prec := by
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
  · have hIlb : I.lb < 0 :=
      f.withBotMap.lt_iff_lt.mp <| hx.left.trans_lt <|
        WithBot.coe_lt_coe.mpr <| hx₀.trans_eq fzero.symm
    apply Interval.mem_map_getD_merge_left f (by simp [neg, hIlb]) <|
      Interval.mem_map_getD_merge_left f (by simp [neg, hIlb]) ?_
    simp only [hIlb, ↓reduceIte, Option.getD_some, neg]
    replace hx : x ∈ I.inter (.Iic (0 : Dyadic)) :=
      Interval.inter_mem f hx (mem_Iic_coe x 0 |>.mpr <| by simpa using hx₀.le)
    exact rpow_mem_negRpow hx hx₀ hy prec
  · have hIlb : I.lb ≤ 0 := f.withBotMap.le_iff_le.mp <| hx.left.trans_eq (by simpa)
    have hIub : 0 ≤ I.ub := f.withTopMap.le_iff_le.mp <| hx.right.trans_eq' (by simpa)
    apply Interval.mem_map_getD_merge_left f (by simp [zero, hIlb, hIub]) <|
      Interval.mem_map_getD_merge_right f (by simp [zero, hIlb, hIub]) ?_
    simp only [hIlb, hIub, and_self, ↓reduceIte, Option.getD_some, zero]
    exact rpow_mem_zeroRpow hy
  · have hIub : 0 < I.ub :=
      f.withTopMap.lt_iff_lt.mp <| hx.right.trans_lt' <|
        WithTop.coe_lt_coe.mpr <| hx₀.trans_eq' fzero.symm
    apply Interval.mem_map_getD_merge_right f (by simp [pos, hIub])
    simp only [hIub, ↓reduceIte, Option.getD_some, pos]
    replace hx : x ∈ I.inter (.Ici (0 : Dyadic)) :=
      Interval.inter_mem f hx (mem_Ici_coe x 0 |>.mpr <| by simpa using hx₀.le)
    exact rpow_mem_posRpow hx hx₀ hy prec

end Inclusion.IntervalDyadicReal
