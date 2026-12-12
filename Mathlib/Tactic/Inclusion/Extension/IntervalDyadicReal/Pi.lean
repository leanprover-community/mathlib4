/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Complex

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Enclosures of `π` for interval\_dyadic\_real

This file defines an inclusion operation for the `interval_dyadic_real` inclusion family that
encloses `Real.pi`.

## Implementation notes

`π / 2` is computed as the zero of `cos` in `[1, 2]`.

The computation starts from a hard-coded starting point which equals `π / 2` up to 128 bits, and
iterates `x ↦ x + cos x`. For `x` in `[1, 2]`, `π / 2` is within `|cos x| ^ 3` of `x + cos x`,
so one step triples the number of correct bits.

## TODO

`arctan`-based formula of `π` could be faster up to medium precision, but requires a fast
computation of `arctan` first.
-/

public section

namespace Inclusion

namespace IntervalDyadicReal

open Inclusion.IntervalDyadicReal
open scoped Real

/--
An enclosure of `π / 2` by `x + cos x ± |cos x|³` from an approximation `x`, which is valid
for `x` within `1` of `π / 2`. As a result `x` is clamped into `[1, 2]` to ensure that the bound
is always valid (because calls to other extensions do not guarantee the width of their results).

The initial `x` is a hardcoded 128-bit constant that would provide 380 bits of precision for the
interval. Above `prec = 380`, `x` is the lower endpoint of the enclosure at precision
`prec / 3 + 2`. That endpoint has `prec / 3 + 2` correct bits, so that `|cos x|³` is below
`2 ^ (-prec - 4)`.

The cosine is within `2 ^ (-prec - 2)` at either end, so the enclosure before the final rounding
is within `2 ^ (-prec - 1)` (due to adding `|cos x|³`). After rounding, the result is within
at most `2 ^ (-prec)` of `π / 2`.
-/
@[expose]
def piDivTwo (prec : ℕ) : Interval Dyadic :=
  let x : Dyadic := max 1 <| min 2 <|
    if 380 < prec then (piDivTwo (prec / 3 + 2)).lb.unbotD 1
    else .ofIntWithPrec 534514292032483373929840186580935391650 128 -- OEIS A068425
  let C := cos (.singleton x) (prec + 2)
  let E := C.abs.pow 3
  roundOut (((Interval.singleton x).add C).add (.Icc E.neg.lb E.ub)) (prec + 1)

theorem piDivTwo_mem (prec : ℕ) : π / 2 ∈ piDivTwo prec := by
  rw [piDivTwo]
  extract_lets x C E
  have hx : x.toReal ∈ Interval.singleton x := Interval.mem_map_singleton x Dyadic.toReal
  have hC : Real.cos x.toReal ∈ C := cos_mem hx (prec + 2)
  have hd : π / 2 - (x.toReal + Real.cos x.toReal) ∈ Interval.Icc E.neg.lb E.ub := by
    have hE : |Real.cos x.toReal| ^ 3 ∈ E := pow_mem 3 (abs_mem hC)
    have hπ : |π / 2 - (x.toReal + Real.cos x.toReal)| ≤ |Real.cos x.toReal| ^ 3 := by
      have hx₁ : 1 ≤ x.toReal := by
        simpa [Dyadic.toReal] using Dyadic.toReal_le_toReal.mpr (le_max_left 1 _ : 1 ≤ x)
      have hx₂ : x.toReal ≤ 2 := by
        simpa using Dyadic.toReal_le_toReal.mpr (max_le one_le_two (min_le_left 2 _) : x ≤ 2)
      refine Real.abs_pi_div_two_sub_add_cos_le ?_
      linarith [abs_sub_le_of_le_of_le Real.one_le_pi_div_two Real.pi_div_two_le_two hx₁ hx₂]
    exact Interval.mem_Icc_of_mem_Icc (abs_le.mp hπ) (neg_mem hE) hE
  rw [← add_sub_cancel (x.toReal + Real.cos x.toReal) (π / 2)]
  exact roundOut_mem (add_mem (add_mem hx hC) hd) _

/-- An enclosure of `π` of width at most `2 ^ (-prec)`. -/
@[expose]
def pi (prec : ℕ) : Interval Dyadic :=
  (Interval.singleton 2).mul (piDivTwo (prec + 1))

@[inclusion_op interval_dyadic_real]
theorem pi_mem (prec : ℕ) : π ∈ pi prec := by
  simpa [pi, mul_div_cancel₀] using mul_mem (ofNat_mem 2) (piDivTwo_mem (prec + 1))

end IntervalDyadicReal

end Inclusion
