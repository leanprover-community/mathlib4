/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Cos

import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Enclosures of `π` for interval_dyadic_real

This file defines an inclusion operation for the `interval_dyadic_real` inclusion family that
encloses `Real.pi`.

## Implementation notes

`π / 2` is computed as the zero of `cos` in `[1, 2]`.

The computation starts from a hard-coded starting point which equals `π / 2` up to 128 bits, and
iterates `x → x + cos x`. For `x` in `[1, 2]`,
`π / 2` is within `|cos x| ^ 3` of `x + cos x`, so one step triples the number of correct bits.

## TODO
`arctan`-based formula of `π` could be faster up to medium precision, but requires a fast
computation of `arctan` first.

This file is opt-in so that `dyadic_interval` doesn't import unnecessary theories.
-/

public section

namespace Inclusion

namespace IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- An enclosure of `π / 2` of width at most `2 ^ (-prec - 1)`, from the zero of `cos`.
The approximation `x` is clamped into `[1, 2]`, so the enclosure is valid
whatever `x` is. The constants are chosen as follows.
- `x` is the lower endpoint of the enclosure at precision `prec / 3 + 2`, so that `|cos x| ^ 3` is
  below `2 ^ (-prec - 7)`. That endpoint has `prec / 3 + 3` correct bits. Up to `prec = 377` this
  is at most `128`, and `x` is `π / 2` rounded down to `128` bits.
- The cosine has width at most `2 ^ (-prec - 3)`, so the enclosure before the final rounding is
  narrower than `2 ^ (-prec - 2)`.
-/
@[expose]
def piDivTwo (prec : ℕ) : Interval Dyadic :=
  let x : Dyadic := max 1 <| min 2 <|
    if 377 < prec then (piDivTwo (prec / 3 + 2)).lb.unbotD 1
    else .ofIntWithPrec 534514292032483373929840186580935391650 128
  let C := cos (.singleton x) (prec + 3)
  let E := C.abs.pow 3
  roundOut (((Interval.singleton x).add C).add ⟨E.neg.lb, E.ub⟩) (prec + 2)

theorem piDivTwo_mem (prec : ℕ) : Real.pi / 2 ∈ piDivTwo prec := by
  rw [piDivTwo]
  extract_lets x C E
  have hx : x.toReal ∈ Interval.singleton x := Interval.mem_map_singleton x Dyadic.toReal
  have hC : Real.cos x.toReal ∈ C := cos_mem hx (prec + 3)
  have hE : |Real.cos x.toReal| ^ 3 ∈ E := pow_mem 3 (abs_mem hC)
  have hπ : |Real.pi / 2 - (x.toReal + Real.cos x.toReal)| ≤ |Real.cos x.toReal| ^ 3 := by
    have hx₁ : 1 ≤ x.toReal := by
      simpa [Dyadic.toReal] using Dyadic.toReal_le_toReal.mpr (le_max_left 1 _ : 1 ≤ x)
    have hx₂ : x.toReal ≤ 2 := by
      simpa using Dyadic.toReal_le_toReal.mpr (max_le one_le_two (min_le_left 2 _) : x ≤ 2)
    exact Real.abs_pi_div_two_sub_add_cos_le
      (abs_le.mpr ⟨by linarith [Real.two_le_pi], by linarith [Real.pi_le_four]⟩)
  rw [← add_sub_cancel (x.toReal + Real.cos x.toReal) (Real.pi / 2)]
  exact roundOut_mem (add_mem (add_mem hx hC)
    (Interval.mem_Icc_of_le (neg_mem hE) (abs_le.mp hπ).1 (abs_le.mp hπ).2 hE)) _

/-- An enclosure of `π` of width at most `2 ^ (-prec)`. -/
@[expose]
def pi (prec : ℕ) : Interval Dyadic :=
  (Interval.singleton 2).mul (piDivTwo prec)

@[inclusion_op interval_dyadic_real]
theorem pi_mem (prec : ℕ) : Real.pi ∈ pi prec := by
  simpa [pi, mul_div_cancel₀] using mul_mem (ofNat_mem 2) (piDivTwo_mem prec)

end IntervalDyadicReal

end Inclusion
