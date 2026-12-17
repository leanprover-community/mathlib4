/-
Copyright (c) 2026 Rao Xiaojia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rao Xiaojia
-/
module

public import Mathlib.Tactic.Inclusion.Extension.IntervalDyadicReal.Pi

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Sine enclosures for `interval_dyadic_real`

This file defines an inclusion operation for the `interval_dyadic_real` inclusion family that
encloses `Real.sin` using `Real.cos` and `Real.pi`.
-/

public section

namespace Inclusion

namespace IntervalDyadicReal
open Inclusion.IntervalDyadicReal

/-- The sine of an interval `I`, computed as `cos (π / 2 - I)`.

`π / 2` and the `cos` are both requested at precision `prec + 1`. This is sufficient to guarantee
the resulting interval for `sin` is at most `2 ^ (-prec)` wider than the true range of `Real.sin I`
at either end as `cos` is 1-Lipschitz.
-/
@[expose]
def sin (I : Interval Dyadic) (prec : ℕ) : Interval Dyadic :=
  if I.lb = 0 ∧ I.ub = 0 then I else cos ((piDivTwo (prec + 1)).sub I) (prec + 1)

@[inclusion_op interval_dyadic_real]
theorem sin_mem {x : ℝ} {I : Interval Dyadic} (hx : x ∈ I) (prec : ℕ) :
    Real.sin x ∈ sin I prec := by
  unfold sin
  split
  next h =>
    obtain ⟨lb, ub⟩ := I
    obtain ⟨rfl, rfl⟩ := h
    obtain ⟨h₁, h₂⟩ := (mem_mk_coe x 0 0).1 hx
    obtain rfl : x = 0 := le_antisymm (by simpa using h₂) (by simpa using h₁)
    simpa using hx
  · simpa [Real.cos_pi_div_two_sub] using
      cos_mem (sub_mem (piDivTwo_mem (prec + 1)) hx) (prec + 1)

end IntervalDyadicReal

end Inclusion
