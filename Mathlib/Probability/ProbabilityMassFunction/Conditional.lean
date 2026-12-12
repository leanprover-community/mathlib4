/-
Copyright (c) 2026 Jingyuan Li. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jingyuan Li
-/
module

public import Mathlib.Probability.ConditionalProbability
public import Mathlib.Probability.ProbabilityMassFunction.Constructions

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Conditioning probability mass functions

This file connects `PMF.filter` with the conditional measure `ProbabilityTheory.cond`: filtering a
probability mass function to a measurable set and renormalizing gives the measure conditioned on
that set.
-/

public section

namespace PMF

open MeasureTheory

variable {α : Type*} [MeasurableSpace α]

/-- Filtering a probability mass function to a measurable set `s` and renormalizing gives the
measure conditioned on `s`. -/
theorem toMeasure_filter (p : PMF α) {s : Set α} (hs : MeasurableSet s)
    (h : ∃ a ∈ s, a ∈ p.support) :
    (p.filter s h).toMeasure = ProbabilityTheory.cond p.toMeasure s := by
  ext t ht
  rw [toMeasure_apply _ ht, ProbabilityTheory.cond_apply hs, toMeasure_apply _ hs,
    toMeasure_apply _ (hs.inter ht), ← ENNReal.tsum_mul_left]
  refine tsum_congr fun a => ?_
  by_cases hat : a ∈ t <;> by_cases has : a ∈ s <;> simp [hat, has, mul_comm]

end PMF
