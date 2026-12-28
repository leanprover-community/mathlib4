/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Covering.DensityTheorem
public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-!
# Vitali filter family on a space with a locally doubling measure

The filters of the family `VitaliFilterFamily.vitali μ` at `x` are nontrivial
if and only if `μ` is doubling at arbitrarily small scales near `x`.
In this file we prove that this is true for `μ`-a.e. `x`, where `μ` is any locally finite measure,
provided that the space admits *some* locally finite locally doubling measure `ν`
that is positive on nonempty open sets.

## Main definitions and results

* `HasLocDoublingMeasure X`: a typeclass saying that `X` admits a measure `ν` as above.
  We provide an instance for finite-dimensional real normed spaces.

* `VitaliFilterFamily.aeNeBot_vitali_of_isLocDoublingMeasure`:
  if `ν` is a measure as above, then `VitaliFilterFamily.vitali μ` satisfies `AENeBot`
  for any locally finite measure `μ`.

* An instance that deduces `(VitaliFilterFamily.vitali μ).AENeBot` from `HasLocDoublingMeasure X`.

## Sketch of proof

Let `N` be the set of points `x` such that the filter at `x` is trivial.
Then for `x ∈ N` and any `C`, we have `C * μ (closedBall x r) < μ (closedBall x (3 * r))`
for all sufficiently small `r > 0`.
Since `ν` is locally doubling, for a sufficiently large `C` this implies that
the ratio `μ (closedBall x r) / ν (closedBall x r)`
is at most half of the similar ratio for the radius `3 * r`.
Therefore, this ratio tends to zero along the sequence of radii `δ / 3 ^ n`.
Thus `μ N = 0` by `IsLocDoublingMeasure.outerMeasure_le_setLIntegral_liminfRatio_restrict`.
-/

public section

open Filter Metric MeasureTheory Set
open scoped ENNReal NNReal Topology

/-- A typeclass saying that a space admits a locally finite locally doubling measure
that is positive on nonempty open sets. -/
class HasLocDoublingMeasure (X : Type*) [PseudoMetricSpace X] [MeasurableSpace X] : Prop where
  exists_isLocDoublingMeasure (X) :
    ∃ ν : Measure X, IsLocallyFiniteMeasure ν ∧ IsLocDoublingMeasure ν ∧ ν.IsOpenPosMeasure

section

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- If `ν` is a locally finite locally doubling measure that is positive on nonempty open sets,
then `X` satisfies `HasLocDoublingMeasure X`.
This is not an instance, because Lean can't guess `ν`. -/
theorem HasLocDoublingMeasure.of_measure (ν : Measure X) [IsLocallyFiniteMeasure ν]
    [IsLocDoublingMeasure ν] [ν.IsOpenPosMeasure] : HasLocDoublingMeasure X :=
  ⟨ν, ‹_›, ‹_›, ‹_›⟩

instance (priority := 100) {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] : HasLocDoublingMeasure E :=
  .of_measure (Measure.addHaar : Measure E)

/-- Let `ν` be a locally doubling measure that is positive on nonempty open sets.
If `μ` is not doubling at arbitrarily small scales near `x`,
then the lower limit of `μ (closedBall x r) / ν (closedBall x r)` as `r → 0⁺` equals zero. -/
private theorem liminf_measure_div_closedBall_eq_zero {μ ν : Measure X} [IsLocallyFiniteMeasure μ]
    [IsLocDoublingMeasure ν] [ν.IsOpenPosMeasure] {x : X}
    (hx : ¬∃ C : ℝ≥0, ∃ᶠ r in 𝓝[>] 0, μ (closedBall x (3 * r)) ≤ C * μ (closedBall x r)) :
    liminf (fun r ↦ μ (closedBall x r) / ν (closedBall x r)) (𝓝[>] 0) = 0 := by
  obtain ⟨D, hD⟩ := IsLocDoublingMeasure.exists_measure_closedBall_le_mul ν x 3
  -- Without loss of generality, `D ≠ 0`.
  wlog hD₀ : D ≠ 0 generalizing D
  · refine this 1 (hD.mono fun r hr ↦ hr.trans ?_) one_ne_zero
    simp [not_not.1 hD₀]
  have hμx : ∀ᶠ r in 𝓝[>] 0,
      ((D * 2 : ℝ≥0) : ℝ≥0∞) * μ (closedBall x r) < μ (closedBall x (3 * r)) := by
    simpa using not_exists.1 hx (D * 2)
  have hfin : ∀ᶠ r in 𝓝[>] (0 : ℝ), μ (closedBall x r) < ∞ :=
    nhdsWithin_le_nhds <| (tendsto_closedBall_smallSets x).eventually (μ.finiteAt_nhds x).eventually
  obtain ⟨δ, hδ₀ : 0 < δ, hδ⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 ((hD.and hμx).and hfin)
  set q : ℝ → ℝ≥0∞ := fun r ↦ μ (closedBall x r) / ν (closedBall x r)
  have hstep : ∀ r ∈ Ioc 0 δ, q r ≤ 2⁻¹ * q (3 * r) := by
    intro r hr
    obtain ⟨⟨hνr, hμr⟩, -⟩ := hδ hr
    calc
      q r = 2⁻¹ * (2 * μ (closedBall x r) / ν (closedBall x r)) := by
        rw [mul_div_assoc, ← mul_assoc, ENNReal.inv_mul_cancel two_ne_zero ENNReal.ofNat_ne_top,
          one_mul]
      _ = 2⁻¹ * (D * (2 * μ (closedBall x r)) / (D * ν (closedBall x r))) := by
        rw [ENNReal.mul_div_mul_left _ _ (by simpa using hD₀) ENNReal.coe_ne_top]
      _ ≤ 2⁻¹ * q (3 * r) := by
        grw [ENNReal.div_le_div (by simpa [mul_assoc] using hμr.le) hνr]
  have hmem (n : ℕ) : δ / 3 ^ n ∈ Ioc 0 δ :=
    ⟨by positivity, div_le_self hδ₀.le (one_le_pow₀ (by norm_num))⟩
  have hq (n : ℕ) : q (δ / 3 ^ n) ≤ 2⁻¹ ^ n * q δ := by
    induction n with
    | zero => simp
    | succ n ihn =>
      calc
        q (δ / 3 ^ (n + 1)) ≤ 2⁻¹ * q (3 * (δ / 3 ^ (n + 1))) := hstep _ (hmem _)
        _ = 2⁻¹ * q (δ / 3 ^ n) := by congr 2; field
        _ ≤ 2⁻¹ ^ (n + 1) * q δ := by grw [ihn, pow_succ', mul_assoc]
  have hqδ : q δ ≠ ∞ :=
    ENNReal.div_ne_top (hδ ⟨hδ₀, le_rfl⟩).2.ne (measure_closedBall_pos ν x hδ₀).ne'
  have hlim : Tendsto (fun n : ℕ ↦ q (δ / 3 ^ n)) atTop (𝓝 0) := by
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ?_ (fun _ ↦ zero_le) hq
    simpa using ENNReal.Tendsto.mul_const
      (ENNReal.tendsto_pow_atTop_nhds_zero_of_lt_one ENNReal.one_half_lt_one) (.inr hqδ)
  have hδlim : Tendsto (fun n : ℕ ↦ δ / 3 ^ n) atTop (𝓝[>] 0) :=
    tendsto_nhdsWithin_iff.2 ⟨tendsto_const_nhds.div_atTop
      (tendsto_pow_atTop_atTop_of_one_lt (by norm_num)), .of_forall fun n ↦ (hmem n).1⟩
  refine nonpos_iff_eq_zero.1 ?_
  calc
    liminf q (𝓝[>] 0) ≤ liminf q (map (fun n : ℕ ↦ δ / 3 ^ n) atTop) :=
      liminf_le_liminf_of_le hδlim
    _ = 0 := hlim.liminf_eq

namespace VitaliFilterFamily

variable [SecondCountableTopology X] [BorelSpace X]

/-- If a second countable space admits a locally finite locally doubling measure `ν`
that is positive on nonempty open sets,
then for any locally finite measure `μ`, the filters `(VitaliFilterFamily.vitali μ).filterAt x`
are nontrivial for `μ`-a.e. `x`. -/
theorem aeNeBot_vitali_of_isLocDoublingMeasure (ν : Measure X) [IsLocallyFiniteMeasure ν]
    [IsLocDoublingMeasure ν] [ν.IsOpenPosMeasure] (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (vitali μ).AENeBot := by
  rw [aeNeBot_vitali_iff, ae_iff]
  set N : Set X :=
    {x | ¬∃ C : ℝ≥0, ∃ᶠ r in 𝓝[>] 0,
      μ (Metric.closedBall x (3 * r)) ≤ C * μ (Metric.closedBall x r)}
  have hN : ∀ x ∈ N,
      (VitaliFilterFamily.closedBall ν).liminfRatio
        (OuterMeasure.restrict N μ.toOuterMeasure) x ≤ 0 := by
    intro x hx
    rw [← liminf_measure_div_closedBall_eq_zero (ν := ν) hx, liminfRatio, filterAt_closedBall]
    change liminf _ (𝓝[>] 0) ≤ _
    refine liminf_le_liminf (.of_forall fun r ↦ ?_)
    dsimp only [Function.comp_apply]
    gcongr
    simpa [OuterMeasure.restrict_apply] using measure_mono inter_subset_left
  refine nonpos_iff_eq_zero.1 ?_
  calc
    μ N ≤ ∫⁻ x in N, (VitaliFilterFamily.closedBall ν).liminfRatio
          (OuterMeasure.restrict N μ.toOuterMeasure) x ∂ν :=
      IsLocDoublingMeasure.outerMeasure_le_setLIntegral_liminfRatio_restrict
        fun x hx ↦ (hN x hx).trans_lt ENNReal.zero_lt_top
    _ ≤ ∫⁻ _ in N, 0 ∂ν := setLIntegral_mono_ae aemeasurable_const (ae_of_all _ hN)
    _ = 0 := lintegral_zero

instance [HasLocDoublingMeasure X] (μ : Measure X) [IsLocallyFiniteMeasure μ] :
    (vitali μ).AENeBot :=
  let ⟨ν, _, _, _⟩ := HasLocDoublingMeasure.exists_isLocDoublingMeasure X
  aeNeBot_vitali_of_isLocDoublingMeasure ν μ

end VitaliFilterFamily

end
