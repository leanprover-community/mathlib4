/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Covering.Differentiation

/-!
# Covering null sets by closed balls of small total measure

In this file we define a typeclass `MeasureTheory.Measure.ClosedBallCoveringMeasure μ` saying that
any `μ`-null set `s` can be covered by countably many closed balls centered at the points of `s`
such that the sum of their measures is arbitrarily small.
Moreover, one can restrict the set of allowed radii at each point `x`
to any set `f x` that accumulates at `0`.

In contrast to Vitali families, which provide coverings of *almost all* points of a set,
this property gives a covering of *all* points of a null set.
This makes it possible to prove that an outer measure `ρ` vanishes on `μ`-null sets,
if we can estimate `ρ` on small closed balls in terms of `μ`.

## Main definitions and results

* `MeasureTheory.Measure.ClosedBallCoveringMeasure`: the typeclass.
* `MeasureTheory.Measure.exists_closedBall_covering_tsum_measure_le_of_measure_eq_zero`:
  the covering property.
* `MeasureTheory.Measure.outerMeasure_null_of_null_of_forall_exists_le_mul`:
  let `s` be a `μ`-null set.
  If for each `x ∈ s` there exists a constant `C` such that
  `ρ (s ∩ closedBall x r) ≤ C * μ (closedBall x r)` for arbitrarily small `r > 0`, then `ρ s = 0`.
* `MeasureTheory.Measure.outerMeasure_restrict_null_of_null_of_forall_exists_le_mul`:
  if `s` is any set that satisfies the assumption above,
  then the restriction of `ρ` to `s` vanishes on `μ`-null sets.

* `VitaliFilterFamily.outerMeasure_le_setLIntegral_liminfRatio_restrict`:
  if `v` is a Vitali filter family that consists of closed balls centered at `x` for all `x ∈ s`
  and the lower limit of the ratio `ρ (s ∩ a) / μ a` along `v.filterAt x` is finite
  for *all* `x ∈ s`, then `ρ s` is at most the lower Lebesgue integral of this limit over `s`.
  We do not assume that `ρ` vanishes on `μ`-null sets.

We prove instances in other files:

* for a measure in a space with the Besicovitch covering property,
  see `Mathlib/MeasureTheory/Covering/Besicovitch.lean`;
* for a locally doubling measure, see `Mathlib/MeasureTheory/Covering/DensityTheorem.lean`.
-/

public section

open Set Filter Metric
open scoped ENNReal NNReal Topology

namespace MeasureTheory.Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X]

/-- We say that a measure `μ` on a metric space has the *closed ball covering property*,
if for any `μ`-null set `s`, for any `ε > 0`, and for any family of sets `f x` accumulating at `0`,
there exists a countable set of points `t ⊆ s` and radii `r x ∈ f x`
such that the closed balls `closedBall x (r x)`, `x ∈ t`, cover `s`,
and the sum of their measures is at most `ε`.

This property holds for outer regular measures in spaces with the Besicovitch covering property
(e.g., finite-dimensional real normed spaces), and for outer regular locally doubling measures. -/
class ClosedBallCoveringMeasure (μ : Measure X) : Prop where
  exists_covering' {ε : ℝ≥0∞} (hε : ε ≠ 0) (f : X → Set ℝ) {s : Set X} (hμs : μ s = 0)
    (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty) :
    ∃ (t : Set X) (r : X → ℝ), t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, r x ∈ f x) ∧
      s ⊆ ⋃ x ∈ t, closedBall x (r x) ∧ ∑' x : t, μ (closedBall x (r x)) ≤ ε

variable (μ : Measure X) [ClosedBallCoveringMeasure μ]

/-- If `μ` has the closed ball covering property,
then any `μ`-null set `s` can be covered with closed balls centered at the points of `s`
whose measures add up to at most `ε`, for any positive `ε`.
This works even if one restricts the set of allowed radii around a point `x` to a set `f x`
which accumulates at `0`. -/
theorem exists_closedBall_covering_tsum_measure_le_of_measure_eq_zero {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (f : X → Set ℝ) {s : Set X} (hμs : μ s = 0)
    (hf : ∀ x ∈ s, ∀ δ > 0, (f x ∩ Ioo 0 δ).Nonempty) :
    ∃ (t : Set X) (r : X → ℝ), t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, r x ∈ f x) ∧
      s ⊆ ⋃ x ∈ t, closedBall x (r x) ∧ ∑' x : t, μ (closedBall x (r x)) ≤ ε :=
  ClosedBallCoveringMeasure.exists_covering' hε f hμs hf

variable {μ} {ρ : OuterMeasure X} {s : Set X}

/-- Let `μ` be a measure with the closed ball covering property, let `ρ` be an outer measure.
Let `s` be a `μ`-null set.
Suppose that for each `x ∈ s` there exists a constant `C` such that the inequality
`ρ (s ∩ closedBall x r) ≤ C * μ (closedBall x r)` holds for arbitrarily small `r > 0`.
Then `s` is a `ρ`-null set. -/
theorem outerMeasure_null_of_null_of_forall_exists_le_mul (hs : μ s = 0)
    (h : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ᶠ r in 𝓝[>] 0, ρ (s ∩ closedBall x r) ≤ C * μ (closedBall x r)) :
    ρ s = 0 := by
  -- Split `s` into countably many sets such that the inequality holds with a constant `C = n`.
  set t : ℕ → Set X := fun n ↦
    {x ∈ s | ∃ᶠ r in 𝓝[>] 0, ρ (s ∩ closedBall x r) ≤ n * μ (closedBall x r)}
  have hst : s ⊆ ⋃ n, t n := fun x hx ↦ by
    rcases h x hx with ⟨C, hC⟩
    rcases exists_nat_ge C with ⟨n, hn⟩
    refine mem_iUnion.2 ⟨n, hx, hC.mono fun r hr ↦ hr.trans ?_⟩
    gcongr
    exact_mod_cast hn
  refine measure_mono_null hst <| measure_iUnion_null fun n ↦ ?_
  -- It suffices to show that `ρ (t n) ≤ n * ε` for any positive `ε`.
  suffices ∀ ε : ℝ≥0∞, ε ≠ 0 → ρ (t n) ≤ n * ε by
    have H : Tendsto (fun ε : ℝ≥0∞ ↦ n * ε) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto id (𝓝[>] (0 : ℝ≥0∞)) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
      simpa using ENNReal.Tendsto.const_mul this (.inr (ENNReal.natCast_ne_top n))
    refine nonpos_iff_eq_zero.1 <| ge_of_tendsto H ?_
    filter_upwards [self_mem_nhdsWithin] with ε hε using this ε hε.ne'
  intro ε hε
  obtain ⟨u, r, huc, hut, hr, htr, hsum⟩ :=
    exists_closedBall_covering_tsum_measure_le_of_measure_eq_zero μ hε
      (fun x ↦ {r | ρ (s ∩ closedBall x r) ≤ n * μ (closedBall x r)})
      (measure_mono_null (sep_subset _ _) hs : μ (t n) = 0) fun x hx δ hδ ↦
        (hx.2.and_eventually (Ioo_mem_nhdsGT hδ)).exists
  have := huc.to_subtype
  calc ρ (t n)
    _ ≤ ρ (⋃ x : u, s ∩ closedBall x (r x)) := by
      rw [← inter_iUnion, iUnion_coe_set]
      exact measure_mono <| subset_inter (sep_subset _ _) htr
    _ ≤ ∑' x : u, ρ (s ∩ closedBall x (r x)) := measure_iUnion_le _
    _ ≤ ∑' x : u, n * μ (closedBall x (r x)) := tsum_le_tsum fun x ↦ hr x x.property
    _ ≤ n * ε := by grw [ENNReal.tsum_mul_left, hsum]

/-- Let `μ` be a measure with the closed ball covering property, let `ρ` be an outer measure.
Suppose that for each `x ∈ s` there exists a constant `C` such that the inequality
`ρ (s ∩ closedBall x r) ≤ C * μ (closedBall x r)` holds for arbitrarily small `r > 0`.
Then `ρ (s ∩ t) = 0` for any `μ`-null set `t`. -/
theorem outerMeasure_inter_null_of_null_of_forall_exists_le_mul
    (h : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ᶠ r in 𝓝[>] 0, ρ (s ∩ closedBall x r) ≤ C * μ (closedBall x r))
    {t : Set X} (ht : μ t = 0) : ρ (s ∩ t) = 0 := by
  refine outerMeasure_null_of_null_of_forall_exists_le_mul (measure_mono_null inter_subset_right ht)
    fun x hx ↦ (h x hx.1).imp fun C hC ↦ hC.mono fun r hr ↦ hr.trans' ?_
  gcongr
  exact inter_subset_left

/-- Let `μ` be a measure with the closed ball covering property, let `ρ` be an outer measure.
Suppose that for each `x ∈ s` there exists a constant `C` such that the inequality
`ρ (s ∩ closedBall x r) ≤ C * μ (closedBall x r)` holds for arbitrarily small `r > 0`.
Then the restriction of `ρ` to `s` vanishes on `μ`-null sets. -/
theorem outerMeasure_restrict_null_of_null_of_forall_exists_le_mul
    (h : ∀ x ∈ s, ∃ C : ℝ≥0, ∃ᶠ r in 𝓝[>] 0, ρ (s ∩ closedBall x r) ≤ C * μ (closedBall x r))
    ⦃t : Set X⦄ (ht : μ t = 0) : OuterMeasure.restrict s ρ t = 0 := by
  rw [OuterMeasure.restrict_apply, inter_comm]
  exact outerMeasure_inter_null_of_null_of_forall_exists_le_mul h ht

end MeasureTheory.Measure

namespace VitaliFilterFamily

open MeasureTheory Measure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] {μ : Measure X}
  [ClosedBallCoveringMeasure μ] (v : VitaliFilterFamily μ) {ρ : OuterMeasure X} {s : Set X}

/-- Let `v` be a Vitali filter family that consists of closed balls centered at `x`
for all `x ∈ s`. Let `ρ` be an outer measure.
If the lower limit of the ratio `ρ (s ∩ a) / μ a` along `v.filterAt x` is finite for all `x ∈ s`,
then the restriction of `ρ` to `s` vanishes on `μ`-null sets. -/
-- The assumption `hv` is important: consider `μ = volume` and `ρ = dirac 0` on the real line,
-- and let `s = {0}`. The intervals that do not contain zero show that the lower limit at zero
-- along `VitaliFilterFamily.vitali μ` is equal to zero, but `ρ s = 1` and `μ s = 0`.
theorem outerMeasure_restrict_null_of_null_of_liminfRatio_lt_top
    (hv : ∀ x ∈ s, v.filterAt x ≤ (𝓝[>] 0).map (closedBall x))
    (h : ∀ x ∈ s, v.liminfRatio (OuterMeasure.restrict s ρ) x < ∞) ⦃t : Set X⦄ (ht : μ t = 0) :
    OuterMeasure.restrict s ρ t = 0 := by
  refine outerMeasure_restrict_null_of_null_of_forall_exists_le_mul (fun x hx ↦ ?_) ht
  obtain ⟨C, hC, -⟩ := ENNReal.lt_iff_exists_nnreal_btwn.1 (h x hx)
  refine ⟨C, ?_⟩
  have := (v.frequently_le_mul_of_liminfRatio_lt ENNReal.coe_ne_top hC).filter_mono (hv x hx)
  simpa [frequently_map, inter_comm] using this

/-- Let `v` be a Vitali filter family that consists of closed balls centered at `x`
for all `x ∈ s`. Let `ρ` be an outer measure.
If the lower limit of the ratio `ρ (s ∩ a) / μ a` along `v.filterAt x` is finite for all `x ∈ s`,
then `ρ s` is at most the lower Lebesgue integral of this limit over `s`.

In contrast to `VitaliFilterFamily.outerMeasure_le_lintegral_liminfRatio`,
we do not assume that `ρ` vanishes on `μ`-null sets.

See `Besicovitch.outerMeasure_le_setLIntegral_liminfRatio_restrict`
and `IsLocDoublingMeasure.outerMeasure_le_setLIntegral_liminfRatio_restrict`
for versions about specific families. -/
theorem outerMeasure_le_setLIntegral_liminfRatio_restrict [SigmaFinite μ] [μ.OuterRegular]
    (hv : ∀ x ∈ s, v.filterAt x ≤ (𝓝[>] 0).map (closedBall x))
    (h : ∀ x ∈ s, v.liminfRatio (OuterMeasure.restrict s ρ) x < ∞) :
    ρ s ≤ ∫⁻ x in s, v.liminfRatio (OuterMeasure.restrict s ρ) x ∂μ := by
  simpa using v.outerMeasure_le_lintegral_liminfRatio
    (v.outerMeasure_restrict_null_of_null_of_liminfRatio_lt_top hv h) s

end VitaliFilterFamily
