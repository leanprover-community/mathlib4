/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Basic
public import Mathlib.MeasureTheory.Measure.WithDensity

import Mathlib.MeasureTheory.Integral.Lebesgue.Countable

/-!
# Upper estimates on outer measures by lower Lebesgue integrals

Let `ρ` be an outer measure (or a measure) and let `μ` be a measure.
In this file we prove sufficient conditions for `ρ s ≤ ∫⁻ x in s, f x ∂μ`.

* `outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le`,
  `outerMeasure_le_setLIntegral_of_forall_apply_inter_preimage_Ico_le`:
  it suffices to check `ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)` for an a.e. measurable `f`;
* `outerMeasure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul`:
  `f` can be any function, and it suffices to check `ρ (toMeasurable μ s) ≤ b * μ s`
  for all `s` such that `f x < b` on `s`.

Each theorem has a `MeasureTheory.Measure` version,
with `outerMeasure_` in the name replaced by `measure_`.
-/

open Filter Set
open scoped Function ENNReal Topology

public section

namespace MeasureTheory

section OuterMeasure

variable {X : Type*} [MeasurableSpace X] {ρ : OuterMeasure X} {μ : Measure X}

/-- Let `ρ` be an outer measure and let `f` be an a.e. measurable function.
Suppose that `ρ (f ⁻¹' {0}) = 0`, `ρ (f ⁻¹' {∞}) = 0`, and
`ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)` for all `a < b < ∞`.
Then `ρ univ ≤ ∫⁻ x, f x ∂μ`.

The proof cuts the space into the sets `f ⁻¹' {0}`, `f ⁻¹' {∞}`, and
`f ⁻¹' Ico (c ^ n) (c ^ (n + 1))`, `n : ℤ`, for some `c > 1`, then lets `c` tend to `1`. -/
theorem outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le'
    {f : X → ℝ≥0∞} (hfm : AEMeasurable f μ) (h₀ : ρ (f ⁻¹' {0}) = 0) (hinf : ρ (f ⁻¹' {∞}) = 0)
    (hIco : ∀ a b, a < b → b ≠ ∞ → ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)) :
    ρ univ ≤ ∫⁻ x, f x ∂μ := by
  replace hIco : ∀ a b, b ≠ ∞ → ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b) := by
    intro a b hb
    by_cases! hab : a < b
    · exact hIco a b hab hb
    · simp [hab]
  -- It suffices to prove `ρ s ≤ c * ∫⁻ x in s, f x ∂μ` for `1 < c < ∞`.
  suffices ∀ c, 1 < c → c < ∞ → ρ univ ≤ c * ∫⁻ x, f x ∂μ by
    have := left_nhdsWithin_Ioo_neBot ENNReal.one_lt_top
    have hlim : Tendsto (fun t ↦ t * ∫⁻ x, f x ∂μ) (𝓝[Ioo 1 ∞] 1) (𝓝 (∫⁻ x, f x ∂μ)) := by
      simpa using (ENNReal.Tendsto.mul_const tendsto_id (.inl one_ne_zero)).mono_left
        nhdsWithin_le_nhds
    refine ge_of_tendsto hlim ?_
    filter_upwards [self_mem_nhdsWithin]
    simpa
  intro c hc₁ hc_inf
  -- We cut `s` into the pieces where `f = 0`, `f = ∞`, and `c ^ n ≤ f x < c ^ (n + 1)`, `n : ℤ`.
  set A : ℤ → Set X := fun n ↦ f ⁻¹' Ico (c ^ n) (c ^ (n + 1))
  have hAm n : NullMeasurableSet (A n) μ :=
    hfm.nullMeasurableSet_preimage measurableSet_Ico
  have hAd : Pairwise (Disjoint on A) := by
    refine pairwise_disjoint_on A |>.mpr fun i j hij ↦ .preimage _ ?_
    simp [ENNReal.zpow_le_of_le hc₁.le (Int.add_one_le_iff.mpr hij)]
  have hS : f ⁻¹' {0} ∪ f ⁻¹' {∞} ∪ ⋃ n, A n = univ := by
    simp_rw [A, ← preimage_iUnion, ← preimage_union,
      ← ENNReal.Ioo_zero_top_eq_iUnion_Ico_zpow hc₁ hc_inf.ne, union_assoc, ← insert_eq]
    simp
  have hAn n : ρ (A n) ≤ c * ∫⁻ x in A n, f x ∂μ := by
    grw [hIco _ _ (by finiteness), ← mul_le_setLIntegral_ae' (hAm n) <| .of_forall fun x hx ↦ hx.1]
    rw [← mul_assoc]
    gcongr
    simp (disch := first | positivity | finiteness) [ENNReal.zpow_add, mul_comm]
  calc
    ρ univ = ρ (f ⁻¹' {0} ∪ f ⁻¹' {∞} ∪ ⋃ n, A n) := by rw [hS]
    _ ≤ ∑' n, c * ∫⁻ x in A n, f x ∂μ := by
      grw [measure_union_le, measure_union_le, measure_iUnion_le, hAn]
      simp [*]
    _ = c * ∫⁻ x in ⋃ n, A n, f x ∂μ := by
      rw [ENNReal.tsum_mul_left, lintegral_iUnion₀ hAm hAd.aedisjoint]
    _ ≤ c * ∫⁻ x, f x ∂μ := by grw [setLIntegral_le_lintegral (⋃ n, A n)]

/-- Let `ρ` be an outer measure and let `f` be an a.e. measurable function.
Suppose that `μ` is finite at the filter `(𝓝 0).comap f` (e.g., `{x | f x = 0}` has finite measure),
`ρ (f ⁻¹' {∞}) = 0`, and `ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)` for all `a < b < ∞`.
Then `ρ univ ≤ ∫⁻ x, f x ∂μ`.

This is a version of `outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le'`
that does not assume `ρ (f ⁻¹' {0}) = 0`. -/
theorem outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le
    {f : X → ℝ≥0∞} (hfm : AEMeasurable f μ)
    (h₀ : μ.FiniteAtFilter ((𝓝 0).comap f)) (hinf : ρ (f ⁻¹' {∞}) = 0)
    (hIco : ∀ a b, a < b → b ≠ ∞ → ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)) :
    ρ univ ≤ ∫⁻ x, f x ∂μ := by
  refine outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le' hfm ?_ hinf hIco
  have hle : ∀ᶠ b in 𝓝[>] 0, ρ (f ⁻¹' {0}) ≤ b * μ (f ⁻¹' Iio b) := by
    filter_upwards [Ioo_mem_nhdsGT ENNReal.zero_lt_top] with b ⟨hb₀, hb_top⟩
    gconvert hIco 0 b hb₀ hb_top.ne
    · simpa
    · apply Ico_subset_Iio_self
  have ht : Tendsto (μ ∘ (f ⁻¹' Iio ·)) (𝓝[>] 0) (𝓝 (μ (f ⁻¹' {0}))) := by
    convert tendsto_measure_biInter_gt _ _ _ <;> try infer_instance
    · ext
      simp [forall_gt_iff_le]
    · refine fun b hb ↦ hfm.nullMeasurableSet_preimage measurableSet_Iio
    · intro b c _ hbc
      grw [hbc]
    · simpa [lt_top_iff_ne_top] using h₀.exists_mem_basis (ENNReal.nhds_zero_basis.comap f)
  have hμ₀ : μ (f ⁻¹' {0}) < ∞ := by
    rcases h₀.exists_mem_basis ((basis_sets _).comap f) with ⟨U, hU₀, hμU⟩
    gconvert hμU
    simpa using mem_of_mem_nhds hU₀
  simpa using ge_of_tendsto
    (ENNReal.Tendsto.mul (tendsto_nhdsWithin_of_tendsto_nhds tendsto_id) (.inr hμ₀.ne) ht (by simp))
    hle

/-- Let `ρ` be an outer measure, let `s` be a set of finite measure `μ`,
and let `f` be a function that is a.e. measurable on `s`.
Suppose that `ρ (s ∩ f ⁻¹' {∞}) = 0` and `ρ (s ∩ f ⁻¹' Ico a b) ≤ b * μ (s ∩ f ⁻¹' Ico a b)`
for all `a < b < ∞`. Then `ρ s ≤ ∫⁻ x in s, f x ∂μ`. -/
theorem outerMeasure_le_setLIntegral_of_forall_apply_inter_preimage_Ico_le
    {f : X → ℝ≥0∞} {s : Set X} (hfm : AEMeasurable f (μ.restrict s))
    (hμs : μ s ≠ ∞) (hinf : ρ (s ∩ f ⁻¹' {∞}) = 0)
    (hIco : ∀ a b, a < b → b ≠ ∞ → ρ (s ∩ f ⁻¹' Ico a b) ≤ b * μ (s ∩ f ⁻¹' Ico a b)) :
    ρ s ≤ ∫⁻ x in s, f x ∂μ :=
  calc
    ρ s = ρ.restrict s univ := by simp
    _ ≤ ∫⁻ x in s, f x ∂μ := by
      apply outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le hfm
      · refine ⟨univ, univ_mem, ?_⟩
        simp [hμs.lt_top]
      · simpa [inter_comm] using hinf
      · grw [← μ.le_restrict_apply]
        simpa [inter_comm] using hIco

/-- Let `ρ` be an outer measure
that is absolutely continuous with respect to a σ-finite measure `μ`.
Let `f : X → ℝ≥0∞` be a function such that `ρ (toMeasurable μ s) ≤ b * μ s`
for all `b < ∞` and all sets `s` such that `f x < b` for all `x ∈ s`.
Then `ρ s ≤ ∫⁻ x in s, f x ∂μ` for any set `s`.

Note that neither `f` nor `s` are assumed to be measurable.

See also `outerMeasure_le_withDensity_of_forall_mapsTo_Iio_apply_le_mul`.
-/
theorem outerMeasure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hρ : ∀ ⦃s⦄, μ s = 0 → ρ s = 0)
    (hle : ∀ b, b < ∞ → ∀ s, MapsTo f s (Iio b) → ρ (toMeasurable μ s) ≤ b * μ s) (s : Set X) :
    ρ s ≤ ∫⁻ x in s, f x ∂μ := by
  /- Replace `f` with a measurable function `g ≤ f` having the same integrals over all sets,
  then apply `outerMeasure_le_setLIntegral_of_forall_apply_inter_preimage_Ico_le` to `g`. -/
  refine outerMeasure_le_lintegral_of_measurable_of_measure_ne_top (ν := μ)
    (fun s hsm hμs ↦ ?_) s
  by_cases! hfμ : ∫⁻ x in s, f x ∂μ = ∞
  · simp [hfμ]
  rcases exists_measurable_le_forall_setLIntegral_eq μ f with ⟨g, hgm, hg_le, hg_int⟩
  rw [hg_int] at *
  apply outerMeasure_le_setLIntegral_of_forall_apply_inter_preimage_Ico_le hgm.aemeasurable hμs
  · apply hρ
    rw [inter_comm, ← Measure.restrict_apply (by measurability)]
    simpa [ae_iff, Set.preimage] using ae_lt_top hgm hfμ
  · intro a b hab hb
    set t := s ∩ f ⁻¹' Iio b ∩ g ⁻¹' Ico a b
    trans ρ (toMeasurable μ t)
    · refine measure_mono_ae <| ae_subset.mpr <| hρ ?_
      apply measure_eq_zero_of_setLIntegral_le_of_ae_lt (f := g) (g := Function.const X b)
      · measurability
      · gconvert hfμ
        rw [Set.sdiff_eq]
        order
      · rw [ae_restrict_iff (by measurability)]
        simp +contextual
      · rw [← hg_int]
        refine setLIntegral_mono' (by measurability) ?_
        grw [← subset_toMeasurable]
        simp +contextual [t, not_le_of_gt]
    · grw [hle b hb.lt_top]
      · gcongr
        order
      · exact fun x hx ↦ hx.1.2

/-- Let `ρ` be an outer measure
that is absolutely continuous with respect to a σ-finite measure `μ`.
Let `f : X → ℝ≥0∞` be a function such that `ρ (toMeasurable μ s) ≤ b * μ s`
for all `b < ∞` and all sets `s` such that `f x < b` for all `x ∈ s`.
Then `ρ` is bounded by the outer measure corresponding to `μ.withDensity f`.

See also `outerMeasure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul`. -/
theorem outerMeasure_le_withDensity_of_forall_mapsTo_Iio_apply_le_mul [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hρ : ∀ ⦃s⦄, μ s = 0 → ρ s = 0)
    (hle : ∀ b, b < ∞ → ∀ s, MapsTo f s (Iio b) → ρ (toMeasurable μ s) ≤ b * μ s) :
    ρ ≤ (μ.withDensity f).toOuterMeasure := fun s ↦ by
  rw [Measure.coe_toOuterMeasure, withDensity_apply']
  exact outerMeasure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul hρ hle s

end OuterMeasure

section Measure

variable {X : Type*} {mX : MeasurableSpace X} {ρ μ : Measure X}

/-- `Measure` version of `outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le'`. -/
theorem measure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le'
    {f : X → ℝ≥0∞} (hfm : AEMeasurable f μ) (h₀ : ρ (f ⁻¹' {0}) = 0) (hinf : ρ (f ⁻¹' {∞}) = 0)
    (hIco : ∀ a b, a < b → b ≠ ∞ → ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)) :
    ρ univ ≤ ∫⁻ x, f x ∂μ :=
  outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le' (ρ := ρ.toOuterMeasure)
    hfm h₀ hinf hIco

/-- `Measure` version of `outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le`. -/
theorem measure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le
    {f : X → ℝ≥0∞} (hfm : AEMeasurable f μ)
    (h₀ : μ.FiniteAtFilter ((𝓝 0).comap f)) (hinf : ρ (f ⁻¹' {∞}) = 0)
    (hIco : ∀ a b, a < b → b ≠ ∞ → ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)) :
    ρ univ ≤ ∫⁻ x, f x ∂μ :=
  outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le (ρ := ρ.toOuterMeasure)
    hfm h₀ hinf hIco

/-- `Measure` version of `outerMeasure_le_setLIntegral_of_forall_apply_inter_preimage_Ico_le`. -/
theorem measure_le_setLIntegral_of_forall_apply_inter_preimage_Ico_le
    {f : X → ℝ≥0∞} {s : Set X} (hfm : AEMeasurable f (μ.restrict s))
    (hμs : μ s ≠ ∞) (hinf : ρ (s ∩ f ⁻¹' {∞}) = 0)
    (hIco : ∀ a b, a < b → b ≠ ∞ → ρ (s ∩ f ⁻¹' Ico a b) ≤ b * μ (s ∩ f ⁻¹' Ico a b)) :
    ρ s ≤ ∫⁻ x in s, f x ∂μ :=
  outerMeasure_le_setLIntegral_of_forall_apply_inter_preimage_Ico_le (ρ := ρ.toOuterMeasure)
    hfm hμs hinf hIco

/-- `Measure` version of `outerMeasure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul`. -/
theorem measure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hρ : ρ ≪ μ)
    (hle : ∀ b, b < ∞ → ∀ s, MapsTo f s (Iio b) → ρ (toMeasurable μ s) ≤ b * μ s) (s : Set X) :
    ρ s ≤ ∫⁻ x in s, f x ∂μ :=
  outerMeasure_le_setLIntegral_of_forall_mapsTo_Iio_apply_le_mul (ρ := ρ.toOuterMeasure) hρ hle s

/-- `Measure` version of `outerMeasure_le_withDensity_of_forall_mapsTo_Iio_apply_le_mul`. -/
theorem measure_le_withDensity_of_forall_mapsTo_Iio_apply_le_mul [SigmaFinite μ]
    {f : X → ℝ≥0∞} (hρ : ρ ≪ μ)
    (hle : ∀ b, b < ∞ → ∀ s, MapsTo f s (Iio b) → ρ (toMeasurable μ s) ≤ b * μ s) :
    ρ ≤ μ.withDensity f :=
  Measure.toOuterMeasure_le.1 <|
    outerMeasure_le_withDensity_of_forall_mapsTo_Iio_apply_le_mul hρ hle

end Measure

end MeasureTheory
