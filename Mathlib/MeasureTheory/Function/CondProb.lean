/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.MeasureTheory.Measure.Decomposition.Lebesgue

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym
import Mathlib.Probability.Notation

/-! # Conditional probability given a σ-algebra

We define the conditional probability of an arbitrary set `s : Set Ω` given a σ-algebra `mΩ`.
Let `P : Measure[mΩ₀] Ω` and let `mΩ` be a sub-σ-algebra of `mΩ₀` (meaning `hm : mΩ ≤ mΩ₀`).
If `P.trim hm` is σ-finite, the conditional probability `P⸨s | mΩ⸩` of `s` given `mΩ` is the
`mΩ`-measurable function such that for every `mΩ`-measurable set `t`,
`∫⁻ ω in t, P⸨s | mΩ⸩ ω ∂P = P (t ∩ s)` (see `setLIntegral_condProb`).
This is unique up to `P`-ae equality (see `ae_eq_condProb`).

## Main definitions

* `condProb` : conditional probability of `s` with respect to `mΩ`.
* `setLIntegral_condProb` – For any `mΩ`-measurable set `t`,
  `∫⁻ ω in t, P⸨s | mΩ⸩ ω ∂P = P (t ∩ s)`.
* `ae_eq_condProb` – the conditional probability is characterized by its (Lebesgue)
  integral on `mΩ`-measurable sets up to `P`-ae equality.

## Notation

For a measure `P : Measure[mΩ₀] Ω`, and another `mΩ : MeasurableSpace Ω`, we define the notation:

* `P⸨s | mΩ⸩ = condProb mΩ P s`

## Design decisions

`P⸨s | mΩ⸩` is assigned the junk value `0` when either `¬ mΩ ≤ mΩ₀` (`mΩ` is not a sub-σ-algebra)
or `hm : mΩ ≤ mΩ₀` but `¬ SigmaFinite (P.trim hm)` (the latter never holds when `P` is a
probability measure). When neither of these holds, in some sense the "user definition" of
`P⸨s | mΩ⸩` should be considered "the" measurable function which satisfies `setLIntegral_condProb`
(which is proven unique up to `P`-ae measurable equality in `ae_eq_condProb`). However for
(potential) convenience the actual definition assigns `P⸨s | mΩ⸩ := s.indicator 1` in the case when
`s` is `mΩ`-measurable (which can be invoked using `condProb_of_measurableSet`).

Note we do not use the common definition `P⸨s | mΩ⸩ := P⁻[s.indicator 1|mΩ]` since we want
for Probability measures `P`, `P⸨s | ⊥⸩ = fun _ ↦ P s` unconditionally (see `condProb_bot`),
but the above definition would only guarantee this for `P` null-measurable sets.
-/

public section

open Set
open scoped ENNReal Function ProbabilityTheory

namespace MeasureTheory

variable {Ω : Type*} {mΩ₀ mΩ : MeasurableSpace Ω} {P : Measure[mΩ₀] Ω} {s t : Set Ω}
  {f : Ω → ℝ≥0∞}

open scoped Classical in
/--
The conditional probability `P⸨s | mΩ⸩` of `s` given `mΩ`.

It is defined as `0` if either `¬ mΩ ≤ mΩ₀` or `hm : mΩ ≤ mΩ₀` but `¬ SigmaFinite (P.trim hm)`.

One should typically not use the definition directly.
-/
noncomputable def condProb (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    Ω → ℝ≥0∞ :=
  if hm : mΩ ≤ mΩ₀ then
    if SigmaFinite (P.trim hm) then
      if MeasurableSet[mΩ] s then s.indicator 1 else
        ∂((P.restrict s).trim hm)/∂(P.trim hm)
    else 0
  else 0

@[inherit_doc MeasureTheory.condProb]
scoped macro:max P:term noWs "⸨" s:term " | " mΩ:term "⸩" : term =>
  `(MeasureTheory.condProb $mΩ $P $s)

/-- Unexpander for the conditional probability notation `P⸨s | mΩ⸩`. -/
@[app_unexpander MeasureTheory.condProb]
meta def condProbUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $mΩ $P $s) => `($P⸨$s | $mΩ⸩)
  | _ => throw ()

/-- info: P⸨s | mΩ⸩ : Ω → ℝ≥0∞ -/
#guard_msgs in
#check P⸨s | mΩ⸩
/-- info: P⸨s | mΩ⸩ sorry : ℝ≥0∞ -/
#guard_msgs in
#check P⸨s | mΩ⸩ (sorry : Ω)

theorem condProb_of_not_le (hm_not : ¬mΩ ≤ mΩ₀) (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    P⸨s | mΩ⸩ = 0 := by
  rw [condProb, dite_eq_right hm_not]

theorem condProb_of_not_sigmaFinite (hm : mΩ ≤ mΩ₀) (hσ_not : ¬SigmaFinite (P.trim hm))
    (s : Set Ω) : P⸨s | mΩ⸩ = 0 := by simp [condProb, dite_eq_left hm, hσ_not]

theorem condProb_eq_zero_or_sigmaFinite (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) :
    (∀ s, P⸨s | mΩ⸩ = 0) ∨ ∃ hm : mΩ ≤ mΩ₀, SigmaFinite (P.trim hm) := by
  grind [condProb_of_not_le, condProb_of_not_sigmaFinite]

theorem condProb_of_measurableSet (hm : mΩ ≤ mΩ₀) (P : Measure[mΩ₀] Ω)
    [hσ : SigmaFinite (P.trim hm)] (hs : MeasurableSet[mΩ] s) : P⸨s | mΩ⸩ = s.indicator 1 := by
  simp [condProb, hm, hσ, hs]

theorem condProb_of_not_sub_sigma_measurableSet (hm : mΩ ≤ mΩ₀) (P : Measure[mΩ₀] Ω)
    [hσ : SigmaFinite (P.trim hm)] (hs : ¬MeasurableSet[mΩ] s) :
    P⸨s | mΩ⸩ = ∂((P.restrict s).trim hm)/∂(P.trim hm) := by
  simp [condProb, hm, hσ, hs]

@[fun_prop]
theorem measurable_condProb (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    Measurable[mΩ] P⸨s | mΩ⸩ := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, measurable_zero]
  by_cases hs : MeasurableSet[mΩ] s
  · simp [condProb_of_measurableSet hm _ hs, measurable_one.indicator hs]
  simp [condProb_of_not_sub_sigma_measurableSet hm _ hs, Measure.measurable_rnDeriv]

@[fun_prop]
theorem measurable_condProb' (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    Measurable[mΩ₀] P⸨s | mΩ⸩ := by
  by_cases hm : mΩ ≤ mΩ₀
  · exact (measurable_condProb _ _ _).mono hm le_rfl
  · simp [condProb_of_not_le hm, measurable_zero]

@[simp]
theorem condProb_empty (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) : P⸨∅ | mΩ⸩ = 0 := by
  simp [condProb, ← Pi.zero_def]

variable (hm : mΩ ≤ mΩ₀)

@[simp]
theorem condProb_univ (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)] : P⸨univ | mΩ⸩ = 1 := by
  simp [condProb_of_measurableSet hm P .univ]

theorem withDensity_condProb (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)] (s : Set Ω) :
    (P.trim hm).withDensity P⸨s | mΩ⸩ = (P.restrict s).trim hm := by
  by_cases hs : MeasurableSet[mΩ] s
  · rw [condProb_of_measurableSet hm P hs, withDensity_indicator_one hs, restrict_trim hm P hs]
  have h : (P.restrict s).trim hm ≪ P.trim hm := Measure.absolutelyContinuous_restrict.trim hm
  have := sfinite_of_absolutelyContinuous h
  rw [condProb_of_not_sub_sigma_measurableSet hm P hs, Measure.withDensity_rnDeriv_eq _ _ h]

theorem condProb_ae_eq_rnDeriv (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)] (s : Set Ω) :
    P⸨s | mΩ⸩ =ᵐ[P.trim hm] ∂((P.restrict s).trim hm)/∂(P.trim hm) := by
  grw [← withDensity_condProb hm P s, Measure.rnDeriv_withDensity _ (measurable_condProb _ _ _)]

theorem setLIntegral_condProb_trim (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)]
    (s : Set Ω) (ht : MeasurableSet[mΩ] t) :
    ∫⁻ ω in t, P⸨s | mΩ⸩ ω ∂P.trim hm = P (t ∩ s) := by
  rw [← withDensity_apply _ ht, withDensity_condProb, trim_measurableSet_eq hm ht,
    Measure.restrict_apply (hm _ ht)]

/--
The (Lebesgue) integral of the conditional probability `P⸨s | mΩ⸩` over an `mΩ`-measurable set
`t` is equal to `P(t ∩ s)`
-/
theorem setLIntegral_condProb (P : Measure[mΩ₀] Ω) [hσ : SigmaFinite (P.trim hm)]
    (s : Set Ω) (ht : MeasurableSet[mΩ] t) :
    ∫⁻ ω in t, P⸨s | mΩ⸩ ω ∂P = P (t ∩ s) := by
  rw [← setLIntegral_trim hm (measurable_condProb _ _ _) ht, setLIntegral_condProb_trim hm P s ht]

theorem setLIntegral_condProb_mul [SigmaFinite (P.trim hm)] (s : Set Ω)
    (hf : Measurable[mΩ] f) (ht : MeasurableSet[mΩ] t) :
    ∫⁻ ω in t, P⸨s | mΩ⸩ ω * f ω ∂P = ∫⁻ ω in t ∩ s, f ω ∂P := by
  rw [← Pi.mul_def, ← setLIntegral_trim hm (by fun_prop) ht,
    ← setLIntegral_withDensity_eq_setLIntegral_mul _ (by fun_prop) hf ht,
    withDensity_condProb, setLIntegral_trim hm hf ht, Measure.restrict_restrict (hm _ ht)]

theorem lintegral_condProb (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)] (s : Set Ω) :
    ∫⁻ ω, P⸨s | mΩ⸩ ω ∂P = P s := by
  simpa using setLIntegral_condProb hm P s MeasurableSet.univ

theorem condProb_ae_eq_zero_iff [SigmaFinite (P.trim hm)] :
    P⸨s | mΩ⸩ =ᵐ[P] 0 ↔ P s = 0 := by
  rw [← lintegral_eq_zero_iff (by fun_prop), lintegral_condProb]

theorem condProb_le_of_forall_setLIntegral_le_trim
    (h : ∀ t, MeasurableSet[mΩ] t → P t < ∞ → P (t ∩ s) ≤ ∫⁻ ω in t, f ω ∂P.trim hm) :
    P⸨s | mΩ⸩ ≤ᵐ[P.trim hm] f := by
  by_cases hσ : SigmaFinite (P.trim hm)
  · apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (by fun_prop)
    intro t ht hfin
    rw [setLIntegral_condProb_trim hm P s ht]
    exact h t ht ((le_trim hm).trans_lt hfin)
  · simp [condProb_of_not_sigmaFinite hm hσ, Filter.EventuallyLE]

theorem condProb_le_of_forall_setLIntegral_le (hf : Measurable[mΩ] f)
    (h : ∀ t, MeasurableSet[mΩ] t → P (t ∩ s) ≤ ∫⁻ ω in t, f ω ∂P) :
    P⸨s | mΩ⸩ ≤ᵐ[P] f := by
  by_cases hm : mΩ ≤ mΩ₀
  · apply ae_le_of_ae_le_trim
    apply condProb_le_of_forall_setLIntegral_le_trim hm
    exact fun t ht _ ↦ (h t ht).trans_eq (setLIntegral_trim hm hf ht).symm
  · simp [condProb_of_not_le hm, Filter.EventuallyLE]

theorem condProb_le_of_le_withDensity
    (h : (P.restrict s).trim hm ≤ (P.trim hm).withDensity f) :
    P⸨s | mΩ⸩ ≤ᵐ[P] f := by
  refine ae_le_of_ae_le_trim <| condProb_le_of_forall_setLIntegral_le_trim hm fun t ht _ ↦ ?_
  simpa [ht, hm _ ht, trim_measurableSet_eq] using h t

theorem ae_eq_condProb_of_withDensity_eq [SigmaFinite (P.trim hm)]
    (hf : AEMeasurable[mΩ] f (P.trim hm))
    (h : (P.trim hm).withDensity f = (P.restrict s).trim hm) :
    f =ᵐ[P] P⸨s | mΩ⸩ := by
  apply ae_eq_of_ae_eq_trim
  rw [← withDensity_eq_iff_of_sigmaFinite hf (by fun_prop), withDensity_condProb, h]

theorem ae_eq_condProb₀ [SigmaFinite (P.trim hm)] (hf : AEMeasurable[mΩ] f (P.trim hm))
    (h : ∀ t, MeasurableSet[mΩ] t → ∫⁻ ω in t, f ω ∂P = P (t ∩ s)) :
    f =ᵐ[P] P⸨s | mΩ⸩ := by
  apply ae_eq_condProb_of_withDensity_eq hm hf
  ext t ht
  simp [ht, hm _ ht, setLIntegral_trim_ae hm hf, h t ht, trim_measurableSet_eq]

/-
The conditional probability `P⸨s | mΩ⸩` is defined uniquely as an `mΩ`-measurable function
up to `P`-ae equality by its (Lebesgue) integral over all `mΩ`-measurable sets.
-/
theorem ae_eq_condProb [SigmaFinite (P.trim hm)] (hf : Measurable[mΩ] f)
    (h : ∀ t, MeasurableSet[mΩ] t → ∫⁻ ω in t, f ω ∂P = P (t ∩ s)) :
    f =ᵐ[P] P⸨s | mΩ⸩ :=
  ae_eq_condProb₀ hm hf.aemeasurable h

theorem ae_eq_condProb_iff₀ [SigmaFinite (P.trim hm)] (s : Set Ω)
    (hf : AEMeasurable[mΩ] f (P.trim hm)) :
    f =ᵐ[P] P⸨s | mΩ⸩ ↔ ∀ t, MeasurableSet[mΩ] t → ∫⁻ ω in t, f ω ∂P = P (t ∩ s) := by
  refine ⟨fun h t ht ↦ ?_, ae_eq_condProb₀ hm hf⟩
  rw [lintegral_congr_ae (ae_restrict_of_ae h), setLIntegral_condProb hm P s ht]

theorem ae_eq_condProb_iff [SigmaFinite (P.trim hm)] (s : Set Ω) (hf : Measurable[mΩ] f) :
    f =ᵐ[P] P⸨s | mΩ⸩ ↔ ∀ t, MeasurableSet[mΩ] t → ∫⁻ ω in t, f ω ∂P = P (t ∩ s) :=
  ae_eq_condProb_iff₀ hm s hf.aemeasurable

theorem condProb_bot' (P : Measure[mΩ₀] Ω) [NeZero P] (s : Set Ω) :
    P⸨s | ⊥⸩ = fun _ ↦ (P univ)⁻¹ * P s := by
  by_cases hP : IsFiniteMeasure P
  · obtain ⟨c, hc⟩ := eq_const_of_measurable_bot (measurable_condProb ⊥ P s)
    simp [← lintegral_condProb bot_le P s, hc, lintegral_const, mul_comm c, ← mul_assoc,
      ENNReal.inv_mul_cancel (NeZero.ne (P univ)) (measure_ne_top _ _)]
  · have hσ_not : ¬SigmaFinite (P.trim bot_le) := by rwa [sigmaFinite_trim_bot_iff]
    rw [not_isFiniteMeasure_iff] at hP
    simp [condProb_of_not_sigmaFinite bot_le hσ_not, hP, Pi.zero_def]

theorem condProb_bot_ae_eq (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    P⸨s | ⊥⸩ =ᵐ[P] fun _ ↦ (P univ)⁻¹ * P s := by
  rcases eq_zero_or_neZero P with rfl | hP
  · rw [ae_zero]; exact Filter.eventually_bot
  · rw [condProb_bot']

@[simp]
theorem condProb_bot (P : Measure[mΩ₀] Ω) [IsProbabilityMeasure P] (s : Set Ω) :
    P⸨s | ⊥⸩ = fun _ ↦ P s := by
  simp [condProb_bot']

@[mono]
theorem condProb_mono_ae (hst : s ≤ᵐ[P] t) : P⸨s | mΩ⸩ ≤ᵐ[P] P⸨t | mΩ⸩ := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, Filter.EventuallyLE.rfl]
  apply condProb_le_of_le_withDensity hm
  grw [withDensity_condProb, trim_mono hm (Measure.restrict_mono_ae hst)]

@[gcongr, mono]
theorem condProb_mono (hst : s ⊆ t) : P⸨s | mΩ⸩ ≤ᵐ[P] P⸨t | mΩ⸩ :=
  condProb_mono_ae (ae_of_all P fun _ hx ↦ hst hx)

@[gcongr]
theorem condProb_congr_ae (hst : s =ᵐ[P] t) : P⸨s | mΩ⸩ =ᵐ[P] P⸨t | mΩ⸩ :=
  (condProb_mono_ae hst.subset).antisymm (condProb_mono_ae hst.symm.subset)

@[gcongr]
theorem condProb_congr_ae_trim (hst : s =ᵐ[P] t) :
    P⸨s | mΩ⸩ =ᵐ[P.trim hm] P⸨t | mΩ⸩ := by
  apply ae_eq_trim_of_measurable hm (measurable_condProb _ _ _) (measurable_condProb _ _ _)
  exact condProb_congr_ae hst

theorem condProb_inter_of_measurableSet (P : Measure[mΩ₀] Ω) (s : Set Ω)
    (ht : MeasurableSet[mΩ] t) : P⸨s ∩ t | mΩ⸩ =ᵐ[P] t.indicator (P⸨s | mΩ⸩) := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  refine (ae_eq_condProb_of_withDensity_eq hm (by fun_prop) ?_).symm
  rw [withDensity_indicator ht, ← restrict_withDensity ht, withDensity_condProb,
    restrict_trim hm _ ht, Measure.restrict_restrict (hm _ ht), inter_comm]

section

variable {mΩ₀ : MeasurableSpace Ω} (mΩ : MeasurableSpace Ω) {P : Measure[mΩ₀] Ω} {s t : Set Ω}

theorem condProb_toMeasurable (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    P⸨@toMeasurable Ω mΩ₀ P s | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  have := SigmaFinite.of_trim (μ := P) hm
  apply ae_eq_condProb_of_withDensity_eq hm (by fun_prop)
  rw [withDensity_condProb, Measure.restrict_toMeasurable_of_sfinite]

theorem condProb_le_one (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    P⸨s | mΩ⸩ ≤ᵐ[P] 1 := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, Filter.EventuallyLE]
  rw [← condProb_univ hm P]
  exact condProb_mono (subset_univ s)

theorem condProb_lt_top (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    ∀ᵐ ω ∂P, P⸨s | mΩ⸩ ω < ∞ := by
  filter_upwards [condProb_le_one mΩ P s] with ω hω using lt_of_le_of_lt hω ENNReal.one_lt_top

theorem condProb_ne_top (P : Measure[mΩ₀] Ω) (s : Set Ω) :
    ∀ᵐ ω ∂P, P⸨s | mΩ⸩ ω ≠ ∞ :=
  (condProb_lt_top mΩ P s).ne_of_lt

section Union

variable {ι : Type*}

theorem condProb_iUnion_le [Countable ι] (P : Measure[mΩ₀] Ω) (u : ι → Set Ω) :
    P⸨⋃ i, u i | mΩ⸩ ≤ᵐ[P] ∑' i, P⸨u i | mΩ⸩ := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, Filter.EventuallyLE.rfl]
  apply condProb_le_of_le_withDensity hm
  rw [withDensity_tsum (by fun_prop)]
  simp_rw [withDensity_condProb, ← trim_sum]
  exact trim_mono hm Measure.restrict_iUnion_le

theorem condProb_inter_iUnion₀ [Countable ι] (s : Set Ω) {u : ι → Set Ω}
    (hd : Pairwise (AEDisjoint P on u)) (hu : ∀ i, NullMeasurableSet[mΩ₀] (u i) P) :
    P⸨s ∩ ⋃ i, u i | mΩ⸩ =ᵐ[P] ∑' i, P⸨s ∩ u i | mΩ⸩ := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  refine (ae_eq_condProb_of_withDensity_eq hm (by fun_prop) ?_).symm
  rw [withDensity_tsum (by fun_prop), ← Measure.restrict_restrict₀' (.iUnion hu),
    Measure.restrict_iUnion_ae hd hu]
  simp [withDensity_condProb, trim_sum, Measure.restrict_restrict₀' (hu _)]

theorem condProb_inter_iUnion [Countable ι] (P : Measure[mΩ₀] Ω) (s : Set Ω) {u : ι → Set Ω}
    (hd : Pairwise (Disjoint on u)) (hu : ∀ i, MeasurableSet[mΩ₀] (u i)) :
    P⸨s ∩ ⋃ i, u i | mΩ⸩ =ᵐ[P] ∑' i, P⸨s ∩ u i | mΩ⸩ :=
  condProb_inter_iUnion₀ mΩ s hd.aedisjoint fun i ↦ (hu i).nullMeasurableSet

theorem condProb_iUnion₀ [Countable ι] {u : ι → Set Ω} (hd : Pairwise (AEDisjoint P on u))
    (hu : ∀ i, NullMeasurableSet[mΩ₀] (u i) P) :
    P⸨⋃ i, u i | mΩ⸩ =ᵐ[P] ∑' i, P⸨u i | mΩ⸩ := by
  simpa using condProb_inter_iUnion₀ mΩ univ hd hu

theorem condProb_iUnion [Countable ι] (P : Measure[mΩ₀] Ω) {u : ι → Set Ω}
    (hd : Pairwise (Disjoint on u)) (hu : ∀ i, MeasurableSet[mΩ₀] (u i)) :
    P⸨⋃ i, u i | mΩ⸩ =ᵐ[P] ∑' i, P⸨u i | mΩ⸩ :=
  condProb_iUnion₀ mΩ hd.aedisjoint fun i ↦ (hu i).nullMeasurableSet

theorem condProb_iUnion_fintype_le [Fintype ι] (P : Measure[mΩ₀] Ω) (u : ι → Set Ω) :
    P⸨⋃ i, u i | mΩ⸩ ≤ᵐ[P] ∑ i, P⸨u i | mΩ⸩ := by
  simpa using condProb_iUnion_le mΩ P u

theorem condProb_iUnion_fintype₀ [Fintype ι] {u : ι → Set Ω} (hd : Pairwise (AEDisjoint P on u))
    (hu : ∀ i, NullMeasurableSet[mΩ₀] (u i) P) :
    P⸨⋃ i, u i | mΩ⸩ =ᵐ[P] ∑ i, P⸨u i | mΩ⸩ := by
  simpa using condProb_iUnion₀ mΩ hd hu

theorem condProb_iUnion_fintype [Fintype ι] (P : Measure[mΩ₀] Ω) {u : ι → Set Ω}
    (hd : Pairwise (Disjoint on u)) (hu : ∀ i, MeasurableSet[mΩ₀] (u i)) :
    P⸨⋃ i, u i | mΩ⸩ =ᵐ[P] ∑ i, P⸨u i | mΩ⸩ := by
  simpa using condProb_iUnion mΩ P hd hu

variable {a : Set ι} {u : ι → Set Ω}

theorem condProb_biUnion_le (P : Measure[mΩ₀] Ω) (ha : a.Countable) (u : ι → Set Ω) :
    P⸨⋃ i ∈ a, u i | mΩ⸩ ≤ᵐ[P] ∑' i : a, P⸨u i | mΩ⸩ := by
  have := ha.to_subtype
  rw [biUnion_eq_iUnion]
  exact condProb_iUnion_le mΩ P _

theorem condProb_biUnion₀ (ha : a.Countable) (hd : a.Pairwise (AEDisjoint P on u))
    (hu : ∀ i ∈ a, NullMeasurableSet[mΩ₀] (u i) P) :
    P⸨⋃ i ∈ a, u i | mΩ⸩ =ᵐ[P] ∑' i : a, P⸨u i | mΩ⸩ := by
  have := ha.to_subtype
  rw [biUnion_eq_iUnion]
  exact condProb_iUnion₀ mΩ (hd.subtype _ _) fun i ↦ hu i i.property

theorem condProb_biUnion (P : Measure[mΩ₀] Ω) (ha : a.Countable) (hd : a.PairwiseDisjoint u)
    (hu : ∀ i ∈ a, MeasurableSet[mΩ₀] (u i)) :
    P⸨⋃ i ∈ a, u i | mΩ⸩ =ᵐ[P] ∑' i : a, P⸨u i | mΩ⸩ :=
  condProb_biUnion₀ mΩ ha hd.aedisjoint fun i hi ↦ (hu i hi).nullMeasurableSet

theorem condProb_biUnion_finset_le (P : Measure[mΩ₀] Ω)
    (s : Finset ι) (u : ι → Set Ω) :
    P⸨⋃ i ∈ s, u i | mΩ⸩ ≤ᵐ[P] ∑ i ∈ s, P⸨u i | mΩ⸩ := by
  simpa [← s.sum_coe_sort] using condProb_biUnion_le mΩ P s.countable_toSet u

variable {s : Finset ι}

theorem condProb_biUnion_finset₀ (hd : Set.Pairwise s (AEDisjoint P on u))
    (hu : ∀ i ∈ s, NullMeasurableSet[mΩ₀] (u i) P) :
    P⸨⋃ i ∈ s, u i | mΩ⸩ =ᵐ[P] ∑ i ∈ s, P⸨u i | mΩ⸩ := by
  rw [← s.set_biUnion_coe, ← s.tsum_subtype']
  exact condProb_biUnion₀ mΩ s.countable_toSet hd fun i hi ↦ hu i (Finset.mem_coe.mp hi)

theorem condProb_biUnion_finset (P : Measure[mΩ₀] Ω) (hd : Set.PairwiseDisjoint s u)
    (hu : ∀ i ∈ s, MeasurableSet[mΩ₀] (u i)) :
    P⸨⋃ i ∈ s, u i | mΩ⸩ =ᵐ[P] ∑ i ∈ s, P⸨u i | mΩ⸩ :=
  condProb_biUnion_finset₀ mΩ hd.aedisjoint fun i hi ↦ (hu i hi).nullMeasurableSet

end Union

theorem condProb_inter_add_sdiff₀ (s : Set Ω) (ht : NullMeasurableSet[mΩ₀] t P) :
    P⸨s ∩ t | mΩ⸩ + P⸨s \ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ := by
  rcases condProb_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  apply ae_eq_condProb_of_withDensity_eq hm (by fun_prop)
  rw [withDensity_add_left (by fun_prop), withDensity_condProb, withDensity_condProb,
    ← trim_add, Measure.restrict_inter_add_sdiff₀ _ ht]

theorem condProb_inter_add_sdiff (P : Measure[mΩ₀] Ω) (s : Set Ω) (ht : MeasurableSet[mΩ₀] t) :
    P⸨s ∩ t | mΩ⸩ + P⸨s \ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ :=
  condProb_inter_add_sdiff₀ mΩ s ht.nullMeasurableSet

theorem condProb_sdiff₀ (s : Set Ω) (ht : NullMeasurableSet[mΩ₀] t P) :
    P⸨s \ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ - P⸨s ∩ t | mΩ⸩ := by
  filter_upwards [condProb_inter_add_sdiff₀ mΩ s ht, condProb_ne_top mΩ P s] with ω h hfin
  exact ENNReal.eq_sub_of_add_eq' hfin (by rwa [add_comm])

theorem condProb_sdiff (P : Measure[mΩ₀] Ω) (s : Set Ω) (ht : MeasurableSet[mΩ₀] t) :
    P⸨s \ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ - P⸨s ∩ t | mΩ⸩ :=
  condProb_sdiff₀ mΩ s ht.nullMeasurableSet

theorem condProb_union_add_inter₀ (s : Set Ω) (ht : NullMeasurableSet[mΩ₀] t P) :
    P⸨s ∪ t | mΩ⸩ + P⸨s ∩ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ := by
  grw [← condProb_inter_add_sdiff₀ mΩ (s ∪ t) ht, ← condProb_inter_add_sdiff₀ mΩ s ht]
  simp [add_comm, add_left_comm]

theorem condProb_union_add_inter₀' (hs : NullMeasurableSet[mΩ₀] s P) (t : Set Ω) :
    P⸨s ∪ t | mΩ⸩ + P⸨s ∩ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ := by
  grw [union_comm, inter_comm, condProb_union_add_inter₀ mΩ t hs, add_comm]

theorem condProb_union_add_inter (P : Measure[mΩ₀] Ω) (s : Set Ω) (ht : MeasurableSet[mΩ₀] t) :
    P⸨s ∪ t | mΩ⸩ + P⸨s ∩ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ :=
  condProb_union_add_inter₀ mΩ s ht.nullMeasurableSet

theorem condProb_union_add_inter' (P : Measure[mΩ₀] Ω) (hs : MeasurableSet[mΩ₀] s) (t : Set Ω) :
    P⸨s ∪ t | mΩ⸩ + P⸨s ∩ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ :=
  condProb_union_add_inter₀' mΩ hs.nullMeasurableSet t

theorem condProb_union_le (P : Measure[mΩ₀] Ω) (s t : Set Ω) :
    P⸨s ∪ t | mΩ⸩ ≤ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ := by
  simpa [union_eq_iUnion] using condProb_iUnion_fintype_le mΩ P (cond · s t)

theorem condProb_union₀ (ht : NullMeasurableSet[mΩ₀] t P) (hd : AEDisjoint P s t) :
    P⸨s ∪ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ := by
  grw [← condProb_union_add_inter₀ mΩ s ht, ae_eq_empty.mpr hd.eq, condProb_empty, add_zero]

theorem condProb_union₀' (hs : NullMeasurableSet[mΩ₀] s P) (hd : AEDisjoint P s t) :
    P⸨s ∪ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ := by
  grw [union_comm, condProb_union₀ mΩ hs hd.symm, add_comm]

theorem condProb_union (P : Measure[mΩ₀] Ω) (hd : Disjoint s t) (ht : MeasurableSet[mΩ₀] t) :
    P⸨s ∪ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ :=
  condProb_union₀ mΩ ht.nullMeasurableSet hd.aedisjoint

theorem condProb_union' (P : Measure[mΩ₀] Ω) (hd : Disjoint s t) (hs : MeasurableSet[mΩ₀] s) :
    P⸨s ∪ t | mΩ⸩ =ᵐ[P] P⸨s | mΩ⸩ + P⸨t | mΩ⸩ :=
  condProb_union₀' mΩ hs.nullMeasurableSet hd.aedisjoint

end

theorem condProb_add_condProb_compl₀ [SigmaFinite (P.trim hm)] (hs : NullMeasurableSet[mΩ₀] s P) :
    P⸨s | mΩ⸩ + P⸨sᶜ | mΩ⸩ =ᵐ[P] 1 := by
  simpa [condProb_univ hm, sdiff_eq] using condProb_inter_add_sdiff₀ mΩ univ hs

theorem condProb_add_condProb_compl (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)]
    (hs : MeasurableSet[mΩ₀] s) :
    P⸨s | mΩ⸩ + P⸨sᶜ | mΩ⸩ =ᵐ[P] 1 :=
  condProb_add_condProb_compl₀ hm hs.nullMeasurableSet

theorem condProb_compl₀ [SigmaFinite (P.trim hm)] (hs : NullMeasurableSet[mΩ₀] s P) :
    P⸨sᶜ | mΩ⸩ =ᵐ[P] 1 - P⸨s | mΩ⸩ := by
  simpa [condProb_univ hm, sdiff_eq] using condProb_sdiff₀ mΩ univ hs

theorem condProb_compl (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)]
    (hs : MeasurableSet[mΩ₀] s) :
    P⸨sᶜ | mΩ⸩ =ᵐ[P] 1 - P⸨s | mΩ⸩ :=
  condProb_compl₀ hm hs.nullMeasurableSet

end MeasureTheory
