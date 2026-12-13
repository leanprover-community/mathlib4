/-
Copyright (c) 2025 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.Probability.Notation

import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Conditional Lebesgue expectation

We define the conditional expectation of a `ℝ≥0∞`-valued function using the Lebesgue integral.
Given a measure `P : Measure[mΩ₀] Ω` and a sub-σ-algebra `mΩ` of `mΩ₀` (meaning `hm : mΩ ≤ mΩ₀`)
and a function `X : Ω → ℝ≥0∞`, if `P.trim hm` is σ-finite, then the conditional (Lebesgue)
expectation `P⁻[X|mΩ]` of `X` is the `mΩ`-measurable function such that for all
`mΩ`-measurable sets `s`, `∫⁻ ω in s, P⁻[X|mΩ] ω ∂P = ∫⁻ ω in s, X ω ∂P`
(see `setLIntegral_condLExp`). This is unique up to `P`-ae equality (see `ae_eq_condLExp`).

## Main definitions

* `condLExp` : conditional (Lebesgue) expectation of `X` with respect to `mΩ`.
* `setLIntegral_condLExp`: For any `mΩ`-measurable set `s`,
  `∫⁻ ω in s, P⁻[X|mΩ] ω ∂P = ∫⁻ ω in s, X ω ∂P`.
* `ae_eq_condLExp` : the conditional (Lebesgue) expectation is characterized by its (Lebesgue)
  integral on `mΩ`-measurable sets up to `P`-ae equality.

## Notation

For a measure `P : Measure[mΩ₀] Ω`, and another `mΩ : MeasurableSpace Ω`, we define the notation

* `P⁻[X|mΩ] = condLExp mΩ P X`

## Design decisions

`P⁻[X|mΩ]` is assigned the junk value `0` when either `¬ mΩ ≤ mΩ₀` (`mΩ` is not a sub-σ-algebra)
or `hm : mΩ ≤ mΩ₀` but `¬ SigmaFinite (P.trim hm)` (the latter never holds when `P` is a
probability measure). When neither of these holds, in some sense the "user definition" of `P⁻[X|mΩ]`
should be considered "the" measurable function which satisfies `setLIntegral_condLExp`
(which is proven unique up to `P`-ae measurable equality in `ae_eq_condLExp`). The actual definition
is just used to show existence. However for (potential) convenience the actual definition assigns
`P⁻[X|mΩ] := X` in the case when `X` is `mΩ`-measurable (which can be invoked using
`condLExp_eq_self`).

## To do

* Prove the pullout property
* Prove a dominated convergence theorem.
-/

public section

open MeasureTheory Measure

open scoped ProbabilityTheory

open scoped ENNReal

namespace MeasureTheory

variable {Ω : Type*} {mΩ₀ mΩ : MeasurableSpace Ω} {P : Measure[mΩ₀] Ω} {X Y : Ω → ℝ≥0∞}

open scoped Classical in
/--
Conditional (Lebesgue) expectation of a function, with notation `P⁻[X|mΩ]`.

It is defined as `0` if either `¬ mΩ ≤ mΩ₀` or `hm : mΩ ≤ mΩ₀` but `¬ SigmaFinite (P.trim hm)`.

One should typically not use the definition directly.
-/
noncomputable def condLExp (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω)
    (X : Ω → ℝ≥0∞) : Ω → ℝ≥0∞ :=
  if hm : mΩ ≤ mΩ₀ then
    if SigmaFinite (P.trim hm) then
      if Measurable[mΩ] X then X else
        ∂((P.withDensity X).trim hm)/∂(P.trim hm)
    else 0
  else 0

@[inherit_doc MeasureTheory.condLExp]
scoped macro:max P:term noWs "⁻[" X:term " | " mΩ:term "]" : term =>
  `(MeasureTheory.condLExp $mΩ $P $X)

/-- Unexpander for `μ⁻[f|m]` notation. -/
@[app_unexpander MeasureTheory.condLExp]
meta def condLExpUnexpander : Lean.PrettyPrinter.Unexpander
  | `($_ $mΩ $P $X) => `($P⁻[$X|$mΩ])
  | _ => throw ()

/-- info: P⁻[X | mΩ] : Ω → ℝ≥0∞ -/
#guard_msgs in
#check P⁻[X|mΩ]
/-- info: P⁻[X | mΩ] sorry : ℝ≥0∞ -/
#guard_msgs in
#check P⁻[X|mΩ] (sorry : Ω)

theorem condLExp_of_not_le (hm_not : ¬mΩ ≤ mΩ₀) (P : Measure[mΩ₀] Ω) (X : Ω → ℝ≥0∞) :
    P⁻[X|mΩ] = 0 := by
  rw [condLExp, dite_eq_right hm_not]

theorem condLExp_of_not_sigmaFinite (hm : mΩ ≤ mΩ₀) (hσ_not : ¬SigmaFinite (P.trim hm))
    (X : Ω → ℝ≥0∞) : P⁻[X|mΩ] = 0 := by simp [condLExp, dite_eq_left hm, hσ_not]

theorem condLExp_eq_zero_or_sigmaFinite (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) :
    (∀ X, P⁻[X|mΩ] = 0) ∨ ∃ hm : mΩ ≤ mΩ₀, SigmaFinite (P.trim hm) := by
  grind [condLExp_of_not_le, condLExp_of_not_sigmaFinite]

theorem condLExp_eq_self (hm : mΩ ≤ mΩ₀) (P : Measure[mΩ₀] Ω) [hσ : SigmaFinite (P.trim hm)]
    (hX : Measurable[mΩ] X) : P⁻[X|mΩ] = X := by
  simp [condLExp, hm, hσ, hX]

theorem condLExp_of_not_sub_sigma_measurable (hm : mΩ ≤ mΩ₀) (P : Measure[mΩ₀] Ω)
    [hσ : SigmaFinite (P.trim hm)] {X : Ω → ℝ≥0∞} (hX : ¬Measurable[mΩ] X) :
    P⁻[X|mΩ] = ∂((P.withDensity X).trim hm)/∂(P.trim hm) := by
  simp [condLExp, hm, hσ, hX]

@[fun_prop]
theorem measurable_condLExp (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) (X : Ω → ℝ≥0∞) :
    Measurable[mΩ] P⁻[X|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, measurable_zero]
  by_cases hX : Measurable[mΩ] X
  · simp [condLExp_eq_self hm, hX]
  simp [condLExp_of_not_sub_sigma_measurable hm _ hX, measurable_rnDeriv]

@[fun_prop]
theorem measurable_condLExp' (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) (X : Ω → ℝ≥0∞) :
    Measurable[mΩ₀] P⁻[X|mΩ] := by
  by_cases hm : mΩ ≤ mΩ₀
  · exact (measurable_condLExp _ _ _).mono hm le_rfl
  · simp [condLExp_of_not_le hm, measurable_zero]

variable (hm : mΩ ≤ mΩ₀)

theorem withDensity_condLExp (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)] (X : Ω → ℝ≥0∞) :
    (P.trim hm).withDensity P⁻[X|mΩ] = (P.withDensity X).trim hm := by
  by_cases hX : Measurable[mΩ] X
  · rw [condLExp_eq_self hm P hX, trim_withDensity hm hX]
  have h := (withDensity_absolutelyContinuous P X).trim hm
  have := sfinite_of_absolutelyContinuous h
  rw [condLExp_of_not_sub_sigma_measurable hm P hX, withDensity_rnDeriv_eq _ _ h]

theorem condLExp_ae_eq_rnDeriv (P : Measure[mΩ₀] Ω) [SigmaFinite (P.trim hm)] (X : Ω → ℝ≥0∞) :
    P⁻[X|mΩ] =ᵐ[P.trim hm] ∂((P.withDensity X).trim hm)/∂(P.trim hm) := by
  grw [← withDensity_condLExp hm P X, rnDeriv_withDensity _ (measurable_condLExp _ _ _)]

theorem setLIntegral_condLExp_trim (P : Measure[mΩ₀] Ω) [hσ : SigmaFinite (P.trim hm)]
    (X : Ω → ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet[mΩ] s) :
    ∫⁻ ω in s, P⁻[X|mΩ] ω ∂P.trim hm = ∫⁻ ω in s, X ω ∂P := by
  rw [← withDensity_apply _ hs, withDensity_condLExp, trim_measurableSet_eq hm hs,
    withDensity_apply _ (hm _ hs)]

/-- The (Lebesgue) integral of the conditional (Lebesgue) expectation `P⁻[X|mΩ]` over an
`mΩ`-measurable set is equal to the integral of `X` on that set. -/
theorem setLIntegral_condLExp (P : Measure[mΩ₀] Ω) [hσ : SigmaFinite (P.trim hm)]
    (X : Ω → ℝ≥0∞) {s : Set Ω} (hs : MeasurableSet[mΩ] s) :
    ∫⁻ ω in s, P⁻[X|mΩ] ω ∂P = ∫⁻ ω in s, X ω ∂P := by
  rw [← setLIntegral_trim hm (measurable_condLExp _ _ _) hs, setLIntegral_condLExp_trim hm P X hs]

theorem lintegral_condLExp (P : Measure[mΩ₀] Ω) [hσ : SigmaFinite (P.trim hm)] (X : Ω → ℝ≥0∞) :
    ∫⁻ ω, P⁻[X|mΩ] ω ∂P = ∫⁻ ω, X ω ∂P := by
  simpa using setLIntegral_condLExp hm P X .univ

theorem condLExp_ae_eq_zero_iff_lintegral_eq_zero [SigmaFinite (P.trim hm)] :
    P⁻[X|mΩ] =ᵐ[P] 0 ↔ ∫⁻ ω, X ω ∂P = 0 := by
  rw [← lintegral_eq_zero_iff (by fun_prop), lintegral_condLExp]

theorem condLExp_ae_eq_zero_iff [SigmaFinite (P.trim hm)] (hX : AEMeasurable[mΩ₀] X P) :
    P⁻[X|mΩ] =ᵐ[P] 0 ↔ X =ᵐ[P] 0 :=
  (condLExp_ae_eq_zero_iff_lintegral_eq_zero hm).trans (lintegral_eq_zero_iff' hX)

lemma condLExp_lt_top (mΩ : MeasurableSpace Ω) {f : Ω → ℝ≥0∞} (hf : ∫⁻ x, f x ∂P ≠ ∞) :
    ∀ᵐ x ∂P, P⁻[f|mΩ] x < ∞ := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  exact ae_lt_top' (by fun_prop) (by rwa [lintegral_condLExp])

lemma condLExp_ne_top (mΩ : MeasurableSpace Ω) {f : Ω → ℝ≥0∞} (hf : ∫⁻ x, f x ∂P ≠ ∞) :
    ∀ᵐ x ∂P, P⁻[f|mΩ] x ≠ ∞ :=
  (condLExp_lt_top mΩ hf).ne_of_lt

theorem condLExp_le_of_forall_setLIntegral_le_trim
    (h : ∀ s, MeasurableSet[mΩ] s → P s < ∞ → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P.trim hm) :
    P⁻[X|mΩ] ≤ᵐ[P.trim hm] Y := by
  by_cases hσ : SigmaFinite (P.trim hm)
  · apply ae_le_of_forall_setLIntegral_le_of_sigmaFinite (measurable_condLExp _ _ _)
    intro s hs hfin
    rw [setLIntegral_condLExp_trim hm P X hs]
    exact h s hs ((le_trim hm).trans_lt hfin)
  · simp [condLExp_of_not_sigmaFinite hm hσ, Filter.EventuallyLE]

theorem condLExp_le_of_forall_setLIntegral_le (hY : Measurable[mΩ] Y)
    (h : ∀ s, MeasurableSet[mΩ] s → ∫⁻ ω in s, X ω ∂P ≤ ∫⁻ ω in s, Y ω ∂P) :
    P⁻[X|mΩ] ≤ᵐ[P] Y := by
  by_cases hm : mΩ ≤ mΩ₀
  · apply ae_le_of_ae_le_trim
    apply condLExp_le_of_forall_setLIntegral_le_trim hm
    exact fun s hs _ ↦ (h s hs).trans_eq (setLIntegral_trim hm hY hs).symm
  · simp [condLExp_of_not_le hm, Filter.EventuallyLE]

theorem condLExp_le_of_le_withDensity
    (h : (P.withDensity X).trim hm ≤ (P.trim hm).withDensity Y) :
    P⁻[X|mΩ] ≤ᵐ[P] Y := by
  refine ae_le_of_ae_le_trim <| condLExp_le_of_forall_setLIntegral_le_trim hm fun s hs _ ↦ ?_
  simpa [hs, hm _ hs, trim_measurableSet_eq] using h s

theorem le_condLExp_of_withDensity_le [SigmaFinite (P.trim hm)]
    (hY : AEMeasurable[mΩ] Y (P.trim hm))
    (h : (P.trim hm).withDensity Y ≤ (P.withDensity X).trim hm) :
    Y ≤ᵐ[P] P⁻[X|mΩ] := by
  apply ae_le_of_ae_le_trim
  refine ae_le_of_forall_setLIntegral_le_of_sigmaFinite₀ hY fun s hs _ ↦ ?_
  rw [setLIntegral_condLExp_trim hm P X hs]
  simpa [hs, hm _ hs, trim_measurableSet_eq] using h s

theorem ae_eq_condLExp_of_withDensity_eq [SigmaFinite (P.trim hm)]
    (hY : AEMeasurable[mΩ] Y (P.trim hm))
    (h : (P.trim hm).withDensity Y = (P.withDensity X).trim hm) :
    Y =ᵐ[P] P⁻[X|mΩ] := by
  apply ae_eq_of_ae_eq_trim
  rw [← withDensity_eq_iff_of_sigmaFinite hY (by fun_prop), withDensity_condLExp, h]

theorem ae_eq_condLExp₀ [SigmaFinite (P.trim hm)] (hY : AEMeasurable[mΩ] Y (P.trim hm))
    (hXY : ∀ s, MeasurableSet[mΩ] s → ∫⁻ ω in s, Y ω ∂P = ∫⁻ ω in s, X ω ∂P) :
    Y =ᵐ[P] P⁻[X|mΩ] := by
  apply ae_eq_condLExp_of_withDensity_eq hm hY
  ext s hs
  simp [hs, hm _ hs, setLIntegral_trim_ae hm hY, hXY s hs, trim_measurableSet_eq]

/-- The conditional (Lebesgue) expectation `P⁻[X|mΩ]` is defined uniquely as an `mΩ`-measurable
function up to `P`-ae equality by its (Lebesgue) integral over all `mΩ`-measurable sets. -/
theorem ae_eq_condLExp [SigmaFinite (P.trim hm)] (hY : Measurable[mΩ] Y)
    (hXY : ∀ s, MeasurableSet[mΩ] s → ∫⁻ ω in s, Y ω ∂P = ∫⁻ ω in s, X ω ∂P) :
    Y =ᵐ[P] P⁻[X|mΩ] := ae_eq_condLExp₀ hm hY.aemeasurable hXY

theorem ae_eq_condLExp_iff₀ [SigmaFinite (P.trim hm)] (X : Ω → ℝ≥0∞)
    (hY : AEMeasurable[mΩ] Y (P.trim hm)) :
    Y =ᵐ[P] P⁻[X|mΩ] ↔ ∀ s, MeasurableSet[mΩ] s → ∫⁻ ω in s, Y ω ∂P = ∫⁻ ω in s, X ω ∂P := by
  refine ⟨fun h s hs ↦ ?_, ae_eq_condLExp₀ hm hY⟩
  rw [lintegral_congr_ae (ae_restrict_of_ae h), setLIntegral_condLExp hm P X hs]

theorem ae_eq_condLExp_iff [SigmaFinite (P.trim hm)] (X : Ω → ℝ≥0∞) (hY : Measurable[mΩ] Y) :
    Y =ᵐ[P] P⁻[X|mΩ] ↔ ∀ s, MeasurableSet[mΩ] s → ∫⁻ ω in s, Y ω ∂P = ∫⁻ ω in s, X ω ∂P :=
  ae_eq_condLExp_iff₀ hm X hY.aemeasurable

theorem condLExp_of_aemeasurable [SigmaFinite (P.trim hm)]
    (hX : AEMeasurable[mΩ] X (P.trim hm)) : P⁻[X|mΩ] =ᵐ[P] X :=
  (ae_eq_condLExp₀ hm hX fun _ _ ↦ rfl).symm

theorem condLExp_const (P : Measure[mΩ₀] Ω) [hσ : SigmaFinite (P.trim hm)] (c : ℝ≥0∞) :
    P⁻[fun _ : Ω ↦ c|mΩ] = fun _ ↦ c := condLExp_eq_self hm P measurable_const

@[simp]
theorem condLExp_zero (mΩ : MeasurableSpace Ω) (P : Measure[mΩ₀] Ω) : P⁻[0|mΩ] = 0 := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · exact h 0
  · exact condLExp_const hm P 0

@[simp]
theorem condLExp_one (P : Measure[mΩ₀] Ω) [hσ : SigmaFinite (P.trim hm)] :
    P⁻[1|mΩ] = 1 := condLExp_const hm P 1

theorem condLExp_bot' (P : Measure[mΩ₀] Ω) [NeZero P] (X : Ω → ℝ≥0∞) :
    P⁻[X|⊥] = fun _ => (P .univ)⁻¹ • ∫⁻ ω, X ω ∂P := by
  by_cases hP : IsFiniteMeasure P; swap
  · have hσ : ¬SigmaFinite (P.trim bot_le) := by rwa [sigmaFinite_trim_bot_iff]
    rw [not_isFiniteMeasure_iff] at hP
    rw [condLExp_of_not_sigmaFinite bot_le hσ]
    simp [hP, Pi.zero_def]
  obtain ⟨c, h_eq⟩ := eq_const_of_measurable_bot (measurable_condLExp ⊥ P X)
  ext _
  rw [← lintegral_condLExp bot_le]
  simp [h_eq, mul_comm, mul_assoc, ENNReal.mul_inv_cancel
    (NeZero.ne (P .univ)) (measure_ne_top _ _)]

theorem condLExp_bot_ae_eq (P : Measure[mΩ₀] Ω) (X : Ω → ℝ≥0∞) :
    P⁻[X|⊥] =ᵐ[P] fun _ => (P .univ)⁻¹ • ∫⁻ ω, X ω ∂P := by
  rcases eq_zero_or_neZero P with rfl | hP
  · rw [ae_zero]; exact Filter.eventually_bot
  · rw [condLExp_bot']

theorem condLExp_bot (P : Measure[mΩ₀] Ω) [IsProbabilityMeasure P] (X : Ω → ℝ≥0∞) :
    P⁻[X|⊥] = fun _ => ∫⁻ ω, X ω ∂P := by
  simp [condLExp_bot']

@[mono]
theorem condLExp_mono_ae (hXY : X ≤ᵐ[P] Y) :
    P⁻[X|mΩ] ≤ᵐ[P] P⁻[Y|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, Filter.EventuallyLE.rfl]
  apply condLExp_le_of_le_withDensity hm
  grw [withDensity_condLExp, trim_mono hm (withDensity_mono hXY)]

/-- If `X ≤ Y` everywhere, then `P⁻[X|mΩ] ≤ᵐ[P] P⁻[Y|mΩ]`.

The former version with hypothesis `X ≤ᵐ[P] Y` is now called `condLExp_mono_ae`. -/
@[gcongr, mono]
theorem condLExp_mono (hXY : X ≤ Y) : P⁻[X|mΩ] ≤ᵐ[P] P⁻[Y|mΩ] :=
  condLExp_mono_ae hXY.eventuallyLE

@[gcongr]
theorem condLExp_congr_ae (hXY : X =ᵐ[P] Y) : P⁻[X|mΩ] =ᵐ[P] P⁻[Y|mΩ] :=
  (condLExp_mono_ae hXY.le).antisymm (condLExp_mono_ae hXY.symm.le)

@[gcongr]
theorem condLExp_congr_ae_trim (hXY : X =ᵐ[P] Y) :
    P⁻[X|mΩ] =ᵐ[P.trim hm] P⁻[Y|mΩ] := by
  apply ae_eq_trim_of_measurable hm (measurable_condLExp _ _ X) (measurable_condLExp _ _ Y)
  exact condLExp_congr_ae hXY

theorem condLExp_indicator (P : Measure[mΩ₀] Ω) (X : Ω → ℝ≥0∞) {t : Set Ω}
    (ht : MeasurableSet[mΩ] t) : P⁻[t.indicator X|mΩ] =ᵐ[P] t.indicator P⁻[X|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  refine (ae_eq_condLExp hm (by fun_prop) fun s hs ↦ ?_).symm
  simp [setLIntegral_indicator (hm _ ht), setLIntegral_condLExp hm P X (ht.inter hs)]

variable (mΩ : MeasurableSpace Ω) {P : Measure[mΩ₀] Ω} {X Y : Ω → ℝ≥0∞}

theorem condLExp_add_le (P : Measure[mΩ₀] Ω) (X Y : Ω → ℝ≥0∞) :
    P⁻[X|mΩ] + P⁻[Y|mΩ] ≤ᵐ[P] P⁻[X + Y|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, Filter.EventuallyLE.rfl]
  apply le_condLExp_of_withDensity_le hm (by fun_prop)
  grw [withDensity_add_left (by fun_prop), withDensity_condLExp, withDensity_condLExp, ← trim_add,
    trim_mono hm (le_withDensity_add X Y)]

theorem condLExp_add_left (Y : Ω → ℝ≥0∞) (hX : AEMeasurable[mΩ₀] X P) :
    P⁻[X + Y|mΩ] =ᵐ[P] P⁻[X|mΩ] + P⁻[Y|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  refine (ae_eq_condLExp_of_withDensity_eq hm (by fun_prop) ?_).symm
  rw [withDensity_add_left (by fun_prop), withDensity_condLExp, withDensity_condLExp,
    withDensity_add_left₀ hX, trim_add]

theorem condLExp_add_right (X : Ω → ℝ≥0∞) (hY : AEMeasurable[mΩ₀] Y P) :
    P⁻[X + Y|mΩ] =ᵐ[P] P⁻[X|mΩ] + P⁻[Y|mΩ] := by
  rw [add_comm, add_comm P⁻[X|mΩ]]
  exact condLExp_add_left mΩ X hY

theorem condLExp_smul (hX : AEMeasurable[mΩ₀] X P) (c : ℝ≥0∞) :
    P⁻[c • X|mΩ] =ᵐ[P] c • P⁻[X|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  refine (ae_eq_condLExp_of_withDensity_eq hm (by fun_prop) ?_).symm
  rw [withDensity_smul _ (by fun_prop), withDensity_condLExp, withDensity_smul₀ _ hX, trim_smul]

theorem condLExp_smul_le (P : Measure[mΩ₀] Ω) (X : Ω → ℝ≥0∞) (c : ℝ≥0∞) :
    c • P⁻[X|mΩ] ≤ᵐ[P] P⁻[c • X|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h, Filter.EventuallyLE.rfl]
  apply le_condLExp_of_withDensity_le hm (by fun_prop)
  grw [withDensity_smul _ (by fun_prop), withDensity_condLExp, ← trim_smul,
    trim_mono hm (le_withDensity_smul c X)]

theorem condLExp_smul' (P : Measure[mΩ₀] Ω) (X : Ω → ℝ≥0∞) {c : ℝ≥0∞} (hc : c ≠ ∞) :
    P⁻[c • X|mΩ] =ᵐ[P] c • P⁻[X|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  refine (ae_eq_condLExp_of_withDensity_eq hm (by fun_prop) ?_).symm
  simp [withDensity_smul' _ _ hc, withDensity_condLExp, trim_smul]

section Sum

variable {ι : Type*}

theorem condLExp_tsum [Countable ι] {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i, AEMeasurable[mΩ₀] (X i) P) :
    P⁻[∑' i, X i|mΩ] =ᵐ[P] ∑' i, P⁻[X i|mΩ] := by
  rcases condLExp_eq_zero_or_sigmaFinite mΩ P with h | ⟨hm, hσ⟩
  · simp [h]
  refine (ae_eq_condLExp_of_withDensity_eq hm (by fun_prop) ?_).symm
  rw [withDensity_tsum (by fun_prop)]
  simp [withDensity_condLExp, withDensity_tsum₀ hX, trim_sum]

theorem condLExp_finsetSum {s : Finset ι} {X : ι → Ω → ℝ≥0∞}
    (hX : ∀ i ∈ s, AEMeasurable[mΩ₀] (X i) P) :
    P⁻[∑ i ∈ s, X i|mΩ] =ᵐ[P] ∑ i ∈ s, P⁻[X i|mΩ] := by
  simpa [← s.sum_coe_sort] using condLExp_tsum mΩ fun i : s ↦ hX i i.property

end Sum

end MeasureTheory
