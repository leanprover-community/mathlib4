/-
Copyright (c) 2026 David Ledvinka. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ledvinka
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Upper Lebesgue integral for `ℝ≥0∞`-valued functions

We define the upper Lebesgue integral of an `ℝ≥0∞`-valued function.

## Notation

We introduce the following notation for the upper Lebesgue integral of a function `f : α → ℝ≥0∞`.

* `∫⁺ x, f x ∂μ`: integral of a function `f : α → ℝ≥0∞` with respect to a measure `μ`;
* `∫⁺ x, f x`: integral of a function `f : α → ℝ≥0∞` with respect to the canonical measure
  `volume` on `α`;
* `∫⁺ x in s, f x ∂μ`: integral of a function `f : α → ℝ≥0∞` over a set `s` with respect
  to a measure `μ`, defined as `∫⁺ x, f x ∂(μ.restrict s)`;
* `∫⁺ x in s, f x`: integral of a function `f : α → ℝ≥0∞` over a set `s` with respect
  to the canonical measure `volume`, defined as `∫⁺ x, f x ∂(volume.restrict s)`.

-/

@[expose] public section

open Filter
open scoped ENNReal NNReal Topology

namespace MeasureTheory

variable {α β γ : Type*}

variable {m : MeasurableSpace α}

/-- The **upper Lebesgue integral** of a function `f` with respect to a measure `μ`. -/
@[no_expose] noncomputable def uintegral (μ : Measure α) (f : α → ℝ≥0∞) : ℝ≥0∞ :=
  ⨅ (g : α → ℝ≥0∞) (_ : Measurable g) (_ : f ≤ g), ∫⁻ x, g x ∂μ

alias uintegral_def := uintegral.eq_def

@[inherit_doc MeasureTheory.uintegral]
notation3 "∫⁺ "(...)", "r:60:(scoped f => f)" ∂"μ:70 => uintegral μ r

@[inherit_doc MeasureTheory.uintegral]
notation3 "∫⁺ "(...)", "r:60:(scoped f => uintegral volume f) => r

@[inherit_doc MeasureTheory.uintegral]
notation3 "∫⁺ "(...)" in "s", "r:60:(scoped f => f)" ∂"μ:70 =>
  uintegral (Measure.restrict μ s) r

@[inherit_doc MeasureTheory.uintegral]
notation3 "∫⁺ "(...)" in "s", "r:60:(scoped f => uintegral (Measure.restrict volume s) f) => r

section LIntegral

variable {μ : Measure α} {f g : α → ℝ≥0∞}

lemma lintegral_le_uintegral : ∫⁻ x, f x ∂μ ≤ ∫⁺ x, f x ∂μ := by
  rw [uintegral_def]
  exact le_iInf fun g ↦ le_iInf fun _ ↦ le_iInf fun hfg ↦ lintegral_mono hfg

lemma uintegral_le_lintegral (hg : Measurable g) (hfg : f ≤ g) :
    ∫⁺ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ := by
  rw [uintegral_def]
  exact iInf_le_of_le g <| iInf_le_of_le hg <| iInf_le _ hfg

lemma uintegral_lt_iff {r : ℝ≥0∞} :
    ∫⁺ x, f x ∂μ < r ↔ ∃ g : α → ℝ≥0∞, Measurable g ∧ f ≤ g ∧ ∫⁻ x, g x ∂μ < r := by
  simp [uintegral_def, iInf_lt_iff, and_left_comm]

lemma uintegral_le_lintegral_ae (hg : AEMeasurable g μ) (hfg : f ≤ᵐ[μ] g) :
    ∫⁺ x, f x ∂μ ≤ ∫⁻ x, g x ∂μ := by
  obtain ⟨g', hg', hfg', hgg'⟩ := hg.exists_measurable_ge hfg
  exact (uintegral_le_lintegral hg' hfg').trans_eq (lintegral_congr_ae hgg'.symm)

lemma uintegral_eq_lintegral_ae (hf : AEMeasurable f μ) :
    ∫⁺ x, f x ∂μ = ∫⁻ x, f x ∂μ :=
  le_antisymm (uintegral_le_lintegral_ae hf Filter.EventuallyLE.rfl) lintegral_le_uintegral

lemma uintegral_eq_lintegral (hf : Measurable f) :
    ∫⁺ x, f x ∂μ = ∫⁻ x, f x ∂μ :=
  uintegral_eq_lintegral_ae hf.aemeasurable

theorem exists_measurable_ge_uintegral_eq_lintegral (μ : Measure α) (f : α → ℝ≥0∞) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ f ≤ g ∧ ∫⁺ x, f x ∂μ = ∫⁻ x, g x ∂μ := by
  rcases eq_or_ne (∫⁺ x, f x ∂μ) ∞ with h_top | h_top
  · refine ⟨fun _ ↦ ∞, measurable_const, le_top, ?_⟩
    exact (uintegral_le_lintegral measurable_const le_top).antisymm (by simp [h_top])
  obtain ⟨c, _, hc, hc_tendsto⟩ := exists_seq_strictAnti_tendsto' h_top.lt_top
  choose g hg_meas hfg hg_lt using fun n ↦ uintegral_lt_iff.mp (hc n).1
  let g₀ : α → ℝ≥0∞ := fun x ↦ ⨅ n, g n x
  have hg₀ : Measurable g₀ := .iInf hg_meas
  have hfg₀ : f ≤ g₀ := fun x ↦ le_iInf (hfg · x)
  refine ⟨g₀, hg₀, hfg₀, (uintegral_le_lintegral hg₀ hfg₀).antisymm ?_⟩
  refine ge_of_tendsto' hc_tendsto fun n ↦ ?_
  grw [lintegral_mono fun x ↦ iInf_le _ n, (hg_lt n).le]

end LIntegral

section Basic

variable {m : MeasurableSpace α} {μ ν : Measure α} {s : Set α}

@[gcongr, mono]
theorem uintegral_mono' {m : MeasurableSpace α} ⦃μ ν : Measure α⦄ (hμν : μ ≤ ν)
    ⦃f g : α → ℝ≥0∞⦄ (hfg : f ≤ g) : ∫⁺ x, f x ∂μ ≤ ∫⁺ x, g x ∂ν := by
  simp only [uintegral_def]
  refine iInf_mono fun h ↦ iInf_mono fun _ ↦ iInf_mono' fun hgh ↦ ?_
  exact ⟨hfg.trans hgh, lintegral_mono' hμν le_rfl⟩

-- version where `hfg` is an explicit forall, so that `@[gcongr]` can recognize it
@[gcongr]
theorem uintegral_mono_fn' (h2 : μ ≤ ν) ⦃f g : α → ℝ≥0∞⦄ (hfg : ∀ x, f x ≤ g x) :
    ∫⁺ x, f x ∂μ ≤ ∫⁺ x, g x ∂ν :=
  uintegral_mono' h2 hfg

lemma uintegral_mono ⦃f g : α → ℝ≥0∞⦄ (hfg : f ≤ g) : ∫⁺ x, f x ∂μ ≤ ∫⁺ x, g x ∂μ :=
  uintegral_mono' le_rfl hfg

theorem uintegral_mono_nnreal {f g : α → ℝ≥0} (h : f ≤ g) :
    ∫⁺ a, f a ∂μ ≤ ∫⁺ a, g a ∂μ :=
  uintegral_mono fun a ↦ ENNReal.coe_le_coe.2 (h a)

theorem iInf_uintegral_measurable_ge_eq_uintegral (f : α → ℝ≥0∞) :
    ⨅ (g : α → ℝ≥0∞) (_ : Measurable g) (_ : f ≤ g), ∫⁺ a, g a ∂μ = ∫⁺ a, f a ∂μ := by
  grind [uintegral_def, uintegral_eq_lintegral]

theorem uintegral_mono_set {_ : MeasurableSpace α} ⦃μ : Measure α⦄ {s t : Set α}
    {f : α → ℝ≥0∞} (hst : s ⊆ t) : ∫⁺ x in s, f x ∂μ ≤ ∫⁺ x in t, f x ∂μ :=
  uintegral_mono' (Measure.restrict_mono hst le_rfl) le_rfl

theorem uintegral_mono_set' {_ : MeasurableSpace α} ⦃μ : Measure α⦄ {s t : Set α}
    {f : α → ℝ≥0∞} (hst : s ≤ᵐ[μ] t) : ∫⁺ x in s, f x ∂μ ≤ ∫⁺ x in t, f x ∂μ :=
  uintegral_mono' (Measure.restrict_mono' hst le_rfl) le_rfl

theorem monotone_uintegral {_ : MeasurableSpace α} (μ : Measure α) : Monotone (uintegral μ) :=
  uintegral_mono

@[simp]
theorem uintegral_const (c : ℝ≥0∞) : ∫⁺ _, c ∂μ = c * μ Set.univ := by
  rw [uintegral_eq_lintegral measurable_const, lintegral_const]

lemma uintegral_zero : ∫⁺ _ : α, 0 ∂μ = 0 := by simp

theorem uintegral_zero_fun : uintegral μ (0 : α → ℝ≥0∞) = 0 :=
  uintegral_zero

theorem uintegral_one : ∫⁺ _, (1 : ℝ≥0∞) ∂μ = μ Set.univ := by
  rw [uintegral_const, one_mul]

theorem setUIntegral_const (s : Set α) (c : ℝ≥0∞) : ∫⁺ _ in s, c ∂μ = c * μ s := by
  rw [uintegral_const, Measure.restrict_apply_univ]

theorem setUIntegral_one (s) : ∫⁺ _ in s, 1 ∂μ = μ s := by
  rw [setUIntegral_const, one_mul]

lemma iInf_mul_le_uintegral (f : α → ℝ≥0∞) : (⨅ x, f x) * μ .univ ≤ ∫⁺ x, f x ∂μ := by
  simpa using uintegral_mono fun x ↦ iInf_le f x

lemma uintegral_le_iSup_mul (f : α → ℝ≥0∞) : ∫⁺ x, f x ∂μ ≤ (⨆ x, f x) * μ .univ := by
  simpa using uintegral_mono fun x ↦ le_iSup f x

theorem exists_measurable_ge_uintegral_eq (μ : Measure α) (f : α → ℝ≥0∞) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ f ≤ g ∧ ∫⁺ a, f a ∂μ = ∫⁺ a, g a ∂μ := by
  obtain ⟨g, hg, hfg, heq⟩ := exists_measurable_ge_uintegral_eq_lintegral μ f
  exact ⟨g, hg, hfg, by rw [heq, uintegral_eq_lintegral hg]⟩

theorem exists_measurable_ge_forall_uintegral_eq {ι : Type*} [Countable ι]
    (μ : ι → Measure α) (f : α → ℝ≥0∞) :
    ∃ g : α → ℝ≥0∞, Measurable g ∧ f ≤ g ∧
      ∀ i, ∫⁺ x, f x ∂μ i = ∫⁺ x, g x ∂μ i := by
  choose g hg hfg h using fun i ↦ exists_measurable_ge_uintegral_eq (μ i) f
  let g₀ : α → ℝ≥0∞ := fun x ↦ ⨅ i, g i x
  have hg₀ : Measurable g₀ := .iInf hg
  have hfg₀ : f ≤ g₀ := fun x ↦ le_iInf (hfg · x)
  refine ⟨g₀, hg₀, hfg₀, fun i ↦ ?_⟩
  refine le_antisymm (uintegral_mono hfg₀) ?_
  grw [h i, uintegral_mono fun _ ↦ iInf_le _ i]

theorem iSup_uintegral_le {ι : Sort*} (f : ι → α → ℝ≥0∞) :
    ⨆ i, ∫⁺ a, f i a ∂μ ≤ ∫⁺ a, ⨆ i, f i a ∂μ := by
  simpa [← iSup_apply] using (monotone_uintegral μ).le_map_iSup

theorem iSup₂_uintegral_le {ι : Sort*} {ι' : ι → Sort*} (f : ∀ i, ι' i → α → ℝ≥0∞) :
    ⨆ (i) (j), ∫⁺ a, f i j a ∂μ ≤ ∫⁺ a, ⨆ (i) (j), f i j a ∂μ := by
  simpa [← iSup_apply] using (monotone_uintegral μ).le_map_iSup₂ f

theorem le_iInf_uintegral {ι : Sort*} (f : ι → α → ℝ≥0∞) :
    ∫⁺ a, ⨅ i, f i a ∂μ ≤ ⨅ i, ∫⁺ a, f i a ∂μ := by
  simpa [← iInf_apply] using (monotone_uintegral μ).map_iInf_le

theorem le_iInf₂_uintegral {ι : Sort*} {ι' : ι → Sort*} (f : ∀ i, ι' i → α → ℝ≥0∞) :
    ∫⁺ a, ⨅ (i) (h : ι' i), f i h a ∂μ ≤ ⨅ (i) (h : ι' i), ∫⁺ a, f i h a ∂μ := by
  simpa [← iInf_apply] using (monotone_uintegral μ).map_iInf₂_le f

theorem uintegral_mono_ae {f g : α → ℝ≥0∞} (h : f ≤ᵐ[μ] g) :
    ∫⁺ a, f a ∂μ ≤ ∫⁺ a, g a ∂μ := by
  obtain ⟨g', hg', hgg', hgeq⟩ := exists_measurable_ge_uintegral_eq_lintegral μ g
  grw [hgeq, uintegral_le_lintegral_ae hg'.aemeasurable (by grw [h, hgg'])]

theorem setUIntegral_mono_ae {s : Set α} {f g : α → ℝ≥0∞}
    (hf : AEMeasurable f (μ.restrict s)) (hfg : ∀ᵐ x ∂μ, x ∈ s → f x ≤ g x) :
    ∫⁺ x in s, f x ∂μ ≤ ∫⁺ x in s, g x ∂μ := by
  obtain ⟨g', hg'm, hle, hg'⟩ := exists_measurable_ge_uintegral_eq_lintegral (μ.restrict s) g
  grw [hle _] at hfg
  grw [uintegral_eq_lintegral_ae hf, hg', setLIntegral_mono_ae hg'm.aemeasurable hfg]

theorem setUIntegral_mono {s : Set α} {f g : α → ℝ≥0∞}
    (hf : Measurable f) (hfg : ∀ x ∈ s, f x ≤ g x) :
    ∫⁺ x in s, f x ∂μ ≤ ∫⁺ x in s, g x ∂μ :=
  setUIntegral_mono_ae hf.aemeasurable (Filter.Eventually.of_forall hfg)

theorem setUIntegral_mono_ae' {s : Set α} {f g : α → ℝ≥0∞} (hs : MeasurableSet s)
    (hfg : ∀ᵐ x ∂μ, x ∈ s → f x ≤ g x) : ∫⁺ x in s, f x ∂μ ≤ ∫⁺ x in s, g x ∂μ :=
  uintegral_mono_ae <| (ae_restrict_iff' hs).2 hfg

theorem setUIntegral_mono' {s : Set α} {f g : α → ℝ≥0∞} (hs : MeasurableSet s)
    (hfg : ∀ x ∈ s, f x ≤ g x) : ∫⁺ x in s, f x ∂μ ≤ ∫⁺ x in s, g x ∂μ :=
  setUIntegral_mono_ae' hs (Filter.Eventually.of_forall hfg)

theorem setUIntegral_le_uintegral (s : Set α) (f : α → ℝ≥0∞) :
    ∫⁺ x in s, f x ∂μ ≤ ∫⁺ x, f x ∂μ :=
  uintegral_mono' Measure.restrict_le_self le_rfl

lemma iInf_mul_le_setUIntegral (f : α → ℝ≥0∞) {s : Set α} :
    (⨅ x ∈ s, f x) * μ s ≤ ∫⁺ x in s, f x ∂μ := by
  grw [← setUIntegral_const, setUIntegral_mono (g := f) measurable_const fun x hx ↦ iInf₂_le x hx]

lemma setUIntegral_le_iSup_mul (f : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    ∫⁺ x in s, f x ∂μ ≤ (⨆ x ∈ s, f x) * μ s := by
  grw [← setUIntegral_const, setUIntegral_mono' hs fun x hx ↦ le_iSup₂ (f := fun x _ ↦ f x) x hx]

theorem uintegral_congr_ae {f g : α → ℝ≥0∞} (h : f =ᵐ[μ] g) :
    ∫⁺ a, f a ∂μ = ∫⁺ a, g a ∂μ :=
  le_antisymm (uintegral_mono_ae h.le) (uintegral_mono_ae h.symm.le)

theorem uintegral_congr {f g : α → ℝ≥0∞} (h : ∀ a, f a = g a) :
    ∫⁺ a, f a ∂μ = ∫⁺ a, g a ∂μ := by
  simp [h]

theorem setUIntegral_congr {f : α → ℝ≥0∞} {s t : Set α} (h : s =ᵐ[μ] t) :
    ∫⁺ x in s, f x ∂μ = ∫⁺ x in t, f x ∂μ := by
  rw [Measure.restrict_congr_set h]

theorem setUIntegral_congr_fun_ae₀ {f g : α → ℝ≥0∞} {s : Set α}
    (hs : NullMeasurableSet s μ) (hfg : ∀ᵐ x ∂μ, x ∈ s → f x = g x) :
    ∫⁺ x in s, f x ∂μ = ∫⁺ x in s, g x ∂μ :=
  uintegral_congr_ae <| (ae_restrict_iff'₀ hs).2 hfg

theorem setUIntegral_congr_fun_ae {f g : α → ℝ≥0∞} {s : Set α}
    (hs : MeasurableSet s) (hfg : ∀ᵐ x ∂μ, x ∈ s → f x = g x) :
    ∫⁺ x in s, f x ∂μ = ∫⁺ x in s, g x ∂μ :=
  setUIntegral_congr_fun_ae₀ hs.nullMeasurableSet hfg

theorem setUIntegral_congr_fun₀ {f g : α → ℝ≥0∞} {s : Set α}
    (hs : NullMeasurableSet s μ) (hfg : Set.EqOn f g s) :
    ∫⁺ x in s, f x ∂μ = ∫⁺ x in s, g x ∂μ :=
  setUIntegral_congr_fun_ae₀ hs (Filter.Eventually.of_forall hfg)

theorem setUIntegral_congr_fun {f g : α → ℝ≥0∞} {s : Set α}
    (hs : MeasurableSet s) (hfg : Set.EqOn f g s) :
    ∫⁺ x in s, f x ∂μ = ∫⁺ x in s, g x ∂μ :=
  setUIntegral_congr_fun₀ hs.nullMeasurableSet hfg

lemma setUIntegral_eq_zero₀ {f : α → ℝ≥0∞} {s : Set α}
    (hs : NullMeasurableSet s μ) (hs' : Set.EqOn f 0 s) :
    ∫⁺ x in s, f x ∂μ = 0 := by
  simp [setUIntegral_congr_fun₀ hs hs']

lemma setUIntegral_eq_zero {f : α → ℝ≥0∞} {s : Set α}
    (hs : MeasurableSet s) (hs' : Set.EqOn f 0 s) :
    ∫⁺ x in s, f x ∂μ = 0 :=
  setUIntegral_eq_zero₀ hs.nullMeasurableSet hs'

section

theorem uintegral_eq_zero_of_ae_eq_zero {f : α → ℝ≥0∞} (h : f =ᵐ[μ] 0) :
    ∫⁺ a, f a ∂μ = 0 :=
  (uintegral_congr_ae h).trans uintegral_zero

@[simp]
theorem uintegral_eq_zero_iff {f : α → ℝ≥0∞} : ∫⁺ a, f a ∂μ = 0 ↔ f =ᵐ[μ] 0 := by
  refine ⟨fun hf ↦ ?_, uintegral_eq_zero_of_ae_eq_zero⟩
  obtain ⟨g, hg, hfg, h⟩ := exists_measurable_ge_uintegral_eq_lintegral μ f
  filter_upwards [(lintegral_eq_zero_iff hg).mp (h.symm.trans hf)] with x hx
  exact nonpos_iff_eq_zero.mp ((hfg x).trans_eq hx)

theorem setUIntegral_eq_zero_iff {s : Set α} (hs : MeasurableSet s) {f : α → ℝ≥0∞} :
    ∫⁺ a in s, f a ∂μ = 0 ↔ ∀ᵐ x ∂μ, x ∈ s → f x = 0 :=
  uintegral_eq_zero_iff.trans (ae_restrict_iff' hs)

theorem uintegral_pos_iff_support {f : α → ℝ≥0∞} :
    (0 < ∫⁺ a, f a ∂μ) ↔ 0 < μ (Function.support f) := by
  simp [pos_iff_ne_zero, Filter.EventuallyEq, ae_iff, Function.support]

theorem setUIntegral_pos_iff {f : α → ℝ≥0∞} (hf : Measurable f) {s : Set α} :
    0 < ∫⁺ a in s, f a ∂μ ↔ 0 < μ (Function.support f ∩ s) := by
  rw [uintegral_pos_iff_support, Measure.restrict_apply (measurableSet_support hf)]

theorem setUIntegral_pos_iff' {f : α → ℝ≥0∞} {s : Set α} (hs : MeasurableSet s) :
    0 < ∫⁺ a in s, f a ∂μ ↔ 0 < μ (Function.support f ∩ s) := by
  rw [uintegral_pos_iff_support, Measure.restrict_apply' hs]

end

/-- If `f` has finite upper integral, then `∫⁺ x in s, f x ∂μ` is absolutely continuous in `s`:
it tends to zero as `μ s` tends to zero. This lemma states this fact in terms of `ε` and `δ`. -/
theorem exists_pos_setUIntegral_lt_of_measure_lt {f : α → ℝ≥0∞}
    (h : ∫⁺ x, f x ∂μ ≠ ∞) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ δ > 0, ∀ s, μ s < δ → ∫⁺ x in s, f x ∂μ < ε := by
  obtain ⟨g, hg, hfg, hg_top⟩ := uintegral_lt_iff.mp h.lt_top
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_setLIntegral_lt_of_measure_lt hg_top.ne hε
  exact ⟨δ, hδ, fun s hs ↦ (uintegral_le_lintegral hg hfg).trans_lt (hδs s hs)⟩

/-- If `f` has finite upper integral, then `∫⁺ x in s, f x ∂μ` is absolutely continuous in `s`:
it tends to zero as `μ s` tends to zero. -/
theorem tendsto_setUIntegral_zero {ι} {f : α → ℝ≥0∞} (h : ∫⁺ x, f x ∂μ ≠ ∞)
    {l : Filter ι} {s : ι → Set α} (hl : Tendsto (μ ∘ s) l (𝓝 0)) :
    Tendsto (fun i ↦ ∫⁺ x in s i, f x ∂μ) l (𝓝 0) := by
  refine ENNReal.nhds_zero_basis.tendsto_right_iff.mpr fun ε hε ↦ ?_
  obtain ⟨δ, hδ, hδs⟩ := exists_pos_setUIntegral_lt_of_measure_lt h hε.ne'
  exact (hl.eventually (gt_mem_nhds hδ)).mono fun i hi ↦ hδs _ hi

@[simp]
theorem uintegral_smul_measure {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (c : R) (f : α → ℝ≥0∞) : ∫⁺ a, f a ∂c • μ = c • ∫⁺ a, f a ∂μ := by
  rw [← smul_one_mul c (∫⁺ a, f a ∂μ)]
  apply le_antisymm
  · obtain ⟨g, hg, hfg, h⟩ := exists_measurable_ge_uintegral_eq_lintegral μ f
    grw [h, uintegral_le_lintegral hg hfg, lintegral_smul_measure, smul_one_mul]
  · obtain ⟨g, hg, hfg, h⟩ := exists_measurable_ge_uintegral_eq_lintegral (c • μ) f
    grw [h, uintegral_le_lintegral hg hfg, smul_one_mul, ← lintegral_smul_measure]

lemma setUIntegral_smul_measure {R : Type*} [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0∞ ℝ≥0∞]
    (c : R) (f : α → ℝ≥0∞) (s : Set α) :
    ∫⁺ a in s, f a ∂(c • μ) = c • ∫⁺ a in s, f a ∂μ := by
  rw [Measure.restrict_smul, uintegral_smul_measure]

@[simp]
theorem uintegral_zero_measure {m : MeasurableSpace α} (f : α → ℝ≥0∞) :
    ∫⁺ a, f a ∂(0 : Measure α) = 0 := by
  simp [uintegral_eq_lintegral_ae]

@[simp]
theorem uintegral_add_measure (f : α → ℝ≥0∞) (μ ν : Measure α) :
    ∫⁺ a, f a ∂(μ + ν) = ∫⁺ a, f a ∂μ + ∫⁺ a, f a ∂ν := by
  simp only [uintegral_def, lintegral_add_measure, iInf_and', iInf_subtype']
  refine (ENNReal.iInf_add_iInf ?_).symm
  rintro ⟨g, hg, hfg⟩ ⟨h, hh, hfh⟩
  refine ⟨⟨g ⊓ h, hg.inf hh, le_inf hfg hfh⟩, ?_⟩
  exact add_le_add (lintegral_mono inf_le_left) (lintegral_mono inf_le_right)

@[simp]
theorem uintegral_finsetSum_measure {ι} (s : Finset ι) (f : α → ℝ≥0∞)
    (μ : ι → Measure α) :
    ∫⁺ a, f a ∂(∑ i ∈ s, μ i) = ∑ i ∈ s, ∫⁺ a, f a ∂μ i :=
  let F : Measure α →+ ℝ≥0∞ :=
    { toFun := (uintegral · f)
      map_zero' := uintegral_zero_measure f
      map_add' := uintegral_add_measure f }
  map_sum F μ s

theorem le_uintegral_sum_measure {m : MeasurableSpace α} {ι} (f : α → ℝ≥0∞)
    (μ : ι → Measure α) :
    ∑' i, ∫⁺ a, f a ∂μ i ≤ ∫⁺ a, f a ∂Measure.sum μ := by
  rw [uintegral_def]
  refine le_iInf fun g ↦ le_iInf fun hg ↦ le_iInf fun hfg ↦ ?_
  grw [lintegral_sum_measure, tsum_le_tsum (fun i ↦ uintegral_le_lintegral hg hfg)]

@[simp]
theorem uintegral_sum_measure {m : MeasurableSpace α} {ι} [Countable ι]
    (f : α → ℝ≥0∞) (μ : ι → Measure α) :
    ∫⁺ a, f a ∂Measure.sum μ = ∑' i, ∫⁺ a, f a ∂μ i := by
  refine le_antisymm ?_ (le_uintegral_sum_measure f μ)
  obtain ⟨g, hg, hfg, h⟩ := exists_measurable_ge_forall_uintegral_eq μ f
  grw [uintegral_le_lintegral hg hfg, lintegral_sum_measure]
  simp [h, uintegral_eq_lintegral hg]

theorem uintegral_sum_measure_of_aemeasurable {m : MeasurableSpace α} {ι}
    (f : α → ℝ≥0∞) (μ : ι → Measure α) (hf : AEMeasurable f (Measure.sum μ)) :
    ∫⁺ a, f a ∂Measure.sum μ = ∑' i, ∫⁺ a, f a ∂μ i := by
  rw [uintegral_eq_lintegral_ae hf, lintegral_sum_measure]
  refine tsum_congr fun i ↦ ?_
  rw [uintegral_eq_lintegral_ae (hf.mono_measure (Measure.le_sum μ i))]

theorem uintegral_sum_measure_of_measurable {m : MeasurableSpace α} {ι}
    (f : α → ℝ≥0∞) (μ : ι → Measure α) (hf : Measurable f) :
    ∫⁺ a, f a ∂Measure.sum μ = ∑' i, ∫⁺ a, f a ∂μ i :=
  uintegral_sum_measure_of_aemeasurable f μ hf.aemeasurable

theorem hasSum_uintegral_measure {ι} {_ : MeasurableSpace α} [Countable ι]
    (f : α → ℝ≥0∞) (μ : ι → Measure α) :
    HasSum (fun i ↦ ∫⁺ a, f a ∂μ i) (∫⁺ a, f a ∂Measure.sum μ) :=
  (uintegral_sum_measure f μ).symm ▸ CompleteLattice.summable.hasSum

theorem hasSum_uintegral_measure_of_aemeasurable {ι} {_ : MeasurableSpace α}
    (f : α → ℝ≥0∞) (μ : ι → Measure α) (hf : AEMeasurable f (Measure.sum μ)) :
    HasSum (fun i ↦ ∫⁺ a, f a ∂μ i) (∫⁺ a, f a ∂Measure.sum μ) :=
  (uintegral_sum_measure_of_aemeasurable f μ hf).symm ▸ CompleteLattice.summable.hasSum

theorem hasSum_uintegral_measure_of_measurable {ι} {_ : MeasurableSpace α}
    (f : α → ℝ≥0∞) (μ : ι → Measure α) (hf : Measurable f) :
    HasSum (fun i ↦ ∫⁺ a, f a ∂μ i) (∫⁺ a, f a ∂Measure.sum μ) :=
  hasSum_uintegral_measure_of_aemeasurable f μ hf.aemeasurable

@[simp]
theorem uintegral_of_isEmpty {α} [MeasurableSpace α] [IsEmpty α]
    (μ : Measure α) (f : α → ℝ≥0∞) : ∫⁺ x, f x ∂μ = 0 := by
  rw [Subsingleton.elim μ 0, uintegral_zero_measure]

theorem setUIntegral_empty (f : α → ℝ≥0∞) : ∫⁺ x in ∅, f x ∂μ = 0 := by
  rw [Measure.restrict_empty, uintegral_zero_measure]

theorem setUIntegral_univ (f : α → ℝ≥0∞) : ∫⁺ x in Set.univ, f x ∂μ = ∫⁺ x, f x ∂μ := by
  rw [Measure.restrict_univ]

theorem setUIntegral_measure_zero (s : Set α) (f : α → ℝ≥0∞) (hs' : μ s = 0) :
    ∫⁺ x in s, f x ∂μ = 0 := by
  rw [Measure.restrict_eq_zero.mpr hs', uintegral_zero_measure]

theorem uintegral_rw₁ {f f' : α → β} (h : f =ᵐ[μ] f') (g : β → ℝ≥0∞) :
    ∫⁺ a, g (f a) ∂μ = ∫⁺ a, g (f' a) ∂μ :=
  uintegral_congr_ae (h.fun_comp g)

theorem uintegral_rw₂ {f₁ f₁' : α → β} {f₂ f₂' : α → γ}
    (h₁ : f₁ =ᵐ[μ] f₁') (h₂ : f₂ =ᵐ[μ] f₂') (g : β → γ → ℝ≥0∞) :
    ∫⁺ a, g (f₁ a) (f₂ a) ∂μ = ∫⁺ a, g (f₁' a) (f₂' a) ∂μ :=
  uintegral_congr_ae (h₁.comp₂ g h₂)

theorem uintegral_indicator_le (f : α → ℝ≥0∞) (s : Set α) :
    ∫⁺ a, s.indicator f a ∂μ ≤ ∫⁺ a in s, f a ∂μ := by
  obtain ⟨g, hg, hfg, h⟩ := exists_measurable_ge_uintegral_eq_lintegral (μ.restrict s) f
  obtain ⟨t, hst, ht, hgt⟩ := exists_measurable_superset_setLIntegral_eq hg.aemeasurable s
  grw [h, ← hgt, ← lintegral_indicator ht, uintegral_le_lintegral (hg.indicator ht)]
  grw [hfg, hst]

@[simp]
theorem uintegral_indicator {s : Set α} (hs : MeasurableSet s) (f : α → ℝ≥0∞) :
    ∫⁺ a, s.indicator f a ∂μ = ∫⁺ a in s, f a ∂μ := by
  refine le_antisymm (uintegral_indicator_le f s) ?_
  grw [← uintegral_congr_ae (indicator_ae_eq_restrict hs.nullMeasurableSet)]
  exact setUIntegral_le_uintegral s _

theorem uintegral_indicator₀ {s : Set α} (hs : NullMeasurableSet s μ) (f : α → ℝ≥0∞) :
    ∫⁺ a, s.indicator f a ∂μ = ∫⁺ a in s, f a ∂μ := by
  refine le_antisymm (uintegral_indicator_le f s) ?_
  rw [← uintegral_congr_ae (indicator_ae_eq_restrict hs)]
  exact setUIntegral_le_uintegral s _

lemma setUIntegral_indicator₀ (f : α → ℝ≥0∞) {s t : Set α}
    (hs : NullMeasurableSet s (μ.restrict t)) :
    ∫⁺ a in t, s.indicator f a ∂μ = ∫⁺ a in s ∩ t, f a ∂μ := by
  rw [uintegral_indicator₀ hs, Measure.restrict_restrict₀ hs]

lemma setUIntegral_indicator {s t : Set α} (hs : MeasurableSet s) (f : α → ℝ≥0∞) :
    ∫⁺ a in t, s.indicator f a ∂μ = ∫⁺ a in s ∩ t, f a ∂μ :=
  setUIntegral_indicator₀ f hs.nullMeasurableSet

theorem uintegral_indicator_const (s : Set α) (c : ℝ≥0∞) :
    ∫⁺ a, s.indicator (fun _ ↦ c) a ∂μ = c * μ s := by
  refine le_antisymm ?_ ?_
  · grw [uintegral_indicator_le, setUIntegral_const]
  · grw [← setUIntegral_const, ← setUIntegral_le_uintegral s (s.indicator fun _ ↦ c)]
    exact setUIntegral_mono measurable_const fun x hx ↦ by simp [hx]

lemma setUIntegral_eq_of_support_subset {s : Set α} {f : α → ℝ≥0∞} (hsf : f.support ⊆ s) :
    ∫⁺ x in s, f x ∂μ = ∫⁺ x, f x ∂μ := by
  refine le_antisymm (setUIntegral_le_uintegral s f) ?_
  simpa only [Set.indicator_eq_self.mpr hsf] using uintegral_indicator_le f s

theorem setUIntegral_eq_const {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (r : ℝ≥0∞) :
    ∫⁺ x in {x | f x = r}, f x ∂μ = r * μ {x | f x = r} := by
  rw [← setUIntegral_const]
  apply setUIntegral_congr_fun₀ (hf.nullMeasurableSet_preimage (measurableSet_singleton r))
  exact fun _ hx ↦ hx

@[to_fun (attr := simp) uintegral_indicator_fun_one]
theorem uintegral_indicator_one (s : Set α) : ∫⁺ a, s.indicator 1 a ∂μ = μ s := by
  simp [Pi.one_def, uintegral_indicator_const]

theorem Measure.le_iff_uintegral (ν : Measure α) :
    μ ≤ ν ↔ ∀ f : α → ℝ≥0∞, Measurable f → ∫⁺ a, f a ∂μ ≤ ∫⁺ a, f a ∂ν := by
  refine ⟨fun h _ _ ↦ uintegral_mono' h le_rfl, fun h ↦ ?_⟩
  refine Measure.le_iff.mpr fun s hs ↦ ?_
  simpa using h (s.indicator 1) (measurable_one.indicator hs)

theorem Measure.le_of_uintegral (ν : Measure α)
    (hμν : ∀ f : α → ℝ≥0∞, Measurable f → ∫⁺ a, f a ∂μ ≤ ∫⁺ a, f a ∂ν) : μ ≤ ν :=
  (μ.le_iff_uintegral ν).mpr hμν

theorem Measure.ext_iff_uintegral (ν : Measure α) :
    μ = ν ↔ ∀ f : α → ℝ≥0∞, Measurable f → ∫⁺ a, f a ∂μ = ∫⁺ a, f a ∂ν := by
  refine ⟨fun h _ _ ↦ by rw [h], fun h ↦ ?_⟩
  ext s hs
  simpa using h (s.indicator 1) (measurable_one.indicator hs)

theorem Measure.ext_of_uintegral (ν : Measure α)
    (hμν : ∀ f : α → ℝ≥0∞, Measurable f → ∫⁺ a, f a ∂μ = ∫⁺ a, f a ∂ν) : μ = ν :=
  (μ.ext_iff_uintegral ν).mpr hμν

open Measure
open scoped Function

theorem uintegral_iUnion₀ [Countable β] {s : β → Set α} (hm : ∀ i, NullMeasurableSet (s i) μ)
    (hd : Pairwise (AEDisjoint μ on s)) (f : α → ℝ≥0∞) :
    ∫⁺ a in ⋃ i, s i, f a ∂μ = ∑' i, ∫⁺ a in s i, f a ∂μ := by
  rw [Measure.restrict_iUnion_ae hd hm, uintegral_sum_measure]

theorem uintegral_iUnion [Countable β] {s : β → Set α} (hm : ∀ i, MeasurableSet (s i))
    (hd : Pairwise (Disjoint on s)) (f : α → ℝ≥0∞) :
    ∫⁺ a in ⋃ i, s i, f a ∂μ = ∑' i, ∫⁺ a in s i, f a ∂μ :=
  uintegral_iUnion₀ (fun i ↦ (hm i).nullMeasurableSet) hd.aedisjoint f

theorem uintegral_biUnion₀ {t : Set β} {s : β → Set α} (ht : t.Countable)
    (hm : ∀ i ∈ t, NullMeasurableSet (s i) μ) (hd : t.Pairwise (AEDisjoint μ on s))
    (f : α → ℝ≥0∞) :
    ∫⁺ a in ⋃ i ∈ t, s i, f a ∂μ = ∑' i : t, ∫⁺ a in s i, f a ∂μ := by
  have := ht.to_subtype
  rw [Set.biUnion_eq_iUnion, uintegral_iUnion₀ (SetCoe.forall'.1 hm) (hd.subtype _ _)]

theorem uintegral_biUnion {t : Set β} {s : β → Set α} (ht : t.Countable)
    (hm : ∀ i ∈ t, MeasurableSet (s i)) (hd : t.PairwiseDisjoint s) (f : α → ℝ≥0∞) :
    ∫⁺ a in ⋃ i ∈ t, s i, f a ∂μ = ∑' i : t, ∫⁺ a in s i, f a ∂μ :=
  uintegral_biUnion₀ ht (fun i hi ↦ (hm i hi).nullMeasurableSet) hd.aedisjoint f

theorem uintegral_biUnion_finset₀ {s : Finset β} {t : β → Set α}
    (hd : Set.Pairwise (↑s) (AEDisjoint μ on t)) (hm : ∀ b ∈ s, NullMeasurableSet (t b) μ)
    (f : α → ℝ≥0∞) : ∫⁺ a in ⋃ b ∈ s, t b, f a ∂μ = ∑ b ∈ s, ∫⁺ a in t b, f a ∂μ := by
  rw [← Finset.tsum_subtype' s (fun i ↦ ∫⁺ a in t i, f a ∂μ)]
  exact uintegral_biUnion₀ s.countable_toSet hm hd f

theorem uintegral_biUnion_finset {s : Finset β} {t : β → Set α} (hd : Set.PairwiseDisjoint (↑s) t)
    (hm : ∀ b ∈ s, MeasurableSet (t b)) (f : α → ℝ≥0∞) :
    ∫⁺ a in ⋃ b ∈ s, t b, f a ∂μ = ∑ b ∈ s, ∫⁺ a in t b, f a ∂μ :=
  uintegral_biUnion_finset₀ hd.aedisjoint (fun b hb ↦ (hm b hb).nullMeasurableSet) f

theorem uintegral_iUnion_le [Countable β] (s : β → Set α) (f : α → ℝ≥0∞) :
    ∫⁺ a in ⋃ i, s i, f a ∂μ ≤ ∑' i, ∫⁺ a in s i, f a ∂μ := by
  grw [← uintegral_sum_measure, uintegral_mono' restrict_iUnion_le le_rfl]

theorem uintegral_union {f : α → ℝ≥0∞} {A B : Set α} (hB : MeasurableSet B) (hAB : Disjoint A B) :
    ∫⁺ a in A ∪ B, f a ∂μ = ∫⁺ a in A, f a ∂μ + ∫⁺ a in B, f a ∂μ := by
  rw [restrict_union hAB hB, uintegral_add_measure]

theorem uintegral_union_le (f : α → ℝ≥0∞) (s t : Set α) :
    ∫⁺ a in s ∪ t, f a ∂μ ≤ ∫⁺ a in s, f a ∂μ + ∫⁺ a in t, f a ∂μ := by
  grw [← uintegral_add_measure, uintegral_mono' (restrict_union_le _ _) le_rfl]

theorem uintegral_inter_add_sdiff {B : Set α} (f : α → ℝ≥0∞) (A : Set α) (hB : MeasurableSet B) :
    ∫⁺ x in A ∩ B, f x ∂μ + ∫⁺ x in A \ B, f x ∂μ = ∫⁺ x in A, f x ∂μ := by
  rw [← uintegral_add_measure, restrict_inter_add_sdiff _ hB]

theorem uintegral_add_compl₀ (f : α → ℝ≥0∞) {s : Set α} (hs : NullMeasurableSet s μ) :
    ∫⁺ x in s, f x ∂μ + ∫⁺ x in sᶜ, f x ∂μ = ∫⁺ x, f x ∂μ := by
  rw [← uintegral_add_measure, Measure.restrict_add_restrict_compl₀ hs]

theorem uintegral_add_compl (f : α → ℝ≥0∞) {s : Set α} (hs : MeasurableSet s) :
    ∫⁺ x in s, f x ∂μ + ∫⁺ x in sᶜ, f x ∂μ = ∫⁺ x, f x ∂μ :=
  uintegral_add_compl₀ f hs.nullMeasurableSet

lemma uintegral_piecewise (hs : NullMeasurableSet s μ) (f g : α → ℝ≥0∞)
    [∀ j, Decidable (j ∈ s)] :
    ∫⁺ a, s.piecewise f g a ∂μ = ∫⁺ a in s, f a ∂μ + ∫⁺ a in sᶜ, g a ∂μ := by
  rw [← uintegral_add_compl₀ _ hs]
  congr 1
  · exact setUIntegral_congr_fun₀ hs fun _ ↦ Set.piecewise_eq_of_mem _ _ _
  · exact setUIntegral_congr_fun₀ hs.compl fun _ ↦ Set.piecewise_eq_of_notMem _ _ _

theorem setUIntegral_compl₀ {f : α → ℝ≥0∞} {s : Set α} (hsm : NullMeasurableSet s μ)
    (hfs : ∫⁺ x in s, f x ∂μ ≠ ∞) :
    ∫⁺ x in sᶜ, f x ∂μ = ∫⁺ x, f x ∂μ - ∫⁺ x in s, f x ∂μ := by
  rw [← uintegral_add_compl₀ f hsm, ENNReal.add_sub_cancel_left hfs]

theorem setUIntegral_compl {f : α → ℝ≥0∞} {s : Set α} (hsm : MeasurableSet s)
    (hfs : ∫⁺ x in s, f x ∂μ ≠ ∞) :
    ∫⁺ x in sᶜ, f x ∂μ = ∫⁺ x, f x ∂μ - ∫⁺ x in s, f x ∂μ :=
  setUIntegral_compl₀ hsm.nullMeasurableSet hfs

theorem setUIntegral_iUnion_of_directed {ι : Type*} [Countable ι]
    (f : α → ℝ≥0∞) {s : ι → Set α} (hd : Directed (· ⊆ ·) s) :
    ∫⁺ x in ⋃ i, s i, f x ∂μ = ⨆ i, ∫⁺ x in s i, f x ∂μ := by
  refine le_antisymm ?_ (iSup_le fun i ↦ uintegral_mono_set (Set.subset_iUnion s i))
  obtain ⟨g, hg, hfg, h⟩ :=
    exists_measurable_ge_forall_uintegral_eq (fun i ↦ μ.restrict (s i)) f
  grw [uintegral_le_lintegral hg hfg, setLIntegral_iUnion_of_directed _ hd]
  simp [h, uintegral_eq_lintegral hg]

theorem uintegral_max {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ) :
    ∫⁺ x, max (f x) (g x) ∂μ =
      ∫⁺ x in {x | f x ≤ g x}, g x ∂μ + ∫⁺ x in {x | g x < f x}, f x ∂μ := by
  rw [uintegral_eq_lintegral_ae (hf.max hg), uintegral_eq_lintegral_ae hg.restrict,
    uintegral_eq_lintegral_ae hf.restrict, lintegral_max hf hg]

theorem setUIntegral_max {f g : α → ℝ≥0∞} (hf : AEMeasurable f μ) (hg : AEMeasurable g μ)
    (s : Set α) :
    ∫⁺ x in s, max (f x) (g x) ∂μ =
      ∫⁺ x in s ∩ {x | f x ≤ g x}, g x ∂μ + ∫⁺ x in s ∩ {x | g x < f x}, f x ∂μ := by
  rw [uintegral_eq_lintegral_ae (hf.max hg).restrict, uintegral_eq_lintegral_ae hg.restrict,
    uintegral_eq_lintegral_ae hf.restrict, setLIntegral_max hf hg]

/-- The upper integral of an essentially bounded function over a set of finite measure is finite. -/
theorem setUIntegral_lt_top_of_ae_le_nnreal {s : Set α} (hs : μ s ≠ ∞) {f : α → ℝ≥0∞}
    (hbdd : ∃ y : ℝ≥0, ∀ᵐ x ∂μ.restrict s, f x ≤ y) :
    ∫⁺ x in s, f x ∂μ < ∞ := by
  grw [uintegral_mono_ae hbdd.choose_spec]
  simp [ENNReal.mul_lt_top, hs.lt_top]

theorem setUIntegral_lt_top_of_le_nnreal₀ {s : Set α} (hs : μ s ≠ ∞) {f : α → ℝ≥0∞}
    (hbdd : ∃ y : ℝ≥0, ∀ x ∈ s, f x ≤ y) (hsm : NullMeasurableSet s μ) :
    ∫⁺ x in s, f x ∂μ < ∞ := by
  obtain ⟨M, hM⟩ := hbdd
  exact setUIntegral_lt_top_of_ae_le_nnreal hs
    ⟨M, (ae_restrict_iff'₀ hsm).2 (Filter.Eventually.of_forall hM)⟩

theorem setUIntegral_lt_top_of_le_nnreal' {s : Set α} (hs : μ s ≠ ∞)
    {f : α → ℝ≥0∞} (hbdd : ∃ y : ℝ≥0, ∀ x ∈ s, f x ≤ y)
    (hf : AEMeasurable f (μ.restrict s)) : ∫⁺ x in s, f x ∂μ < ∞ := by
  rw [uintegral_eq_lintegral_ae hf]
  exact setLIntegral_lt_top_of_le_nnreal hs hbdd

theorem setUIntegral_lt_top_of_bddAbove₀ {s : Set α} (hs : μ s ≠ ∞) {f : α → ℝ≥0}
    (hbdd : BddAbove (f '' s)) (hsm : NullMeasurableSet s μ) : ∫⁺ x in s, f x ∂μ < ∞ := by
  refine setUIntegral_lt_top_of_le_nnreal₀ hs ?_ hsm
  exact hbdd.imp fun _ hM x hx ↦ ENNReal.coe_le_coe.mpr (hM (Set.mem_image_of_mem f hx))

theorem setUIntegral_lt_top_of_bddAbove {s : Set α} (hs : μ s ≠ ∞)
    {f : α → ℝ≥0} (hbdd : BddAbove (f '' s)) (hf : AEMeasurable f (μ.restrict s)) :
    ∫⁺ x in s, f x ∂μ < ∞ := by
  refine setUIntegral_lt_top_of_le_nnreal' hs ?_ hf.coe_nnreal_ennreal
  exact hbdd.imp fun _ hM x hx ↦ ENNReal.coe_le_coe.mpr (hM (Set.mem_image_of_mem f hx))

theorem setUIntegral_lt_top_of_isCompact₀ [TopologicalSpace α] {s : Set α}
    (hs : μ s ≠ ∞) (hsc : IsCompact s) {f : α → ℝ≥0} (hf : ContinuousOn f s)
    (hsm : NullMeasurableSet s μ) : ∫⁺ x in s, f x ∂μ < ∞ :=
  setUIntegral_lt_top_of_bddAbove₀ hs (hsc.image_of_continuousOn hf).bddAbove hsm

theorem setUIntegral_lt_top_of_isCompact [TopologicalSpace α] {s : Set α}
    (hs : μ s ≠ ∞) (hsc : IsCompact s) {f : α → ℝ≥0} (hf : ContinuousOn f s)
    (hfm : AEMeasurable f (μ.restrict s)) : ∫⁺ x in s, f x ∂μ < ∞ :=
  setUIntegral_lt_top_of_bddAbove hs (hsc.image_of_continuousOn hf).bddAbove hfm

end Basic

end MeasureTheory
