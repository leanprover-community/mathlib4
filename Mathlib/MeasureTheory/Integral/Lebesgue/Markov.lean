/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Johannes Hölzl
-/
module

public import Mathlib.MeasureTheory.Integral.Lebesgue.Add

/-!
# Markov's inequality

The classical form of Markov's inequality states that for a nonnegative random variable `X` and
real number `ε > 0`, `P(X ≥ ε) ≤ E(X) / ε`. Multiplying both sides by the measure of the space gives
the measure-theoretic form:
```
μ { x | ε ≤ f x } ≤ (∫⁻ a, f a ∂μ) / ε
```
This file proves a few variants of the inequality and other lemmas that depend on it.
-/

public section

namespace MeasureTheory

open Function Set Filter ENNReal

open scoped Topology

variable {α : Type*} {mα : MeasurableSpace α} {μ : Measure α}

/-- A version of **Markov's inequality** for two functions. It doesn't follow from the standard
Markov's inequality because we only assume measurability of `g`, not `f`. -/
theorem lintegral_add_mul_meas_add_le_le_lintegral {f g : α → ℝ≥0∞} (hle : f ≤ᵐ[μ] g)
    (hg : AEMeasurable g μ) (ε : ℝ≥0∞) :
    ∫⁻ a, f a ∂μ + ε * μ { x | f x + ε ≤ g x } ≤ ∫⁻ a, g a ∂μ := by
  rcases exists_measurable_le_lintegral_eq μ f with ⟨φ, hφm, hφ_le, hφ_eq⟩
  calc
    ∫⁻ x, f x ∂μ + ε * μ { x | f x + ε ≤ g x } = ∫⁻ x, φ x ∂μ + ε * μ { x | f x + ε ≤ g x } := by
      rw [hφ_eq]
    _ ≤ ∫⁻ x, φ x ∂μ + ε * μ { x | φ x + ε ≤ g x } := by
      gcongr
      exact hφ_le _
    _ = ∫⁻ x, φ x + indicator { x | φ x + ε ≤ g x } (fun _ => ε) x ∂μ := by
      rw [lintegral_add_left hφm, lintegral_indicator₀, setLIntegral_const]
      exact measurableSet_le (hφm.nullMeasurable.measurable'.add_const _) hg.nullMeasurable
    _ ≤ ∫⁻ x, g x ∂μ := lintegral_mono_ae (hle.mono fun x hx₁ => ?_)
  simp only [indicator_apply]; split_ifs with hx₂
  exacts [hx₂, (add_zero _).trans_le <| (hφ_le x).trans hx₁]

/-- **Markov's inequality** also known as **Chebyshev's first inequality**. -/
theorem mul_meas_ge_le_lintegral₀ {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (ε : ℝ≥0∞) :
    ε * μ { x | ε ≤ f x } ≤ ∫⁻ a, f a ∂μ := by
  simpa only [lintegral_zero, zero_add] using
    lintegral_add_mul_meas_add_le_le_lintegral (ae_of_all _ fun x => zero_le) hf ε

/-- **Markov's inequality** also known as **Chebyshev's first inequality**. For a version assuming
`AEMeasurable`, see `mul_meas_ge_le_lintegral₀`. -/
theorem mul_meas_ge_le_lintegral {f : α → ℝ≥0∞} (hf : Measurable f) (ε : ℝ≥0∞) :
    ε * μ { x | ε ≤ f x } ≤ ∫⁻ a, f a ∂μ :=
  mul_meas_ge_le_lintegral₀ hf.aemeasurable ε

lemma meas_le_lintegral₀ {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    {s : Set α} (hs : ∀ x ∈ s, 1 ≤ f x) : μ s ≤ ∫⁻ a, f a ∂μ := by
  apply le_trans _ (mul_meas_ge_le_lintegral₀ hf 1)
  rw [one_mul]
  exact measure_mono hs

lemma lintegral_le_meas {s : Set α} {f : α → ℝ≥0∞} (hf : ∀ a, f a ≤ 1) (h'f : ∀ a ∈ sᶜ, f a = 0) :
    ∫⁻ a, f a ∂μ ≤ μ s := by
  apply (lintegral_mono (fun x ↦ ?_)).trans (lintegral_indicator_one_le s)
  by_cases hx : x ∈ s
  · simpa [hx] using hf x
  · simpa [hx] using h'f x hx

lemma setLIntegral_le_meas {s t : Set α} (hs : MeasurableSet s)
    {f : α → ℝ≥0∞} (hf : ∀ a ∈ s, a ∈ t → f a ≤ 1)
    (hf' : ∀ a ∈ s, a ∉ t → f a = 0) : ∫⁻ a in s, f a ∂μ ≤ μ t := by
  rw [← lintegral_indicator hs]
  refine lintegral_le_meas (fun a ↦ ?_) (by simp_all)
  by_cases has : a ∈ s <;> [by_cases hat : a ∈ t; skip] <;> simp [*]

theorem lintegral_eq_top_of_measure_eq_top_ne_zero {f : α → ℝ≥0∞} (hf : AEMeasurable f μ)
    (hμf : μ {x | f x = ∞} ≠ 0) : ∫⁻ x, f x ∂μ = ∞ :=
  eq_top_iff.mpr <|
    calc
      ∞ = ∞ * μ { x | ∞ ≤ f x } := by simp [hμf]
      _ ≤ ∫⁻ x, f x ∂μ := mul_meas_ge_le_lintegral₀ hf ∞

theorem setLIntegral_eq_top_of_measure_eq_top_ne_zero {f : α → ℝ≥0∞} {s : Set α}
    (hf : AEMeasurable f (μ.restrict s)) (hμf : μ ({x ∈ s | f x = ∞}) ≠ 0) :
    ∫⁻ x in s, f x ∂μ = ∞ :=
  lintegral_eq_top_of_measure_eq_top_ne_zero hf <|
    mt (eq_bot_mono <| by rw [← ofPred_inter_eq_sep]; exact Measure.le_restrict_apply _ _) hμf

theorem measure_eq_top_of_lintegral_ne_top {f : α → ℝ≥0∞}
    (hf : AEMeasurable f μ) (hμf : ∫⁻ x, f x ∂μ ≠ ∞) : μ {x | f x = ∞} = 0 :=
  of_not_not fun h => hμf <| lintegral_eq_top_of_measure_eq_top_ne_zero hf h

theorem measure_eq_top_of_setLIntegral_ne_top {f : α → ℝ≥0∞} {s : Set α}
    (hf : AEMeasurable f (μ.restrict s)) (hμf : ∫⁻ x in s, f x ∂μ ≠ ∞) :
    μ ({x ∈ s | f x = ∞}) = 0 :=
  of_not_not fun h => hμf <| setLIntegral_eq_top_of_measure_eq_top_ne_zero hf h

/-- **Markov's inequality**, also known as **Chebyshev's first inequality**. -/
theorem meas_ge_le_lintegral_div {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) {ε : ℝ≥0∞} (hε : ε ≠ 0)
    (hε' : ε ≠ ∞) : μ { x | ε ≤ f x } ≤ (∫⁻ a, f a ∂μ) / ε :=
  (ENNReal.le_div_iff_mul_le (Or.inl hε) (Or.inl hε')).2 <| by
    rw [mul_comm]
    exact mul_meas_ge_le_lintegral₀ hf ε

theorem ae_eq_of_ae_le_of_lintegral_le {f g : α → ℝ≥0∞} (hfg : f ≤ᵐ[μ] g) (hf : ∫⁻ x, f x ∂μ ≠ ∞)
    (hg : AEMeasurable g μ) (hgf : ∫⁻ x, g x ∂μ ≤ ∫⁻ x, f x ∂μ) : f =ᵐ[μ] g := by
  have : ∀ n : ℕ, ∀ᵐ x ∂μ, g x < f x + (n : ℝ≥0∞)⁻¹ := by
    intro n
    simp only [ae_iff, not_lt]
    have : ∫⁻ x, f x ∂μ + (↑n)⁻¹ * μ { x : α | f x + (n : ℝ≥0∞)⁻¹ ≤ g x } ≤ ∫⁻ x, f x ∂μ :=
      (lintegral_add_mul_meas_add_le_le_lintegral hfg hg n⁻¹).trans hgf
    rw [(ENNReal.cancel_of_ne hf).add_le_iff_nonpos_right, nonpos_iff_eq_zero, mul_eq_zero] at this
    exact this.resolve_left (ENNReal.inv_ne_zero.2 (ENNReal.natCast_ne_top _))
  refine hfg.mp ((ae_all_iff.2 this).mono fun x hlt hle => hle.antisymm ?_)
  suffices Tendsto (fun n : ℕ => f x + (n : ℝ≥0∞)⁻¹) atTop (𝓝 (f x)) from
    ge_of_tendsto' this fun i => (hlt i).le
  simpa only [inv_top, add_zero] using
    tendsto_const_nhds.add (tendsto_inv_iff.2 ENNReal.tendsto_nat_nhds_top)

theorem lintegral_eq_iff_ae_eq_of_ae_le {f g : α → ℝ≥0∞} (hf : ∫⁻ x, f x ∂μ ≠ ∞)
    (hg : AEMeasurable g μ) (h : f ≤ᵐ[μ] g) : ∫⁻ x, f x ∂μ = ∫⁻ x, g x ∂μ ↔ f =ᵐ[μ] g :=
  ⟨fun heq ↦ ae_eq_of_ae_le_of_lintegral_le h hf hg heq.ge, lintegral_congr_ae⟩

theorem lintegral_strict_mono_of_ae_le_of_frequently_ae_lt {f g : α → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hfi : ∫⁻ x, f x ∂μ ≠ ∞) (h_le : f ≤ᵐ[μ] g) (h : ∃ᵐ x ∂μ, f x ≠ g x) :
    ∫⁻ x, f x ∂μ < ∫⁻ x, g x ∂μ := by
  contrapose! h
  exact ae_eq_of_ae_le_of_lintegral_le h_le hfi hg h

theorem lintegral_strict_mono_of_ae_le_of_ae_lt_on {f g : α → ℝ≥0∞} (hg : AEMeasurable g μ)
    (hfi : ∫⁻ x, f x ∂μ ≠ ∞) (h_le : f ≤ᵐ[μ] g) {s : Set α} (hμs : μ s ≠ 0)
    (h : ∀ᵐ x ∂μ, x ∈ s → f x < g x) : ∫⁻ x, f x ∂μ < ∫⁻ x, g x ∂μ :=
  lintegral_strict_mono_of_ae_le_of_frequently_ae_lt hg hfi h_le <|
    ((frequently_ae_mem_iff.2 hμs).and_eventually h).mono fun _x hx => (hx.2 hx.1).ne

theorem lintegral_strict_mono {f g : α → ℝ≥0∞} (hμ : μ ≠ 0) (hg : AEMeasurable g μ)
    (hfi : ∫⁻ x, f x ∂μ ≠ ∞) (h : ∀ᵐ x ∂μ, f x < g x) : ∫⁻ x, f x ∂μ < ∫⁻ x, g x ∂μ := by
  rw [Ne, ← Measure.measure_univ_eq_zero] at hμ
  refine lintegral_strict_mono_of_ae_le_of_ae_lt_on hg hfi (ae_le_of_ae_lt h) hμ ?_
  simpa using h

theorem setLIntegral_strict_mono {f g : α → ℝ≥0∞} {s : Set α} (hsm : MeasurableSet s)
    (hs : μ s ≠ 0) (hg : Measurable g) (hfi : ∫⁻ x in s, f x ∂μ ≠ ∞)
    (h : ∀ᵐ x ∂μ, x ∈ s → f x < g x) : ∫⁻ x in s, f x ∂μ < ∫⁻ x in s, g x ∂μ :=
  lintegral_strict_mono (by simp [hs]) hg.aemeasurable hfi ((ae_restrict_iff' hsm).mpr h)

/-- If `f < g` almost everywhere on `s` and `∫⁻ x in s, g x ∂μ ≤ ∫⁻ x in s, f x ∂μ < ∞`,
then `s` is a null set. -/
theorem measure_eq_zero_of_setLIntegral_le_of_ae_lt {f g : α → ℝ≥0∞} {s : Set α}
    (hg : AEMeasurable g (μ.restrict s)) (hfi : ∫⁻ x in s, f x ∂μ ≠ ∞)
    (hlt : ∀ᵐ x ∂μ.restrict s, f x < g x) (hle : ∫⁻ x in s, g x ∂μ ≤ ∫⁻ x in s, f x ∂μ) :
    μ s = 0 := by
  by_contra hs
  exact (lintegral_strict_mono (by simpa) hg hfi hlt).not_ge hle

theorem ae_lt_top' {f : α → ℝ≥0∞} (hf : AEMeasurable f μ) (h2f : ∫⁻ x, f x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, f x < ∞ := by
  simp_rw [ae_iff, ENNReal.not_lt_top]
  exact measure_eq_top_of_lintegral_ne_top hf h2f

theorem ae_lt_top {f : α → ℝ≥0∞} (hf : Measurable f) (h2f : ∫⁻ x, f x ∂μ ≠ ∞) :
    ∀ᵐ x ∂μ, f x < ∞ :=
  ae_lt_top' hf.aemeasurable h2f

section OuterMeasure

variable {ρ : OuterMeasure α}

/-- Let `ρ` be an outer measure and let `f` be an a.e. measurable function.
Suppose that `ρ (f ⁻¹' {0}) = 0`, `ρ (f ⁻¹' {∞}) = 0`, and
`ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)` for all `a < b < ∞`.
Then `ρ univ ≤ ∫⁻ x, f x ∂μ`.

The proof cuts the space into the sets `f ⁻¹' {0}`, `f ⁻¹' {∞}`, and
`f ⁻¹' Ico (c ^ n) (c ^ (n + 1))`, `n : ℤ`, for some `c > 1`, then lets `c` tend to `1`. -/
theorem outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le'
    {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ) (h₀ : ρ (f ⁻¹' {0}) = 0) (hinf : ρ (f ⁻¹' {∞}) = 0)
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
  set A : ℤ → Set α := fun n ↦ f ⁻¹' Ico (c ^ n) (c ^ (n + 1))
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
    {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ)
    (h₀ : μ.FiniteAtFilter ((𝓝 0).comap f)) (hinf : ρ (f ⁻¹' {∞}) = 0)
    (hIco : ∀ a b, a < b → b ≠ ∞ → ρ (f ⁻¹' Ico a b) ≤ b * μ (f ⁻¹' Ico a b)) :
    ρ univ ≤ ∫⁻ x, f x ∂μ := by
  refine outerMeasure_univ_le_lintegral_of_forall_apply_inter_preimage_Ico_le' hfm ?_ hinf hIco
  have hle : ∀ᶠ b in 𝓝[>] 0, ρ (f ⁻¹' {0}) ≤ b * μ (f ⁻¹' Iio b) := by
    filter_upwards [Ioo_mem_nhdsGT zero_lt_top] with b ⟨hb₀, hb_top⟩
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
    {f : α → ℝ≥0∞} {s : Set α} (hfm : AEMeasurable f (μ.restrict s))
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

end OuterMeasure

end MeasureTheory
