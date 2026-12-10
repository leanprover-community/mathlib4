/-
Copyright (c) 2020 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.NNReal
public import Mathlib.MeasureTheory.Function.EssSup
public import Mathlib.MeasureTheory.Function.StronglyMeasurable.AEStronglyMeasurable

/-!
# ℒp space

This file describes properties of almost everywhere strongly measurable functions with finite
`p`-seminorm, denoted by `eLpNorm f p μ` and defined for `p:ℝ≥0∞` as `0` if `p=0`,
`(∫ ‖f a‖ₑ^p ∂μ) ^ (1/p)` for `0 < p < ∞` and `essSup ‖f‖ₑ μ` for `p=∞`. We define it to be infinite
if the function is not almost everywhere strongly measurable.

It also introduces the inhomogeneous `p`-seminorm, equal to the `L^p` norm for `p ≥ 1`, to
`∫⁻ ‖f a‖ₑ^p ∂μ` for `0 < p < 1`, and to the measure of the support of `f` for `p = 0` (also
setting it to `∞` when the function is not almost everywhere strongly measurable). This
version is denoted by `inhmgELpNorm` and always satisfies the triangle inequality.

The Prop-valued `MemLp f p μ` states that a function `f : α → E` has finite
inhomogeneous `p`-seminorm.

## Main definitions

* `eLpNorm' f p μ` : `(∫ ‖f a‖ₑ^p ∂μ) ^ (1/p)` for `f : α → F` and `p : ℝ`, where `α` is a
  measurable space and `F` is a normed group.
* `eLpNormEssSup f μ` : seminorm in `ℒ∞`, equal to the essential supremum `essSup ‖f‖ₑ μ`.
* `eLpNorm f p μ` : for `p : ℝ≥0∞`, seminorm in `ℒp`, equal for ae strongly measurable functions
  to `0` for `p=0`, to `eLpNorm' f p μ` for `0 < p < ∞` and to `eLpNormEssSup f μ` for `p = ∞`.
* `inhmgELpNorm`: An inhomogeneous version of `eLpNorm`, defined differently for `p < 1` to make
  sure that it satisfies the triangle inequality.
* `MemLp f p μ` : property that the function `f` has finite inhomogeneous `p`-seminorm for the
  measure `μ`, i.e. that `inhmgELpNorm f p μ < ∞`. By definition of the inhomogeneous seminorm,
  this property implies almost everywhere strong measurability.
-/

@[expose] public section

noncomputable section

open scoped NNReal ENNReal

variable {α ε E : Type*} {m0 : MeasurableSpace α} {p : ℝ≥0∞} {q : ℝ} {f : α → E}
  [NormedAddCommGroup E] [ENorm ε]

namespace MeasureTheory

section Homogeneous

/-!
### ℒp seminorm

We define the ℒp seminorm, denoted by `eLpNorm f p μ`. For real `p`, it is given by an integral
formula (for which we use the notation `eLpNorm' f p μ`), and for `p = ∞` it is the essential
supremum (for which we use the notation `eLpNormEssSup f μ`).

This paragraph is devoted to the basic properties of these definitions. It is constructed as
follows: for a given property, we prove it for `eLpNorm'` and `eLpNormEssSup` when it makes sense,
deduce it for `eLpNorm`.
-/

/-- `(∫⁻ ‖f a‖ₑ^q ∂μ) ^ (1/q)`, which is a seminorm on the space of measurable functions for which
this quantity is finite.

Note: this is a purely auxiliary quantity; lemmas about `eLpNorm'` should only be used to
prove results about `eLpNorm`; every `eLpNorm'` lemma should have a `eLpNorm` version. -/
def eLpNorm' {_ : MeasurableSpace α} (f : α → ε) (q : ℝ) (μ : Measure α) : ℝ≥0∞ :=
  (∫⁻ a, ‖f a‖ₑ ^ q ∂μ) ^ (1 / q)

lemma eLpNorm'_eq_lintegral_eNorm (f : α → ε) (q : ℝ) (μ : Measure α) :
    eLpNorm' f q μ = (∫⁻ a, ‖f a‖ₑ ^ q ∂μ) ^ (1 / q) :=
  rfl

@[deprecated (since := "2026-11-06")]
alias eLpNorm'_eq_lintegral_enorm := eLpNorm'_eq_lintegral_eNorm

/-- seminorm for `ℒ∞`, equal to the essential supremum of `‖f‖ₑ`. -/
def eLpNormEssSup (f : α → ε) (μ : Measure α) :=
  essSup (fun x => ‖f x‖ₑ) μ

lemma eLpNormEssSup_eq_essSup_eNorm (f : α → ε) (μ : Measure α) :
    eLpNormEssSup f μ = essSup (‖f ·‖ₑ) μ := rfl

@[deprecated (since := "2026-11-06")]
alias eLpNormEssSup_eq_essSup_enorm := eLpNormEssSup_eq_essSup_eNorm

@[simp]
lemma eLpNormEssSup_dirac [MeasurableSingletonClass α] (f : α → ε) (a : α) :
    eLpNormEssSup f (Measure.dirac a) = ‖f a‖ₑ := by
  simp [eLpNormEssSup]

/-- `ℒp` seminorm, for almost everywhere strongly measurable functions,
equal to `0` for `p=0`, to `(∫⁻ ‖f a‖ₑ^p ∂μ) ^ (1/p)` for `0 < p < ∞` and to
`essSup ‖f‖ₑ μ` for `p = ∞`. For not almost everywhere strongly measurable functions,
it is defined to be `∞`. -/
def eLpNorm [TopologicalSpace ε] {_ : MeasurableSpace α}
    (f : α → ε) (p : ℝ≥0∞) (μ : Measure α := by volume_tac) : ℝ≥0∞ :=
  open scoped Classical in
  if AEStronglyMeasurable f μ then
  if p = 0 then 0 else if p = ∞ then eLpNormEssSup f μ else eLpNorm' f p.toReal μ
  else ∞

variable {μ : Measure α}

theorem eLpNorm_of_not_aestronglyMeasurable [TopologicalSpace ε]
    {f : α → ε} {p : ℝ≥0∞} (h : ¬ AEStronglyMeasurable f μ) :
    eLpNorm f p μ = ∞ := by
  simp [eLpNorm, h]

theorem aestronglyMeasurable_of_eLpNorm_ne_top [TopologicalSpace ε]
    {f : α → ε} {p : ℝ≥0∞} (h : eLpNorm f p μ ≠ ∞) : AEStronglyMeasurable f μ := by
  contrapose h
  exact eLpNorm_of_not_aestronglyMeasurable h

theorem aestronglyMeasurable_of_eLpNorm_lt_top [TopologicalSpace ε]
    {f : α → ε} {p : ℝ≥0∞} (h : eLpNorm f p μ < ∞) : AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_eLpNorm_ne_top h.ne

theorem eLpNorm_eq_eLpNorm' [TopologicalSpace ε]
    (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞) {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = eLpNorm' f p.toReal μ := by simp [eLpNorm, hp_ne_zero, hp_ne_top, hf]

lemma eLpNorm_nnreal_eq_eLpNorm' [TopologicalSpace ε] {f : α → ε} {p : ℝ≥0}
    (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = eLpNorm' f p μ :=
  eLpNorm_eq_eLpNorm' (mod_cast hp) ENNReal.coe_ne_top hf

lemma eLpNorm_eq_lintegral_rpow_eNorm_toReal [TopologicalSpace ε]
    (hp_ne_zero : p ≠ 0) (hp_ne_top : p ≠ ∞) {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ) ^ (1 / p.toReal) := by
  rw [eLpNorm_eq_eLpNorm' hp_ne_zero hp_ne_top hf, eLpNorm'_eq_lintegral_eNorm]

@[deprecated (since := "2026-11-06")]
alias eLpNorm_eq_lintegral_rpow_enorm_toReal := eLpNorm_eq_lintegral_rpow_eNorm_toReal

lemma eLpNorm_nnreal_eq_lintegral [TopologicalSpace ε] {f : α → ε} {p : ℝ≥0}
    (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ = (∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ) ^ (1 / (p : ℝ)) :=
  eLpNorm_nnreal_eq_eLpNorm' hp hf

theorem eLpNorm_one_eq_lintegral_eNorm [TopologicalSpace ε] {f : α → ε}
    (hf : AEStronglyMeasurable f μ) :
    eLpNorm f 1 μ = ∫⁻ x, ‖f x‖ₑ ∂μ := by
  simp_rw [eLpNorm_eq_lintegral_rpow_eNorm_toReal one_ne_zero ENNReal.coe_ne_top hf,
    ENNReal.toReal_one, one_div_one, ENNReal.rpow_one]

@[deprecated (since := "2026-11-06")]
alias eLpNorm_one_eq_lintegral_enorm := eLpNorm_one_eq_lintegral_eNorm

theorem lintegral_eNorm_le_eLpNorm_one [TopologicalSpace ε] {f : α → ε} :
    ∫⁻ x, ‖f x‖ₑ ∂μ ≤ eLpNorm f 1 μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · simp [eLpNorm_one_eq_lintegral_eNorm hf]
  · simp [eLpNorm_of_not_aestronglyMeasurable, hf]

@[deprecated (since := "2026-11-06")]
alias lintegral_enorm_le_eLpNorm_one := lintegral_eNorm_le_eLpNorm_one

@[simp]
theorem eLpNorm_exponent_top [TopologicalSpace ε] {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    eLpNorm f ∞ μ = eLpNormEssSup f μ := by simp [eLpNorm, hf]

theorem eLpNormEssSup_le_eLpNorm_top [TopologicalSpace ε] {f : α → ε} :
    eLpNormEssSup f μ ≤ eLpNorm f ∞ μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · simp [hf]
  · simp [eLpNorm_of_not_aestronglyMeasurable, hf]

theorem lintegral_rpow_eNorm_eq_rpow_eLpNorm' {f : α → ε} (hq0_lt : 0 < q) :
    ∫⁻ a, ‖f a‖ₑ ^ q ∂μ = eLpNorm' f q μ ^ q := by
  rw [eLpNorm'_eq_lintegral_eNorm, ← ENNReal.rpow_mul, one_div, inv_mul_cancel₀, ENNReal.rpow_one]
  exact hq0_lt.ne'

@[deprecated (since := "2026-11-06")]
alias lintegral_rpow_enorm_eq_rpow_eLpNorm' := lintegral_rpow_eNorm_eq_rpow_eLpNorm'

lemma eLpNorm_nnreal_pow_eq_lintegral [TopologicalSpace ε] {f : α → ε} {p : ℝ≥0}
    (hp : p ≠ 0) (hf : AEStronglyMeasurable f μ) :
    eLpNorm f p μ ^ (p : ℝ) = ∫⁻ x, ‖f x‖ₑ ^ (p : ℝ) ∂μ := by
  simp [eLpNorm_eq_eLpNorm' (mod_cast hp) ENNReal.coe_ne_top hf,
    lintegral_rpow_eNorm_eq_rpow_eLpNorm' ((NNReal.coe_pos.trans pos_iff_ne_zero).mpr hp)]

/-- Real-valued `ℒp` seminorm, equal to `0` for `p = 0`, to `(∫ ‖f a‖^p ∂μ) ^ p⁻¹` for `0 < p < ∞`
and to `essSup ‖f‖ μ` for `p = ∞`.

This is well-defined only if `MemLp f p μ`. Otherwise, it equals `0`. -/
noncomputable def lpNorm (f : α → E) (p : ℝ≥0∞) (μ : Measure α) : ℝ :=
  (eLpNorm f p μ).toReal

end Homogeneous

section Inhomogeneous


/-!
### Inhomogeneous ℒp seminorm

We define an inhomogeneous version of the ℒp seminorm, denoted by `inhmgELpNorm f p μ`, which
differs from `eLpNorm f p μ` when `p < 1`: the inhomogeneous version is not homogeneous in this
case, but it satisfies the triangular inequality in all situations.

We also define a predicate `MemLp f p μ`, requesting that a function has
finite `inhmgELpNorm f p μ`.
-/

variable [TopologicalSpace ε] {f : α → ε}

/-- An inhomogeneous version of the `eLpNorm`;
agreeing with it on `1 ≤ p`, equal to `∫⁻ ‖f a‖ₑ ^ p ∂μ` for `0 < p ≤ 1`
and  `μ (Function.support fun x ↦ ‖f x‖ₑ)` for `p = 0`. For not almost everywhere strongly
measurable functions, it is defined to be `∞`.

Under this modification, the triangle inequality holds for all `p`. This makes the inhomogeneous
version sometimes more convenient. -/
def inhmgELpNorm {_ : MeasurableSpace α}
    (f : α → ε) (p : ℝ≥0∞) (μ : Measure α := by volume_tac) : ℝ≥0∞ :=
  open scoped Classical in
  if AEStronglyMeasurable f μ then
    if p = 0 then μ (Function.support fun x ↦ ‖f x‖ₑ)
    else if p < 1 then ∫⁻ a, ‖f a‖ₑ ^ p.toReal ∂μ
    else eLpNorm f p μ
  else ∞

variable {μ : Measure α}

theorem inhmgELpNorm_of_not_aestronglyMeasurable (h : ¬ AEStronglyMeasurable f μ) :
    inhmgELpNorm f p μ = ∞ := by
  simp [inhmgELpNorm, h]

theorem aestronglyMeasurable_of_inhmgELpNorm_ne_top (h : inhmgELpNorm f p μ ≠ ∞) :
    AEStronglyMeasurable f μ := by
  contrapose h
  exact inhmgELpNorm_of_not_aestronglyMeasurable h

theorem inhmgELpNorm_eq_eLpNorm (hp : 1 ≤ p) :
    inhmgELpNorm f p μ = eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · have p0 : p ≠ 0 := fun _ ↦ by simp_all
    simp [inhmgELpNorm, hf, not_lt.mpr hp, p0]
  · rw [inhmgELpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hf]

theorem inhmgELpNorm_exponent_zero (hf : AEStronglyMeasurable f μ) :
    inhmgELpNorm f 0 μ = μ (Function.support fun x ↦ ‖f x‖ₑ) := by
  simp [inhmgELpNorm, hf]

@[simp]
theorem inhmgELpNorm_exponent_top {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    inhmgELpNorm f ∞ μ = eLpNormEssSup f μ := by
  simp [inhmgELpNorm, hf]

theorem _root_.Function.support_eNorm {α ε : Type*}
    [TopologicalSpace ε] [ENormedAddMonoid ε] {f : α → ε} :
    Function.support (fun x ↦ ‖f x‖ₑ) = Function.support f := by
  ext
  simp

@[deprecated (since := "2026-11-06")]
alias _root_.Function.support_enorm := _root_.Function.support_eNorm

theorem inhmgELpNorm_pow_eq_eLpNorm (hp : p ≤ 1) (hp' : p ≠ 0) :
    inhmgELpNorm f p μ ^ p.toReal⁻¹ = eLpNorm f p μ := by
  by_cases hf : AEStronglyMeasurable f μ
  · rcases eq_or_ne p 1 with rfl | hp''
    · simp [inhmgELpNorm, hf]
    rw [eLpNorm_eq_eLpNorm' (by grind) (fun _ ↦ by simp_all) hf]
    simp [inhmgELpNorm, hf, lt_of_le_of_ne hp hp'', hp', eLpNorm']
  · simp [inhmgELpNorm_of_not_aestronglyMeasurable hf, eLpNorm_of_not_aestronglyMeasurable hf,
      ENNReal.toReal_pos hp' (fun _ ↦ by simp_all)]

theorem inhmgELpNorm_eq_eLpNorm_pow (hp : p ≤ 1) (hp' : p ≠ 0) :
    inhmgELpNorm f p μ = eLpNorm f p μ ^ p.toReal:= by
  rw [← inhmgELpNorm_pow_eq_eLpNorm hp hp', ENNReal.rpow_inv_rpow ?_ (inhmgELpNorm f p μ)]
  exact ENNReal.toReal_ne_zero.mpr ⟨hp', fun _ ↦ by simp_all⟩

theorem inhmgELpNorm_eq_lintegral
    (hp : p ≤ 1) (hp' : p ≠ 0) (hf : AEStronglyMeasurable f μ) :
    inhmgELpNorm f p μ = ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ := by
  rw [inhmgELpNorm_eq_eLpNorm_pow hp hp', lintegral_rpow_eNorm_eq_rpow_eLpNorm'
    (ENNReal.toReal_pos hp' (fun _ ↦ by simp_all)),
    eLpNorm_eq_eLpNorm' hp' (fun _ ↦ by simp_all) hf]

@[simp]
theorem inhmgELpNorm_exponent_top {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    inhmgELpNorm f ∞ μ = eLpNormEssSup f μ := by
  simp [inhmgELpNorm, hf]

lemma inhmgELpNorm_le_iff_eLpNorm_le {β ε' : Type*} {hβ : MeasurableSpace β} {ν : Measure β}
    [ENorm ε'] [TopologicalSpace ε'] {g : β → ε'} (hp : p ≠ 0) :
    inhmgELpNorm f p μ ≤ inhmgELpNorm g p ν ↔ eLpNorm f p μ ≤ eLpNorm g p ν := by
  rcases le_or_gt 1 p with h'p | h'p
  · simp [inhmgELpNorm_eq_eLpNorm h'p]
  · simp only [inhmgELpNorm_eq_eLpNorm_pow h'p.le hp]
    rw [ENNReal.rpow_le_rpow_iff]
    exact ENNReal.toReal_pos hp (by finiteness)

lemma inhmgELpNorm_eq_iff_eLpNorm_eq {β ε' : Type*} {hβ : MeasurableSpace β} {ν : Measure β}
    [ENorm ε'] [TopologicalSpace ε'] {g : β → ε'} (hp : p ≠ 0) :
    inhmgELpNorm f p μ = inhmgELpNorm g p ν ↔ eLpNorm f p μ = eLpNorm g p ν := by
  simp [le_antisymm_iff, inhmgELpNorm_le_iff_eLpNorm_le hp]

/-- The property that `f : α → E` is a.e. strongly measurable and `(∫ ‖f a‖ₑ ^ p ∂μ) ^ (1/p)`
is finite if `0 < p < ∞`, or `essSup ‖f‖ₑ < ∞` if `p = ∞`, or the support of `f` has finite
measure if `p = 0`. -/
def MemLp (f : α → ε) (p : ℝ≥0∞) (μ : Measure α := by volume_tac) : Prop :=
  inhmgELpNorm f p μ < ∞

lemma memLp_iff {f : α → ε} : MemLp f p μ ↔ inhmgELpNorm f p μ < ∞ := Iff.rfl

lemma memLp_iff_eLpNorm_of_ne_zero (hp : p ≠ 0) :
    MemLp f p μ ↔ eLpNorm f p μ < ∞ := by
  rcases le_or_gt 1 p with h'p | h'p
  · simp [memLp_iff, inhmgELpNorm_eq_eLpNorm h'p]
  · simp only [memLp_iff, ← inhmgELpNorm_pow_eq_eLpNorm h'p.le hp]
    refine ⟨fun h ↦ by finiteness, fun h ↦ ?_⟩
    rwa [ENNReal.rpow_lt_top_iff_of_pos] at h
    simpa using ENNReal.toReal_pos hp (by finiteness)

lemma memLp_iff_eLpNorm_of_pos (hp : 0 < p) :
    MemLp f p μ ↔ eLpNorm f p μ < ∞ :=
  memLp_iff_eLpNorm_of_ne_zero hp.ne'

theorem memLp_exponent_top (hf : AEStronglyMeasurable f μ) :
    MemLp f ∞ μ ↔ eLpNormEssSup f μ < ∞ := by simp [MemLp, hf]

lemma memLp_exponent_zero_of_enorm (hf : AEStronglyMeasurable f μ) :
    MemLp f 0 μ ↔ μ (Function.support fun x ↦ ‖f x‖ₑ) < ∞ := by
  simp [MemLp, ← inhmgELpNorm_exponent_zero, hf]

lemma memLp_exponent_zero {ε : Type*} [TopologicalSpace ε] [ENormedAddMonoid ε]
    {f : α → ε} (hf : AEStronglyMeasurable f μ) :
    MemLp f 0 μ ↔ μ (Function.support f) < ∞ := by
  simp [memLp_exponent_zero_of_enorm hf, Function.support_eNorm]

theorem memLp_iff_lintegral_rpow_eNorm_lt_top
    (hp : p ≠ 0) (h'p : p ≠ ∞) (hf : AEStronglyMeasurable f μ) :
    MemLp f p μ ↔ ∫⁻ x, ‖f x‖ₑ ^ p.toReal ∂μ < ∞ := by
  rw [memLp_iff_eLpNorm_of_ne_zero hp, eLpNorm_eq_lintegral_rpow_eNorm_toReal hp h'p hf,
    ENNReal.rpow_lt_top_iff_of_pos]
  simp [ENNReal.toReal_pos hp h'p]

lemma memLp_iff_eLpNorm_of_isFiniteMeasure [IsFiniteMeasure μ] {f : α → ε} :
    MemLp f p μ ↔ eLpNorm f p μ < ∞ := by
  rcases eq_or_ne p 0 with rfl | hp
  · have : μ (Function.support fun x ↦ ‖f x‖ₑ) < ∞ := by finiteness
    simp only [memLp_iff, inhmgELpNorm, eLpNorm]
    split_ifs <;> simp
  · simp [memLp_iff_eLpNorm_of_ne_zero hp]

theorem MemLp.aestronglyMeasurable {f : α → ε} {p : ℝ≥0∞} (h : MemLp f p μ) :
    AEStronglyMeasurable f μ :=
  aestronglyMeasurable_of_inhmgELpNorm_ne_top h.ne

lemma MemLp.aemeasurable [MeasurableSpace ε]
    [TopologicalSpace.PseudoMetrizableSpace ε] [BorelSpace ε]
    {f : α → ε} {p : ℝ≥0∞} (hf : MemLp f p μ) :
    AEMeasurable f μ :=
  hf.aestronglyMeasurable.aemeasurable

lemma MemLp.measure_support_lt_top {f : α → ε} (h : MemLp f 0 μ) :
    μ (Function.support fun x ↦ ‖f x‖ₑ) < ∞ := by
  rwa [← inhmgELpNorm_exponent_zero h.aestronglyMeasurable]

end Inhomogeneous

end MeasureTheory
