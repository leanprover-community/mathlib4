/-
Copyright (c) 2025 Lua Viana Reis. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Lua Viana Reis
-/
module

public import Mathlib.Dynamics.BirkhoffSum.Integrable

import Mathlib.Algebra.Order.Group.PartialSups
import Mathlib.Algebra.Order.Ring.Star
import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Maximal ergodic theorem.

In this file we prove two closely related versions of maximal ergodic theorem for a
measure-preserving map `f`.

The first version deals with integrable real-valued functions `g`, and states that the integral of
`g` over the set $`\left\{ x : \sup_{n ≥ 0} \sum_{i = 0}^{n - 1} (g ∘ f ^ i)(x) > 0\right\}` is
nonnegative.

The second version, a corollary of the first, states that for integrable normed-space valued `g`,
the operator $`g ↦ \sup_{n ≥ 0} \frac{1}{n}\sum_{i=0}^{n-1}g ∘ f^i` satisfies a weak-type
inequality. In other words, its cumulative distribution function
`a ↦ a * μ.real {x | a < birkhoffAverageSup f g x}` is bounded above by the `L1` norm of `g`.

## Main definitions

* `birkhoffMax f g n`: the maximum of `birkhoffSum f g i` for `i` ranging from `0` to `n`.
* `birkhoffSumSup f g`: the supremum of the Birkhoff sums of `g` along orbits of `f`.
* `birkhoffAverageSup f g`: the maximal ergodic operator, defined as the supremum of the
  Birkhoff averages of `g` along orbits of `f`.

## Main results

* `setIntegral_birkhoffSumSup_nonneg`: for a measure-preserving `f`, the integral of an integrable
  real-valued `g` over the set where `birkhoffSumSup f g` is positive is non-negative.
* `mul_measureReal_lt_birkhoffAverageSup_le_integral`: the cumulative distribution function of
  `birkhoffAverageSup` at `a` is less than or equal to the integral of `g` on the set where
  `a < birkhoffAverageSup f g x`.
* `mul_measureReal_lt_birkhoffAverageSup_le_norm`: the operator `birkhoffAverageSup` satisfies a
   weak-type inequality.

## Implementation

Write $`M_n` for `birkhoffMax f g n`, which is non-negative and monotone in `n`. We have a
recurrence relation $`M_{n+1} = g + M_n ∘ f` in the set where $`M_{n+1} > 0` (`birkhoffMax_succ'`),
so by monotonicity of $`M_n`, $`M_n ≤ 1_{\{M_n > 0\}} g + M_n ∘ f` pointwise
(`birkhoffMax_le_indicator_add_comp`). Integrating this inequality and using
that `f` preserves `μ`, we conclude that $`\int_{\{M_n > 0\}} g` is nonnegative
(`setIntegral_support_birkhoffMax_nonneg`). The sets $`\{M_n > 0\}` increase to the set where
`birkhoffSumSup f g` is positive (`setOf_birkhoffSumSup_pos_eq_iUnion_birkhoffMax_support`), so
`setIntegral_birkhoffSumSup_nonneg` follows by passing to the limit
(`tendsto_setIntegral_support_birkhoffMax`).

For `0 ≤ a`, the set where `a < birkhoffAverageSup f g` equals the set where
`birkhoffSumSup f (g - a)` is positive (`lt_birkhoffAverageSup_iff_lt_birkhoffSumSup`). Applying
the previous result to `g - a` on this set gives
`mul_measureReal_lt_birkhoffAverageSup_le_integral`. Applying that to `‖g ·‖` gives the
weak-type inequality.
-/

@[expose] public section

open MeasureTheory Measure MeasurableSpace Filter Topology

variable {α M : Type*} {f : α → α} {g : α → M} {m n : ℕ} {x : α}

section BirkhoffMax

/-- The maximum of the Birkhoff sums of `g` along orbits of `f` from `0` to `n`. -/
def birkhoffMax [AddCommMonoid M] [SemilatticeSup M]
    (f : α → α) (g : α → M) : ℕ →o (α → M) :=
  partialSups (birkhoffSum f g)

lemma birkhoffMax_monotone [AddCommMonoid M] [SemilatticeSup M] : Monotone (birkhoffMax f g) :=
  (birkhoffMax ..).mono

@[gcongr]
lemma birkhoffMax_apply_mono [AddCommMonoid M] [SemilatticeSup M] (h : m ≤ n) :
    birkhoffMax f g m x ≤ birkhoffMax f g n x :=
  (birkhoffMax ..).mono h _

lemma birkhoffMax_nonneg [AddCommMonoid M] [SemilatticeSup M] : 0 ≤ birkhoffMax f g n x :=
  (birkhoffMax ..).mono n.zero_le x

variable [AddCommGroup M]

variable [SemilatticeSup M] [IsOrderedAddMonoid M] in
lemma birkhoffMax_succ :
    birkhoffMax f g (n + 1) x = 0 ⊔ (g x + birkhoffMax f g n (f x)) := by
  have : birkhoffSum f g ∘ (· + 1) = (g + birkhoffSum f g · ∘ f) :=
    funext <| fun k ↦ birkhoffSum_succ' ..
  rw [birkhoffMax, partialSups_add_one', this, partialSups_const_add]
  simp [Pi.partialSups_apply]

variable [LinearOrder M] [IsOrderedAddMonoid M]

lemma birkhoffMax_succ' (hpos : 0 < birkhoffMax f g (n + 1) x) :
    birkhoffMax f g (n + 1) x = g x + birkhoffMax f g n (f x) := by
  rw [birkhoffMax_succ, birkhoffMax, lt_sup_iff] at hpos
  rcases hpos with h | h
  · grind
  · rw [birkhoffMax_succ, birkhoffMax, sup_of_le_right h.le]

lemma birkhoffMax_le_self_add_comp (hpos : 0 < birkhoffMax f g n x) :
    birkhoffMax f g n x ≤ g x + birkhoffMax f g n (f x) := by
  have hle : birkhoffMax f g n x ≤ birkhoffMax f g (n + 1) x := birkhoffMax_apply_mono n.le_succ
  rwa [birkhoffMax_succ' (hpos.trans_le hle)] at hle

lemma birkhoffMax_le_indicator_add_comp :
    birkhoffMax f g n x ≤ (birkhoffMax f g n).support.indicator g x + birkhoffMax f g n (f x) := by
  by_cases hx : x ∈ (birkhoffMax f g n).support
  · simpa [hx] using birkhoffMax_le_self_add_comp (birkhoffMax_nonneg.lt_of_ne' hx)
  · simp [hx, Function.notMem_support.mp hx, birkhoffMax_nonneg]

end BirkhoffMax

variable {g : α → ℝ}

@[fun_prop]
lemma measurable_birkhoffMax {mα : MeasurableSpace α} (hf : Measurable f) (hg : Measurable g) :
    Measurable (birkhoffMax f g n) := by
  unfold birkhoffMax
  induction n <;> measurability

section MeasurePreserving

attribute [local fun_prop] MeasurePreserving.integrable_comp_of_integrable

variable {mα : MeasurableSpace α} (μ : Measure α)

@[fun_prop]
lemma aestronglyMeasurable_birkhoffMax
    (hf : QuasiMeasurePreserving f μ μ) (hg : AEStronglyMeasurable g μ) :
    AEStronglyMeasurable (birkhoffMax f g n) μ := by
  unfold birkhoffMax
  induction n <;> measurability

@[fun_prop]
lemma integrable_birkhoffMax (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    Integrable (birkhoffMax f g n) μ := by
  unfold birkhoffMax
  induction n with
  | zero => simp
  | succ n hn => simpa using hn.sup (by fun_prop)

lemma setIntegral_support_birkhoffMax_nonneg (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    0 ≤ ∫ x in (birkhoffMax f g n).support, g x ∂μ := by
  have hg₁ : AEStronglyMeasurable (birkhoffMax f g n) μ := by fun_prop
  have hs := hg₁.nullMeasurableSet_support
  calc
    0 = ∫ x, birkhoffMax f g n x ∂μ - ∫ x, birkhoffMax f g n (f x) ∂μ := by
      rw [← integral_map hf.aemeasurable (hf.map_eq.symm ▸ hg₁), hf.map_eq, sub_self]
    _ ≤ ∫ x, (birkhoffMax f g n).support.indicator g x + birkhoffMax f g n (f x) ∂μ -
        ∫ x, birkhoffMax f g n (f x) ∂μ := by
      gcongr
      exacts [by fun_prop, by fun_prop, fun x ↦ birkhoffMax_le_indicator_add_comp]
    _ = ∫ x in (birkhoffMax f g n).support, g x ∂μ := by
      rw [integral_add (hg.indicator₀ hs) (by fun_prop), integral_indicator₀ hs,
        add_sub_cancel_right]

end MeasurePreserving

noncomputable section BirkhoffSup

/-- The supremum of the Birkhoff sums of `g` along orbits of `f`. -/
def birkhoffSumSup (f : α → α) (g : α → ℝ) (x : α) : EReal :=
  ⨆ n, ↑(birkhoffSum f g n x)

@[fun_prop]
lemma measurable_birkhoffSumSup [MeasurableSpace α] (hf : Measurable f) (hg : Measurable g) :
    Measurable (birkhoffSumSup f g) := by
  fun_prop [birkhoffSumSup]

lemma birkhoffSumSup_eq_iSup_birkhoffMax :
    birkhoffSumSup f g x = ⨆ n, ↑(birkhoffMax f g n x) := by
  simp [birkhoffMax, birkhoffSumSup, Pi.partialSups_apply, ← EReal.coe_orderEmbedding,
    ← map_partialSups]

/-- The maximal ergodic operator: the supremum of the Birkhoff averages of `g`. -/
def birkhoffAverageSup (f : α → α) (g : α → ℝ) (x : α) : EReal :=
  ⨆ n, ↑(birkhoffAverage ℝ f g n x)

end BirkhoffSup

lemma setOf_birkhoffSumSup_pos_eq_iUnion_birkhoffMax_support :
    {x | 0 < birkhoffSumSup f g x} = ⋃ n : ℕ, (birkhoffMax f g n).support := by
  simp_rw [birkhoffSumSup_eq_iSup_birkhoffMax, lt_iSup_iff, Set.ofPred_exists, EReal.coe_pos,
    birkhoffMax_nonneg.lt_iff_ne, Function.support, ne_comm]

theorem lt_birkhoffAverage_iff_lt_birkhoffSum {a : ℝ} (ha : 0 ≤ a) :
    a < birkhoffAverage ℝ f g n x ↔ 0 < birkhoffSum f (g - fun _ ↦ a) n x := by
  by_cases! hn : n = 0
  · simpa [hn]
  calc
    a < birkhoffAverage ℝ f g n x
    _ ↔ birkhoffAverage ℝ f (fun x ↦ a) n x < birkhoffAverage ℝ f g n x := by
      rw [birkhoffAverage_const ℝ]
    _ ↔ 0 < birkhoffSum f (g - fun _ ↦ a) n x := by
      simp [birkhoffAverage, birkhoffSum_sub, field]

theorem lt_birkhoffAverageSup_iff_lt_birkhoffSumSup {a : ℝ} (ha : 0 ≤ a) :
    a < birkhoffAverageSup f g x ↔ 0 < birkhoffSumSup f (g - fun _ ↦ a) x := by
  simp [birkhoffAverageSup, birkhoffSumSup, lt_iSup_iff, lt_birkhoffAverage_iff_lt_birkhoffSum ha]

section MeasurePreserving

variable {mα : MeasurableSpace α} (μ : Measure α)

section Real

variable {g : α → ℝ}

lemma tendsto_setIntegral_support_birkhoffMax
    (hf : QuasiMeasurePreserving f μ μ) (hg : Integrable g μ) :
    Tendsto (fun n ↦ ∫ x in (birkhoffMax f g n).support, g x ∂μ) atTop
    (𝓝 <| ∫ x in {x | 0 < birkhoffSumSup f g x}, g x ∂ μ) := by
  rw [setOf_birkhoffSumSup_pos_eq_iUnion_birkhoffMax_support]
  apply tendsto_setIntegral_of_monotone₀ _ _ hg.integrableOn
  · intros
    exact AEStronglyMeasurable.nullMeasurableSet_support (by measurability)
  · intro i j hij x
    grind [birkhoffMax_nonneg, (birkhoffMax f g).mono hij x]

/-- The integral of `g` over the set where `birkhoffSumSup f g` is positive is non-negative. -/
theorem setIntegral_birkhoffSumSup_nonneg
    (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) :
    0 ≤ ∫ x in {x | 0 < birkhoffSumSup f g x}, g x ∂μ := by
  apply ge_of_tendsto' (tendsto_setIntegral_support_birkhoffMax μ hf.quasiMeasurePreserving hg)
  grind [setIntegral_support_birkhoffMax_nonneg]

/-- The cumulative distribution function of `birkhoffAverageSup` at `a` is less than or equal to the
integral of `g` on the set where `a < birkhoffAverageSup f g x`. -/
theorem mul_measureReal_lt_birkhoffAverageSup_le_integral [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) (a : ℝ) (ha : 0 ≤ a) :
    a * μ.real {x | a < birkhoffAverageSup f g x}
    ≤ ∫ x in {x | a < birkhoffAverageSup f g x}, g x ∂μ := by
  calc
    a * μ.real {x | a < birkhoffAverageSup f g x}
    _ = ∫ x in {x | 0 < birkhoffSumSup f (g - fun _ ↦ a) x}, a ∂μ := by
      simp [lt_birkhoffAverageSup_iff_lt_birkhoffSumSup ha, field]
    _ ≤ ∫ x in {x | 0 < birkhoffSumSup f (g - fun _ ↦ a) x}, a ∂μ +
        ∫ x in {x | 0 < birkhoffSumSup f (g - fun _ ↦ a) x}, g x - a ∂μ :=
      le_add_of_nonneg_right (setIntegral_birkhoffSumSup_nonneg μ hf (by fun_prop))
    _ = ∫ x in {x | a < birkhoffAverageSup f g x}, g x ∂μ := by
      rw [← integral_add (by fun_prop) (by fun_prop)]
      simp [lt_birkhoffAverageSup_iff_lt_birkhoffSumSup ha]

end Real

section NormedAddCommGroup

variable [NormedAddCommGroup M] {g : α → M} [IsFiniteMeasure μ]

/-- Maximal ergodic theorem: the operator `birkhoffAverageSup` satisfies a weak-type inequality. -/
theorem mul_measureReal_lt_birkhoffAverageSup_le_norm
    (hf : MeasurePreserving f μ μ) (hg : Integrable g μ) (a : ℝ) :
    a * μ.real {x | a < birkhoffAverageSup f (‖g ·‖) x} ≤ ∫ x, ‖g x‖ ∂μ := by
  by_cases! ha : 0 ≤ a; swap
  · calc
      a * μ.real {x | ↑a < birkhoffAverageSup f (fun x ↦ ‖g x‖) x}
      _ ≤ 0 := mul_nonpos_of_nonpos_of_nonneg ha.le (by positivity)
      _ ≤ ∫ (x : α), ‖g x‖ ∂μ := by positivity
  calc
    a * μ.real {x | ↑a < birkhoffAverageSup f (fun x ↦ ‖g x‖) x}
    _ ≤ ∫ x in {x | a < birkhoffAverageSup f (‖g ·‖) x}, ‖g x‖ ∂μ :=
      mul_measureReal_lt_birkhoffAverageSup_le_integral μ hf hg.norm a ha
    _ ≤ ∫ x, ‖g x‖ ∂μ :=
      setIntegral_le_integral hg.norm (ae_of_all _ (norm_nonneg <| g ·))

end NormedAddCommGroup

end MeasurePreserving
