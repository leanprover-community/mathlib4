/-
Copyright (c) 2026 Zhide Duan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhide Duan
-/
module

public import Mathlib.MeasureTheory.Integral.Bochner.Basic

import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.MeasureTheory.Integral.Bochner.SumMeasure
import Mathlib.Topology.MetricSpace.Contracting

/-!
# Continuous and discrete Sinkhorn diagonal scaling

This file proves Sinkhorn's DAD diagonal scaling theorem with prescribed row sums (Sinkhorn 1966,
Corollary 2) for strictly positive continuous integral kernels on compact spaces, together with
its finite-dimensional matrix scaling corollary:

* `MeasureTheory.existsUnique_continuous_mul_integral_eq`: for a compact space `X`, a nonzero
  finite measure `μ` on `X`, a continuous strictly positive kernel `K : X → X → ℝ`, and a
  continuous strictly positive target `ρ : X → ℝ`, there exists a unique continuous positive
  function `a : X → ℝ` such that `a x * ∫ y, K x y * a y ∂μ = ρ x` for all `x`. (For non-symmetric
  `K`, only the row integrals are prescribed; when `K` is symmetric, both row and column integrals
  equal `ρ`.)
* `existsUnique_pos_mul_sum_eq`: for a finite type `ι`, a strictly positive matrix
  `K : ι → ι → ℝ`, and a strictly positive vector `ρ : ι → ℝ`, there exists a unique positive
  vector `a : ι → ℝ` such that `a i * ∑ j, K i j * a j = ρ i` for all `i`.

## Implementation notes

The proof works in logarithmic coordinates on bounded continuous functions `X →ᵇ Set.Icc l u`.
The damped Sinkhorn averaging step `f ↦ projIcc l u ((f + log ρ - log (K e^f)) / 2)` is
nonexpansive in the uniform norm, and its second iterate is a strict contraction
(`ContractingWith`), yielding both existence and uniqueness via Banach's fixed-point theorem
without requiring kernel symmetry or compactness of the integral operator.
-/

@[expose] public section

noncomputable section

open MeasureTheory Real Set Topology
open scoped NNReal ENNReal BoundedContinuousFunction

namespace MeasureTheory

section CompactScaling

variable {X : Type*} [TopologicalSpace X] [CompactSpace X]
  [MeasurableSpace X] [OpensMeasurableSpace X]

private abbrev LogBox (X : Type*) [TopologicalSpace X] (l u : ℝ) := X →ᵇ Icc l u

private def boxVal {l u : ℝ} (f : LogBox X l u) (x : X) : ℝ := (f x).val

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma continuous_boxVal {l u : ℝ} (f : LogBox X l u) : Continuous (boxVal f) :=
  IsEmbedding.subtypeVal.continuous.comp f.continuous

omit [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] in
private lemma boxVal_sub_le_dist {l u : ℝ} {f g : LogBox X l u} {D : ℝ}
    (hd : dist f g ≤ D) (y : X) : boxVal f y - boxVal g y ≤ D :=
  (le_abs_self _).trans <| by
    rw [← Real.dist_eq]
    exact (BoundedContinuousFunction.dist_coe_le_dist y).trans hd

private lemma clip_sub {l u a b d : ℝ} (hd : 0 ≤ d) (hab : a - b ≤ d) (h : l ≤ u) :
    (projIcc l u h a).val - (projIcc l u h b).val ≤ d := by
  change max l (min u a) - max l (min u b) ≤ d
  grind

private lemma exp_gap {l a b D : ℝ} (h : b - a ≤ D) (hb : l ≤ b) :
    exp l * (D + (a - b)) ≤ exp D * exp a - exp b := by
  have he := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (D + (a - b))) (exp_pos b).le
  rw [← Real.exp_add, show b + (D + (a - b)) = D + a by ring, Real.exp_add] at he
  exact (mul_le_mul_of_nonneg_right (exp_le_exp.mpr hb) (by linarith)).trans (by linarith)

private def kernelRow (μ : Measure X) (K : X → X → ℝ) (a : X → ℝ) (x : X) : ℝ :=
  ∫ y, K x y * a y ∂μ

private lemma integrable_kernelRow {μ : Measure X} [IsFiniteMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (Function.uncurry K)) {a : X → ℝ} (ha : Continuous a) (x : X) :
    Integrable (fun y ↦ K x y * a y) μ :=
  ((hK.comp (continuous_const.prodMk continuous_id)).mul ha).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma continuous_kernelRow {μ : Measure X} [IsFiniteMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (Function.uncurry K)) {a : X → ℝ} (ha : Continuous a) :
    Continuous (kernelRow μ K a) := by
  let F : C(X, C(X, ℝ)) :=
    ContinuousMap.curry ⟨Function.uncurry fun x y ↦ K x y * a y, hK.mul (ha.comp continuous_snd)⟩
  have hint (g : C(X, ℝ)) : Integrable g μ :=
    g.continuous.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hlip : Continuous fun g : C(X, ℝ) ↦ ∫ y, g y ∂μ := by
    refine (LipschitzWith.of_dist_le_mul (K := ⟨μ.real univ, ENNReal.toReal_nonneg⟩)
      fun g₁ g₂ ↦ ?_).continuous
    rw [Real.dist_eq, ← integral_sub (hint g₁) (hint g₂)]
    have hle : ‖∫ y, g₁ y - g₂ y ∂μ‖ ≤ dist g₁ g₂ * μ.real univ := by
      refine norm_integral_le_of_norm_le_const (.of_forall fun y ↦ ?_)
      rw [← dist_eq_norm]
      exact ContinuousMap.dist_apply_le_dist y
    change |∫ y, g₁ y - g₂ y ∂μ| ≤ μ.real univ * dist g₁ g₂
    simpa only [Real.norm_eq_abs, mul_comm (dist g₁ g₂)] using hle
  exact hlip.comp F.continuous

private lemma kernelRow_pos {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] {K : X → X → ℝ}
    (hK : Continuous (Function.uncurry K)) {k : ℝ} (hk : 0 < k) (hlo : ∀ x y, k ≤ K x y)
    {a : X → ℝ} (ha : Continuous a) {A : ℝ} (hA : 0 < A) (halo : ∀ y, A ≤ a y) (x : X) :
    0 < kernelRow μ K a x := by
  have hm : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have h1 : k * A * μ.real univ ≤ kernelRow μ K a x := by
    have hconst : (∫ _ : X, k * A ∂μ) = k * A * μ.real univ := by
      rw [integral_const, smul_eq_mul, mul_comm]
    rw [← hconst]
    exact integral_mono (integrable_const _) (integrable_kernelRow hK ha x) fun y ↦
      mul_le_mul (hlo x y) (halo y) hA.le (hk.le.trans (hlo x y))
  exact (mul_pos (mul_pos hk hA) hm).trans_le h1

private lemma kernelRow_le {μ : Measure X} [IsFiniteMeasure μ] {K : X → X → ℝ}
    (hK : Continuous (Function.uncurry K)) {U : ℝ} (hU : 0 ≤ U) (hhi : ∀ x y, K x y ≤ U)
    {a : X → ℝ} (ha : Continuous a) {B : ℝ} (ha0 : ∀ y, 0 ≤ a y) (hahi : ∀ y, a y ≤ B) (x : X) :
    kernelRow μ K a x ≤ U * B * μ.real univ := by
  have hconst : (∫ _ : X, U * B ∂μ) = U * B * μ.real univ := by
    rw [integral_const, smul_eq_mul, mul_comm]
  rw [← hconst]
  exact integral_mono (integrable_kernelRow hK ha x) (integrable_const _) fun y ↦
    mul_le_mul (hhi x y) (hahi y) (ha0 y) hU

private def sinkhornStep {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ] {K : X → X → ℝ}
    (hK : Continuous (Function.uncurry K)) {k : ℝ} (hk : 0 < k) (hlo : ∀ x y, k ≤ K x y)
    {ρ : X → ℝ} (hρ : Continuous ρ) (hr : ∀ x, 0 < ρ x) {l u : ℝ} (hlu : l ≤ u)
    (f : LogBox X l u) : LogBox X l u :=
  let Z : X → ℝ := kernelRow μ K (fun y ↦ exp (boxVal f y))
  have hZpos (x : X) : 0 < Z x :=
    kernelRow_pos hK hk hlo (continuous_boxVal f).rexp (exp_pos l)
      (fun y ↦ exp_le_exp.mpr (f y).property.1) x
  let r : X → ℝ := fun x ↦ (boxVal f x + log (ρ x) - log (Z x)) / 2
  let t : C(X, Icc l u) :=
    ⟨fun x ↦ projIcc l u hlu (r x),
      continuous_projIcc.comp ((((continuous_boxVal f).add (hρ.log fun x ↦ (hr x).ne')).sub
        ((continuous_kernelRow hK (continuous_boxVal f).rexp).log
          fun x ↦ (hZpos x).ne')).div_const 2)⟩
  BoundedContinuousFunction.mkOfBound t (u - l) fun x y ↦ by
    change dist (t x).val (t y).val ≤ u - l
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(t x).property.1, (t x).property.2,
      (t y).property.1, (t y).property.2]

private lemma contractingWith_sinkhornStep_two {μ : Measure X} [IsFiniteMeasure μ] [NeZero μ]
    {K : X → X → ℝ} (hK : Continuous (Function.uncurry K)) {k U : ℝ} (hk : 0 < k)
    (hlo : ∀ x y, k ≤ K x y) (hhi : ∀ x y, K x y ≤ U)
    {ρ : X → ℝ} (hρ : Continuous ρ) (hr : ∀ x, 0 < ρ x) {l u : ℝ} (hlu : l ≤ u) :
    ∃ c : ℝ≥0, ContractingWith c (sinkhornStep (μ := μ) hK hk hlo hρ hr hlu)^[2] := by
  have : Nonempty X := Measure.nonempty_of_neZero μ
  have hm : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  have hU : 0 < U := hk.trans_le ((hlo (Classical.arbitrary X) (Classical.arbitrary X)).trans
    (hhi (Classical.arbitrary X) (Classical.arbitrary X)))
  let step := sinkhornStep (μ := μ) hK hk hlo hρ hr hlu
  let Z (f : LogBox X l u) : X → ℝ := kernelRow μ K (fun y ↦ exp (boxVal f y))
  have hZpos (f : LogBox X l u) (x : X) : 0 < Z f x :=
    kernelRow_pos hK hk hlo (continuous_boxVal f).rexp (exp_pos l)
      (fun y ↦ exp_le_exp.mpr (f y).property.1) x
  have hZle (f : LogBox X l u) (x : X) : Z f x ≤ U * exp u * μ.real univ :=
    kernelRow_le hK hU.le hhi (continuous_boxVal f).rexp (fun _ ↦ (exp_pos _).le)
      (fun y ↦ exp_le_exp.mpr (f y).property.2) x
  let slack (f g : LogBox X l u) (D : ℝ) : ℝ := ∫ y, D + (boxVal f y - boxVal g y) ∂μ
  have hint (f : LogBox X l u) : Integrable (boxVal f) μ :=
    (continuous_boxVal f).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have hslack_nn {f g : LogBox X l u} {D : ℝ} (hd : dist f g ≤ D) : 0 ≤ slack f g D :=
    integral_nonneg fun y ↦ by dsimp; linarith [boxVal_sub_le_dist ((dist_comm g f).trans_le hd) y]
  have hslack_add (f g : LogBox X l u) (D : ℝ) :
      slack f g D + slack g f D = μ.real univ * (2 * D) := by
    have hfg : Integrable (fun y ↦ D + (boxVal f y - boxVal g y)) μ :=
      (integrable_const D).add ((hint f).sub (hint g))
    have hgf : Integrable (fun y ↦ D + (boxVal g y - boxVal f y)) μ :=
      (integrable_const D).add ((hint g).sub (hint f))
    unfold slack
    rw [← integral_add hfg hgf]
    simp_rw [show ∀ y, D + (boxVal f y - boxVal g y) + (D + (boxVal g y - boxVal f y)) = 2 * D
      from fun _ ↦ by ring, integral_const, smul_eq_mul]
  let rate : ℝ :=
    min (1 / (2 * μ.real univ)) (k * exp l / (2 * (exp (u - l) * (U * exp u * μ.real univ))))
  have hrate_pos : 0 < rate := by unfold rate; positivity
  have hrate_m : rate * μ.real univ ≤ 1 / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_left _ _) hm.le).trans ?_
    field_simp
    exact le_rfl
  have hgap {f g : LogBox X l u} {D : ℝ} (hd : dist f g ≤ D) (x : X) :
      k * (exp l * slack f g D) ≤ exp D * Z f x - Z g x := by
    have h1 (y : X) := exp_gap (boxVal_sub_le_dist ((dist_comm g f).trans_le hd) y)
      (show l ≤ boxVal g y from (g y).property.1)
    have hi := (integrable_kernelRow (μ := μ) hK (continuous_boxVal f).rexp x).const_mul (exp D)
    have hj := integrable_kernelRow (μ := μ) hK (continuous_boxVal g).rexp x
    unfold Z kernelRow slack
    rw [← integral_const_mul (exp l), ← integral_const_mul k, ← integral_const_mul (exp D),
      ← integral_sub hi hj]
    refine integral_mono
      ((((integrable_const D).add ((hint f).sub (hint g))).const_mul _).const_mul _)
      (hi.sub hj) fun y ↦ ?_
    have hnn : 0 ≤ exp l * (D + (boxVal f y - boxVal g y)) :=
      mul_nonneg (exp_pos _).le (by linarith [boxVal_sub_le_dist ((dist_comm g f).trans_le hd) y])
    linarith only [mul_le_mul (hlo x y) (h1 y) hnn (hk.le.trans (hlo x y))]
  have hlog {f g : LogBox X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u - l) (x : X) :
      rate * slack f g D ≤ (D + (log (Z f x) - log (Z g x))) / 2 := by
    have hf := hZpos f x
    have hg := hZpos g x
    have hA := mul_pos (exp_pos D) hf
    have hlg := Real.log_le_sub_one_of_pos (div_pos hg hA)
    rw [Real.log_div hg.ne' hA.ne', Real.log_mul (exp_pos _).ne' hf.ne', Real.log_exp] at hlg
    have htop : exp D * Z f x ≤ exp (u - l) * (U * exp u * μ.real univ) :=
      mul_le_mul (exp_le_exp.mpr hD) (hZle f x) hf.le (exp_pos _).le
    have hr' : rate ≤ k * exp l / (2 * (exp D * Z f x)) :=
      (min_le_right _ _).trans (by gcongr)
    refine (mul_le_mul_of_nonneg_right hr' (hslack_nn hd)).trans ?_
    rw [div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
    have hlg' : log (Z g x) - (D + log (Z f x)) + 1 ≤ Z g x / (exp D * Z f x) := by linarith
    rw [le_div_iff₀ hA] at hlg'
    linarith only [hlg', hgap hd x]
  have hdec {f g : LogBox X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u - l) (x : X) :
      (D - (boxVal f x - boxVal g x)) / 2 ≤ D - (boxVal (step f) x - boxVal (step g) x) ∧
      rate * slack f g D ≤ D - (boxVal (step f) x - boxVal (step g) x) := by
    have h1 := hlog hd hD x
    have h2 := hlog ((dist_comm g f).trans_le hd) hD x
    have hs := mul_nonneg hrate_pos.le (hslack_nn ((dist_comm g f).trans_le hd))
    have ht := mul_nonneg hrate_pos.le (hslack_nn hd)
    have hz1 := boxVal_sub_le_dist ((dist_comm g f).trans_le hd) x
    have hz2 := boxVal_sub_le_dist hd x
    constructor <;> rw [le_sub_comm] <;> refine clip_sub ?_ ?_ hlu <;> linarith
  have hstep_le {f g : LogBox X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u - l) :
      dist (step f) (step g) ≤ D := by
    have H {a b : LogBox X l u} (hab : dist a b ≤ D) (x : X) :
        boxVal (step a) x - boxVal (step b) x ≤ D := by
      linarith only [(hdec hab hD x).1, boxVal_sub_le_dist hab x]
    refine (BoundedContinuousFunction.dist_le (dist_nonneg.trans hd)).mpr fun x ↦ ?_
    change dist (boxVal (step f) x) (boxVal (step g) x) ≤ D
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [H ((dist_comm g f).trans_le hd) x], H hd x⟩
  have htwo {f g : LogBox X l u} {D : ℝ} (hd : dist f g ≤ D) (hD : D ≤ u - l) (x : X) :
      boxVal (step (step f)) x - boxVal (step (step g)) x ≤
        (1 - (rate * μ.real univ) ^ 2) * D := by
    have h1 := (hdec hd hD x).2
    have h2 : μ.real univ * (rate * slack g f D) ≤ slack (step f) (step g) D := by
      have hconst : (∫ _ : X, rate * slack g f D ∂μ) = μ.real univ * (rate * slack g f D) := by
        rw [integral_const, smul_eq_mul]
      rw [← hconst]
      refine integral_mono (integrable_const _)
        ((integrable_const D).add ((hint (step f)).sub (hint (step g)))) fun z ↦ ?_
      linarith only [(hdec ((dist_comm g f).trans_le hd) hD z).2]
    have h3 := hdec (hstep_le hd hD) hD x
    have h4 := mul_le_mul_of_nonneg_left h2 hrate_pos.le
    have h5 := mul_le_mul_of_nonneg_right hrate_m (mul_nonneg hrate_pos.le (hslack_nn hd))
    have h6 := congrArg (fun a ↦ rate ^ 2 * μ.real univ * a) (hslack_add f g D)
    linarith only [h1, h3.1, h3.2, h4, h5, h6]
  have h0 : 0 ≤ 1 - (rate * μ.real univ) ^ 2 := by nlinarith [mul_pos hrate_pos hm]
  refine ⟨⟨_, h0⟩, NNReal.coe_lt_one.mp ?_, LipschitzWith.of_dist_le_mul fun f g ↦ ?_⟩
  · change 1 - (rate * μ.real univ) ^ 2 < 1
    exact sub_lt_self _ (sq_pos_of_pos (mul_pos hrate_pos hm))
  · have hD : dist f g ≤ u - l := by
      refine (BoundedContinuousFunction.dist_le (sub_nonneg.mpr hlu)).mpr fun x ↦ ?_
      change dist (f x).val (g x).val ≤ u - l
      rw [Real.dist_eq, abs_le]
      constructor <;> linarith [(f x).property.1, (f x).property.2,
        (g x).property.1, (g x).property.2]
    refine (BoundedContinuousFunction.dist_le (mul_nonneg h0 dist_nonneg)).mpr fun x ↦ ?_
    change dist (boxVal (step (step f)) x) (boxVal (step (step g)) x) ≤ _
    rw [Real.dist_eq, abs_le]
    exact ⟨by linarith [htwo (dist_comm g f).le hD x], htwo le_rfl hD x⟩

private def mkLogBox {a : X → ℝ} (ha : Continuous a) {A B : ℝ} (hA : 0 < A)
    (hb : ∀ x, A ≤ a x ∧ a x ≤ B) : LogBox X (log A) (log B) :=
  let f : C(X, Icc (log A) (log B)) :=
    ⟨fun x ↦ ⟨log (a x), log_le_log hA (hb x).1, log_le_log (hA.trans_le (hb x).1) (hb x).2⟩,
      (ha.log fun x ↦ (hA.trans_le (hb x).1).ne').subtype_mk _⟩
  BoundedContinuousFunction.mkOfBound f (log B - log A) fun x y ↦ by
    change dist (f x).val (f y).val ≤ log B - log A
    rw [Real.dist_eq, abs_le]
    constructor <;> linarith [(f x).property.1, (f x).property.2,
      (f y).property.1, (f y).property.2]

/-- **Continuous Sinkhorn diagonal scaling on compact spaces**: for any nonzero finite measure `μ`
on a nonempty compact space `X`, any continuous strictly positive kernel `K : X → X → ℝ`, and any
continuous strictly positive target density `ρ : X → ℝ`, there exists a unique continuous positive
function `a : X → ℝ` such that `a x * ∫ y, K x y * a y ∂μ = ρ x` for all `x`. -/
theorem existsUnique_continuous_mul_integral_eq (μ : Measure X) [IsFiniteMeasure μ] [NeZero μ]
    {K : X → X → ℝ} (hK : Continuous (Function.uncurry K)) (hk : ∀ x y, 0 < K x y)
    {ρ : X → ℝ} (hρ : Continuous ρ) (hr : ∀ x, 0 < ρ x) :
    ∃! a : X → ℝ, Continuous a ∧ (∀ x, 0 < a x) ∧ ∀ x, a x * ∫ y, K x y * a y ∂μ = ρ x := by
  have : Nonempty X := Measure.nonempty_of_neZero μ
  obtain ⟨z₀, _, hz₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hK.continuousOn
  obtain ⟨w₀, _, hw₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hK.continuousOn
  obtain ⟨u₀, _, hu₀⟩ := isCompact_univ.exists_isMinOn univ_nonempty hρ.continuousOn
  obtain ⟨v₀, _, hv₀⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hρ.continuousOn
  let k := K z₀.1 z₀.2
  let U := K w₀.1 w₀.2
  let c := ρ u₀
  let C := ρ v₀
  have hlo (x y : X) : k ≤ K x y := hz₀ (mem_univ (x, y))
  have hhi (x y : X) : K x y ≤ U := hw₀ (mem_univ (x, y))
  have hρlo (x : X) : c ≤ ρ x := hu₀ (mem_univ x)
  have hρhi (x : X) : ρ x ≤ C := hv₀ (mem_univ x)
  have hk0 : 0 < k := hk _ _
  have hU0 : 0 < U := hk _ _
  have hc0 : 0 < c := hr _
  have hC0 : 0 < C := hr _
  have hm : 0 < μ.real univ := ENNReal.toReal_pos (NeZero.ne _) (measure_ne_top _ _)
  let D := max (U * μ.real univ) (C * U / k)
  have hD0 : 0 < D := lt_of_lt_of_le (mul_pos hU0 hm) (le_max_left _ _)
  let A := min 1 (c / (2 * D))
  have hA0 : 0 < A := lt_min zero_lt_one (div_pos hc0 (mul_pos two_pos hD0))
  have hA1 : A ≤ 1 := min_le_left _ _
  have hAD : A * D ≤ c / 2 := by
    refine (mul_le_mul_of_nonneg_right (min_le_right _ _) hD0.le).trans ?_
    field_simp
    exact le_rfl
  let B := max 1 (2 * C / (k * μ.real univ * A))
  have hB1 : 1 ≤ B := le_max_left _ _
  have hAB : A ≤ B := hA1.trans hB1
  have hB0 : 0 < B := hA0.trans_le hAB
  have hBA : 2 * C ≤ B * (k * μ.real univ * A) :=
    (div_le_iff₀ (by positivity)).mp (le_max_right _ _)
  have hlu : log A ≤ log B := log_le_log hA0 hAB
  have : Nonempty (LogBox X (log A) (log B)) :=
    ⟨BoundedContinuousFunction.const X ⟨log A, le_rfl, hlu⟩⟩
  obtain ⟨r, hr'⟩ := contractingWith_sinkhornStep_two (μ := μ) hK hk0 hlo hhi hρ hr hlu
  let f := hr'.fixedPoint _
  have hfix : sinkhornStep hK hk0 hlo hρ hr hlu f = f := hr'.isFixedPt_fixedPoint_iterate
  have hval (x : X) : boxVal f x = max (log A) (min (log B)
      ((boxVal f x + log (ρ x) - log (kernelRow μ K (fun y ↦ exp (boxVal f y)) x)) / 2)) :=
    congrArg (fun g ↦ boxVal g x) hfix.symm
  let a : X → ℝ := fun x ↦ exp (boxVal f x)
  have ha_cont : Continuous a := (continuous_boxVal f).rexp
  have ha_box (x : X) : A ≤ a x ∧ a x ≤ B :=
    ⟨(log_le_iff_le_exp hA0).mp (f x).property.1, (le_log_iff_exp_le hB0).mp (f x).property.2⟩
  have hZpos (x : X) : 0 < kernelRow μ K a x :=
    kernelRow_pos hK hk0 hlo ha_cont hA0 (fun y ↦ (ha_box y).1) x
  have hup (x : X) (hx : A < a x) : a x * kernelRow μ K a x ≤ ρ x := by
    have hlt : log A < boxVal f x := (log_lt_iff_lt_exp hA0).mpr hx
    rw [← log_le_log_iff (mul_pos (exp_pos _) (hZpos x)) (hr x),
      log_mul (exp_pos _).ne' (hZpos x).ne', log_exp]
    have := hval x
    grind
  have hdn (x : X) (hx : a x < B) : ρ x ≤ a x * kernelRow μ K a x := by
    have hlt : boxVal f x < log B := (lt_log_iff_exp_lt hB0).mpr hx
    rw [← log_le_log_iff (hr x) (mul_pos (exp_pos _) (hZpos x)),
      log_mul (exp_pos _).ne' (hZpos x).ne', log_exp]
    have := hval x
    grind
  have hrow_le (x : X) : kernelRow μ K a x ≤ D := by
    by_contra hgt
    push Not at hgt
    have hgt1 : C * U / k < kernelRow μ K a x := (le_max_right _ _).trans_lt hgt
    have ha_le1 (y : X) : a y ≤ 1 := by
      by_contra hy
      push Not at hy
      have hcmp : (k / U) * kernelRow μ K a x ≤ kernelRow μ K a y := by
        unfold kernelRow
        rw [← integral_const_mul]
        refine integral_mono ((integrable_kernelRow hK ha_cont x).const_mul _)
          (integrable_kernelRow hK ha_cont y) fun t ↦ ?_
        rw [← mul_assoc]
        refine mul_le_mul_of_nonneg_right ?_ (exp_pos _).le
        exact (mul_le_mul_of_nonneg_left (hhi x t) (div_pos hk0 hU0).le).trans_eq
          (div_mul_cancel₀ k hU0.ne') |>.trans (hlo y t)
      have hCy : C < kernelRow μ K a y := by
        have : C < (k / U) * kernelRow μ K a x := by
          rw [div_lt_iff₀ hk0] at hgt1
          rw [div_mul_eq_mul_div, lt_div_iff₀ hU0]; linarith
        exact this.trans_le hcmp
      have hleC : a y * kernelRow μ K a y ≤ C :=
        (hup y (hA1.trans_lt hy)).trans (hρhi y)
      nlinarith [hCy, hy, hC0]
    have hUbound : kernelRow μ K a x ≤ U * μ.real univ := by
      simpa using kernelRow_le hK hU0.le hhi ha_cont (fun _ ↦ (exp_pos _).le) ha_le1 x
    exact not_lt_of_ge (hUbound.trans (le_max_left _ _)) hgt
  have hrow_ge (x : X) : k * μ.real univ * A ≤ kernelRow μ K a x := by
    have hconst : (∫ _ : X, k * A ∂μ) = k * μ.real univ * A := by
      rw [integral_const, smul_eq_mul]; ring
    rw [← hconst]
    exact integral_mono (integrable_const _) (integrable_kernelRow hK ha_cont x) fun y ↦
      mul_le_mul (hlo x y) (ha_box y).1 hA0.le (hk0.le.trans (hlo x y))
  have ha_eq (x : X) : a x * kernelRow μ K a x = ρ x := by
    refine le_antisymm ?_ ?_
    · rcases (ha_box x).1.eq_or_lt with hx | hx
      · rw [← hx]
        have : A * kernelRow μ K a x ≤ c / 2 :=
          (mul_le_mul_of_nonneg_left (hrow_le x) hA0.le).trans hAD
        linarith [hρlo x]
      · exact hup x hx
    · rcases (ha_box x).2.eq_or_lt with hx | hx
      · rw [hx]
        have : 2 * C ≤ B * kernelRow μ K a x :=
          hBA.trans (mul_le_mul_of_nonneg_left (hrow_ge x) hB0.le)
        linarith [hρhi x]
      · exact hdn x hx
  refine ⟨a, ⟨ha_cont, fun x ↦ exp_pos _, ha_eq⟩, fun b ⟨hb_cont, hb_pos, hb_eq⟩ ↦ ?_⟩
  obtain ⟨p₁, _, hp₁⟩ := isCompact_univ.exists_isMinOn univ_nonempty hb_cont.continuousOn
  obtain ⟨p₂, _, hp₂⟩ := isCompact_univ.exists_isMaxOn univ_nonempty hb_cont.continuousOn
  let A' := min A (b p₁)
  let B' := max B (b p₂)
  have hA'0 : 0 < A' := lt_min hA0 (hb_pos p₁)
  have hA'B' : A' ≤ B' := (min_le_left _ _).trans (hAB.trans (le_max_left _ _))
  have ha_in (x : X) : A' ≤ a x ∧ a x ≤ B' :=
    ⟨(min_le_left _ _).trans (ha_box x).1, (ha_box x).2.trans (le_max_left _ _)⟩
  have hb_in (x : X) : A' ≤ b x ∧ b x ≤ B' :=
    ⟨(min_le_right _ _).trans (hp₁ (mem_univ x)), (hp₂ (mem_univ x)).trans (le_max_right _ _)⟩
  have hfixed {g : X → ℝ} (hg_cont : Continuous g) (hg_pos : ∀ x, 0 < g x)
      (hg_eq : ∀ x, g x * kernelRow μ K g x = ρ x) (hg_in : ∀ x, A' ≤ g x ∧ g x ≤ B') :
      Function.IsFixedPt (sinkhornStep (μ := μ) hK hk0 hlo hρ hr (log_le_log hA'0 hA'B'))
        (mkLogBox hg_cont hA'0 hg_in) := by
    let F := mkLogBox hg_cont hA'0 hg_in
    have he (x : X) : exp (boxVal F x) = g x := Real.exp_log (hg_pos x)
    have hZ : kernelRow μ K (fun y ↦ exp (boxVal F y)) = kernelRow μ K g := by
      funext x; unfold kernelRow; simp_rw [he]
    ext x
    change max (log A') (min (log B')
      ((log (g x) + log (ρ x) - log (kernelRow μ K (fun y ↦ exp (boxVal F y)) x)) / 2)) =
      log (g x)
    have hZp : 0 < kernelRow μ K g x :=
      kernelRow_pos hK hk0 hlo hg_cont hA'0 (fun y ↦ (hg_in y).1) x
    have hm' : log (ρ x) = log (g x) + log (kernelRow μ K g x) := by
      rw [← log_mul (hg_pos x).ne' hZp.ne', hg_eq x]
    rw [hZ, hm', show (log (g x) + (log (g x) + log (kernelRow μ K g x)) -
      log (kernelRow μ K g x)) / 2 = log (g x) by ring,
      min_eq_right (log_le_log (hg_pos x) (hg_in x).2),
      max_eq_right (log_le_log hA'0 (hg_in x).1)]
  obtain ⟨r', hr''⟩ :=
    contractingWith_sinkhornStep_two (μ := μ) hK hk0 hlo hhi hρ hr (log_le_log hA'0 hA'B')
  have heq := hr''.fixedPoint_unique'
    ((hfixed hb_cont hb_pos hb_eq hb_in).iterate 2)
    ((hfixed ha_cont (fun x ↦ exp_pos _) ha_eq ha_in).iterate 2)
  funext x
  exact log_injOn_pos (hb_pos x) (exp_pos _) (congrArg (fun g ↦ boxVal g x) heq)

end CompactScaling

end MeasureTheory

/-- **Finite matrix Sinkhorn DAD diagonal scaling**: for a finite type `ι`, a strictly positive
matrix `K : ι → ι → ℝ`, and a strictly positive vector `ρ : ι → ℝ`, there exists a unique positive
vector `a : ι → ℝ` such that `a i * ∑ j, K i j * a j = ρ i` for all `i`. -/
theorem existsUnique_pos_mul_sum_eq {ι : Type*} [Fintype ι]
    {K : ι → ι → ℝ} (hK : ∀ i j, 0 < K i j) {ρ : ι → ℝ} (hρ : ∀ i, 0 < ρ i) :
    ∃! a : ι → ℝ, (∀ i, 0 < a i) ∧ ∀ i, a i * ∑ j, K i j * a j = ρ i := by
  rcases isEmpty_or_nonempty ι with hι | hι
  · exact ⟨isEmptyElim, ⟨fun i ↦ isEmptyElim i, fun i ↦ isEmptyElim i⟩,
      fun _ _ ↦ funext fun i ↦ isEmptyElim i⟩
  let : TopologicalSpace ι := ⊥
  have : DiscreteTopology ι := ⟨rfl⟩
  let : MeasurableSpace ι := ⊤
  have : MeasurableSingletonClass ι := ⟨fun _ ↦ trivial⟩
  have : OpensMeasurableSpace ι := ⟨fun _ _ ↦ trivial⟩
  obtain ⟨a, ⟨_, ha_pos, ha_eq⟩, huniq⟩ :=
    MeasureTheory.existsUnique_continuous_mul_integral_eq (Measure.count : Measure ι)
      continuous_of_discreteTopology hK continuous_of_discreteTopology hρ
  simp_rw [MeasureTheory.integral_count] at ha_eq
  refine ⟨a, ⟨ha_pos, ha_eq⟩, fun b ⟨hb_pos, hb_eq⟩ ↦
    huniq b ⟨continuous_of_discreteTopology, hb_pos, fun i ↦ ?_⟩⟩
  simpa only [MeasureTheory.integral_count] using hb_eq i
