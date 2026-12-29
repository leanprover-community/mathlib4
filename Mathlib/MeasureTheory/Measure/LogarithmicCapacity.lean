/-
Copyright (c) 2026 Zhide Duan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zhide Duan
-/
module

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure

import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Logarithmic energy and logarithmic capacity

This file defines the exponentiated double logarithmic energy `MeasureTheory.logEnergyExp` of a
probability measure on a subset `K` of a metric space `X`, and the logarithmic capacity
`MeasureTheory.logarithmicCapacity K`, and establishes their fundamental properties on bounded and
compact sets:

* `MeasureTheory.upperSemicontinuous_logEnergyExp`: on any compact subset `K` of a metric space,
  `logEnergyExp` is upper semicontinuous on `ProbabilityMeasure K`.
* `MeasureTheory.isGreatest_range_logEnergyExp`: on any nonempty compact subset `K`,
  `logarithmicCapacity K` is attained by a probability measure on `K`.
* `MeasureTheory.logarithmicCapacity_le_diam`: `logarithmicCapacity K ≤ Metric.diam K` for bounded
  `K`.
* `MeasureTheory.logarithmicCapacity_expansion`: if `f : X → Y` is continuous on compact `K`, maps
  `K` into compact `L`, and satisfies `c * dist x y ≤ dist (f x) (f y)` for `0 < c`, then
  `c * logarithmicCapacity K ≤ logarithmicCapacity L`.
* `MeasureTheory.logarithmicCapacity_mono`, `Isometry.logarithmicCapacity_image`,
  `MeasureTheory.logarithmicCapacity_vadd`, and `MeasureTheory.logarithmicCapacity_smul`:
  monotonicity, isometry and translation invariance, and scaling by `|c|`.

## Implementation notes

The classical potential-theoretic interpretation applies to bounded sets `K`, where
`Real.log (dist x y)` is bounded above and non-integrability corresponds to logarithmic energy
`-∞`. For arbitrary sets `K`, `logarithmicCapacity` takes the standard `Real.sSup` convention
(returning `0` if the range is empty or not bounded above); our main theorems assume `K` is
bounded or compact.
-/

@[expose] public section

noncomputable section

open Filter MeasureTheory Metric Set Topology
open scoped ENNReal Pointwise

namespace MeasureTheory

section Basic

variable {X : Type*} [MetricSpace X] [MeasurableSpace X]

/-- The exponentiated double logarithmic energy `exp (∫ z, log (dist z.1 z.2) d(p × p))` of a
probability measure `p` on `K`. If `p × p` charges the diagonal or `log (dist x y)` is not
integrable, the value is defined to be `0` (on bounded sets `K`, this corresponds to logarithmic
energy `-∞`). -/
def logEnergyExp {K : Set X} (p : ProbabilityMeasure K) : ℝ :=
  open Classical in
  let μ := (p : Measure K).prod (p : Measure K)
  if μ (diagonal K) = 0 ∧ Integrable (fun z : K × K ↦ Real.log (dist z.1 z.2)) μ then
    Real.exp (∫ z, Real.log (dist z.1 z.2) ∂μ)
  else 0

/-- The logarithmic capacity of a subset `K` of a metric space, defined as the supremum of the
exponentiated logarithmic energy over all probability measures on `K` (taking the `Real.sSup`
convention `0` if the range is empty or not bounded above). -/
def logarithmicCapacity (K : Set X) : ℝ :=
  sSup (Set.range (logEnergyExp (K := K)))

theorem logEnergyExp_nonneg {K : Set X} (p : ProbabilityMeasure K) : 0 ≤ logEnergyExp p := by
  unfold logEnergyExp
  dsimp only
  split_ifs
  · exact (Real.exp_pos _).le
  · exact le_rfl

theorem logarithmicCapacity_nonneg (K : Set X) : 0 ≤ logarithmicCapacity K :=
  Real.sSup_nonneg fun _ ⟨p, hp⟩ ↦ hp ▸ logEnergyExp_nonneg p

@[simp]
theorem logarithmicCapacity_empty : logarithmicCapacity (∅ : Set X) = 0 := by
  have : IsEmpty (ProbabilityMeasure (∅ : Set X)) :=
    ⟨fun p ↦ p.nonempty.elim fun x ↦ x.property⟩
  rw [logarithmicCapacity, Set.range_eq_empty, Real.sSup_empty]

@[simp]
theorem logarithmicCapacity_singleton (x : X) : logarithmicCapacity ({x} : Set X) = 0 := by
  refine le_antisymm (Real.sSup_nonpos ?_) (logarithmicCapacity_nonneg _)
  rintro _ ⟨p, rfl⟩
  unfold logEnergyExp
  have hdiag : ((p : Measure ({x} : Set X)).prod (p : Measure ({x} : Set X)))
      (diagonal ({x} : Set X)) ≠ 0 := by
    have hsub : diagonal ({x} : Set X) = univ :=
      eq_univ_of_forall fun z ↦ Subsingleton.elim z.1 z.2
    rw [hsub, measure_univ]
    exact one_ne_zero
  simp [hdiag]

theorem logarithmicCapacity_le_diam {K : Set X} (hK : Bornology.IsBounded K) :
    logarithmicCapacity K ≤ Metric.diam K := by
  refine Real.sSup_le ?_ Metric.diam_nonneg
  rintro _ ⟨p, rfl⟩
  unfold logEnergyExp
  dsimp only
  split_ifs with h
  · let μ := (p : Measure K).prod (p : Measure K)
    obtain ⟨z, hz⟩ := (measure_eq_zero_iff_ae_notMem.mp h.1).exists
    have hdiam : 0 < Metric.diam K :=
      (dist_pos.mpr fun e ↦ hz (Subtype.ext e)).trans_le
        (Metric.dist_le_diam_of_mem hK z.1.property z.2.property)
    have hle : (∫ z, Real.log (dist z.1 z.2) ∂μ) ≤ Real.log (Metric.diam K) := by
      have hconst : (∫ _ : K × K, Real.log (Metric.diam K) ∂μ) = Real.log (Metric.diam K) := by
        rw [integral_const, probReal_univ, one_smul]
      rw [← hconst]
      refine integral_mono_ae h.2 (integrable_const _) ?_
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp h.1] with w hw
      exact Real.log_le_log (dist_pos.mpr fun e ↦ hw e)
        (Metric.dist_le_diam_of_mem hK w.1.property w.2.property)
    exact (Real.exp_le_exp.mpr hle).trans_eq (Real.exp_log hdiam)
  · exact Metric.diam_nonneg

variable [BorelSpace X]

private def logCut (j : ℕ) (x y : X) : ℝ :=
  Real.log (max (dist x y) (Real.exp (-(j : ℝ))))

omit [MeasurableSpace X] [BorelSpace X] in
private lemma logCut_anti {i j : ℕ} (hij : i ≤ j) (x y : X) :
    logCut j x y ≤ logCut i x y :=
  Real.log_le_log ((Real.exp_pos _).trans_le (le_max_right _ _))
    (max_le_max le_rfl (Real.exp_le_exp.mpr (neg_le_neg (Nat.cast_le.mpr hij))))

omit [MeasurableSpace X] [BorelSpace X] in
private lemma continuous_logCut {α : Type*} [TopologicalSpace α] {f g : α → X}
    (hf : Continuous f) (hg : Continuous g) (j : ℕ) :
    Continuous (fun a ↦ logCut j (f a) (g a)) :=
  ((hf.dist hg).max continuous_const).log fun _ ↦
    ((Real.exp_pos _).trans_le (le_max_right _ _)).ne'

private def cutEnergy {K : Set X} (j : ℕ) (p : ProbabilityMeasure K) : ℝ :=
  ∫ z, logCut j (z.1 : X) (z.2 : X) ∂((p : Measure K).prod (p : Measure K))

private lemma integrable_logCut {K : Set X} (hK : IsCompact K) (j : ℕ)
    (p : ProbabilityMeasure K) :
    Integrable (fun z : K × K ↦ logCut j (z.1 : X) (z.2 : X))
      ((p : Measure K).prod (p : Measure K)) := by
  have := isCompact_iff_compactSpace.mp hK
  exact (continuous_logCut (IsEmbedding.subtypeVal.continuous.comp continuous_fst)
    (IsEmbedding.subtypeVal.continuous.comp continuous_snd) j).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)

private lemma continuous_cutEnergy {K : Set X} (hK : IsCompact K) (j : ℕ) :
    Continuous (cutEnergy (K := K) j) := by
  have := isCompact_iff_compactSpace.mp hK
  let f : K × K → ℝ := fun z ↦ logCut j (z.1 : X) (z.2 : X)
  have hf : Continuous f :=
    continuous_logCut (IsEmbedding.subtypeVal.continuous.comp continuous_fst)
      (IsEmbedding.subtypeVal.continuous.comp continuous_snd) j
  exact ProbabilityMeasure.continuous_iff_forall_continuousMap_continuous_integral.mp
    (ProbabilityMeasure.continuous_prod.comp (continuous_id.prodMk continuous_id)) ⟨f, hf⟩

private lemma cutEnergy_anti {K : Set X} (hK : IsCompact K) (p : ProbabilityMeasure K) :
    Antitone (fun j ↦ cutEnergy j p) := fun _ _ hij ↦
  integral_mono (integrable_logCut hK _ p) (integrable_logCut hK _ p) fun _ ↦
    logCut_anti hij _ _

omit [BorelSpace X] in
private lemma tendsto_logCut_ae {K : Set X} (μ : Measure (K × K)) (hd : μ (diagonal K) = 0) :
    ∀ᵐ z ∂μ, Tendsto (fun j ↦ logCut j (z.1 : X) (z.2 : X)) atTop
      (𝓝 (Real.log (dist z.1 z.2))) := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp hd] with z hz
  have hp : 0 < dist (z.1 : X) z.2 := dist_pos.mpr fun e ↦ hz (Subtype.ext e)
  have h := Real.tendsto_exp_neg_atTop_nhds_zero.comp tendsto_natCast_atTop_atTop
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [h.eventually (gt_mem_nhds hp)] with j hj
  have hle : Real.exp (-(j : ℝ)) ≤ dist (z.1 : X) z.2 := le_of_lt hj
  exact congrArg Real.log (max_eq_left hle).symm

private lemma tendsto_exp_cutEnergy {K : Set X} (hK : IsCompact K) (p : ProbabilityMeasure K) :
    Tendsto (fun j ↦ Real.exp (cutEnergy j p)) atTop (𝓝 (logEnergyExp p)) := by
  have := isCompact_iff_compactSpace.mp hK
  let μ := (p : Measure K).prod (p : Measure K)
  have hanti : Antitone (fun j ↦ Real.exp (cutEnergy j p)) :=
    fun _ _ hij ↦ Real.exp_le_exp.mpr (cutEnergy_anti hK p hij)
  have hbdd : BddBelow (Set.range (fun j ↦ Real.exp (cutEnergy j p))) :=
    ⟨0, by rintro _ ⟨j, rfl⟩; exact (Real.exp_pos _).le⟩
  have hlim : Tendsto (fun j ↦ Real.exp (cutEnergy j p)) atTop
      (𝓝 (⨅ j, Real.exp (cutEnergy j p))) := tendsto_atTop_ciInf hanti hbdd
  suffices (⨅ j, Real.exp (cutEnergy j p)) = logEnergyExp p from this ▸ hlim
  unfold logEnergyExp
  dsimp only
  split_ifs with h
  · have ht := integral_tendsto_of_tendsto_of_antitone (integrable_logCut hK · p) h.2
      (.of_forall fun z _ _ hij ↦ logCut_anti hij (z.1 : X) (z.2 : X)) (tendsto_logCut_ae μ h.1)
    exact tendsto_nhds_unique hlim ht.rexp
  · refine le_antisymm (not_lt.mp fun hp ↦ h ?_) (ge_of_tendsto' hlim fun _ ↦ (Real.exp_pos _).le)
    have hl (j : ℕ) : Real.log (⨅ i, Real.exp (cutEnergy i p)) ≤ cutEnergy j p :=
      (Real.log_le_iff_le_exp hp).mpr (ciInf_le hbdd j)
    have hb (j : ℕ) :
        (∫ z, ‖logCut j (z.1 : X) (z.2 : X)‖ ∂μ) ≤
          2 * cutEnergy 0 p - Real.log (⨅ i, Real.exp (cutEnergy i p)) := by
      have h1 : (∫ z, ‖logCut j (z.1 : X) (z.2 : X)‖ ∂μ) ≤
          ∫ z, 2 * logCut 0 (z.1 : X) (z.2 : X) - logCut j (z.1 : X) (z.2 : X) ∂μ := by
        refine integral_mono (integrable_logCut hK j p).norm
          (((integrable_logCut hK 0 p).const_mul 2).sub (integrable_logCut hK j p)) fun z ↦ ?_
        have hn : 0 ≤ logCut 0 (z.1 : X) (z.2 : X) := Real.log_nonneg (by simp)
        have ha : logCut j (z.1 : X) (z.2 : X) ≤ logCut 0 (z.1 : X) (z.2 : X) :=
          logCut_anti (Nat.zero_le j) _ _
        rw [Real.norm_eq_abs, abs_le]
        constructor <;> linarith
      rw [integral_sub ((integrable_logCut hK 0 p).const_mul 2) (integrable_logCut hK j p),
        integral_const_mul] at h1
      exact h1.trans (sub_le_sub_left (hl j) _)
    have hd : μ (diagonal K) = 0 := by
      by_contra hn
      have hm : 0 < μ.real (diagonal K) := ENNReal.toReal_pos hn (measure_ne_top _ _)
      obtain ⟨j, hj⟩ :=
        exists_nat_gt ((2 * cutEnergy 0 p - Real.log (⨅ i, Real.exp (cutEnergy i p))) /
          μ.real (diagonal K))
      have h2 : (∫ z, (diagonal K).indicator (fun _ ↦ (j : ℝ)) z ∂μ) ≤
          ∫ z, ‖logCut j (z.1 : X) (z.2 : X)‖ ∂μ := by
        refine integral_mono ((integrable_const _).indicator measurableSet_diagonal)
          (integrable_logCut hK j p).norm fun z ↦ ?_
        by_cases he : z ∈ diagonal K
        · rw [indicator_of_mem he, mem_diagonal_iff.mp he]
          simp [logCut, max_eq_right (Real.exp_pos _).le]
        · rw [indicator_of_notMem he]
          exact norm_nonneg _
      rw [integral_indicator_const _ measurableSet_diagonal, smul_eq_mul] at h2
      linarith [(div_lt_iff₀ hm).mp hj, hb j]
    have ht := tendsto_logCut_ae μ hd
    refine ⟨hd, aestronglyMeasurable_of_tendsto_ae _
      (fun j ↦ (integrable_logCut hK j p).aestronglyMeasurable) ht, ?_⟩
    have he : (∫⁻ z, ‖Real.log (dist z.1 z.2)‖ₑ ∂μ) ≤
        liminf (fun j ↦ ∫⁻ z, ‖logCut j (z.1 : X) (z.2 : X)‖ₑ ∂μ) atTop := by
      refine le_trans (le_of_eq (lintegral_congr_ae ?_))
        (lintegral_liminf_le' fun j ↦ (integrable_logCut hK j p).aemeasurable.eNorm)
      filter_upwards [ht] with z hz using hz.eNorm.liminf_eq.symm
    refine he.trans_lt ((liminf_le_of_frequently_le' ?_).trans_lt
      (ENNReal.ofReal_lt_top (r := 2 * cutEnergy 0 p - Real.log (⨅ i, Real.exp (cutEnergy i p)))))
    refine Eventually.frequently (.of_forall fun j ↦ ?_)
    rw [← ofReal_integral_norm_eq_lintegral_eNorm (integrable_logCut hK j p)]
    exact ENNReal.ofReal_le_ofReal (hb j)

private lemma logEnergyExp_eq_iInf_exp_cutEnergy {K : Set X} (hK : IsCompact K)
    (p : ProbabilityMeasure K) :
    logEnergyExp p = ⨅ j, Real.exp (cutEnergy j p) :=
  tendsto_nhds_unique (tendsto_exp_cutEnergy hK p)
    (tendsto_atTop_ciInf (fun _ _ hij ↦ Real.exp_le_exp.mpr (cutEnergy_anti hK p hij))
      ⟨0, by rintro _ ⟨j, rfl⟩; exact (Real.exp_pos _).le⟩)

/-- On any compact subset `K` of a metric space, the exponentiated logarithmic energy is upper
semicontinuous on `ProbabilityMeasure K`. -/
theorem upperSemicontinuous_logEnergyExp {K : Set X} (hK : IsCompact K) :
    UpperSemicontinuous (logEnergyExp (K := K)) := by
  have heq : (logEnergyExp (K := K)) = fun p ↦ ⨅ j, Real.exp (cutEnergy j p) :=
    funext (logEnergyExp_eq_iInf_exp_cutEnergy hK)
  rw [heq]
  exact upperSemicontinuous_ciInf
    (fun p ↦ ⟨0, by rintro _ ⟨j, rfl⟩; exact (Real.exp_pos _).le⟩)
    (fun j ↦ (continuous_cutEnergy hK j).rexp.upperSemicontinuous)

/-- **Existence of an energy-maximizing measure**: on any nonempty compact subset `K` of a metric
space, the logarithmic capacity is attained by a probability measure on `K`. (When the capacity is
`0`, every probability measure attains the maximum; neither finite energy nor uniqueness is
claimed.) -/
theorem isGreatest_range_logEnergyExp {K : Set X} (hK : IsCompact K) (hne : K.Nonempty) :
    IsGreatest (Set.range (logEnergyExp (K := K))) (logarithmicCapacity K) := by
  have := isCompact_iff_compactSpace.mp hK
  have : Nonempty (ProbabilityMeasure K) :=
    ⟨⟨Measure.dirac ⟨hne.choose, hne.choose_spec⟩, inferInstance⟩⟩
  obtain ⟨p, _, hm⟩ :=
    ((upperSemicontinuous_logEnergyExp hK).upperSemicontinuousOn univ).exists_isMaxOn
      univ_nonempty isCompact_univ
  have hgr : IsGreatest (Set.range (logEnergyExp (K := K))) (logEnergyExp p) :=
    ⟨mem_range_self p, by rintro _ ⟨q, rfl⟩; exact hm (mem_univ q)⟩
  rwa [logarithmicCapacity, hgr.csSup_eq]

theorem logEnergyExp_le_logarithmicCapacity {K : Set X} (hK : IsCompact K)
    (p : ProbabilityMeasure K) : logEnergyExp p ≤ logarithmicCapacity K :=
  (isGreatest_range_logEnergyExp hK (p.nonempty.elim fun x ↦ ⟨x.val, x.property⟩)).2
    (mem_range_self p)

/-- **Expansion comparison for logarithmic capacity**: if `f : X → Y` is continuous on compact `K`,
maps `K` into compact `L`, and expands distances by at least `c > 0`, then
`c * logarithmicCapacity K ≤ logarithmicCapacity L`. -/
theorem logarithmicCapacity_expansion {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {K : Set X} {L : Set Y} (hK : IsCompact K) (hL : IsCompact L)
    {c : ℝ} (hc : 0 < c) {f : X → Y} (hf : ContinuousOn f K) (hs : MapsTo f K L)
    (hd : ∀ x ∈ K, ∀ y ∈ K, c * dist x y ≤ dist (f x) (f y)) :
    c * logarithmicCapacity K ≤ logarithmicCapacity L := by
  rcases K.eq_empty_or_nonempty with rfl | hne
  · simp [logarithmicCapacity_nonneg]
  have := isCompact_iff_compactSpace.mp hK
  have := isCompact_iff_compactSpace.mp hL
  let g : K → L := fun x ↦ ⟨f x, hs x.property⟩
  have hg : Continuous g := hf.domRestrict.subtype_mk _
  obtain ⟨p, hp⟩ := (isGreatest_range_logEnergyExp hK hne).1
  let q : ProbabilityMeasure L := p.map g
  have hq : logEnergyExp q ≤ logarithmicCapacity L := logEnergyExp_le_logarithmicCapacity hL q
  rw [← hp, logEnergyExp_eq_iInf_exp_cutEnergy hK p]
  refine le_trans (b := logEnergyExp q) ?_ hq
  rw [logEnergyExp_eq_iInf_exp_cutEnergy hL q]
  refine le_ciInf fun j ↦ ?_
  obtain ⟨k, hk⟩ := exists_nat_gt (Real.log c + j)
  have hu : c * Real.exp (-(k : ℝ)) ≤ Real.exp (-(j : ℝ)) := by
    rw [← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp]
    linarith
  refine le_trans (mul_le_mul_of_nonneg_left
    (ciInf_le ⟨0, by rintro _ ⟨i, rfl⟩; exact (Real.exp_pos _).le⟩ k) hc.le) ?_
  rw [← Real.exp_log hc, ← Real.exp_add, Real.exp_le_exp, cutEnergy, cutEnergy]
  have hmap : ((q : Measure L).prod (q : Measure L)) =
      ((p : Measure K).prod (p : Measure K)).map (Prod.map g g) :=
    Measure.map_prod_map _ _ hg.measurable hg.measurable
  rw [hmap, integral_map (hg.prodMap hg).aemeasurable
    (by
      rw [← hmap]
      exact (integrable_logCut hL j q).aestronglyMeasurable)]
  have hconst : (∫ _ : K × K, Real.log c ∂((p : Measure K).prod (p : Measure K))) =
      Real.log c := by
    rw [integral_const, probReal_univ, one_smul]
  have hintR : Integrable (fun z : K × K ↦ logCut j (f z.1) (f z.2))
      ((p : Measure K).prod (p : Measure K)) :=
    (continuous_logCut (IsEmbedding.subtypeVal.continuous.comp (hg.comp continuous_fst))
      (IsEmbedding.subtypeVal.continuous.comp (hg.comp continuous_snd))
      j).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [← hconst, ← integral_add (integrable_const _) (integrable_logCut hK k p)]
  refine integral_mono ((integrable_const _).add (integrable_logCut hK k p)) hintR fun z ↦ ?_
  have ht : 0 < max (dist (z.1 : X) z.2) (Real.exp (-(k : ℝ))) :=
    (Real.exp_pos _).trans_le (le_max_right _ _)
  change Real.log c + Real.log (max (dist (z.1 : X) z.2) (Real.exp (-(k : ℝ)))) ≤
    Real.log (max (dist (f z.1) (f z.2)) (Real.exp (-(j : ℝ))))
  rw [← Real.log_mul hc.ne' ht.ne']
  refine Real.log_le_log (mul_pos hc ht) ?_
  rw [mul_max_of_nonneg _ _ hc.le]
  exact max_le_max (hd _ z.1.property _ z.2.property) hu

theorem logarithmicCapacity_mono {K L : Set X} (hK : IsCompact K) (hL : IsCompact L)
    (hKL : K ⊆ L) : logarithmicCapacity K ≤ logarithmicCapacity L := by
  simpa using logarithmicCapacity_expansion hK hL one_pos continuousOn_id
    (fun _ hx ↦ hKL hx) (fun _ _ _ _ ↦ by simp)

theorem _root_.Isometry.logarithmicCapacity_image {Y : Type*} [MetricSpace Y] [MeasurableSpace Y]
    [BorelSpace Y] {K : Set X} (hK : IsCompact K) {f : X → Y} (hf : Isometry f) :
    logarithmicCapacity (f '' K) = logarithmicCapacity K := by
  have hL : IsCompact (f '' K) := hK.image hf.continuous
  refine le_antisymm ?_ ?_
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    have : Nonempty X := ⟨hne.choose⟩
    let g : Y → X := Function.invFunOn f K
    have hg (y : Y) (hy : y ∈ f '' K) : f (g y) = y := Function.invFunOn_eq hy
    have hcont : ContinuousOn g (f '' K) :=
      hf.comp_continuousOn_iff.mp (continuousOn_id.congr hg)
    have hmap : MapsTo g (f '' K) K := fun _ hy ↦ Function.invFunOn_mem hy
    have hdist : ∀ y ∈ f '' K, ∀ z ∈ f '' K, 1 * dist y z ≤ dist (g y) (g z) := by
      intro y hy z hz
      rw [one_mul, ← hf.dist_eq (g y) (g z), hg y hy, hg z hz]
    simpa using logarithmicCapacity_expansion hL hK one_pos hcont hmap hdist
  · simpa using logarithmicCapacity_expansion hK hL one_pos hf.continuous.continuousOn
      (mapsTo_image f K) (fun x _ y _ ↦ by simp [hf.dist_eq])

@[simp]
theorem logarithmicCapacity_vadd {G : Type*} [VAdd G X] [IsIsometricVAdd G X]
    {K : Set X} (hK : IsCompact K) (a : G) :
    logarithmicCapacity (a +ᵥ K) = logarithmicCapacity K := by
  simpa only [Set.image_vadd] using (isometry_vadd X a).logarithmicCapacity_image hK

end Basic

section Normed

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E]

theorem logarithmicCapacity_smul {K : Set E} (hK : IsCompact K) (c : ℝ) :
    logarithmicCapacity (c • K) = |c| * logarithmicCapacity K := by
  rcases eq_or_ne c 0 with rfl | hc
  · rcases K.eq_empty_or_nonempty with rfl | hne
    · simp
    · rw [Set.zero_smul_set hne, abs_zero, zero_mul]
      exact logarithmicCapacity_singleton 0
  have hpos : 0 < |c| := abs_pos.mpr hc
  have hL : IsCompact (c • K) := hK.image (continuous_const_smul c)
  refine le_antisymm ?_ ?_
  · have hinv : MapsTo (fun x : E ↦ c⁻¹ • x) (c • K) K := by
      rintro _ ⟨x, hx, rfl⟩
      simpa [hc] using hx
    have h := logarithmicCapacity_expansion hL hK (inv_pos.mpr hpos)
      (continuous_const_smul c⁻¹).continuousOn hinv fun x _ y _ ↦ by
        rw [dist_smul₀, Real.norm_eq_abs, abs_inv]
    exact (inv_mul_le_iff₀ hpos).mp h
  · exact logarithmicCapacity_expansion hK hL hpos (continuous_const_smul c).continuousOn
      (mapsTo_image _ _) fun x _ y _ ↦ by
        rw [dist_smul₀, Real.norm_eq_abs]

end Normed

end MeasureTheory
