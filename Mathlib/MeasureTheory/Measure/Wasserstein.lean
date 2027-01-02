/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metric
public import Mathlib.MeasureTheory.Function.SpecialFunctions.Basic
public import Mathlib.MeasureTheory.Integral.MeanInequalities
public import Mathlib.MeasureTheory.Measure.DiracProba
public import Mathlib.MeasureTheory.Measure.Gluing
public import Mathlib.MeasureTheory.Measure.Kantorovich
public import Mathlib.Topology.MetricSpace.Isometry

/-!
# The `p`-Wasserstein extended metric on probability measures

This file defines the `p`-Wasserstein extended distance `ProbabilityMeasure.wassersteinEDist` on
`ProbabilityMeasure α` via the Kantorovich optimal transport cost with cost `(x, y) ↦ edist x y ^ p`
and proves that for `1 ≤ p` it defines a `PseudoEMetricSpace` on `ProbabilityMeasure α` (on any
second-countable standard Borel pseudo-emetric space) and an `EMetricSpace` on Polish Borel
extended metric spaces.

## Main definitions

* `MeasureTheory.ProbabilityMeasure.wassersteinEDist p μ ν`: The `p`-Wasserstein extended distance
  `W_p(μ, ν) = (inf_{π ∈ Π(μ, ν)} ∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p)`.
* `MeasureTheory.ProbabilityMeasure.HasFiniteMoment p μ`: Predicate stating that `μ` has a finite
  `p`-th moment around some basepoint `x₀ : α`.
* `MeasureTheory.Wasserstein p α`: Type synonym used to equip `ProbabilityMeasure α` with the
  `p`-Wasserstein extended metric (following the `MeasureTheory.LevyProkhorov` pattern).

## Main results

* `MeasureTheory.ProbabilityMeasure.wassersteinEDist_eq_iInf`: Representation of `W_p(μ, ν)` as the
  infimum of `(∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p)` over couplings `π ∈ Π(μ, ν)`.
* `MeasureTheory.ProbabilityMeasure.wassersteinEDist_self`: `W_p(μ, μ) = 0` for `0 < p`.
* `MeasureTheory.ProbabilityMeasure.wassersteinEDist_comm`: Symmetry `W_p(μ, ν) = W_p(ν, μ)`.
* `MeasureTheory.ProbabilityMeasure.exists_optimal_wasserstein_coupling`: Existence of an optimal
  coupling attaining `W_p(μ, ν)` on Polish Borel spaces.
* `MeasureTheory.ProbabilityMeasure.wassersteinEDist_eq_zero_iff`: On Polish Borel extended metric
  spaces, `W_p(μ, ν) = 0 ↔ μ = ν` for `0 < p`.
* `MeasureTheory.ProbabilityMeasure.wassersteinEDist_triangle`: Triangle inequality for `W_p` when
  `1 ≤ p`, proved via the Gluing Lemma and Minkowski's inequality (`ENNReal.lintegral_Lp_add_le`).
* `MeasureTheory.ProbabilityMeasure.wassersteinEDist_lt_top`: On a `PseudoMetricSpace`, `W_p(μ, ν)`
  is finite whenever `μ` and `ν` have finite `p`-th moments (`1 ≤ p`).
* `MeasureTheory.ProbabilityMeasure.wassersteinEDist_dirac_dirac`: Exact formula
  `W_p(δ_x, δ_y) = edist x y` for `0 < p`.
* `MeasureTheory.Wasserstein.instPseudoEMetricSpaceProbabilityMeasure` and
  `MeasureTheory.Wasserstein.instEMetricSpaceProbabilityMeasure`: Metric space instances on
  `Wasserstein p (ProbabilityMeasure α)` for `[Fact (1 ≤ p)]`.
* `MeasureTheory.Wasserstein.isometry_ofMeasure_diracProba`: Isometric embedding `x ↦ δ_x` into
  `Wasserstein p (ProbabilityMeasure α)` for `1 ≤ p`.

## References

* {cite "kantorovich1942"}[L. V. Kantorovich, _On the translocation of masses_]
* {cite "villani2009"}[C. Villani, _Optimal Transport: Old and New_], Chapter 6 (Definition 6.1)
* {cite "ags2008"}[L. Ambrosio, N. Gigli, G. Savaré, _Gradient Flows_], Chapter 7
-/

@[expose] public section

open scoped ENNReal

namespace MeasureTheory

namespace ProbabilityMeasure

section WassersteinEDist

variable {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]

/-- The `p`-Wasserstein extended distance between two probability measures `μ` and `ν` on a
pseudo-emetric space `α`, defined as
`W_p(μ, ν) = (inf_{π ∈ Π(μ, ν)} ∫⁻ z, edist z.1 z.2 ^ p ∂π) ^ (1 / p)`.
This matches the standard Wasserstein distance for `1 ≤ p` (and is meaningful for `0 < p`,
though the triangle inequality requires `1 ≤ p`). For `p ≤ 0` the values are junk (in particular
`p = 0` gives `1`). -/
noncomputable def wassersteinEDist (p : ℝ) (μ ν : ProbabilityMeasure α) : ℝ≥0∞ :=
  (optimalTransportCost (fun z : α × α ↦ edist z.1 z.2 ^ p) μ ν) ^ (1 / p)

/-- Any coupling `π ∈ couplings μ ν` yields an upper bound on `wassersteinEDist p μ ν` for
`0 ≤ p`. -/
lemma wassersteinEDist_le {p : ℝ} (hp : 0 ≤ p) {μ ν : ProbabilityMeasure α}
    {π : ProbabilityMeasure (α × α)} (hπ : π ∈ couplings μ ν) :
    wassersteinEDist p μ ν ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (α × α))) ^ (1 / p) :=
  ENNReal.rpow_le_rpow (optimalTransportCost_le hπ) (div_nonneg zero_le_one hp)

/-- Lower bound characterization of `wassersteinEDist p μ ν` for `0 < p`. -/
lemma le_wassersteinEDist_iff {p : ℝ} (hp : 0 < p) {μ ν : ProbabilityMeasure α} {r : ℝ≥0∞} :
    r ≤ wassersteinEDist p μ ν ↔
      ∀ π ∈ couplings μ ν, r ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (α × α))) ^ (1 / p) := by
  simp_rw [wassersteinEDist, one_div, ENNReal.le_rpow_inv_iff hp]
  exact le_optimalTransportCost_iff

/-- For `0 < p`, `wassersteinEDist p μ ν` equals the infimum of the `L^p` transport cost over all
couplings `π ∈ couplings μ ν`. -/
lemma wassersteinEDist_eq_iInf {p : ℝ} (hp : 0 < p) (μ ν : ProbabilityMeasure α) :
    wassersteinEDist p μ ν =
      ⨅ π ∈ couplings μ ν, (∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (α × α))) ^ (1 / p) :=
  le_antisymm (le_iInf₂ fun _ hπ ↦ wassersteinEDist_le hp.le hπ)
    ((le_wassersteinEDist_iff hp).mpr fun π hπ ↦ iInf₂_le π hπ)

/-- The `p`-Wasserstein extended distance from a probability measure to itself is `0` for `0 < p`,
witnessed by the diagonal coupling `μ.map (fun x ↦ (x, x))`. -/
lemma wassersteinEDist_self [OpensMeasurableSpace α] [SecondCountableTopology α]
    {p : ℝ} (hp : 0 < p) (μ : ProbabilityMeasure α) :
    wassersteinEDist p μ μ = 0 := by
  let π : ProbabilityMeasure (α × α) := μ.map (fun x : α ↦ (x, x))
  have hπ : π ∈ couplings μ μ :=
    ⟨(Measure.fst_map_prodMk measurable_id measurable_id).trans Measure.map_id,
      (Measure.snd_map_prodMk measurable_id measurable_id).trans Measure.map_id⟩
  refine le_antisymm ?_ zero_le
  refine (wassersteinEDist_le hp.le hπ).trans_eq ?_
  have hint : ∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (α × α)) = 0 := by
    change ∫⁻ z, edist z.1 z.2 ^ p ∂((μ : Measure α).map (fun x : α ↦ (x, x))) = 0
    rw [lintegral_map (measurable_edist.pow_const p) (by fun_prop)]
    simp [ENNReal.zero_rpow_of_pos hp]
  rw [hint, ENNReal.zero_rpow_of_pos (div_pos zero_lt_one hp)]

/-- The `p`-Wasserstein extended distance is symmetric. -/
lemma wassersteinEDist_comm (p : ℝ) (μ ν : ProbabilityMeasure α) :
    wassersteinEDist p μ ν = wassersteinEDist p ν μ := by
  unfold wassersteinEDist
  congr 1
  have hcomm : (fun z : α × α ↦ edist z.1 z.2 ^ p) =
      fun z : α × α ↦ (fun w : α × α ↦ edist w.1 w.2 ^ p) z.swap := by
    funext ⟨x, y⟩
    exact congrArg (· ^ p) (edist_comm x y)
  conv_lhs => rw [hcomm]
  exact optimalTransportCost_swap (c := fun w : α × α ↦ edist w.1 w.2 ^ p)

/-- On a Polish Borel pseudo-emetric space, there exists an optimal coupling attaining the
`p`-Wasserstein extended distance `wassersteinEDist p μ ν`. -/
theorem exists_optimal_wasserstein_coupling [PolishSpace α] [BorelSpace α]
    (p : ℝ) (μ ν : ProbabilityMeasure α) :
    ∃ π ∈ couplings μ ν,
      (∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (α × α))) ^ (1 / p) =
        wassersteinEDist p μ ν := by
  have hc : LowerSemicontinuous (fun z : α × α ↦ edist z.1 z.2 ^ p) :=
    (ENNReal.continuous_rpow_const.comp continuous_edist).lowerSemicontinuous
  obtain ⟨π, hπ, hopt⟩ := exists_optimal_coupling hc μ ν
  exact ⟨π, hπ, congrArg (· ^ (1 / p)) hopt⟩

/-- *Triangle inequality for the `p`-Wasserstein extended distance* (Villani Chapter 6,
following Definition 6.1; Ambrosio–Gigli–Savaré Chapter 7): on a second-countable standard Borel
pseudo-emetric space, `W_p(μ, ξ) ≤ W_p(μ, ν) + W_p(ν, ξ)` for `1 ≤ p`, proved via the Gluing Lemma
and Minkowski's inequality without compactness assumptions. -/
theorem wassersteinEDist_triangle [StandardBorelSpace α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] {p : ℝ} (hp : 1 ≤ p) (μ ν ξ : ProbabilityMeasure α) :
    wassersteinEDist p μ ξ ≤ wassersteinEDist p μ ν + wassersteinEDist p ν ξ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  rw [wassersteinEDist_eq_iInf hp_pos μ ν, wassersteinEDist_eq_iInf hp_pos ν ξ]
  refine ENNReal.le_iInf₂_add_iInf₂ fun π₁₂ h₁₂ π₂₃ h₂₃ ↦ ?_
  obtain ⟨ρ, hρ₁₂, hρ₂₃, hρ₁₃⟩ := exists_gluing h₁₂ h₂₃
  have hmeas_cost : Measurable (fun z : α × α ↦ edist z.1 z.2 ^ p) :=
    measurable_edist.pow_const p
  have hmeas₁₂ : Measurable (fun x : α × α × α ↦ (x.1, x.2.1)) :=
    measurable_fst.prodMk (measurable_fst.comp measurable_snd)
  have hmeas₁₃ : Measurable (fun x : α × α × α ↦ (x.1, x.2.2)) :=
    measurable_fst.prodMk (measurable_snd.comp measurable_snd)
  have hf₁₂ : Measurable (fun x : α × α × α ↦ edist x.1 x.2.1) :=
    measurable_fst.edist (measurable_fst.comp measurable_snd)
  have hf₂₃ : Measurable (fun x : α × α × α ↦ edist x.2.1 x.2.2) :=
    (measurable_fst.comp measurable_snd).edist (measurable_snd.comp measurable_snd)
  calc wassersteinEDist p μ ξ
      ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂((ρ.map (fun x : α × α × α ↦ (x.1, x.2.2)) :
          ProbabilityMeasure (α × α)) : Measure (α × α))) ^ (1 / p) :=
        wassersteinEDist_le hp_pos.le hρ₁₃
    _ = (∫⁻ x, edist x.1 x.2.2 ^ p ∂(ρ : Measure (α × α × α))) ^ (1 / p) := by
        rw [ProbabilityMeasure.toMeasure_map, lintegral_map hmeas_cost hmeas₁₃]
    _ ≤ (∫⁻ x, (edist x.1 x.2.1 + edist x.2.1 x.2.2) ^ p
          ∂(ρ : Measure (α × α × α))) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun x ↦ ?_) (div_nonneg zero_le_one hp_pos.le)
        exact ENNReal.rpow_le_rpow (edist_triangle x.1 x.2.1 x.2.2) hp_pos.le
    _ ≤ (∫⁻ x, edist x.1 x.2.1 ^ p ∂(ρ : Measure (α × α × α))) ^ (1 / p) +
          (∫⁻ x, edist x.2.1 x.2.2 ^ p ∂(ρ : Measure (α × α × α))) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le hf₁₂.aemeasurable hf₂₃.aemeasurable hp
    _ = (∫⁻ z, edist z.1 z.2 ^ p ∂(π₁₂ : Measure (α × α))) ^ (1 / p) +
          (∫⁻ z, edist z.1 z.2 ^ p ∂(π₂₃ : Measure (α × α))) ^ (1 / p) := by
        rw [← hρ₁₂, ← hρ₂₃]
        congr 1
        · rw [ProbabilityMeasure.toMeasure_map, lintegral_map hmeas_cost hmeas₁₂]
        · rw [ProbabilityMeasure.toMeasure_map, lintegral_map hmeas_cost measurable_snd]

/-- A probability measure `μ` has a finite `p`-th moment if `∫⁻ x, edist x x₀ ^ p ∂μ < ⊤` for some
basepoint `x₀ : α`. -/
def HasFiniteMoment (p : ℝ) (μ : ProbabilityMeasure α) : Prop :=
  ∃ x₀ : α, ∫⁻ x, edist x x₀ ^ p ∂(μ : Measure α) < ⊤

/-- Quantitative moment bound on `wassersteinEDist p μ ν` for `1 ≤ p` around any shared basepoint
`x₀ : α`, proved by comparing against the independent product coupling `μ.prod ν`. -/
lemma wassersteinEDist_le_add_moment [OpensMeasurableSpace α]
    {p : ℝ} (hp : 1 ≤ p) (μ ν : ProbabilityMeasure α) (x₀ : α) :
    wassersteinEDist p μ ν ≤
      (∫⁻ x, edist x x₀ ^ p ∂(μ : Measure α)) ^ (1 / p) +
      (∫⁻ y, edist y x₀ ^ p ∂(ν : Measure α)) ^ (1 / p) := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hf : Measurable (fun z : α × α ↦ edist z.1 x₀) :=
    measurable_edist_left.comp measurable_fst
  have hg : Measurable (fun z : α × α ↦ edist z.2 x₀) :=
    measurable_edist_left.comp measurable_snd
  have hfst : ∫⁻ z, edist z.1 x₀ ^ p ∂((μ : Measure α).prod (ν : Measure α)) =
      ∫⁻ x, edist x x₀ ^ p ∂(μ : Measure α) := by
    rw [lintegral_prod _ (hf.pow_const p).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  have hsnd : ∫⁻ z, edist z.2 x₀ ^ p ∂((μ : Measure α).prod (ν : Measure α)) =
      ∫⁻ y, edist y x₀ ^ p ∂(ν : Measure α) := by
    rw [lintegral_prod_symm _ (hg.pow_const p).aemeasurable]
    simp only [lintegral_const, measure_univ, mul_one]
  calc wassersteinEDist p μ ν
      ≤ (∫⁻ z, edist z.1 z.2 ^ p ∂((μ : Measure α).prod (ν : Measure α))) ^ (1 / p) :=
        ENNReal.rpow_le_rpow (optimalTransportCost_le_prod μ ν)
          (div_nonneg zero_le_one hp_pos.le)
    _ ≤ (∫⁻ z, (edist z.1 x₀ + edist z.2 x₀) ^ p
          ∂((μ : Measure α).prod (ν : Measure α))) ^ (1 / p) := by
        refine ENNReal.rpow_le_rpow (lintegral_mono fun z ↦ ?_) (div_nonneg zero_le_one hp_pos.le)
        refine ENNReal.rpow_le_rpow ?_ hp_pos.le
        rw [edist_comm z.2 x₀]
        exact edist_triangle z.1 x₀ z.2
    _ ≤ (∫⁻ z, edist z.1 x₀ ^ p ∂((μ : Measure α).prod (ν : Measure α))) ^ (1 / p) +
          (∫⁻ z, edist z.2 x₀ ^ p ∂((μ : Measure α).prod (ν : Measure α))) ^ (1 / p) :=
        ENNReal.lintegral_Lp_add_le hf.aemeasurable hg.aemeasurable hp
    _ = (∫⁻ x, edist x x₀ ^ p ∂(μ : Measure α)) ^ (1 / p) +
          (∫⁻ y, edist y x₀ ^ p ∂(ν : Measure α)) ^ (1 / p) := by
        rw [hfst, hsnd]

/-- If `μ` has a finite `p`-th moment around `x₀` (`1 ≤ p`) and `edist x₀ y₀ < ⊤`, then `μ` also
has a finite `p`-th moment around `y₀`. -/
lemma lintegral_edist_rpow_lt_top_of_edist_lt_top [OpensMeasurableSpace α]
    {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure α} {x₀ y₀ : α}
    (hx₀ : ∫⁻ x, edist x x₀ ^ p ∂(μ : Measure α) < ⊤) (hxy : edist x₀ y₀ < ⊤) :
    ∫⁻ x, edist x y₀ ^ p ∂(μ : Measure α) < ⊤ := by
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  have hconst : ∫⁻ _ : α, edist x₀ y₀ ^ p ∂(μ : Measure α) < ⊤ := by
    rw [lintegral_const, measure_univ, mul_one]
    exact ENNReal.rpow_lt_top_of_nonneg hp_pos.le hxy.ne
  refine lt_of_le_of_lt (lintegral_mono fun x ↦ ?_)
    (ENNReal.lintegral_rpow_add_lt_top_of_lintegral_rpow_lt_top
      (f := fun x ↦ edist x x₀) (g := fun _ ↦ edist x₀ y₀)
      measurable_edist_left.aemeasurable hx₀ hconst hp)
  exact ENNReal.rpow_le_rpow (edist_triangle x x₀ y₀) hp_pos.le

/-- The `p`-Wasserstein extended distance between two Dirac probability measures `diracProba x`
and `diracProba y` equals `edist x y` for `0 < p`. -/
lemma wassersteinEDist_dirac_dirac [OpensMeasurableSpace α]
    {p : ℝ} (hp : 0 < p) (x y : α) :
    wassersteinEDist p (diracProba x) (diracProba y) = edist x y := by
  have hint_eq : ∀ π ∈ couplings (diracProba x) (diracProba y),
      ∫⁻ z, edist z.1 z.2 ^ p ∂(π : Measure (α × α)) = edist x y ^ p := by
    intro π hπ
    have hπ' : (π : Measure (α × α)).IsCoupling (Measure.dirac x) (Measure.dirac y) := hπ
    have hs₁ : MeasurableSet {a : α | edist a x ≠ 0} :=
      (measurable_edist_left (measurableSet_singleton (0 : ℝ≥0∞))).compl
    have hs₂ : MeasurableSet {b : α | edist b y ≠ 0} :=
      (measurable_edist_left (measurableSet_singleton (0 : ℝ≥0∞))).compl
    have hae₁ : ∀ᵐ z : α × α ∂(π : Measure (α × α)), edist z.1 x = 0 := by
      rw [ae_iff]
      change (π : Measure (α × α)) (Prod.fst ⁻¹' {a : α | edist a x ≠ 0}) = 0
      rw [← Measure.fst_apply hs₁, hπ'.fst_eq, Measure.dirac_apply' x hs₁]
      exact Set.indicator_of_notMem (by simp) (1 : α → ℝ≥0∞)
    have hae₂ : ∀ᵐ z : α × α ∂(π : Measure (α × α)), edist z.2 y = 0 := by
      rw [ae_iff]
      change (π : Measure (α × α)) (Prod.snd ⁻¹' {b : α | edist b y ≠ 0}) = 0
      rw [← Measure.snd_apply hs₂, hπ'.snd_eq, Measure.dirac_apply' y hs₂]
      exact Set.indicator_of_notMem (by simp) (1 : α → ℝ≥0∞)
    have hae : (fun z : α × α ↦ edist z.1 z.2 ^ p) =ᵐ[(π : Measure (α × α))]
        fun _ ↦ edist x y ^ p := by
      filter_upwards [hae₁, hae₂] with z hz₁ hz₂
      have hed : edist z.1 z.2 = edist x y := by
        refine le_antisymm ?_ ?_
        · calc edist z.1 z.2
              ≤ edist z.1 x + edist x z.2 := edist_triangle z.1 x z.2
            _ ≤ edist z.1 x + (edist x y + edist y z.2) :=
                add_le_add le_rfl (edist_triangle x y z.2)
            _ = edist x y := by rw [hz₁, edist_comm y z.2, hz₂, zero_add, add_zero]
        · calc edist x y
              ≤ edist x z.1 + edist z.1 y := edist_triangle x z.1 y
            _ ≤ edist x z.1 + (edist z.1 z.2 + edist z.2 y) :=
                add_le_add le_rfl (edist_triangle z.1 z.2 y)
            _ = edist z.1 z.2 := by rw [edist_comm x z.1, hz₁, hz₂, zero_add, add_zero]
      rw [hed]
    rw [lintegral_congr_ae hae, lintegral_const, measure_univ, mul_one]
  refine le_antisymm ?_ ?_
  · refine (wassersteinEDist_le hp.le
      (prod_mem_couplings (diracProba x) (diracProba y))).trans_eq ?_
    rw [hint_eq _ (prod_mem_couplings (diracProba x) (diracProba y)), one_div,
      ENNReal.rpow_rpow_inv hp.ne']
  · rw [le_wassersteinEDist_iff hp]
    intro π hπ
    rw [hint_eq π hπ, one_div, ENNReal.rpow_rpow_inv hp.ne']

end WassersteinEDist

section PseudoMetric

variable {α : Type*} [PseudoMetricSpace α] [MeasurableSpace α]

/-- On a pseudometric space, a probability measure with a finite `p`-th moment (`1 ≤ p`) has finite
`p`-th moment around every basepoint `x₀ : α`. -/
lemma HasFiniteMoment.lintegral_lt_top [OpensMeasurableSpace α]
    {p : ℝ} (hp : 1 ≤ p) {μ : ProbabilityMeasure α} (hμ : HasFiniteMoment p μ) (x₀ : α) :
    ∫⁻ x, edist x x₀ ^ p ∂(μ : Measure α) < ⊤ := by
  obtain ⟨y₀, hy₀⟩ := hμ
  exact lintegral_edist_rpow_lt_top_of_edist_lt_top hp hy₀ (edist_lt_top y₀ x₀)

/-- On a pseudometric space, the `p`-Wasserstein extended distance between two probability measures
with finite `p`-th moments (`1 ≤ p`) is finite. Note that `PseudoMetricSpace` is necessary: on a
general `PseudoEMetricSpace`, two Dirac masses at points with `edist x y = ⊤` each have finite
`p`-th moment around themselves yet `W_p(δ_x, δ_y) = ⊤`. -/
lemma wassersteinEDist_lt_top [OpensMeasurableSpace α]
    {p : ℝ} (hp : 1 ≤ p) {μ ν : ProbabilityMeasure α}
    (hμ : HasFiniteMoment p μ) (hν : HasFiniteMoment p ν) :
    wassersteinEDist p μ ν < ⊤ := by
  obtain ⟨x₀, hx₀⟩ := hμ
  have hy₀ : ∫⁻ y, edist y x₀ ^ p ∂(ν : Measure α) < ⊤ := hν.lintegral_lt_top hp x₀
  have hp_pos : 0 < p := lt_of_lt_of_le zero_lt_one hp
  refine lt_of_le_of_lt (wassersteinEDist_le_add_moment hp μ ν x₀) ?_
  rw [ENNReal.add_lt_top]
  exact ⟨ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hp_pos.le) hx₀.ne,
    ENNReal.rpow_lt_top_of_nonneg (div_nonneg zero_le_one hp_pos.le) hy₀.ne⟩

end PseudoMetric

section EMetric

variable {α : Type*} [EMetricSpace α] [MeasurableSpace α]

/-- On a Polish Borel extended metric space, the `p`-Wasserstein extended distance separates
probability measures: `W_p(μ, ν) = 0 ↔ μ = ν` for `0 < p`. -/
theorem wassersteinEDist_eq_zero_iff [PolishSpace α] [BorelSpace α]
    {p : ℝ} (hp : 0 < p) {μ ν : ProbabilityMeasure α} :
    wassersteinEDist p μ ν = 0 ↔ μ = ν := by
  constructor
  · intro h
    obtain ⟨π, hπ, hopt⟩ := exists_optimal_wasserstein_coupling p μ ν
    rw [h, ENNReal.rpow_eq_zero_iff_of_pos (div_pos zero_lt_one hp)] at hopt
    rw [lintegral_eq_zero_iff (measurable_edist.pow_const p)] at hopt
    have hae : (Prod.fst : α × α → α) =ᵐ[(π : Measure (α × α))] Prod.snd := by
      filter_upwards [hopt] with z hz
      exact edist_eq_zero.mp ((ENNReal.rpow_eq_zero_iff_of_pos hp).mp hz)
    have hπ' : (π : Measure (α × α)).IsCoupling μ ν := hπ
    apply ProbabilityMeasure.toMeasure_injective
    ext s hs
    rw [← hπ'.fst_eq, ← hπ'.snd_eq, Measure.fst_apply hs, Measure.snd_apply hs]
    exact measure_congr (hae.preimage s)
  · rintro rfl
    exact wassersteinEDist_self hp μ

end EMetric

end ProbabilityMeasure

section WassersteinSpace

/-! ### Equipping probability measures with the `p`-Wasserstein extended metric -/

/-- A type synonym, to be used for `ProbabilityMeasure α` when it is equipped with the
`p`-Wasserstein extended metric. -/
structure Wasserstein (p : ℝ) (α : Type*) where
  /-- Turn a measure into the corresponding element of the space of measures equipped with the
  `p`-Wasserstein extended metric. -/
  ofMeasure ::
  /-- Turn an element of the space of measures equipped with the `p`-Wasserstein extended metric
  into the corresponding measure. -/
  toMeasure : α

namespace Wasserstein

/-- `Wasserstein.toMeasure` is injective. -/
lemma toMeasure_injective {p : ℝ} {α : Type*} :
    (toMeasure : Wasserstein p α → α).Injective :=
  fun ⟨_⟩ ⟨_⟩ h ↦ by cases h; rfl

/-- `Wasserstein.toMeasure` as an equivalence. -/
@[simps]
def toMeasureEquiv {p : ℝ} {α : Type*} : Wasserstein p α ≃ α where
  toFun := toMeasure
  invFun := ofMeasure
  left_inv _ := rfl
  right_inv _ := rfl

/-- The `p`-Wasserstein extended distance `ProbabilityMeasure.wassersteinEDist` makes
`ProbabilityMeasure α` a pseudo-emetric space for `1 ≤ p` on a second-countable standard Borel
pseudo-emetric space. The instance is recorded on the type synonym
`Wasserstein p (ProbabilityMeasure α)`. -/
noncomputable instance instPseudoEMetricSpaceProbabilityMeasure {p : ℝ} [Fact (1 ≤ p)]
    {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α] [StandardBorelSpace α]
    [SecondCountableTopology α] [OpensMeasurableSpace α] :
    PseudoEMetricSpace (Wasserstein p (ProbabilityMeasure α)) where
  edist μ ν := ProbabilityMeasure.wassersteinEDist p μ.toMeasure ν.toMeasure
  edist_self μ :=
    ProbabilityMeasure.wassersteinEDist_self (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) μ.toMeasure
  edist_comm μ ν :=
    ProbabilityMeasure.wassersteinEDist_comm p μ.toMeasure ν.toMeasure
  edist_triangle μ ν ξ :=
    ProbabilityMeasure.wassersteinEDist_triangle (Fact.out : 1 ≤ p)
      μ.toMeasure ν.toMeasure ξ.toMeasure

/-- Definitional unfolding of `edist` on `Wasserstein p (ProbabilityMeasure α)`. -/
lemma edist_def {p : ℝ} [Fact (1 ≤ p)] {α : Type*} [PseudoEMetricSpace α] [MeasurableSpace α]
    [StandardBorelSpace α] [SecondCountableTopology α] [OpensMeasurableSpace α]
    (μ ν : Wasserstein p (ProbabilityMeasure α)) :
    edist μ ν = ProbabilityMeasure.wassersteinEDist p μ.toMeasure ν.toMeasure :=
  rfl

/-- On a Polish Borel extended metric space, the `p`-Wasserstein extended distance makes
`ProbabilityMeasure α` an extended metric space for `1 ≤ p`. The instance is recorded on the type
synonym `Wasserstein p (ProbabilityMeasure α)`. -/
noncomputable instance instEMetricSpaceProbabilityMeasure {p : ℝ} [Fact (1 ≤ p)]
    {α : Type*} [EMetricSpace α] [MeasurableSpace α] [PolishSpace α] [BorelSpace α] :
    EMetricSpace (Wasserstein p (ProbabilityMeasure α)) where
  eq_of_edist_eq_zero {_ _} h :=
    toMeasure_injective <|
      (ProbabilityMeasure.wassersteinEDist_eq_zero_iff
        (zero_lt_one.trans_le (Fact.out : 1 ≤ p))).mp h

/-- Sending `x : α` to the Dirac probability measure `diracProba x` is an isometric embedding of
`α` into `Wasserstein p (ProbabilityMeasure α)` for `1 ≤ p`. -/
lemma isometry_ofMeasure_diracProba {p : ℝ} [Fact (1 ≤ p)] {α : Type*} [PseudoEMetricSpace α]
    [MeasurableSpace α] [StandardBorelSpace α] [SecondCountableTopology α]
    [OpensMeasurableSpace α] :
    Isometry (fun x : α ↦ (ofMeasure (diracProba x) :
      Wasserstein p (ProbabilityMeasure α))) :=
  fun x y ↦ ProbabilityMeasure.wassersteinEDist_dirac_dirac
    (zero_lt_one.trans_le (Fact.out : 1 ≤ p)) x y

end Wasserstein

end WassersteinSpace

end MeasureTheory
