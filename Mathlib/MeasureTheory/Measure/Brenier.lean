/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.Analysis.Calculus.Rademacher
public import Mathlib.Analysis.Convex.Continuous
public import Mathlib.Analysis.Convex.Measure
public import Mathlib.Analysis.InnerProductSpace.Dual
public import Mathlib.MeasureTheory.Measure.CyclicalMonotonicity
public import Mathlib.MeasureTheory.Measure.Wasserstein

/-!
# Brenier's theorem and uniqueness of `W₂`-optimal couplings

This file proves almost-everywhere Fréchet differentiability of convex functions on finite-
dimensional real normed spaces (combining `ConvexOn.locallyLipschitzOn` with Rademacher's theorem)
and deduces Brenier's optimal-map theorem and uniqueness of `W₂`-optimal couplings in the
finite-cost / finite-second-moment setting on finite-dimensional real inner product spaces.

## Main results

* `MeasureTheory.eq_gradient_of_mem_subdiff_of_differentiableAt_nhds` and
  `MeasureTheory.eq_gradient_of_mem_subdiff_of_differentiableAt`: At a point of Fréchet
  differentiability, any subgradient of `f : E → ℝ` equals its Riesz gradient
  `(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)`.
* `ConvexOn.ae_differentiableAt_of_isOpen`: Any convex function on an open subset of a
  finite-dimensional real normed space is Fréchet differentiable almost everywhere with respect to
  any additive Haar measure.
* `MeasureTheory.brenier_subdiff_eq_gradient_ae`: Any coupling with Haar-absolutely-continuous
  first marginal supported on the subdifferential of a proper convex function `ψ : E → EReal` is
  induced by the measurable gradient map of `fun w ↦ (ψ w).toReal`.
* `MeasureTheory.brenier_mccann_map_ae`: Brenier's optimal-map theorem for finite-cost
  `W₂`-optimal couplings on finite-dimensional real inner product spaces.
* `MeasureTheory.unique_optimal_wasserstein_two_coupling` and
  `MeasureTheory.existsUnique_optimal_wasserstein_two_coupling`: Uniqueness (and existence under
  finite second moments) of `W₂`-optimal couplings when the source marginal is absolutely
  continuous with respect to an additive Haar measure.

## References

* {cite "brenier1991"}[Y. Brenier, _Polar factorization and monotone rearrangement of
  vector-valued functions_]
* {cite "mccann1995"}[R. J. McCann, _Existence and uniqueness of monotone measure-preserving
  maps_]
* {cite "villani2009"}[C. Villani, _Optimal Transport: Old and New_], Theorem 5.10 and Chapter 9
-/

@[expose] public section

open scoped ENNReal NNReal Topology

namespace MeasureTheory

section BrenierMcCann

/-- If `f : E → ℝ` is Fréchet differentiable at `x` and `y` satisfies the subgradient inequality
locally around `x`, then `y` equals the Riesz gradient
`(InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)`. -/
theorem eq_gradient_of_mem_subdiff_of_differentiableAt_nhds
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x y : E}
    (hf : DifferentiableAt ℝ f x)
    (hsub : ∀ᶠ z in 𝓝 x, f x + inner ℝ y (z - x) ≤ f z) :
    y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) := by
  have hle : ∀ v : E, inner ℝ y v ≤ fderiv ℝ f x v := by
    intro v
    have hline : HasLineDerivAt ℝ f (fderiv ℝ f x v) x v := hf.hasFDerivAt.hasLineDerivAt v
    have htend : Filter.Tendsto (fun t : ℝ ↦ t⁻¹ • (f (x + t • v) - f x))
        (𝓝[>] (0 : ℝ)) (𝓝 (fderiv ℝ f x v)) :=
      hline.tendsto_slope_zero_right
    have hray : Filter.Tendsto (fun t : ℝ ↦ x + t • v) (𝓝[>] (0 : ℝ)) (𝓝 x) := by
      have h0 : x + (0 : ℝ) • v = x := by simp
      have hcont : Continuous (fun t : ℝ ↦ x + t • v) := by fun_prop
      simpa only [h0] using (hcont.tendsto 0).mono_left nhdsWithin_le_nhds
    have hev : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), inner ℝ y v ≤ t⁻¹ • (f (x + t • v) - f x) := by
      filter_upwards [self_mem_nhdsWithin, hray.eventually hsub] with t ht hst
      have ht_pos : (0 : ℝ) < t := ht
      have hdiff : x + t • v - x = t • v := add_sub_cancel_left x (t • v)
      rw [hdiff, real_inner_smul_right] at hst
      have hstep : t * inner ℝ y v ≤ f (x + t • v) - f x := by linarith
      have hmul := mul_le_mul_of_nonneg_left hstep (inv_nonneg.mpr ht_pos.le)
      rwa [inv_mul_cancel_left₀ ht_pos.ne', ← smul_eq_mul] at hmul
    exact ge_of_tendsto htend hev
  refine ext_inner_right ℝ fun v ↦ ?_
  rw [InnerProductSpace.toDual_symm_apply]
  refine le_antisymm (hle v) ?_
  have hneg := hle (-v)
  rw [inner_neg_right, map_neg] at hneg
  linarith

/-- If `f : E → ℝ` is Fréchet differentiable at `x` and `y` is a global subgradient of `f` at `x`,
then `y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x)`. -/
theorem eq_gradient_of_mem_subdiff_of_differentiableAt
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
    {f : E → ℝ} {x y : E}
    (hf : DifferentiableAt ℝ f x)
    (hsub : ∀ z : E, f x + inner ℝ y (z - x) ≤ f z) :
    y = (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ f x) :=
  eq_gradient_of_mem_subdiff_of_differentiableAt_nhds hf (Filter.Eventually.of_forall hsub)

/-- **Rademacher differentiability of convex functions**: Any convex function `f : E → ℝ` on an
open subset `U` of a finite-dimensional real normed space is Fréchet differentiable almost
everywhere on `U` with respect to any additive Haar measure `ρ`. -/
theorem _root_.ConvexOn.ae_differentiableAt_of_isOpen
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {U : Set E} (hU : IsOpen U) {f : E → ℝ} (hf : ConvexOn ℝ U f) :
    ∀ᵐ x ∂ρ, x ∈ U → DifferentiableAt ℝ f x := by
  have : ProperSpace E := inferInstance
  have : SecondCountableTopology E := inferInstance
  have hloc : LocallyLipschitzOn U f := hf.locallyLipschitzOn hU
  have hex : ∀ x : U, ∃ K : ℝ≥0, ∃ r : ℝ, 0 < r ∧
      Metric.ball x.val r ⊆ U ∧ LipschitzOnWith K f (Metric.ball x.val r) := by
    intro x
    obtain ⟨K, t, ht, hKt⟩ := hloc x.property
    rw [hU.nhdsWithin_eq x.property] at ht
    obtain ⟨r, hr_pos, hr_sub⟩ :=
      Metric.mem_nhds_iff.mp (Filter.inter_mem (hU.mem_nhds x.property) ht)
    exact ⟨K, r, hr_pos, hr_sub.trans Set.inter_subset_left,
      hKt.mono (hr_sub.trans Set.inter_subset_right)⟩
  choose K r hr_pos _ hKlip using hex
  obtain ⟨T, hT_count, hT_eq⟩ := TopologicalSpace.isOpen_iUnion_countable
    (fun x : U ↦ Metric.ball x.val (r x)) (fun _ ↦ Metric.isOpen_ball)
  have hcov : U ⊆ ⋃ x ∈ T, Metric.ball x.val (r x) := by
    rw [hT_eq]
    intro z hz
    exact Set.mem_iUnion.mpr ⟨⟨z, hz⟩, Metric.mem_ball_self (hr_pos ⟨z, hz⟩)⟩
  have hae_each : ∀ x ∈ T,
      ∀ᵐ z ∂ρ, z ∈ Metric.ball x.val (r x) → DifferentiableAt ℝ f z := by
    intro x _
    filter_upwards [(hKlip x).ae_differentiableWithinAt_of_mem (μ := ρ)] with z hz hzm
    exact (hz hzm).differentiableAt (Metric.isOpen_ball.mem_nhds hzm)
  filter_upwards [(ae_ball_iff hT_count).mpr hae_each] with z hz hzU
  obtain ⟨x, hxT, hzm⟩ := Set.mem_iUnion₂.mp (hcov hzU)
  exact hz x hxT hzm

/-- If `π` has first marginal `μ` and satisfies `z.2 = T z.1` almost everywhere for a measurable
map `T`, then `π = μ.map (fun x ↦ (x, T x))`. -/
private lemma measure_eq_map_graph_of_ae_eq {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]
    {μ : Measure α} {π : Measure (α × β)} (hfst : π.fst = μ)
    {T : α → β} (hT : Measurable T) (hae : ∀ᵐ z ∂π, z.2 = T z.1) :
    π = μ.map (fun x ↦ (x, T x)) := by
  have hgraph : (fun z : α × β ↦ (z.1, T z.1)) =ᵐ[π] id := by
    filter_upwards [hae] with z hz
    exact Prod.ext rfl hz.symm
  calc π = π.map id := Measure.map_id.symm
    _ = π.map (fun z : α × β ↦ (z.1, T z.1)) := Measure.map_congr hgraph.symm
    _ = π.map ((fun x : α ↦ (x, T x)) ∘ Prod.fst) := rfl
    _ = (π.map Prod.fst).map (fun x : α ↦ (x, T x)) :=
        (Measure.map_map (measurable_id.prodMk hT) measurable_fst).symm
    _ = μ.map (fun x ↦ (x, T x)) := by rw [← Measure.fst, hfst]

/-- **Brenier–McCann gradient identification**: Let `π ∈ ProbabilityMeasure.couplings μ ν` on a
finite-dimensional real inner product space `E`, with `(μ : Measure E) ≪ ρ` for an additive Haar
measure `ρ`. If `π` is almost surely supported on the subdifferential of a proper convex function
`ψ : E → EReal`, then `T x := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun w ↦ (ψ w).toReal)
x)` is measurable, `z.2 = T z.1` holds `π`-a.e., `(π : Measure (E × E)) = (μ : Measure E).map
(fun x ↦ (x, T x))`, and `(μ : Measure E).map T = (ν : Measure E)`. -/
theorem brenier_subdiff_eq_gradient_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ ν : ProbabilityMeasure E} (hμ : (μ : Measure E) ≪ ρ)
    {π : ProbabilityMeasure (E × E)} (hπ : π ∈ ProbabilityMeasure.couplings μ ν)
    {ψ : E → EReal}
    (hψ_bot : ∀ x, ψ x ≠ ⊥)
    (hψ_proper : ∃ x₀, ψ x₀ < ⊤)
    (hψ_conv : Convex ℝ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)})
    (hψ_subdiff : ∀ᵐ z ∂(π : Measure (E × E)),
      ∀ w : E, ψ z.1 + (inner ℝ z.2 (w - z.1) : EReal) ≤ ψ w) :
    let T : E → E := fun x ↦
      (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun w ↦ (ψ w).toReal) x)
    Measurable T ∧
    (∀ᵐ z ∂(π : Measure (E × E)), z.2 = T z.1) ∧
    (π : Measure (E × E)) = (μ : Measure E).map (fun x ↦ (x, T x)) ∧
    (μ : Measure E).map T = (ν : Measure E) := by
  have : ProperSpace E := inferInstance
  have : CompleteSpace E := inferInstance
  intro T
  let f : E → ℝ := fun w ↦ (ψ w).toReal
  have hT_meas : Measurable T :=
    ((InnerProductSpace.toDual ℝ E).symm.continuous.measurable).comp (measurable_fderiv ℝ f)
  have hπ' : (π : Measure (E × E)).IsCoupling (μ : Measure E) (ν : Measure E) := hπ
  let D : Set E := {x : E | ψ x < ⊤}
  have hD_conv : Convex ℝ D := by
    intro x₁ hx₁ x₂ hx₂ a b ha hb hab
    have h1 : (x₁, f x₁) ∈ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} :=
      EReal.le_coe_toReal (ne_of_lt hx₁)
    have h2 : (x₂, f x₂) ∈ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} :=
      EReal.le_coe_toReal (ne_of_lt hx₂)
    have hcomb : ψ (a • x₁ + b • x₂) ≤ ((a * f x₁ + b * f x₂ : ℝ) : EReal) :=
      hψ_conv h1 h2 ha hb hab
    exact hcomb.trans_lt (EReal.coe_lt_top _)
  have hf_conv : ConvexOn ℝ D f := by
    refine ⟨hD_conv, fun x₁ hx₁ x₂ hx₂ a b ha hb hab ↦ ?_⟩
    have h1 : (x₁, f x₁) ∈ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} :=
      EReal.le_coe_toReal (ne_of_lt hx₁)
    have h2 : (x₂, f x₂) ∈ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} :=
      EReal.le_coe_toReal (ne_of_lt hx₂)
    have hcomb : ψ (a • x₁ + b • x₂) ≤ ((a * f x₁ + b * f x₂ : ℝ) : EReal) :=
      hψ_conv h1 h2 ha hb hab
    have hto := EReal.toReal_le_toReal hcomb (hψ_bot _) (EReal.coe_ne_top _)
    simpa only [f, EReal.toReal_coe, smul_eq_mul] using hto
  let U : Set E := interior D
  have hU_open : IsOpen U := isOpen_interior
  have hf_conv_U : ConvexOn ℝ U f := hf_conv.subset interior_subset hD_conv.interior
  have hqmp : QuasiMeasurePreserving Prod.fst (π : Measure (E × E)) (μ : Measure E) :=
    ⟨measurable_fst.aemeasurable, hπ'.fst_eq.absolutelyContinuous⟩
  have hae_D : ∀ᵐ z ∂(π : Measure (E × E)), z.1 ∈ D := by
    obtain ⟨x₀, hx₀⟩ := hψ_proper
    filter_upwards [hψ_subdiff] with z hz
    have hle := hz x₀
    change ψ z.1 < ⊤
    rw [lt_top_iff_ne_top]
    intro htop
    rw [htop, EReal.top_add_coe] at hle
    exact not_lt_of_ge hle hx₀
  have hae_not_fr : ∀ᵐ z ∂(π : Measure (E × E)), z.1 ∉ frontier D := by
    have hfr_μ : (μ : Measure E) (frontier D) = 0 := hμ (hD_conv.addHaar_frontier ρ)
    have hfr_ae : ∀ᵐ x ∂(μ : Measure E), x ∉ frontier D := by
      rw [ae_iff]
      simpa only [not_not, Set.ofPred_mem_eq] using hfr_μ
    exact hqmp.ae hfr_ae
  have hae_U : ∀ᵐ z ∂(π : Measure (E × E)), z.1 ∈ U := by
    filter_upwards [hae_D, hae_not_fr] with z hzD hzfr
    by_contra hnotU
    exact hzfr ⟨subset_closure hzD, hnotU⟩
  have hae_diff : ∀ᵐ z ∂(π : Measure (E × E)), z.1 ∈ U → DifferentiableAt ℝ f z.1 :=
    hqmp.ae (hμ.ae_le (hf_conv_U.ae_differentiableAt_of_isOpen hU_open))
  have hae_eq : ∀ᵐ z ∂(π : Measure (E × E)), z.2 = T z.1 := by
    filter_upwards [hae_U, hae_diff, hψ_subdiff] with z hzU hzdiff hzsub
    have hloc_sub : ∀ᶠ w in 𝓝 z.1, f z.1 + inner ℝ z.2 (w - z.1) ≤ f w := by
      filter_upwards [hU_open.mem_nhds hzU] with w hwU
      have hwD : w ∈ D := interior_subset hwU
      have hzD : z.1 ∈ D := interior_subset hzU
      have h := hzsub w
      rw [← EReal.coe_toReal (ne_of_lt hzD) (hψ_bot z.1),
        ← EReal.coe_toReal (ne_of_lt hwD) (hψ_bot w),
        ← EReal.coe_add, EReal.coe_le_coe_iff] at h
      exact h
    exact eq_gradient_of_mem_subdiff_of_differentiableAt_nhds (hzdiff hzU) hloc_sub
  have hdet : (π : Measure (E × E)) = (μ : Measure E).map (fun x ↦ (x, T x)) :=
    measure_eq_map_graph_of_ae_eq hπ'.fst_eq hT_meas hae_eq
  have hpush : (μ : Measure E).map T = (ν : Measure E) := by
    have hm : Measurable (fun x : E ↦ (x, T x)) := measurable_id.prodMk hT_meas
    rw [← hπ'.snd_eq, hdet, Measure.snd, Measure.map_map measurable_snd hm]
    rfl
  exact ⟨hT_meas, hae_eq, hdet, hpush⟩

/-- **Brenier's Optimal-Map Theorem** (Brenier 1991; see also McCann 1995 for the moment-free
generalization, not formalized here): On a finite-dimensional real inner product space `E`, if
`(μ : Measure E) ≪ ρ` for an additive Haar measure `ρ` and `π ∈ ProbabilityMeasure.couplings μ ν`
attains a finite quadratic optimal transport cost, then there exists a proper lower semicontinuous
convex function `ψ : E → EReal` whose subdifferential contains `(π : Measure (E × E)).support`, and
whose measurable gradient `T x := (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun w ↦
(ψ w).toReal) x)` deterministically realizes `π` via
`(π : Measure (E × E)) = (μ : Measure E).map (fun x ↦ (x, T x))` and pushes `μ` forward to `ν`. -/
theorem brenier_mccann_map_ae
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ ν : ProbabilityMeasure E} (hμ : (μ : Measure E) ≪ ρ)
    {π : ProbabilityMeasure (E × E)} (hπ : π ∈ ProbabilityMeasure.couplings μ ν)
    (hopt : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E)) =
      ProbabilityMeasure.optimalTransportCost (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν)
    (hfin : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E)) < ⊤) :
    ∃ ψ : E → EReal,
      (∃ x₀, ψ x₀ = 0) ∧
      (∀ x, ψ x ≠ ⊥) ∧
      LowerSemicontinuous ψ ∧
      Convex ℝ {q : E × ℝ | ψ q.1 ≤ (q.2 : EReal)} ∧
      (∀ x y, (x, y) ∈ (π : Measure (E × E)).support →
        ∀ z : E, ψ x + (inner ℝ y (z - x) : EReal) ≤ ψ z) ∧
      let T : E → E := fun x ↦
        (InnerProductSpace.toDual ℝ E).symm (fderiv ℝ (fun w ↦ (ψ w).toReal) x)
      Measurable T ∧
      (∀ᵐ z ∂(π : Measure (E × E)), z.2 = T z.1) ∧
      (π : Measure (E × E)) = (μ : Measure E).map (fun x ↦ (x, T x)) ∧
      (μ : Measure E).map T = (ν : Measure E) := by
  have : ProperSpace E := inferInstance
  have : SecondCountableTopology E := inferInstance
  have : CompleteSpace E := inferInstance
  have hcost_pt : ∀ x y : E, edist x y ^ (2 : ℝ) = ((nnDist x y ^ 2 : ℝ≥0) : ℝ≥0∞) := fun x y ↦ by
    rw [ENNReal.rpow_two, eDist_nnDist, ENNReal.coe_pow]
  have hopt_nn : ∫⁻ z, ((nnDist z.1 z.2 ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(π : Measure (E × E)) =
      ProbabilityMeasure.optimalTransportCost
        (fun z : E × E ↦ ((nnDist z.1 z.2 ^ 2 : ℝ≥0) : ℝ≥0∞)) μ ν := by
    simpa only [hcost_pt] using hopt
  have hfin_nn : ∫⁻ z, ((nnDist z.1 z.2 ^ 2 : ℝ≥0) : ℝ≥0∞) ∂(π : Measure (E × E)) < ⊤ := by
    simpa only [hcost_pt] using hfin
  have hcm_nn : IsCCyclicallyMonotone (fun x y : E ↦ ((nnDist x y ^ 2 : ℝ≥0) : ℝ≥0∞))
      (π : Measure (E × E)).support :=
    isCCyclicallyMonotone_support_of_optimal (c := fun x y : E ↦ nnDist x y ^ 2)
      (continuous_nnDist.pow 2) hπ hopt_nn hfin_nn
  have hcm_sq : IsCCyclicallyMonotone (fun x y : E ↦ edist x y ^ (2 : ℝ))
      (π : Measure (E × E)).support := by
    simpa only [hcost_pt] using hcm_nn
  have hcm : IsEuclideanCyclicallyMonotone (π : Measure (E × E)).support :=
    (isCCyclicallyMonotone_edist_rpow_two_iff _).mp hcm_sq
  obtain ⟨ψ, ⟨x₀, hx₀⟩, hψ_bot, hψ_lsc, hψ_conv, hψ_sub⟩ := hcm.exists_convex_potential
  have hψ_proper : ∃ x₀, ψ x₀ < ⊤ := ⟨x₀, by rw [hx₀]; exact EReal.coe_lt_top 0⟩
  have hψ_subdiff : ∀ᵐ z ∂(π : Measure (E × E)),
      ∀ w : E, ψ z.1 + (inner ℝ z.2 (w - z.1) : EReal) ≤ ψ w := by
    filter_upwards [Measure.support_mem_ae (μ := (π : Measure (E × E)))] with z hz
    exact hψ_sub z.1 z.2 hz
  exact ⟨ψ, ⟨x₀, hx₀⟩, hψ_bot, hψ_lsc, hψ_conv, hψ_sub,
    brenier_subdiff_eq_gradient_ae hμ hπ hψ_bot hψ_proper hψ_conv hψ_subdiff⟩

/-- **Uniqueness of `W₂`-optimal couplings** (Brenier 1991; see also McCann 1995): On a
finite-dimensional real inner product space `E`, if `(μ : Measure E) ≪ ρ` for an additive Haar
measure `ρ` and the quadratic optimal transport cost between `μ` and `ν` is finite, then any two
optimal couplings in `ProbabilityMeasure.couplings μ ν` coincide. -/
theorem unique_optimal_wasserstein_two_coupling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ ν : ProbabilityMeasure E} (hμ : (μ : Measure E) ≪ ρ)
    {π₁ π₂ : ProbabilityMeasure (E × E)}
    (hπ₁ : π₁ ∈ ProbabilityMeasure.couplings μ ν)
    (hπ₂ : π₂ ∈ ProbabilityMeasure.couplings μ ν)
    (hopt₁ : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π₁ : Measure (E × E)) =
      ProbabilityMeasure.optimalTransportCost (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν)
    (hopt₂ : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π₂ : Measure (E × E)) =
      ProbabilityMeasure.optimalTransportCost (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν)
    (hfin : ProbabilityMeasure.optimalTransportCost
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν < ⊤) :
    π₁ = π₂ := by
  have hπ₁' : (π₁ : Measure (E × E)).IsCoupling (μ : Measure E) (ν : Measure E) := hπ₁
  have hπ₂' : (π₂ : Measure (E × E)).IsCoupling (μ : Measure E) (ν : Measure E) := hπ₂
  let mAvg : Measure (E × E) :=
    (2 : ℝ≥0∞)⁻¹ • (π₁ : Measure (E × E)) + (2 : ℝ≥0∞)⁻¹ • (π₂ : Measure (E × E))
  have hAvg_coupl : mAvg.IsCoupling (μ : Measure E) (ν : Measure E) := by
    constructor
    · simp only [mAvg, Measure.fst_add]
      rw [Measure.fst, Measure.fst, Measure.map_smul (2 : ℝ≥0∞)⁻¹ measurable_fst.aemeasurable,
        Measure.map_smul (2 : ℝ≥0∞)⁻¹ measurable_fst.aemeasurable, ← Measure.fst, ← Measure.fst,
        hπ₁'.fst_eq, hπ₂'.fst_eq, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
    · simp only [mAvg, Measure.snd_add]
      rw [Measure.snd, Measure.snd, Measure.map_smul (2 : ℝ≥0∞)⁻¹ measurable_snd.aemeasurable,
        Measure.map_smul (2 : ℝ≥0∞)⁻¹ measurable_snd.aemeasurable, ← Measure.snd, ← Measure.snd,
        hπ₁'.snd_eq, hπ₂'.snd_eq, ← add_smul, ENNReal.inv_two_add_inv_two, one_smul]
  let πAvg : ProbabilityMeasure (E × E) := ⟨mAvg, hAvg_coupl.isProbabilityMeasure⟩
  have hoptAvg : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(πAvg : Measure (E × E)) =
      ProbabilityMeasure.optimalTransportCost (fun z ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν := by
    change ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂mAvg = _
    simp only [mAvg, lintegral_add_measure, lintegral_smul_measure, smul_eq_mul, hopt₁, hopt₂,
      ← add_mul, ENNReal.inv_two_add_inv_two, one_mul]
  obtain ⟨_, -, -, -, -, -, hT_meas, haeAvg, -, -⟩ :=
    brenier_mccann_map_ae hμ (show πAvg ∈ ProbabilityMeasure.couplings μ ν from hAvg_coupl)
      hoptAvg (hoptAvg.symm ▸ hfin)
  have htwo_inv : (2 : ℝ≥0∞)⁻¹ ≠ 0 := ENNReal.inv_ne_zero.mpr ENNReal.ofNat_ne_top
  have hac₁ : (π₁ : Measure (E × E)) ≪ mAvg :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      simp only [mAvg, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs
      exact hs.1.resolve_left htwo_inv
  have hac₂ : (π₂ : Measure (E × E)) ≪ mAvg :=
    Measure.AbsolutelyContinuous.mk fun s _ hs ↦ by
      simp only [mAvg, add_apply, smul_apply, smul_eq_mul, add_eq_zero, mul_eq_zero] at hs
      exact hs.2.resolve_left htwo_inv
  have hdet₁ := measure_eq_map_graph_of_ae_eq hπ₁'.fst_eq hT_meas (hac₁.ae_le haeAvg)
  have hdet₂ := measure_eq_map_graph_of_ae_eq hπ₂'.fst_eq hT_meas (hac₂.ae_le haeAvg)
  exact ProbabilityMeasure.toMeasure_injective (hdet₁.trans hdet₂.symm)

/-- **Existence and uniqueness of `W₂`-optimal couplings**: On a finite-dimensional real inner
product space `E`, if `(μ : Measure E) ≪ ρ` for an additive Haar measure `ρ` and both `μ` and `ν`
have finite second moments, then there exists a unique coupling
`π ∈ ProbabilityMeasure.couplings μ ν` attaining `ProbabilityMeasure.wassersteinEDist 2 μ ν`. -/
theorem existsUnique_optimal_wasserstein_two_coupling
    {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E]
    {ρ : Measure E} [ρ.IsAddHaarMeasure]
    {μ ν : ProbabilityMeasure E} (hμ : (μ : Measure E) ≪ ρ)
    (hμ_mom : ProbabilityMeasure.HasFiniteMoment 2 μ)
    (hν_mom : ProbabilityMeasure.HasFiniteMoment 2 ν) :
    ∃! π : ProbabilityMeasure (E × E),
      π ∈ ProbabilityMeasure.couplings μ ν ∧
      (∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E))) ^ (1 / (2 : ℝ)) =
        ProbabilityMeasure.wassersteinEDist 2 μ ν := by
  have : ProperSpace E := inferInstance
  have : SecondCountableTopology E := inferInstance
  have : CompleteSpace E := inferInstance
  have : PolishSpace E := inferInstance
  obtain ⟨π, hπ, hopt⟩ := ProbabilityMeasure.exists_optimal_wasserstein_coupling (2 : ℝ) μ ν
  have hw_lt_top : ProbabilityMeasure.wassersteinEDist 2 μ ν < ⊤ :=
    ProbabilityMeasure.wassersteinEDist_lt_top (by norm_num : (1 : ℝ) ≤ 2) hμ_mom hν_mom
  have h2_ne : (2 : ℝ) ≠ 0 := by norm_num
  have hsq : ∀ {a : ℝ≥0∞},
      a ^ (1 / (2 : ℝ)) = ProbabilityMeasure.wassersteinEDist 2 μ ν →
      a = ProbabilityMeasure.optimalTransportCost
        (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν := by
    intro a ha
    have h := congrArg (fun t : ℝ≥0∞ ↦ t ^ (2 : ℝ)) ha
    dsimp only [ProbabilityMeasure.wassersteinEDist] at h
    rwa [one_div, ENNReal.rpow_inv_rpow h2_ne, ENNReal.rpow_inv_rpow h2_ne] at h
  have hopt_cost : ∫⁻ z, edist z.1 z.2 ^ (2 : ℝ) ∂(π : Measure (E × E)) =
      ProbabilityMeasure.optimalTransportCost
        (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν :=
    hsq hopt
  have hfin : ProbabilityMeasure.optimalTransportCost
      (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν < ⊤ := by
    have heq : ProbabilityMeasure.optimalTransportCost
        (fun z : E × E ↦ edist z.1 z.2 ^ (2 : ℝ)) μ ν =
        ProbabilityMeasure.wassersteinEDist 2 μ ν ^ (2 : ℝ) := by
      dsimp only [ProbabilityMeasure.wassersteinEDist]
      rw [one_div, ENNReal.rpow_inv_rpow h2_ne]
    rw [heq]
    exact ENNReal.rpow_lt_top_of_nonneg (by norm_num) hw_lt_top.ne
  refine ⟨π, ⟨hπ, hopt⟩, fun π' ⟨hπ', hopt'⟩ ↦ ?_⟩
  exact unique_optimal_wasserstein_two_coupling hμ hπ' hπ (hsq hopt') hopt_cost hfin

end BrenierMcCann

end MeasureTheory
