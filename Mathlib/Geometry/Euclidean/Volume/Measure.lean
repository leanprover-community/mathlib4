/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Analysis.Normed.Lp.MeasurableSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique
public import Mathlib.MeasureTheory.Measure.Hausdorff

import Mathlib.Geometry.Euclidean.Projection
import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.BrunnMinkowski
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.Topology.Algebra.Module.Equiv.Submodule

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Volume measure for Euclidean geometry

In this file we introduce a `d`-dimensional measure for `n`-dimensional Euclidean affine space,
namely `MeasureTheory.Measure.euclideanHausdorffMeasure d` with notation `μHE[d]`.
This is the suitable measure to describe area and volume in an environment of arbitrary dimension.
It is characterized by the following properties:

* Coincides with Lebesgue measure when `d = n`.
* Preserved through isometry, and specifically through affine subspace inclusion.

Internally, this is defined as the `MeasureTheory.Measure.hausdorffMeasure` scaled by a factor.
The factor is defined as the `MeasureTheory.Measure.addHaarScalarFactor` between the Hausdorff
measure and the Lebesgue measure on a model Euclidean space, and equals the ratio between the
volume of the `d`-dimensional unit Euclidean ball and the unit cube (`2 ^ d`).

## Main definitions

* `MeasureTheory.Measure.euclideanHausdorffMeasure`: the Euclidean Hausdorff measure.

## Main statements

* `MeasureTheory.Measure.addHaar_le_ediam_div_two_pow_mul_ball`: the **isodiametric inequality**
  for an additive Haar measure on a finite-dimensional real normed space.
* `MeasureTheory.hausdorffMeasure_ball_one`: in any finite-dimensional real normed space `E`,
  `μH[Module.finrank ℝ E] (Metric.ball 0 1) = 2 ^ Module.finrank ℝ E`.
* `MeasureTheory.Measure.addHaarScalarFactor_hausdorffMeasure_eq`: the scaling factor between
  Lebesgue measure and `μH[d]` on `EuclideanSpace ℝ (Fin d)` equals the ratio between the volumes
  of the Euclidean and sup-norm unit balls.
* `EuclideanGeometry.measurePreserving_vaddConst`: `μHE[d]` on an affine space matches volume on the
  associated inner product space.
* `AffineSubspace.euclideanHausdorffMeasure_coe_image`: `μHE[d]` is preserved through subspace
  inclusion.

## Tags

Hausdorff measure, measure, metric measure, volume, area
-/

open MeasureTheory Measure Module AffineSubspace

public section

instance (d : ℕ) : (μH[d] : Measure (EuclideanSpace ℝ (Fin d))).IsAddHaarMeasure := by
  simpa using MeasureTheory.isAddHaarMeasure_hausdorffMeasure (E := EuclideanSpace ℝ (Fin d))

variable {X Y : Type*}
variable [EMetricSpace X] [MeasurableSpace X] [BorelSpace X]
variable [EMetricSpace Y] [MeasurableSpace Y] [BorelSpace Y]

/--
Euclidean Hausdorff measure `μHE[d]`, defined as `μH[d]` scaled to agree with Lebesgue measure
on a `d`-dimensional Euclidean space. While this is defined on any (e)metric space, it is intended
to be used for affine space associated with an inner product space, where it agrees with the volume
measure on the inner product space.
-/
noncomputable
def MeasureTheory.Measure.euclideanHausdorffMeasure (d : ℕ) : Measure X :=
  addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] • μH[d]

@[inherit_doc]
scoped[MeasureTheory] notation "μHE[" d "]" => MeasureTheory.Measure.euclideanHausdorffMeasure d

theorem MeasureTheory.Measure.euclideanHausdorffMeasure_def (d : ℕ) :
    (μHE[d] : Measure X) =
    addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] • μH[d] := by
  rfl

set_option backward.isDefEq.respectTransparency false in -- needed by simplifying `1 • _`
/-- `μHE[0]` and `μH[0]` are equal. -/
@[simp]
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_zero :
    (μHE[0] : Measure X) = (μH[0] : Measure X) := by
  let basis : OrthonormalBasis (Fin 0) ℝ (EuclideanSpace ℝ (Fin 0)) :=
    EuclideanSpace.basisFun (Fin 0) ℝ
  obtain h := isAddLeftInvariant_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin 0))) μH[(0 : ℕ)]
  obtain h := congr($h.symm {0})
  conv_rhs at h => rw [← parallelepiped_of_isEmpty (K := ℝ) basis,
    OrthonormalBasis.volume_parallelepiped]
  simp_rw [CharP.cast_eq_zero, smul_apply, hausdorffMeasure_zero_singleton, ENNReal.smul_def,
    smul_eq_mul, mul_one, ENNReal.coe_eq_one] at h
  simp [euclideanHausdorffMeasure_def, h]

/-- The scalar that defines `μHE[d]` is non-zero. -/
theorem MeasureTheory.Measure.addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (d : ℕ) :
    addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] ≠ 0 := by
  intro h0
  obtain h := isAddLeftInvariant_eq_smul (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d]
  obtain h := congr($h (parallelepiped ℝ (stdOrthonormalBasis ℝ (EuclideanSpace ℝ (Fin d)))))
  simp [OrthonormalBasis.volume_parallelepiped, h0] at h

open Pointwise in
/-- **Isodiametric inequality** for an additive Haar measure on a finite-dimensional real normed
space `E`: any set `s` has measure at most `(ediam s / 2) ^ finrank ℝ E * μ (ball 0 1)`. -/
theorem MeasureTheory.Measure.addHaar_le_ediam_div_two_pow_mul_ball {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] (s : Set E) :
    μ s ≤ (Metric.ediam s / 2) ^ finrank ℝ E * μ (Metric.ball (0 : E) 1) := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  by_cases htop : Metric.ediam s = ⊤
  · have : Nontrivial E :=
      Set.nontrivial_of_nontrivial ((Metric.ediam_pos_iff (s := s)).mp (by simp [htop]))
    have hpos := Metric.measure_ball_pos μ (0 : E) zero_lt_one
    simp [htop, ENNReal.top_div_of_ne_top, ENNReal.top_pow finrank_pos.ne', hpos.ne']
  -- Brunn–Minkowski at weight 1/2 bounds the measure by that of the half-difference set.
  let K := closure s
  have hK : K.Nonempty := hs.mono subset_closure
  have hdiam : Metric.ediam K ≠ ⊤ := by rwa [Metric.ediam_closure]
  have hbm := measure_rpow_mul_measure_rpow_le μ (a := 1 / 2) (by norm_num) (by norm_num)
    hK hK.neg isClosed_closure.measurableSet isClosed_closure.neg.measurableSet
  rw [sub_half, measure_neg, ← ENNReal.rpow_add_of_nonneg _ _ (by positivity) (by positivity),
    add_halves, ENNReal.rpow_one] at hbm
  calc
    μ s ≤ μ K := measure_mono subset_closure
    _ ≤ μ ((1 / 2 : ℝ) • K + (1 / 2 : ℝ) • -K) := hbm
    _ ≤ μ (Metric.closedBall (0 : E) (Metric.diam K / 2)) := by
      apply measure_mono
      rintro _ ⟨_, ⟨x, hx, rfl⟩, _, ⟨y, hy, rfl⟩, rfl⟩
      change -y ∈ K at hy
      dsimp only
      rw [Metric.mem_closedBall, dist_zero_right, ← smul_add, norm_smul,
        Real.norm_of_nonneg (by positivity), ← sub_neg_eq_add, ← dist_eq_norm,
        one_div, inv_mul_eq_div]
      exact div_le_div_of_nonneg_right (Metric.dist_le_diam_of_mem' hdiam hx hy) zero_le_two
    _ = (Metric.ediam s / 2) ^ finrank ℝ E * μ (Metric.ball (0 : E) 1) := by
      have h : 0 ≤ Metric.diam K / 2 := by positivity
      rw [Measure.addHaar_closedBall μ _ h, ENNReal.ofReal_pow h,
        ENNReal.ofReal_div_of_pos zero_lt_two,
        Metric.diam, ENNReal.ofReal_toReal hdiam, Metric.ediam_closure, ENNReal.ofReal_ofNat]

open Filter Topology in
/-- In any finite-dimensional real normed space `E`, the `finrank ℝ E`-dimensional Hausdorff
measure of the open unit ball is `2 ^ finrank ℝ E`. -/
theorem MeasureTheory.hausdorffMeasure_ball_one {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] :
    (μH[finrank ℝ E] : Measure E) (Metric.ball (0 : E) 1) = 2 ^ finrank ℝ E := by
  let d := finrank ℝ E
  let μ : Measure E := μH[d]
  let U : Set E := Metric.ball 0 1
  have hU_pos : 0 < μ U := Metric.measure_ball_pos μ 0 zero_lt_one
  have hU_ne_top : μ U ≠ ⊤ := measure_ball_lt_top.ne
  apply le_antisymm
  · -- Upper bound via the Vitali covering theorem applied to `μH[d]` itself.
    rw [show (μH[finrank ℝ E] : Measure E) U =
        OuterMeasure.mkMetric (fun r => r ^ (d : ℝ)) U from by
      rw [hausdorffMeasure, OuterMeasure.coe_mkMetric]]
    simp only [OuterMeasure.mkMetric, OuterMeasure.mkMetric', OuterMeasure.iSup_apply]
    refine iSup₂_le fun ε hε => ?_
    let m_pre := OuterMeasure.mkMetric'.pre (fun t : Set E => Metric.ediam t ^ (d : ℝ)) ε
    let B (p : E × ℝ) := Metric.closedBall p.1 p.2
    let t := {p : E × ℝ | 0 < p.2 ∧ Metric.ediam (B p) ≤ ε ∧ B p ⊆ U}
    have hf : ∀ x ∈ U, ∃ᶠ r in 𝓝[>] (0 : ℝ), ∃ p ∈ t, p.2 = r ∧ p.1 = x := by
      intro x hx
      have h : Continuous (fun r : ℝ ↦ 2 * ENNReal.ofReal r) :=
        (ENNReal.continuous_const_mul (by finiteness)).comp ENNReal.continuous_ofReal
      have hε' : ∀ᶠ r in 𝓝 (0 : ℝ), 2 * ENNReal.ofReal r ≤ ε :=
        h.continuousAt.eventually (Iic_mem_nhds (by simpa using hε))
      have hU := eventually_closedBall_subset (Metric.isOpen_ball.mem_nhds hx)
      apply Eventually.frequently
      filter_upwards [self_mem_nhdsWithin, hε'.filter_mono nhdsWithin_le_nhds,
        hU.filter_mono nhdsWithin_le_nhds] with r hr hrε hsub
      exact ⟨(x, r), ⟨hr, Metric.ediam_closedBall_le.trans hrε, hsub⟩, rfl, rfl⟩
    obtain ⟨u, hu, hcount, hdisj, hnull⟩ :=
      Vitali.exists_disjoint_covering_ae' μ U t ((3 : NNReal) ^ d) Prod.snd Prod.fst B
        (fun _ _ ↦ Set.Subset.rfl) (fun p hp ↦ by
          rw [Measure.addHaar_closedBall_mul μ p.1 zero_le_three hp.1.le,
            Measure.addHaar_closedBall_center μ p.1]
          simp [ENNReal.ofReal_pow zero_le_three, d])
        (fun _ hp ↦ (Metric.nonempty_ball.mpr hp.1).mono Metric.ball_subset_interior_closedBall)
        (fun _ _ ↦ Metric.isClosed_closedBall) hf
    have hm_le : m_pre ≤ μ.toOuterMeasure := by
      rw [show μ.toOuterMeasure = OuterMeasure.mkMetric (fun r => r ^ (d : ℝ)) from
        Measure.mkMetric_toOuterMeasure _]
      exact le_iSup₂ (f := fun r (_ : 0 < r) =>
        OuterMeasure.mkMetric'.pre (fun t : Set E => Metric.ediam t ^ (d : ℝ)) r) ε hε
    have hterm (p : u) : m_pre (B p) ≤ (2 ^ d / μ U) * μ (B p) := by
      obtain ⟨hr, hdiam, _⟩ := hu p.property
      calc
        m_pre (B p) ≤ Metric.ediam (B p) ^ (d : ℝ) := OuterMeasure.mkMetric'.pre_le hdiam
        _ = Metric.ediam (B p) ^ d := ENNReal.rpow_natCast _ d
        _ ≤ (2 * ENNReal.ofReal p.val.2) ^ d := pow_le_pow_left Metric.ediam_closedBall_le d
        _ = (2 ^ d / μ U) * μ (B p) := by
          rw [Measure.addHaar_closedBall μ p.val.1 hr.le, mul_pow, ENNReal.ofReal_pow hr.le,
            mul_comm _ (μ U), ← mul_assoc, ENNReal.div_mul_cancel hU_pos.ne' hU_ne_top]
    calc
      m_pre U ≤ m_pre (⋃ p ∈ u, B p) :=
        measure_mono_ae (ae_subset.mpr (le_antisymm ((hm_le _).trans_eq hnull) bot_le))
      _ ≤ ∑' p : u, m_pre (B p) := measure_biUnion_le _ hcount B
      _ ≤ ∑' p : u, (2 ^ d / μ U) * μ (B p) := tsum_le_tsum hterm
      _ = (2 ^ d / μ U) * μ (⋃ p ∈ u, B p) := by
        rw [ENNReal.tsum_mul_left, measure_biUnion hcount hdisj fun _ _ ↦
          Metric.isClosed_closedBall.measurableSet]
      _ ≤ (2 ^ d / μ U) * μ U :=
        mul_le_mul_right (measure_mono (Set.iUnion₂_subset fun _ hp ↦ (hu hp).2.2)) _
      _ = 2 ^ d := ENNReal.div_mul_cancel hU_pos.ne' hU_ne_top
  · -- Lower bound via the isodiametric inequality.
    have hle : (2 ^ d / μ U) • μ ≤ (μH[d] : Measure E) := by
      refine le_hausdorffMeasure (d : ℝ) _ ⊤ ENNReal.zero_lt_top fun s _ => ?_
      rw [smul_apply, smul_eq_mul, ENNReal.rpow_natCast]
      have hiso := Measure.addHaar_le_ediam_div_two_pow_mul_ball μ s
      calc
        (2 ^ d / μ U) * μ s
            ≤ (2 ^ d / μ U) * ((Metric.ediam s / 2) ^ d * μ U) := by gcongr
        _ = 2 ^ d * (Metric.ediam s / 2) ^ d := by
              rw [mul_comm ((Metric.ediam s / 2) ^ d), ← mul_assoc,
                ENNReal.div_mul_cancel hU_pos.ne' hU_ne_top]
        _ = Metric.ediam s ^ d := by
              rw [← mul_pow, mul_comm 2, ENNReal.div_mul_cancel (by positivity) (by finiteness)]
    have heval := Measure.le_iff'.mp hle U
    rw [smul_apply, smul_eq_mul, ENNReal.div_mul_cancel hU_pos.ne' hU_ne_top] at heval
    exact heval

/-- In any finite-dimensional real normed space `E`, the `finrank ℝ E`-dimensional Hausdorff
measure of a closed ball of radius `r ≥ 0` is `(2 * r) ^ finrank ℝ E`. -/
theorem MeasureTheory.hausdorffMeasure_closedBall {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) {r : ℝ} (hr : 0 ≤ r) :
    (μH[finrank ℝ E] : Measure E) (Metric.closedBall x r) =
      ENNReal.ofReal (2 * r) ^ finrank ℝ E := by
  rw [Measure.addHaar_closedBall _ x hr, hausdorffMeasure_ball_one, ENNReal.ofReal_pow hr,
    ← mul_pow, mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]

/-- In any finite-dimensional real normed space `E`, the `finrank ℝ E`-dimensional Hausdorff
measure of an open ball of positive radius `r` is `(2 * r) ^ finrank ℝ E`. -/
theorem MeasureTheory.hausdorffMeasure_ball_of_pos {E : Type*} [NormedAddCommGroup E]
    [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
    (x : E) {r : ℝ} (hr : 0 < r) :
    (μH[finrank ℝ E] : Measure E) (Metric.ball x r) =
      ENNReal.ofReal (2 * r) ^ finrank ℝ E := by
  rw [Measure.addHaar_ball_of_pos _ x hr, hausdorffMeasure_ball_one, ENNReal.ofReal_pow hr.le,
    ← mul_pow, mul_comm, ← ENNReal.ofReal_ofNat, ← ENNReal.ofReal_mul zero_le_two]

/-- In any finite-dimensional real normed space `E`, the Haar scalar factor between an additive
Haar measure `μ` and `μH[finrank ℝ E]` is `μ (Metric.ball 0 1) / 2 ^ finrank ℝ E`. -/
theorem MeasureTheory.Measure.addHaarScalarFactor_hausdorffMeasure_eq_div
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure] :
    (addHaarScalarFactor μ (μH[finrank ℝ E] : Measure E) : ENNReal) =
      μ (Metric.ball (0 : E) 1) / 2 ^ finrank ℝ E := by
  have h := congr($(isAddLeftInvariant_eq_smul μ (μH[finrank ℝ E] : Measure E))
    (Metric.ball (0 : E) 1))
  rw [smul_apply, ENNReal.smul_def, smul_eq_mul, hausdorffMeasure_ball_one] at h
  rw [h, ENNReal.mul_div_cancel_right (by positivity) (by finiteness)]

/-- The scaling factor between Lebesgue measure and `μH[d]` on `EuclideanSpace ℝ (Fin d)` equals
the ratio between the volume of the `d`-dimensional `Metric.ball` with Euclidean metric and with
sup metric (i.e. a cube), or explicitly `π ^ (d / 2) / (2 ^ d * Γ (d / 2 + 1))`. -/
theorem MeasureTheory.Measure.addHaarScalarFactor_hausdorffMeasure_eq (d : ℕ) :
    addHaarScalarFactor (volume : Measure (EuclideanSpace ℝ (Fin d))) μH[d] =
      volume (Metric.ball (0 : EuclideanSpace ℝ (Fin d)) 1) /
        volume (Metric.ball (0 : Fin d → ℝ) 1) := by
  have h := addHaarScalarFactor_hausdorffMeasure_eq_div
    (volume : Measure (EuclideanSpace ℝ (Fin d)))
  simp only [finrank_euclideanSpace_fin] at h
  rw [h, Real.volume_pi_ball _ zero_lt_one, Fintype.card_fin, mul_one,
    ENNReal.ofReal_pow zero_le_two, ENNReal.ofReal_ofNat]

set_option backward.isDefEq.respectTransparency false in -- needed by `ENNReal.smul_def`
instance MeasureTheory.isAddHaarMeasure_euclideanHausdorffMeasure {E : Type*}
    [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [MeasurableSpace E]
    [BorelSpace E] : (μHE[Module.finrank ℝ E] : Measure E).IsAddHaarMeasure := by
  rw [euclideanHausdorffMeasure_def, ENNReal.smul_def]
  exact IsAddHaarMeasure.smul _
    (by simpa using addHaarScalarFactor_volume_hausdorffMeasure_ne_zero (Module.finrank ℝ E))
    (by simp)

set_option backward.isDefEq.respectTransparency false in -- needed by `ENNReal.smul_top`
/-- If `d₁ < d₂`, then for any set s we have either `μHE[d₂] s = 0`, or `μHE[d₁] s = ∞`. -/
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_zero_or_top {d₁ d₂ : ℕ} (h : d₁ < d₂)
    (s : Set X) : μHE[d₂] s = 0 ∨ μHE[d₁] s = ⊤ := by
  simp_rw [euclideanHausdorffMeasure_def]
  obtain h | h := hausdorffMeasure_zero_or_top (show (d₁ : ℝ) < d₂ by simpa using h) s
  · simp [h]
  · right
    rw [smul_apply, h, ENNReal.smul_top]
    simp [addHaarScalarFactor_volume_hausdorffMeasure_ne_zero]

/-!
### `μHE[d]` is preserved through isometry
-/

theorem IsometryEquiv.measurePreserving_euclideanHausdorffMeasure (e : X ≃ᵢ Y) (d : ℕ) :
    MeasurePreserving e μHE[d] μHE[d] :=
  (IsometryEquiv.measurePreserving_hausdorffMeasure e d).smul_measure _

theorem Isometry.euclideanHausdorffMeasure_image {f : X → Y} {d : ℕ} (hf : Isometry f) (s : Set X) :
    μHE[d] (f '' s) = μHE[d] s := by
  simp_rw [euclideanHausdorffMeasure_def, smul_apply]
  rw [Isometry.hausdorffMeasure_image hf (by simp)]

theorem Isometry.euclideanHausdorffMeasure_preimage {f : X → Y} {d : ℕ} (hf : Isometry f)
    (s : Set Y) : μHE[d] (f ⁻¹' s) = μHE[d] (s ∩ Set.range f) := by
  simp_rw [euclideanHausdorffMeasure_def, smul_apply]
  rw [Isometry.hausdorffMeasure_preimage hf (by simp)]

theorem Isometry.map_euclideanHausdorffMeasure {f : X → Y} {d : ℕ} (hf : Isometry f) :
    μHE[d].map f = μHE[d].restrict (Set.range f) := by
  simp_rw [euclideanHausdorffMeasure_def]
  rw [Measure.map_smul _ hf.continuous.aemeasurable, map_hausdorffMeasure hf (by simp),
    Measure.restrict_smul]

/-!
### Applying scalers to `μHE[d]`
-/

open scoped Pointwise in
theorem MeasureTheory.Measure.euclideanHausdorffMeasure_smul₀ {𝕜 : Type*} {E : Type*}
    [NormedAddCommGroup E] [NormedDivisionRing 𝕜] [Module 𝕜 E] [NormSMulClass 𝕜 E]
    [MeasurableSpace E] [BorelSpace E] (d : ℕ) {r : 𝕜} (hr : r ≠ 0) (s : Set E) :
    μHE[d] (r • s) = ‖r‖₊ ^ d • μHE[d] s := by
  rw [euclideanHausdorffMeasure_def, smul_apply, hausdorffMeasure_smul₀ (by simp) hr, smul_apply,
    smul_comm]
  simp

section Homothety
variable {𝕜 V P : Type*} [NormedField 𝕜] [NormedAddCommGroup V] [NormedSpace 𝕜 V]
  [MeasurableSpace P] [MetricSpace P] [NormedAddTorsor V P] [BorelSpace P]

theorem MeasureTheory.euclideanHausdorffMeasure_homothety_image (d : ℕ) (x : P) {c : 𝕜}
    (hc : c ≠ 0) (s : Set P) :
    μHE[d] (AffineMap.homothety x c '' s) = ‖c‖₊ ^ d • μHE[d] s := by
  simp_rw [euclideanHausdorffMeasure_def, smul_apply]
  rw [hausdorffMeasure_homothety_image (by simp) x hc, smul_comm, NNReal.rpow_natCast]

theorem MeasureTheory.euclideanHausdorffMeasure_homothety_preimage (d : ℕ) (x : P) {c : 𝕜}
    (hc : c ≠ 0) (s : Set P) :
    μHE[d] (AffineMap.homothety x c ⁻¹' s) = ‖c‖₊⁻¹ ^ d • μHE[d] s := by
  simp_rw [euclideanHausdorffMeasure_def, smul_apply]
  rw [hausdorffMeasure_homothety_preimage (by simp) x hc, smul_comm, NNReal.rpow_natCast]

end Homothety

variable {V P : Type*}
variable [NormedAddCommGroup V] [InnerProductSpace ℝ V] [MeasurableSpace V] [BorelSpace V]
variable [FiniteDimensional ℝ V]
variable [MetricSpace P] [MeasurableSpace P] [BorelSpace P] [NormedAddTorsor V P]

/-!
### `μHE[d]` agree with the volume measure on inner product spaces
-/

theorem EuclideanSpace.euclideanHausdorffMeasure_eq_volume (d : ℕ) :
    (μHE[d] : Measure (EuclideanSpace ℝ (Fin d))) = volume := by
  rw [euclideanHausdorffMeasure_def, ← isAddLeftInvariant_eq_smul]

theorem InnerProductSpace.euclideanHausdorffMeasure_eq_volume :
    (μHE[finrank ℝ V] : Measure V) = volume := by
  rw [← (stdOrthonormalBasis ℝ V).measurePreserving_repr_symm.map_eq,
    ← (stdOrthonormalBasis ℝ V).repr.toIsometryEquiv
      |>.symm.measurePreserving_euclideanHausdorffMeasure _ |>.map_eq,
    EuclideanSpace.euclideanHausdorffMeasure_eq_volume]
  simp

/-!
### `μHE[d]` on an affine space matches the volume measure on the associated inner product space.
-/
/-- We may want to endow an affine space with a `MeasureSpace` that transfers `volume` from its
associated inner product space. If it is implemented, we can unify this lemma with the previous one.
-/
theorem EuclideanGeometry.euclideanHausdorffMeasure_eq (p : P) :
    μHE[finrank ℝ V] = volume.map (IsometryEquiv.vaddConst p) := by
  have h := (IsometryEquiv.vaddConst p)
    |>.measurePreserving_euclideanHausdorffMeasure (finrank ℝ V) |>.map_eq
  rw [InnerProductSpace.euclideanHausdorffMeasure_eq_volume] at h
  exact h.symm

theorem EuclideanGeometry.measurePreserving_vaddConst (p : P) :
    MeasurePreserving (IsometryEquiv.vaddConst p) volume μHE[finrank ℝ V] where
  measurable := (IsometryEquiv.vaddConst p).toHomeomorph.measurable
  map_eq := (euclideanHausdorffMeasure_eq p).symm

open EuclideanGeometry

/-!
### `μHE[d]` is preserved through subspace inclusion
-/

namespace AffineSubspace
omit [MeasurableSpace V] [BorelSpace V] [FiniteDimensional ℝ V]

theorem euclideanHausdorffMeasure_coe_image (d : ℕ) (s : AffineSubspace ℝ P)
    (t : Set s) : μHE[d] (Subtype.val '' t) = μHE[d] t :=
  isometry_subtypeVal.euclideanHausdorffMeasure_image _

theorem euclideanHausdorffMeasure_preimage_coe (d : ℕ) {s : AffineSubspace ℝ P} {t : Set P} :
    μHE[d] ((Subtype.val : s → P) ⁻¹' t) = μHE[d] (t ∩ s) := by
  rw [isometry_subtypeVal.euclideanHausdorffMeasure_preimage, Subtype.range_coe]

theorem euclideanHausdorffMeasure_preimage_coe_of_subset (d : ℕ) {s : AffineSubspace ℝ P}
    {t : Set P} (ht : t ⊆ s) :
    μHE[d] ((Subtype.val : s → P) ⁻¹' t) = μHE[d] t := by
  rw [euclideanHausdorffMeasure_preimage_coe, Set.inter_eq_left.mpr ht]

end AffineSubspace

/-!
### `μHE[d]` is translation invariant
-/

instance {α : Type*} [AddGroup α] [AddAction α X] [IsIsometricVAdd α X] (d : ℕ) :
    VAddInvariantMeasure α X μHE[d] := by
  rw [euclideanHausdorffMeasure_def]
  infer_instance

instance [AddGroup X] [IsIsometricVAdd X X] (d : ℕ) :
    (μHE[d] : Measure X).IsAddLeftInvariant := by
  rw [euclideanHausdorffMeasure_def]
  infer_instance

instance [AddGroup X] [IsIsometricVAdd Xᵃᵒᵖ X] (d : ℕ) :
    (μHE[d] : Measure X).IsAddRightInvariant := by
  rw [euclideanHausdorffMeasure_def]
  infer_instance

/-!
### Integration formula for `μHE[d]`
-/

/-- A measurable equivalence between an affine space and its orthogonal decomposition by a base
point and a direction. We show that this is measure preserving between `μHE[finrank ℝ V]` and
`volume` at `Submodule.measurePreserving_measurableEquivProd`.

This is similar to `Submodule.orthogonalDecomposition` as a `MeasurableEquiv`, but as the right-hand
side is not with L²-norm, this is not an isometry.
-/
noncomputable def Submodule.measurableEquivProd (s : Submodule ℝ V) (p : P) : P ≃ᵐ s × sᗮ :=
  (IsometryEquiv.vaddConst p).toHomeomorph.toMeasurableEquiv.symm.trans <|
  s.orthogonalDecomposition.toHomeomorph.toMeasurableEquiv.trans
  (MeasurableEquiv.toLp 2 _).symm

@[simp]
theorem Submodule.measurableEquivProd_apply (s : Submodule ℝ V) (p q : P) :
    s.measurableEquivProd p q =
    (s.orthogonalProjectionOnto (q -ᵥ p), sᗮ.orthogonalProjectionOnto (q -ᵥ p)) := by
  simp [measurableEquivProd]

@[simp]
theorem Submodule.measurableEquivProd_symm_apply (s : Submodule ℝ V) (p : P) (q : s × sᗮ) :
    (s.measurableEquivProd p).symm q = (q.1.val + q.2.val) +ᵥ p := by
  simp [measurableEquivProd]

theorem Submodule.measurePreserving_measurableEquivProd (s : Submodule ℝ V) (p : P) :
    MeasurePreserving (s.measurableEquivProd p) μHE[finrank ℝ V] := by
  refine (measurePreserving_vaddConst _).symm.trans ?_
  refine s.orthogonalDecomposition.measurePreserving.trans ?_
  exact WithLp.volume_preserving_ofLp _ _

/-- The `n`-dimensional volume of an object in an `n`-dimensional space is equal to the integral
of the volume of `(n-d)`-dimensional cross-section along an orthogonal `d`-dimensional subspace.
This is an analogue to `MeasureTheory.Measure.prod_apply`. -/
theorem AffineSubspace.euclideanHausdorffMeasure_eq_lintegral (s : AffineSubspace ℝ P)
    [hs : Nonempty s] {t : Set P} (ht : MeasurableSet t) :
    μHE[finrank ℝ V] t = ∫⁻ (x : s), μHE[finrank ℝ s.directionᗮ] (t ∩ mk' x.val s.directionᗮ)
      ∂μHE[finrank ℝ s.direction] := by
  obtain p := hs.some
  rw [← (s.direction.measurePreserving_measurableEquivProd p.val).symm.measure_preimage_equiv,
    volume_eq_prod, Measure.prod_apply (by measurability), euclideanHausdorffMeasure_eq,
    MeasurableEmbedding.lintegral_map
        (by simpa using (IsometryEquiv.vaddConst p).toHomeomorph.measurableEmbedding)]
  congr with x
  let u : Set (mk' (x +ᵥ p).val s.directionᗮ) := Subtype.val ⁻¹' (t ∩ mk' (x +ᵥ p).val s.directionᗮ)
  have hu : MeasurableSet u :=
    (ht.inter (isClosed_of_finiteDimensional _).measurableSet).preimage measurable_subtypeVal
  have hinter : t ∩ (mk' (x +ᵥ p).val s.directionᗮ) = Subtype.val '' u := by
    ext x
    simp [u]
  have hxp : (x +ᵥ p).val ∈ mk' (x +ᵥ p).val s.directionᗮ := by simp
  have hrank : finrank ℝ s.directionᗮ = finrank ℝ (mk' (x +ᵥ p).val s.directionᗮ).direction := by
    rw [direction_mk']
  rw [IsometryEquiv.vaddConst_apply, hinter, euclideanHausdorffMeasure_coe_image, hrank,
    euclideanHausdorffMeasure_eq ⟨x +ᵥ p, hxp⟩, map_apply (by fun_prop) hu]
  /- we have ⊢ volume (a : Set A) = volume (b : Set B). We'd like show a = b, but A and B are
    non-defeq subspaces!
    Lucky we have just developed euclideanHausdorffMeasure, which allows us to move the measure to
    the global vector space. -/
  simp_rw [← InnerProductSpace.euclideanHausdorffMeasure_eq_volume]
  conv_lhs => rw [← isometry_subtypeVal.euclideanHausdorffMeasure_image]
  conv_rhs => rw [← isometry_subtypeVal.euclideanHausdorffMeasure_image]
  congrm μHE[$hrank] ?_
  ext y
  simp [u, vadd_vadd, add_comm]

/-- The `n`-dimensional volume of an object in an `n`-dimensional space is equal to the integral
of the volume of `(n-1)`-dimensional orthogonal cross-section along a line defined by a direction
vector. This is a special case of `AffineSubspace.euclideanHausdorffMeasure_eq_lintegral` with a
one-dimensional subspace. -/
theorem EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral (p : P) {v : V} (hv : v ≠ 0)
    {t : Set P} (ht : MeasurableSet t) :
    μHE[finrank ℝ V] t =
      ‖v‖ₑ * ∫⁻ (x : ℝ), μHE[finrank ℝ V - 1] (t ∩ AffineSubspace.mk' (x • v +ᵥ p) (ℝ ∙ v)ᗮ) := by
  have hrank : finrank ℝ (AffineSubspace.mk' p (ℝ ∙ v)).direction = 1 := by
    rw [AffineSubspace.direction_mk']
    apply finrank_span_singleton hv
  have hrank' : finrank ℝ (AffineSubspace.mk' p (ℝ ∙ v)).directionᗮ = finrank ℝ V - 1 := by
    rw [← (AffineSubspace.mk' p (ℝ ∙ v)).direction.finrank_add_finrank_orthogonal, hrank,
      Nat.add_sub_cancel_left]
  let f : ℝ ≃L[ℝ] (AffineSubspace.mk' p (ℝ ∙ v)).direction :=
    (ContinuousLinearEquiv.toSpanNonzeroSingleton ℝ v hv).trans
    (ContinuousLinearEquiv.ofEq (ℝ ∙ v) ((AffineSubspace.mk' p (ℝ ∙ v)).direction) (by simp))
  have hf : MeasurableEmbedding f := f.toHomeomorph.measurableEmbedding
  let p' : AffineSubspace.mk' p (ℝ ∙ v) := ⟨p, by simp⟩
  let g : ℝ → AffineSubspace.mk' p (ℝ ∙ v) := IsometryEquiv.vaddConst p' ∘ f
  have hadd : MeasurableEmbedding (IsometryEquiv.vaddConst p') :=
    (IsometryEquiv.vaddConst p').toHomeomorph.measurableEmbedding
  have hg : MeasurableEmbedding g := hadd.comp hf
  have hm : μHE[finrank ℝ (AffineSubspace.mk' p (ℝ ∙ v)).direction] =
      ‖v‖ₑ • (volume : Measure ℝ).map g := by
    unfold g
    rw [euclideanHausdorffMeasure_eq p', ← map_map hadd.measurable hf.measurable,
      ← Measure.map_smul _ (by fun_prop)]
    congr
    let v' : (AffineSubspace.mk' p (ℝ ∙ v)).direction := ⟨v, by simp⟩
    suffices volume = ‖v'‖ₑ • volume.map f by simpa [v']
    exact volume_eq_of_finrank_eq_one hrank (by simpa [v'] using hv)
  have hx (x : ℝ) : x • v +ᵥ p = g x := by rfl
  simp_rw [(AffineSubspace.mk' p (ℝ ∙ v)).euclideanHausdorffMeasure_eq_lintegral ht, hx,
    hm, lintegral_smul_measure, hg.lintegral_map, smul_eq_mul, hrank', AffineSubspace.direction_mk']

omit [FiniteDimensional ℝ V] in
/-- An alternative version of `EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral` that allows
the ambient space to have a dimension larger than the measure dimension. It still requires the set
to be contained in a subspace of the measure dimension. -/
theorem EuclideanGeometry.euclideanHausdorffMeasure_eq_lintegral_of_subset (p : P) {v : V}
    (hv : v ≠ 0) {t : Set P} (ht : MeasurableSet t) {s : AffineSubspace ℝ P} (hvs : v ∈ s.direction)
    (hts : t ⊆ s) [FiniteDimensional ℝ s.direction] :
    μHE[finrank ℝ s.direction] t =
      ‖v‖ₑ * ∫⁻ (x : ℝ), μHE[finrank ℝ s.direction - 1] (t ∩ mk' (x • v +ᵥ p) (ℝ ∙ v)ᗮ) := by
  have : Nonempty s := (s.nonempty_iff_ne_bot.mpr fun h ↦ hv (by simpa [h] using hvs)).to_subtype
  let v' : s.direction := ⟨v, hvs⟩
  rw [← s.euclideanHausdorffMeasure_preimage_coe_of_subset _ hts,
    euclideanHausdorffMeasure_eq_lintegral (orthogonalProjection s p)
      (show v' ≠ 0 by simpa [v'] using hv) (ht.preimage measurable_subtypeVal)]
  congrm ‖v'‖ₑ * ∫⁻ (x : ℝ), ?_
  suffices mk' (x • v' +ᵥ orthogonalProjection s p) (ℝ ∙ v')ᗮ =
      comap s.subtype (mk' (x • v +ᵥ p) (ℝ ∙ v)ᗮ) from by
    simp [this, ← Set.preimage_inter,
      s.euclideanHausdorffMeasure_preimage_coe_of_subset _ (Set.inter_subset_left.trans hts)]
  rw [comap_subtype_mk' s _
    (Submodule.orthogonal_le ((Submodule.span_singleton_le_iff_mem _ _).mpr hvs))]
  congr 1
  · exact (orthogonalProjection_vadd s (x • v') p).symm
  · ext w
    simp [Submodule.mem_orthogonal_singleton_iff_inner_right, v']
