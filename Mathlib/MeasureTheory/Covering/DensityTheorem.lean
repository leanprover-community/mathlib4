/-
Copyright (c) 2022 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash
-/
module

public import Mathlib.MeasureTheory.Covering.ClosedBallCovering
public import Mathlib.MeasureTheory.Covering.Differentiation
public import Mathlib.MeasureTheory.Covering.Vitali

/-!
# Uniformly locally doubling measures and Lebesgue's density theorem

Lebesgue's density theorem states that given a set `S` in a sigma compact metric space with
locally-finite uniformly locally doubling measure `μ` then for almost all points `x` in `S`, for any
sequence of closed balls `B₀, B₁, B₂, ...` containing `x`, the limit `μ (S ∩ Bⱼ) / μ (Bⱼ) → 1` as
`j → ∞`.

In this file we combine general results about existence of Vitali families for uniformly locally
doubling measures with results about differentiation along a Vitali family to obtain an explicit
form of Lebesgue's density theorem.

## Main results

* `IsUnifLocDoublingMeasure.ae_tendsto_measure_inter_div`: a version of Lebesgue's density
  theorem for sequences of balls converging on a point but whose centres are not required to be
  fixed.
* `IsLocDoublingMeasure.exists_closedBall_covering_tsum_measure_le_of_measure_eq_zero`:
  any null set can be covered by closed balls with arbitrarily small sum of measures.
-/

public section

noncomputable section

open Set Filter Metric MeasureTheory

open scoped NNReal ENNReal Topology

namespace IsLocDoublingMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [SecondCountableTopology X] (μ : Measure X) [IsLocDoublingMeasure μ] [μ.OuterRegular]

/-- In a space with a locally doubling measure, any null set `s` can be covered with
closed balls whose measures add up to at most `ε`, for any positive `ε`. This works even if one
restricts the set of allowed radii around a point `x` to a set `f x` which accumulates at `0`.

See `Besicovitch.exists_closedBall_covering_tsum_measure_le` for a version for any set `s`
in a space with the Besicovitch covering property. -/
theorem exists_closedBall_covering_tsum_measure_le_of_measure_eq_zero
    {ε : ℝ≥0∞} (hε : ε ≠ 0) (f : X → Set ℝ) {s : Set X} (hμs : μ s = 0)
    (hf : ∀ x ∈ s, ∃ᶠ r in 𝓝[>] 0, r ∈ f x) :
    ∃ (t : Set X) (r : X → ℝ), t.Countable ∧ t ⊆ s ∧ (∀ x ∈ t, r x ∈ f x) ∧
      s ⊆ ⋃ x ∈ t, closedBall x (r x) ∧ ∑' x : t, μ (closedBall x (r x)) ≤ ε := by
  /- First, we reduce to the case when the measure is doubling around all points `x ∈ s`
  at the scales `r ≤ 1 / (N + 1)` with the constant `N + 1`, where `N` doesn't depend on `x`. -/
  wlog h : ∃ N : ℕ, ∀ x ∈ s, ∀ r > 0, r ≤ 1 / ((N : ℝ) + 1) →
      μ (closedBall x (4 * r)) ≤ (N + 1) * μ (closedBall x r) generalizing s ε with H
  · /- For each `x`, choose a natural number `N x` that works for this `x`. -/
    clear h
    have (x : X) : ∃ N : ℕ, ∀ r > 0, r ≤ 1 / ((N : ℝ) + 1) →
        μ (closedBall x (4 * r)) ≤ (N + 1) * μ (closedBall x r) := by
      obtain ⟨C, hC⟩ := exists_measure_closedBall_le_mul μ x 4
      obtain ⟨R, hR₀, hR⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hC
      obtain ⟨m, hm⟩ := exists_nat_one_div_lt (mem_Ioi.1 hR₀)
      obtain ⟨n, hn⟩ := exists_nat_ge C
      refine ⟨max m n, fun r hr₀ hr ↦ (hR ⟨hr₀, hr.trans ?_⟩).trans ?_⟩
      · refine le_trans ?_ hm.le
        gcongr
        exact le_max_left _ _
      · gcongr
        calc (C : ℝ≥0∞) ≤ n := mod_cast hn
          _ ≤ (max m n : ℕ) + 1 := mod_cast (le_max_right m n).trans (Nat.le_succ _)
    choose N hN using this
    /- Cover each of the sets `{x ∈ s | N x = n}` separately,
    with the sum of measures at most `δ n`, where `∑ n, δ n < ε`. -/
    obtain ⟨δ, hδ₀, hδ⟩ := ENNReal.exists_pos_sum_of_countable' hε ℕ
    have (n : ℕ) := H (s := {x ∈ s | N x = n}) (hδ₀ n).ne' (measure_mono_null (sep_subset _ _) hμs)
      (fun x hx ↦ hf x hx.1) ⟨n, fun x hx ↦ hx.2 ▸ hN x⟩
    choose t r htc hts hrf hst hsum using this
    refine ⟨⋃ n, t n, fun x ↦ r (N x) x, countable_iUnion htc,
      iUnion_subset fun n x hx ↦ (hts n hx).1, fun x hx ↦ ?_, fun x hx ↦ ?_, ?_⟩
    · obtain ⟨n, hn⟩ := mem_iUnion.1 hx
      obtain rfl := (hts n hn).2
      exact hrf _ x hn
    · obtain ⟨y, hyt, hxy⟩ := mem_iUnion₂.1 (hst (N x) ⟨hx, rfl⟩)
      refine mem_biUnion (mem_iUnion.2 ⟨_, hyt⟩) ?_
      rwa [← (hts _ hyt).2] at hxy
    · calc ∑' x : ⋃ n, t n, μ (closedBall x (r (N x) x))
        _ ≤ ∑' n, ∑' x : t n, μ (closedBall x (r (N x) x)) :=
          tsum_iUnion_le_tsum (fun x ↦ μ (closedBall x (r (N x) x))) t
        _ = ∑' n, ∑' x : t n, μ (closedBall x (r n x)) :=
          tsum_congr fun n ↦ tsum_congr fun x ↦ by rw [(hts n x.property).2]
        _ ≤ ∑' n, δ n := tsum_le_tsum hsum
        _ ≤ ε := hδ.le
  /- Now we prove the theorem for a uniform `N`.
  Choose an open set `U ⊇ s` of measure less than `ε / (N + 1)`.
  Cover `s` by balls `closedBall x (4 * r x)` such that the balls `closedBall x (r x)`
  are pairwise disjoint and are included in `U`. -/
  obtain ⟨N, hN⟩ := h
  obtain ⟨U, hsU, hUo, hμU⟩ : ∃ U ⊇ s, IsOpen U ∧ μ U < ε / (N + 1) :=
    s.exists_isOpen_lt_of_lt _ <| by
      rw [hμs]
      exact ENNReal.div_pos hε (by finiteness)
  have : ∀ x ∈ s, ∃ r > 0, r ≤ 1 / ((N : ℝ) + 1) ∧ 4 * r ∈ f x ∧ closedBall x r ⊆ U := by
    intro x hx
    rcases nhds_basis_closedBall.mem_iff.mp (hUo.mem_nhds (hsU hx)) with ⟨η, hη₀, hηU⟩
    have hpos : 0 < min η (4 * (1 / ((N : ℝ) + 1))) := by positivity
    obtain ⟨r, hfr, hr₀, hr⟩ := ((hf x hx).and_eventually (Ioo_mem_nhdsGT hpos)).exists
    rw [lt_min_iff] at hr
    refine ⟨r / 4, by positivity, by linarith, by rwa [mul_div_cancel₀ _ four_ne_zero], ?_⟩
    exact (closedBall_subset_closedBall (by linarith)).trans hηU
  choose! r hr₀ hrN hrf hrU using this
  obtain ⟨t, hts, ht_disj, ht_covers⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_closedBall
      s id r (1 / ((N : ℝ) + 1)) hrN 4 (by norm_num)
  simp only [id] at ht_disj ht_covers
  have htc : t.Countable := ht_disj.countable_of_nonempty_interior fun x hx ↦
    (nonempty_ball.2 (hr₀ x (hts hx))).mono ball_subset_interior_closedBall
  refine ⟨t, (4 * r ·), htc, hts, fun x hx ↦ hrf x (hts hx), fun x hx ↦ ?_, ?_⟩
  · rcases ht_covers x hx with ⟨y, hyt, hxy⟩
    exact mem_biUnion hyt (hxy <| mem_closedBall_self (hr₀ x hx).le)
  · calc ∑' x : t, μ (closedBall x (4 * r x))
      _ ≤ ∑' x : t, (N + 1) * μ (closedBall x (r x)) :=
        tsum_le_tsum fun ⟨x, hx⟩ ↦ hN x (hts hx) (r x) (hr₀ x (hts hx)) (hrN x (hts hx))
      _ = (N + 1) * μ (⋃ x ∈ t, closedBall x (r x)) := by
        rw [measure_biUnion htc ht_disj fun _ _ ↦ measurableSet_closedBall, ENNReal.tsum_mul_left]
      _ ≤ (N + 1) * μ U := by
        gcongr
        exact iUnion₂_subset fun x hx ↦ hrU x (hts hx)
      _ ≤ ε := by
        grw [hμU]
        exact ENNReal.mul_div_le

instance : μ.ClosedBallCoveringMeasure where
  exists_covering' := exists_closedBall_covering_tsum_measure_le_of_measure_eq_zero μ

variable [IsLocallyFiniteMeasure μ] [OpensMeasurableSpace X] [SecondCountableTopology X]

/-- For a locally finite locally doubling measure on a second countable space,
closed balls centered at `x` with radii tending to zero form a Vitali filter family.

This family is smaller than `VitaliFilterFamily.vitali μ`, but it is useful for the theorems
that need estimates on closed balls centered at `x`,
see `VitaliFilterFamily.outerMeasure_le_setLIntegral_liminfRatio_restrict`. -/
def _root_.VitaliFilterFamily.closedBall : VitaliFilterFamily μ :=
  (VitaliFilterFamily.vitali μ).ofLE (fun x ↦ (𝓝[>] 0).map (Metric.closedBall x))
    (VitaliFilterFamily.tendsto_closedBall_filterAt_vitali μ)

@[simp]
theorem _root_.VitaliFilterFamily.filterAt_closedBall (x : X) :
    (VitaliFilterFamily.closedBall μ).filterAt x = (𝓝[>] 0).map (Metric.closedBall x) := by
  rfl

instance (x : X) : ((VitaliFilterFamily.closedBall μ).filterAt x).NeBot := by
  rw [VitaliFilterFamily.filterAt_closedBall]
  infer_instance

variable {μ} in
/-- Let `ρ` be an outer measure, let `μ` be a locally doubling measure, and let `s` be a set.
If the lower limit of the ratio `ρ (s ∩ closedBall x r) / μ (closedBall x r)` as `r → 0⁺`
is finite for all `x ∈ s`,
then `ρ s` is at most the lower Lebesgue integral of this limit over `s`.

We assume neither that `s` is measurable, nor that `ρ` vanishes on `μ`-null sets. -/
theorem outerMeasure_le_setLIntegral_liminfRatio_restrict [μ.OuterRegular]
    {ρ : OuterMeasure X} {s : Set X}
    (h : ∀ x ∈ s,
      (VitaliFilterFamily.closedBall μ).liminfRatio (OuterMeasure.restrict s ρ) x < ∞) :
    ρ s ≤ ∫⁻ x in s,
      (VitaliFilterFamily.closedBall μ).liminfRatio (OuterMeasure.restrict s ρ) x ∂μ :=
  (VitaliFilterFamily.closedBall μ).outerMeasure_le_setLIntegral_liminfRatio_restrict
    (fun x _ ↦ (VitaliFilterFamily.filterAt_closedBall μ x).le) h

end IsLocDoublingMeasure

namespace IsUnifLocDoublingMeasure

variable {X : Type*} [PseudoMetricSpace X] [MeasurableSpace X] (μ : Measure X)
  [IsUnifLocDoublingMeasure μ]

section

variable [SecondCountableTopology X] [BorelSpace X] [IsLocallyFiniteMeasure μ]

open scoped Topology

/-- A Vitali family in a space with a uniformly locally doubling measure, designed so that the sets
at `x` contain all `closedBall y r` when `dist x y ≤ K * r`. -/
def vitaliFamily (K : ℝ) : VitaliFamily μ := by
  /- the Vitali covering theorem gives a family that works well at small scales, thanks to the
    doubling property. We enlarge this family to add large sets, to make sure that all balls and not
    only small ones belong to the family, for convenience. -/
  let R := scalingScaleOf μ (max (4 * K + 3) 3)
  have Rpos : 0 < R := scalingScaleOf_pos _ _
  have A : ∀ x : X, ∃ᶠ r in 𝓝[>] (0 : ℝ),
      μ (closedBall x (3 * r)) ≤ scalingConstantOf μ (max (4 * K + 3) 3) * μ (closedBall x r) := by
    intro x
    apply frequently_iff.2 fun {U} hU => ?_
    obtain ⟨ε, εpos, hε⟩ := mem_nhdsGT_iff_exists_Ioc_subset.1 hU
    refine ⟨min ε R, hε ⟨lt_min εpos Rpos, min_le_left _ _⟩, ?_⟩
    exact measure_mul_le_scalingConstantOf_mul μ
      ⟨zero_lt_three, le_max_right _ _⟩ (min_le_right _ _)
  exact (Vitali.vitaliFamily μ (fun _ ↦ scalingConstantOf μ (max (4 * K + 3) 3)) A).enlarge (R / 4)
    (by linarith)

/-- In the Vitali family `IsUnifLocDoublingMeasure.vitaliFamily K`, the sets based at `x`
contain all balls `closedBall y r` when `dist x y ≤ K * r`. -/
theorem closedBall_mem_vitaliFamily_of_dist_le_mul {K : ℝ} {x y : X} {r : ℝ} (h : dist x y ≤ K * r)
    (rpos : 0 < r) : closedBall y r ∈ (vitaliFamily μ K).setsAt x := by
  let R := scalingScaleOf μ (max (4 * K + 3) 3)
  simp only [vitaliFamily, VitaliFamily.enlarge, Vitali.vitaliFamily, mem_union, mem_ofPred_eq,
    isClosed_closedBall, true_and, (nonempty_ball.2 rpos).mono ball_subset_interior_closedBall,
    measurableSet_closedBall]
  /- The measure is doubling on scales smaller than `R`. Therefore, we treat differently small
    and large balls. For large balls, this follows directly from the enlargement we used in the
    definition. -/
  by_cases H : closedBall y r ⊆ closedBall x (R / 4)
  swap; · exact Or.inr H
  left
  /- For small balls, there is the difficulty that `r` could be large but still the ball could be
    small, if the annulus `{y | ε ≤ dist y x ≤ R/4}` is empty. We split between the cases `r ≤ R`
    and `r > R`, and use the doubling for the former and rough estimates for the latter. -/
  rcases le_or_gt r R with (hr | hr)
  · refine ⟨(K + 1) * r, ?_⟩
    constructor
    · apply closedBall_subset_closedBall'
      rw [dist_comm]
      linarith
    · have I1 : closedBall x (3 * ((K + 1) * r)) ⊆ closedBall y ((4 * K + 3) * r) := by
        apply closedBall_subset_closedBall'
        linarith
      have I2 : closedBall y ((4 * K + 3) * r) ⊆ closedBall y (max (4 * K + 3) 3 * r) := by
        gcongr
        exact le_max_left ..
      apply (measure_mono (I1.trans I2)).trans
      exact measure_mul_le_scalingConstantOf_mul _
        ⟨zero_lt_three.trans_le (le_max_right _ _), le_rfl⟩ hr
  · refine ⟨_, H, ?_⟩
    grw [scalingConstantOf, ← le_max_right, ENNReal.coe_one, one_mul,
      closedBall_subset_closedBall' (y := y)]
    have A : y ∈ closedBall y r := mem_closedBall_self rpos.le
    have B := mem_closedBall'.1 (H A)
    linarith

theorem tendsto_closedBall_filterAt {K : ℝ} {x : X} {ι : Type*} {l : Filter ι} (w : ι → X)
    (δ : ι → ℝ) (δlim : Tendsto δ l (𝓝[>] 0)) (xmem : ∀ᶠ j in l, x ∈ closedBall (w j) (K * δ j)) :
    Tendsto (fun j => closedBall (w j) (δ j)) l ((vitaliFamily μ K).filterAt x) := by
  refine (vitaliFamily μ K).tendsto_filterAt_iff.mpr ⟨?_, fun ε hε => ?_⟩
  · filter_upwards [xmem, δlim self_mem_nhdsWithin] with j hj h'j
    exact closedBall_mem_vitaliFamily_of_dist_le_mul μ hj h'j
  · rcases l.eq_or_neBot with rfl | h
    · simp
    have hK : 0 ≤ K := by
      rcases (xmem.and (δlim self_mem_nhdsWithin)).exists with ⟨j, hj, h'j⟩
      have : 0 ≤ K * δ j := nonempty_closedBall.1 ⟨x, hj⟩
      exact (mul_nonneg_iff_left_nonneg_of_pos (mem_Ioi.1 h'j)).1 this
    have δpos := eventually_mem_of_tendsto_nhdsWithin δlim
    replace δlim := tendsto_nhds_of_tendsto_nhdsWithin δlim
    replace hK : 0 < K + 1 := by linarith
    apply (((Metric.tendsto_nhds.mp δlim _ (div_pos hε hK)).and δpos).and xmem).mono
    rintro j ⟨⟨hjε, hj₀ : 0 < δ j⟩, hx⟩ y hy
    replace hjε : (K + 1) * δ j < ε := by
      simpa [abs_eq_self.mpr hj₀.le] using (lt_div_iff₀' hK).mp hjε
    simp only [mem_closedBall] at hx hy ⊢
    linarith [dist_triangle_right y x (w j)]

/-- For a uniformly locally doubling measure and any `K`,
small closed balls `closedBall (w j) (δ j)` such that `x ∈ closedBall (w j) (K * δ j)`
belong to the family `VitaliFilterFamily.vitali μ` at `x`.

In contrast to `IsUnifLocDoublingMeasure.vitaliFamily`, the family does not depend on `K`. -/
theorem tendsto_closedBall_filterAt_vitali {K : ℝ} {x : X} {ι : Type*} {l : Filter ι} (w : ι → X)
    (δ : ι → ℝ) (δlim : Tendsto δ l (𝓝[>] 0)) (xmem : ∀ᶠ j in l, x ∈ closedBall (w j) (K * δ j)) :
    Tendsto (fun j ↦ closedBall (w j) (δ j)) l ((VitaliFilterFamily.vitali μ).filterAt x) := by
  have δpos : ∀ᶠ j in l, 0 < δ j := δlim.eventually self_mem_nhdsWithin
  have δlim₀ : Tendsto δ l (𝓝 0) := tendsto_nhds_of_tendsto_nhdsWithin δlim
  rw [VitaliFilterFamily.filterAt_vitali]
  refine Tendsto.mono_right ?_ (le_iSup _ (scalingConstantOf μ (max (4 * K + 3) 3)))
  refine tendsto_inf.2 ⟨nhds_basis_closedBall.smallSets.tendsto_right_iff.2 fun ε hε ↦ ?_,
    tendsto_principal.2 ?_⟩
  · have hlim : Tendsto (fun j ↦ (K + 1) * δ j) l (𝓝 0) := by
      simpa using δlim₀.const_mul (K + 1)
    filter_upwards [xmem, hlim.eventually_lt_const hε] with j hx hj
    refine closedBall_subset_closedBall' ?_
    rw [mem_closedBall'] at hx
    linarith
  · filter_upwards [xmem, δpos,
      δlim₀.eventually_lt_const (scalingScaleOf_pos μ (max (4 * K + 3) 3))] with j hx hj₀ hj
    rw [mem_closedBall] at hx
    refine ⟨isClosed_closedBall, (nonempty_ball.2 hj₀).mono ball_subset_interior_closedBall,
      (K + 1) * δ j, closedBall_subset_closedBall' ?_, ?_⟩
    · rw [dist_comm]
      linarith
    · calc μ (closedBall x (3 * ((K + 1) * δ j)))
        _ ≤ μ (closedBall (w j) (max (4 * K + 3) 3 * δ j)) := by
          gcongr
          refine closedBall_subset_closedBall' ?_
          grw [← le_max_left]
          linarith
        _ ≤ _ := measure_mul_le_scalingConstantOf_mul _
          ⟨zero_lt_three.trans_le (le_max_right _ _), le_rfl⟩ hj.le

end

section Applications

variable [SecondCountableTopology X] [BorelSpace X] [IsLocallyFiniteMeasure μ] {E : Type*}
  [NormedAddCommGroup E]

/-- A version of *Lebesgue's density theorem* for a sequence of closed balls whose centers are
not required to be fixed.

See also `Besicovitch.ae_tendsto_measure_inter_div`. -/
theorem ae_tendsto_measure_inter_div (S : Set X) (K : ℝ) : ∀ᵐ x ∂μ.restrict S,
    ∀ {ι : Type*} {l : Filter ι} (w : ι → X) (δ : ι → ℝ) (_ : Tendsto δ l (𝓝[>] 0))
      (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (K * δ j)),
      Tendsto (fun j => μ (S ∩ closedBall (w j) (δ j)) / μ (closedBall (w j) (δ j))) l (𝓝 1) := by
  filter_upwards [(vitaliFamily μ K).ae_tendsto_measure_inter_div S] with x hx ι l w δ δlim
    xmem using hx.comp (tendsto_closedBall_filterAt μ _ _ δlim xmem)

/-- A version of *Lebesgue differentiation theorem* for a sequence of closed balls whose
centers are not required to be fixed. -/
theorem ae_tendsto_average_norm_sub {f : X → E} (hf : LocallyIntegrable f μ) (K : ℝ) : ∀ᵐ x ∂μ,
    ∀ {ι : Type*} {l : Filter ι} (w : ι → X) (δ : ι → ℝ) (_ : Tendsto δ l (𝓝[>] 0))
      (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (K * δ j)),
      Tendsto (fun j => ⨍ y in closedBall (w j) (δ j), ‖f y - f x‖ ∂μ) l (𝓝 0) := by
  filter_upwards [(vitaliFamily μ K).ae_tendsto_average_norm_sub hf] with x hx ι l w δ δlim
    xmem using hx.comp (tendsto_closedBall_filterAt μ _ _ δlim xmem)

/-- A version of *Lebesgue differentiation theorem* for a sequence of closed balls whose
centers are not required to be fixed. -/
theorem ae_tendsto_average [NormedSpace ℝ E] [CompleteSpace E]
    {f : X → E} (hf : LocallyIntegrable f μ) (K : ℝ) : ∀ᵐ x ∂μ,
      ∀ {ι : Type*} {l : Filter ι} (w : ι → X) (δ : ι → ℝ) (_ : Tendsto δ l (𝓝[>] 0))
        (_ : ∀ᶠ j in l, x ∈ closedBall (w j) (K * δ j)),
        Tendsto (fun j => ⨍ y in closedBall (w j) (δ j), f y ∂μ) l (𝓝 (f x)) := by
  filter_upwards [(vitaliFamily μ K).ae_tendsto_average hf] with x hx ι l w δ δlim xmem using
    hx.comp (tendsto_closedBall_filterAt μ _ _ δlim xmem)

end Applications

end IsUnifLocDoublingMeasure
