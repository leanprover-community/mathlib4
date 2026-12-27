/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.MeasureTheory.Constructions.BorelSpace.Metrizable
public import Mathlib.Topology.MetricSpace.Polish

/-!
# Kuratowski–Ryll-Nardzewski measurable selection theorem

This file defines Effros (weak) measurability for set-valued maps `F : Ω → Set α` and proves the
Kuratowski–Ryll-Nardzewski measurable selection theorem on complete separable metric Borel spaces
and on Polish Borel spaces, together with a direct minimizer-selection corollary for lower
semicontinuous objectives on nonempty compact sets.

## Main definitions

* `MeasureTheory.EffrosMeasurable F`: A set-valued map `F : Ω → Set α` is Effros measurable
  (weakly measurable) if `{ω | (F ω ∩ U).Nonempty}` is measurable for every open set `U ⊆ α`.

## Main results

* `MeasureTheory.exists_measurable_selection_of_complete`: On a complete separable metric Borel
  space, every Effros measurable set-valued map with nonempty closed values admits a Borel
  measurable selector.
* `MeasureTheory.exists_measurable_selection`: On a Polish Borel space, every Effros measurable
  set-valued map with nonempty closed values admits a Borel measurable selector (Kuratowski and
  Ryll-Nardzewski, 1965).
* `LowerSemicontinuousOn.isCompact_setOf_isMinOn`: The set of minimizers of a lower semicontinuous
  function on a compact set is compact.
* `MeasureTheory.exists_measurable_selection_isMinOn`: Direct corollary of
  Kuratowski–Ryll-Nardzewski yielding a Borel measurable minimizer selector when the argmin
  set-valued map is Effros measurable.

## References

* {cite "kuratowski1965"}[K. Kuratowski and C. Ryll-Nardzewski, _A general theorem on selectors_]
-/

@[expose] public section

open Filter TopologicalSpace
open scoped Topology

namespace MeasureTheory

section EffrosMeasurable

/-- A set-valued map `F : Ω → Set α` is Effros measurable (weakly measurable) if for every open
set `U ⊆ α`, the hit set `{ω | (F ω ∩ U).Nonempty}` is measurable. -/
def EffrosMeasurable {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    (F : Ω → Set α) : Prop :=
  ∀ U : Set α, IsOpen U → MeasurableSet {ω | (F ω ∩ U).Nonempty}

/-- Every constant set-valued map is Effros measurable. -/
lemma effrosMeasurable_const {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    (s : Set α) : EffrosMeasurable (fun _ : Ω ↦ s) := fun U _ ↦
  MeasurableSet.const (s ∩ U).Nonempty

/-- Intersecting an Effros measurable set-valued map with a fixed open set preserves Effros
measurability. -/
lemma EffrosMeasurable.inter_open {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    {F : Ω → Set α} (hF : EffrosMeasurable F) {V : Set α} (hV : IsOpen V) :
    EffrosMeasurable (fun ω ↦ F ω ∩ V) := fun U hU ↦ by
  have h : {ω | (F ω ∩ V ∩ U).Nonempty} = {ω | (F ω ∩ (V ∩ U)).Nonempty} := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.inter_assoc]
  rw [h]
  exact hF (V ∩ U) (hV.inter hU)

/-- If `F` is Effros measurable, then for every open ball `Metric.ball x r`, the hit set
`{ω | (F ω ∩ Metric.ball x r).Nonempty}` is measurable. -/
lemma EffrosMeasurable.measurableSet_inter_ball
    {Ω α : Type*} [MeasurableSpace Ω] [PseudoMetricSpace α]
    {F : Ω → Set α} (hF : EffrosMeasurable F) (x : α) (r : ℝ) :
    MeasurableSet {ω | (F ω ∩ Metric.ball x r).Nonempty} :=
  hF _ Metric.isOpen_ball

/-- A measurable function into a topological space with measurable open sets induces an Effros
measurable singleton-valued map `ω ↦ {f ω}`. -/
lemma _root_.Measurable.effrosMeasurable_singleton
    {Ω α : Type*} [MeasurableSpace Ω] [TopologicalSpace α]
    [MeasurableSpace α] [OpensMeasurableSpace α]
    {f : Ω → α} (hf : Measurable f) :
    EffrosMeasurable (fun ω ↦ ({f ω} : Set α)) := fun U hU ↦ by
  have h : {ω | ({f ω} ∩ U).Nonempty} = f ⁻¹' U := by
    ext ω
    simp only [Set.mem_ofPred_eq, Set.singleton_inter_nonempty, Set.mem_preimage]
  rw [h]
  exact hf hU.measurableSet

end EffrosMeasurable

section KuratowskiRyllNardzewski

/-- **Kuratowski–Ryll-Nardzewski measurable selection theorem** on a complete separable metric
Borel space: every Effros measurable set-valued map with nonempty closed values admits a Borel
measurable selector. -/
theorem exists_measurable_selection_of_complete
    {Ω α : Type*} [MeasurableSpace Ω]
    [MetricSpace α] [CompleteSpace α] [SeparableSpace α]
    [MeasurableSpace α] [BorelSpace α]
    {F : Ω → Set α} (hne : ∀ ω, (F ω).Nonempty) (hclosed : ∀ ω, IsClosed (F ω))
    (hmeas : EffrosMeasurable F) :
    ∃ f : Ω → α, Measurable f ∧ ∀ ω, f ω ∈ F ω := by
  rcases isEmpty_or_nonempty Ω with hΩ | hΩ
  · exact ⟨isEmptyElim, measurable_of_empty _, isEmptyElim⟩
  classical
  obtain ⟨ω₀⟩ := hΩ
  obtain ⟨a₀, _⟩ := hne ω₀
  have : Nonempty α := ⟨a₀⟩
  obtain ⟨d, hd⟩ := exists_dense_seq α
  let r : ℕ → ℝ := fun n ↦ (1 / 2 : ℝ) ^ n
  have hhalf_pos : (0 : ℝ) < 1 / 2 := by norm_num
  have hhalf_lt : (1 / 2 : ℝ) < 1 := by norm_num
  have hr_pos (n : ℕ) : 0 < r n := pow_pos hhalf_pos n
  have h_ex0 (ω : Ω) : ∃ k, (F ω ∩ Metric.ball (d k) (r 0)).Nonempty := by
    obtain ⟨y, hy⟩ := hne ω
    obtain ⟨k, hk⟩ := hd.exists_dist_lt y (hr_pos 0)
    exact ⟨k, y, hy, hk⟩
  have h_ex_step (n : ℕ) (ω : Ω) (m : ℕ)
      (hm : (F ω ∩ Metric.ball (d m) (r n)).Nonempty) :
      ∃ k, (F ω ∩ (Metric.ball (d m) (r n) ∩ Metric.ball (d k) (r (n + 1)))).Nonempty := by
    obtain ⟨y, hyF, hym⟩ := hm
    obtain ⟨k, hk⟩ := hd.exists_dist_lt y (hr_pos (n + 1))
    exact ⟨k, y, hyF, hym, hk⟩
  let idx0 : Ω → ℕ := fun ω ↦
    if h : ∃ k, (F ω ∩ Metric.ball (d k) (r 0)).Nonempty then Nat.find h else 0
  let step : ℕ → Ω → ℕ → ℕ := fun n ω m ↦
    if h : ∃ k, (F ω ∩ (Metric.ball (d m) (r n) ∩ Metric.ball (d k) (r (n + 1)))).Nonempty then
      Nat.find h
    else 0
  let idx : ℕ → Ω → ℕ :=
    Nat.rec (motive := fun _ ↦ Ω → ℕ) idx0 (fun n prev ω ↦ step n ω (prev ω))
  have h_ball (n : ℕ) (ω : Ω) : (F ω ∩ Metric.ball (d (idx n ω)) (r n)).Nonempty := by
    induction n with
    | zero =>
      have h0 : idx 0 ω = Nat.find (h_ex0 ω) := dite_eq_left (h_ex0 ω)
      rw [h0]
      exact Nat.find_spec (h_ex0 ω)
    | succ n ih =>
      have hex := h_ex_step n ω (idx n ω) ih
      have hsucc : idx (n + 1) ω = Nat.find hex := dite_eq_left hex
      rw [hsucc]
      obtain ⟨y, hyF, _, hy1⟩ := Nat.find_spec hex
      exact ⟨y, hyF, hy1⟩
  have h_inter (n : ℕ) (ω : Ω) :
      (F ω ∩ (Metric.ball (d (idx n ω)) (r n) ∩
        Metric.ball (d (idx (n + 1) ω)) (r (n + 1)))).Nonempty := by
    have hex := h_ex_step n ω (idx n ω) (h_ball n ω)
    have hsucc : idx (n + 1) ω = Nat.find hex := dite_eq_left hex
    rw [hsucc]
    exact Nat.find_spec hex
  have h_dist (n : ℕ) (ω : Ω) :
      dist (d (idx n ω)) (d (idx (n + 1) ω)) ≤ 2 * (1 / 2 : ℝ) ^ n := by
    obtain ⟨y, _, hy0, hy1⟩ := h_inter n ω
    rw [Metric.mem_ball] at hy0 hy1
    have htri : dist (d (idx n ω)) (d (idx (n + 1) ω)) ≤ r n + r (n + 1) := by
      calc dist (d (idx n ω)) (d (idx (n + 1) ω))
          ≤ dist (d (idx n ω)) y + dist y (d (idx (n + 1) ω)) := dist_triangle _ _ _
        _ = dist y (d (idx n ω)) + dist y (d (idx (n + 1) ω)) := by
            rw [dist_comm (d (idx n ω)) y]
        _ ≤ r n + r (n + 1) := add_le_add hy0.le hy1.le
    have hnn : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ n := pow_nonneg hhalf_pos.le n
    have hle : (1 / 2 : ℝ) ^ (n + 1) ≤ (1 / 2 : ℝ) ^ n := by
      rw [pow_succ]
      exact mul_le_of_le_one_right hnn hhalf_lt.le
    have hsum : r n + r (n + 1) ≤ 2 * (1 / 2 : ℝ) ^ n := by
      change (1 / 2 : ℝ) ^ n + (1 / 2 : ℝ) ^ (n + 1) ≤ 2 * (1 / 2 : ℝ) ^ n
      linarith
    exact htri.trans hsum
  have h_idx_meas (n : ℕ) : ∀ k, MeasurableSet {ω | idx n ω = k} := by
    induction n with
    | zero =>
      intro k
      let A : ℕ → Set Ω := fun j ↦ {ω | (F ω ∩ Metric.ball (d j) (r 0)).Nonempty}
      have hA (j : ℕ) : MeasurableSet (A j) := hmeas.measurableSet_inter_ball (d j) (r 0)
      have heq : {ω | idx 0 ω = k} = A k \ ⋃ (j : ℕ) (_ : j < k), A j := by
        ext ω
        have h0 : idx 0 ω = Nat.find (h_ex0 ω) := dite_eq_left (h_ex0 ω)
        simp only [Set.mem_ofPred_eq, h0, Nat.find_eq_iff, Set.mem_sdiff, Set.mem_iUnion,
          exists_prop, not_exists, not_and, A]
      rw [heq]
      exact (hA k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hA j)
    | succ n ih =>
      intro k
      let B : ℕ → ℕ → Set Ω := fun m j ↦
        {ω | (F ω ∩ (Metric.ball (d m) (r n) ∩ Metric.ball (d j) (r (n + 1)))).Nonempty}
      have hB (m j : ℕ) : MeasurableSet (B m j) :=
        hmeas _ (Metric.isOpen_ball.inter Metric.isOpen_ball)
      have heq : {ω | idx (n + 1) ω = k} =
          ⋃ m : ℕ, {ω | idx n ω = m} ∩ (B m k \ ⋃ (j : ℕ) (_ : j < k), B m j) := by
        ext ω
        simp only [Set.mem_ofPred_eq, Set.mem_iUnion, Set.mem_inter_iff, Set.mem_sdiff,
          exists_prop, not_exists, not_and]
        constructor
        · intro hk
          refine ⟨idx n ω, rfl, ?_⟩
          have hex := h_ex_step n ω (idx n ω) (h_ball n ω)
          have hsucc : idx (n + 1) ω = Nat.find hex := dite_eq_left hex
          rw [hsucc, Nat.find_eq_iff] at hk
          exact hk
        · rintro ⟨m, hm, hmk, hmin⟩
          have hex : ∃ j,
              (F ω ∩ (Metric.ball (d m) (r n) ∩ Metric.ball (d j) (r (n + 1)))).Nonempty :=
            ⟨k, hmk⟩
          have hsucc : idx (n + 1) ω = Nat.find hex := by
            change step n ω (idx n ω) = Nat.find hex
            rw [hm]
            exact dite_eq_left hex
          rw [hsucc, Nat.find_eq_iff]
          exact ⟨hmk, hmin⟩
      rw [heq]
      refine MeasurableSet.iUnion fun m ↦ (ih m).inter ?_
      exact (hB m k).diff (MeasurableSet.biUnion (Set.to_countable _) fun j _ ↦ hB m j)
  have h_approx_meas (n : ℕ) : Measurable (fun ω ↦ d (idx n ω)) := by
    intro s _
    have hpre : (fun ω ↦ d (idx n ω)) ⁻¹' s =
        ⋃ (k : ℕ) (_ : d k ∈ s), {ω | idx n ω = k} := by
      ext ω
      simp only [Set.mem_preimage, Set.mem_iUnion, Set.mem_ofPred_eq, exists_prop]
      exact ⟨fun h ↦ ⟨idx n ω, h, rfl⟩, fun ⟨k, hk, heq⟩ ↦ by rw [heq]; exact hk⟩
    rw [hpre]
    exact MeasurableSet.biUnion (Set.to_countable _) fun k _ ↦ h_idx_meas n k
  have h_cauchy (ω : Ω) : CauchySeq (fun n ↦ d (idx n ω)) :=
    cauchySeq_of_le_geometric (1 / 2) 2 hhalf_lt fun n ↦ h_dist n ω
  let f : Ω → α := fun ω ↦ limUnder atTop (fun n ↦ d (idx n ω))
  have h_tendsto (ω : Ω) : Tendsto (fun n ↦ d (idx n ω)) atTop (𝓝 (f ω)) :=
    tendsto_nhds_limUnder (cauchySeq_tendsto_of_complete (h_cauchy ω))
  refine ⟨f, measurable_of_tendsto_metrizable h_approx_meas (tendsto_pi_nhds.mpr h_tendsto),
    fun ω ↦ ?_⟩
  choose y hyF hyb using fun n ↦ h_ball n ω
  have hy_tendsto : Tendsto y atTop (𝓝 (f ω)) := by
    rw [tendsto_iff_dist_tendsto_zero]
    have h_le (n : ℕ) : dist (y n) (f ω) ≤ r n + dist (d (idx n ω)) (f ω) := by
      have h1 : dist (y n) (d (idx n ω)) < r n := Metric.mem_ball.mp (hyb n)
      exact (dist_triangle (y n) (d (idx n ω)) (f ω)).trans (add_le_add h1.le le_rfl)
    have h_rhs : Tendsto (fun n ↦ r n + dist (d (idx n ω)) (f ω)) atTop (𝓝 0) := by
      have hr0 : Tendsto r atTop (𝓝 0) :=
        tendsto_pow_atTop_nhds_zero_of_lt_one hhalf_pos.le hhalf_lt
      have hd0 : Tendsto (fun n ↦ dist (d (idx n ω)) (f ω)) atTop (𝓝 0) :=
        tendsto_iff_dist_tendsto_zero.mp (h_tendsto ω)
      rw [← add_zero (0 : ℝ)]
      exact hr0.add hd0
    exact squeeze_zero (fun _ ↦ dist_nonneg) h_le h_rhs
  exact (hclosed ω).mem_of_tendsto hy_tendsto (Eventually.of_forall hyF)

/-- **Kuratowski–Ryll-Nardzewski measurable selection theorem** on a Polish Borel space: every
weakly measurable set-valued map with nonempty closed values admits a Borel measurable
selector. -/
theorem exists_measurable_selection
    {Ω α : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    {F : Ω → Set α} (hne : ∀ ω, (F ω).Nonempty) (hclosed : ∀ ω, IsClosed (F ω))
    (hmeas : EffrosMeasurable F) :
    ∃ f : Ω → α, Measurable f ∧ ∀ ω, f ω ∈ F ω := by
  let := upgradeIsCompletelyMetrizable α
  exact exists_measurable_selection_of_complete hne hclosed hmeas

end KuratowskiRyllNardzewski

section MeasurableArgmin

/-- The set of minimizers of a lower semicontinuous function on a compact set is compact. -/
lemma _root_.LowerSemicontinuousOn.isCompact_setOf_isMinOn
    {α β : Type*} [TopologicalSpace α] [LinearOrder β]
    {s : Set α} {g : α → β} (hg : LowerSemicontinuousOn g s) (hs : IsCompact s) :
    IsCompact {x ∈ s | IsMinOn g s x} := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · rw [Set.sep_empty]
    exact isCompact_empty
  · obtain ⟨x₀, hx₀, hmin⟩ := hg.exists_isMinOn hne hs
    rw [isMinOn_iff] at hmin
    have heq : {x ∈ s | IsMinOn g s x} = s ∩ g ⁻¹' Set.Iic (g x₀) := by
      ext x
      simp only [Set.mem_sep_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_Iic, isMinOn_iff]
      exact ⟨fun ⟨hxs, hx⟩ ↦ ⟨hxs, hx x₀ hx₀⟩,
        fun ⟨hxs, hx⟩ ↦ ⟨hxs, fun y hy ↦ hx.trans (hmin y hy)⟩⟩
    rw [heq]
    exact hg.isCompact_inter_preimage_Iic hs (g x₀)

/-- Direct corollary of Kuratowski–Ryll-Nardzewski for minimizers on a Polish Borel space: if
`C : Ω → Set α` has nonempty compact values, `g ω` is lower semicontinuous on `C ω` for each `ω`,
and the argmin multifunction `ω ↦ {x ∈ C ω | IsMinOn (g ω) (C ω) x}` is Effros measurable, then
there exists a Borel measurable selector `f : Ω → α` attaining the minimum of `g ω` on `C ω` for
every `ω`. -/
theorem exists_measurable_selection_isMinOn
    {Ω α β : Type*} [MeasurableSpace Ω]
    [TopologicalSpace α] [PolishSpace α] [MeasurableSpace α] [BorelSpace α]
    [LinearOrder β]
    {C : Ω → Set α} {g : Ω → α → β}
    (hne : ∀ ω, (C ω).Nonempty)
    (hcompact : ∀ ω, IsCompact (C ω))
    (hg : ∀ ω, LowerSemicontinuousOn (g ω) (C ω))
    (hmeas : EffrosMeasurable fun ω ↦ {x ∈ C ω | IsMinOn (g ω) (C ω) x}) :
    ∃ f : Ω → α, Measurable f ∧ ∀ ω, f ω ∈ C ω ∧ IsMinOn (g ω) (C ω) (f ω) := by
  have hne_arg (ω : Ω) : {x ∈ C ω | IsMinOn (g ω) (C ω) x}.Nonempty := by
    obtain ⟨x, hx, hmin⟩ := (hg ω).exists_isMinOn (hne ω) (hcompact ω)
    exact ⟨x, hx, hmin⟩
  have hcl_arg (ω : Ω) : IsClosed {x ∈ C ω | IsMinOn (g ω) (C ω) x} :=
    ((hg ω).isCompact_setOf_isMinOn (hcompact ω)).isClosed
  exact exists_measurable_selection hne_arg hcl_arg hmeas

end MeasurableArgmin

end MeasureTheory
