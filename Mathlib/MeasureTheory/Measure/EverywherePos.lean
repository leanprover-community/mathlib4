/-
Copyright (c) 2024 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.MeasureTheory.Group.Measure
public import Mathlib.SetTheory.Cardinal.Continuum

import Mathlib.Topology.Metrizable.ContinuousMap
import Mathlib.Topology.UrysohnsLemma

/-!
# Everywhere positive sets in measure spaces

A set `s` in a topological space with a measure `μ` is _everywhere positive_ (also called
_self-supporting_) if any neighborhood `n` of any point of `s` satisfies `μ (s ∩ n) > 0`.

## Main definitions and results

* `μ.IsEverywherePos s` registers that, for any point in `s`, all its neighborhoods have positive
  measure inside `s`.
* `μ.everywherePosSubset s` is the subset of `s` made of those points all of whose neighborhoods
  have positive measure inside `s`.
* `everywherePosSubset_ae_eq` shows that `s` and `μ.everywherePosSubset s` coincide almost
  everywhere if `μ` is inner regular and `s` is measurable.
* `isEverywherePos_everywherePosSubset` shows that `μ.everywherePosSubset s` satisfies the property
  `μ.IsEverywherePos` if `μ` is inner regular and `s` is measurable.

The latter two statements have also versions when `μ` is inner regular for finite measure sets,
assuming additionally that `s` has finite measure.

* `IsEverywherePos.IsGδ` proves that an everywhere positive compact closed set is a Gδ set,
  in a topological group with a left-invariant measure. This is a nontrivial statement, used
  crucially in the study of the uniqueness of Haar measures.
* `innerRegularWRT_preimage_one_hasCompactSupport_measure_ne_top`: for a Haar measure, any
  finite measure set can be approximated from inside by level sets of continuous
  compactly supported functions. This property is also known as completion-regularity of Haar
  measures.
* `exists_normal_subgroup_card_quotient_le_continuum`: in a σ-compact locally compact group, a null
  set is contained in a null set invariant under a normal subgroup of index at most continuum.
-/

@[expose] public section

open scoped Topology ENNReal NNReal
open Set Filter

namespace MeasureTheory.Measure

variable {X : Type*} [TopologicalSpace X] [MeasurableSpace X]

/-- A set `s` is _everywhere positive_ (also called _self-supporting_) with respect to a
measure `μ` if it has positive measure around each of its points, i.e., if all neighborhoods `n`
of points of `s` satisfy `μ (s ∩ n) > 0`. -/
def IsEverywherePos (μ : Measure X) (s : Set X) : Prop :=
  ∀ x ∈ s, ∀ n ∈ 𝓝[s] x, 0 < μ n

/-- The everywhere positive subset of a set is the subset made of those points all of whose
neighborhoods have positive measure inside the set. -/
def everywherePosSubset (μ : Measure X) (s : Set X) : Set X :=
  {x | x ∈ s ∧ ∀ n ∈ 𝓝[s] x, 0 < μ n}

lemma everywherePosSubset_subset (μ : Measure X) (s : Set X) : μ.everywherePosSubset s ⊆ s :=
  fun _x hx ↦ hx.1

/-- The everywhere positive subset of a set is obtained by removing an open set. -/
lemma exists_isOpen_everywherePosSubset_eq_sdiff (μ : Measure X) (s : Set X) :
    ∃ u, IsOpen u ∧ μ.everywherePosSubset s = s \ u := by
  refine ⟨{x | ∃ n ∈ 𝓝[s] x, μ n = 0}, ?_, by ext x; simp [everywherePosSubset, pos_iff_ne_zero]⟩
  rw [isOpen_iff_mem_nhds]
  intro x ⟨n, ns, hx⟩
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.1 ns with ⟨v, vx, hv⟩
  rcases mem_nhds_iff.1 vx with ⟨w, wv, w_open, xw⟩
  have A : w ⊆ {x | ∃ n ∈ 𝓝[s] x, μ n = 0} := by
    intro y yw
    refine ⟨s ∩ w, inter_mem_nhdsWithin _ (w_open.mem_nhds yw), measure_mono_null ?_ hx⟩
    rw [inter_comm]
    exact (inter_subset_inter_left _ wv).trans hv
  have B : w ∈ 𝓝 x := w_open.mem_nhds xw
  exact mem_of_superset B A

@[deprecated (since := "2026-06-03")]
alias exists_isOpen_everywherePosSubset_eq_diff := exists_isOpen_everywherePosSubset_eq_sdiff

variable {μ ν : Measure X} {s k : Set X}

protected lemma _root_.MeasurableSet.everywherePosSubset [OpensMeasurableSpace X]
    (hs : MeasurableSet s) :
    MeasurableSet (μ.everywherePosSubset s) := by
  rcases exists_isOpen_everywherePosSubset_eq_sdiff μ s with ⟨u, u_open, hu⟩
  rw [hu]
  exact hs.diff u_open.measurableSet

protected lemma _root_.IsClosed.everywherePosSubset (hs : IsClosed s) :
    IsClosed (μ.everywherePosSubset s) := by
  rcases exists_isOpen_everywherePosSubset_eq_sdiff μ s with ⟨u, u_open, hu⟩
  rw [hu]
  exact hs.sdiff u_open

protected lemma _root_.IsCompact.everywherePosSubset (hs : IsCompact s) :
    IsCompact (μ.everywherePosSubset s) := by
  rcases exists_isOpen_everywherePosSubset_eq_sdiff μ s with ⟨u, u_open, hu⟩
  rw [hu]
  exact hs.diff u_open

/-- Any compact set contained in `s \ μ.everywherePosSubset s` has zero measure. -/
lemma measure_eq_zero_of_subset_sdiff_everywherePosSubset
    (hk : IsCompact k) (h'k : k ⊆ s \ μ.everywherePosSubset s) : μ k = 0 := by
  apply hk.induction_on (p := fun t ↦ μ t = 0)
  · exact measure_empty
  · exact fun s t hst ht ↦ measure_mono_null hst ht
  · exact fun s t hs ht ↦ measure_union_null hs ht
  · intro x hx
    obtain ⟨u, ux, hu⟩ : ∃ u ∈ 𝓝[s] x, μ u = 0 := by
      simpa [everywherePosSubset, (h'k hx).1] using (h'k hx).2
    exact ⟨u, nhdsWithin_mono x (h'k.trans sdiff_subset) ux, hu⟩

/-- In a space with an inner regular measure, any measurable set coincides almost everywhere with
its everywhere positive subset. -/
lemma everywherePosSubset_ae_eq [OpensMeasurableSpace X] [InnerRegular μ] (hs : MeasurableSet s) :
    μ.everywherePosSubset s =ᵐ[μ] s := by
  simp only [ae_eq_set, sdiff_eq_empty.mpr (everywherePosSubset_subset μ s), measure_empty,
    true_and, (hs.diff hs.everywherePosSubset).measure_eq_iSup_isCompact, ENNReal.iSup_eq_zero]
  intro k hk h'k
  exact measure_eq_zero_of_subset_sdiff_everywherePosSubset h'k hk

/-- In a space with an inner regular measure for finite measure sets, any measurable set of finite
measure coincides almost everywhere with its everywhere positive subset. -/
lemma everywherePosSubset_ae_eq_of_measure_ne_top
    [OpensMeasurableSpace X] [InnerRegularCompactLTTop μ] (hs : MeasurableSet s) (h's : μ s ≠ ∞) :
    μ.everywherePosSubset s =ᵐ[μ] s := by
  have A : μ (s \ μ.everywherePosSubset s) ≠ ∞ :=
    ((measure_mono sdiff_subset).trans_lt h's.lt_top).ne
  simp only [ae_eq_set, sdiff_eq_empty.mpr (everywherePosSubset_subset μ s), measure_empty,
    true_and, (hs.diff hs.everywherePosSubset).measure_eq_iSup_isCompact_of_ne_top A,
    ENNReal.iSup_eq_zero]
  intro k hk h'k
  exact measure_eq_zero_of_subset_sdiff_everywherePosSubset h'k hk

/-- In a space with an inner regular measure, the everywhere positive subset of a measurable set
is itself everywhere positive. This is not obvious as `μ.everywherePosSubset s` is defined as
the points whose neighborhoods intersect `s` along positive measure subsets, but this does not
say they also intersect `μ.everywherePosSubset s` along positive measure subsets. -/
lemma isEverywherePos_everywherePosSubset
    [OpensMeasurableSpace X] [InnerRegular μ] (hs : MeasurableSet s) :
    μ.IsEverywherePos (μ.everywherePosSubset s) := by
  intro x hx n hn
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hn with ⟨u, u_mem, hu⟩
  have A : 0 < μ (u ∩ s) := by
    have : u ∩ s ∈ 𝓝[s] x := by rw [inter_comm]; exact inter_mem_nhdsWithin s u_mem
    exact hx.2 _ this
  have B : u ∩ μ.everywherePosSubset s =ᵐ[μ] u ∩ s :=
    .inter .rfl (everywherePosSubset_ae_eq hs)
  rw [← B.measure_eq] at A
  exact A.trans_le (measure_mono hu)

/-- In a space with an inner regular measure for finite measure sets, the everywhere positive subset
of a measurable set of finite measure is itself everywhere positive. This is not obvious as
`μ.everywherePosSubset s` is defined as the points whose neighborhoods intersect `s` along positive
measure subsets, but this does not say they also intersect `μ.everywherePosSubset s` along positive
measure subsets. -/
lemma isEverywherePos_everywherePosSubset_of_measure_ne_top
    [OpensMeasurableSpace X] [InnerRegularCompactLTTop μ] (hs : MeasurableSet s) (h's : μ s ≠ ∞) :
    μ.IsEverywherePos (μ.everywherePosSubset s) := by
  intro x hx n hn
  rcases mem_nhdsWithin_iff_exists_mem_nhds_inter.1 hn with ⟨u, u_mem, hu⟩
  have A : 0 < μ (u ∩ s) := by
    have : u ∩ s ∈ 𝓝[s] x := by rw [inter_comm]; exact inter_mem_nhdsWithin s u_mem
    exact hx.2 _ this
  have B : u ∩ μ.everywherePosSubset s =ᵐ[μ] u ∩ s :=
    .inter .rfl (everywherePosSubset_ae_eq_of_measure_ne_top hs h's)
  rw [← B.measure_eq] at A
  exact A.trans_le (measure_mono hu)

lemma IsEverywherePos.smul_measure (hs : IsEverywherePos μ s) {c : ℝ≥0∞} (hc : c ≠ 0) :
    IsEverywherePos (c • μ) s :=
  fun x hx n hn ↦ by simpa [hc.bot_lt, hs x hx n hn] using hc.bot_lt

lemma IsEverywherePos.smul_measure_nnreal (hs : IsEverywherePos μ s) {c : ℝ≥0} (hc : c ≠ 0) :
    IsEverywherePos (c • μ) s :=
  hs.smul_measure (by simpa using hc)

/-- If two measures coincide locally, then a set which is everywhere positive for the former is
also everywhere positive for the latter. -/
lemma IsEverywherePos.of_forall_exists_nhds_eq (hs : IsEverywherePos μ s)
    (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ u ⊆ t, ν u = μ u) : IsEverywherePos ν s := by
  intro x hx n hn
  rcases h x hx with ⟨t, t_mem, ht⟩
  grw [← inter_subset_left (s := n)]
  rw [ht (n ∩ t) inter_subset_right]
  exact hs x hx _ (inter_mem hn (mem_nhdsWithin_of_mem_nhds t_mem))

/-- If two measures coincide locally, then a set is everywhere positive for the former iff it is
everywhere positive for the latter. -/
lemma isEverywherePos_iff_of_forall_exists_nhds_eq (h : ∀ x ∈ s, ∃ t ∈ 𝓝 x, ∀ u ⊆ t, ν u = μ u) :
    IsEverywherePos ν s ↔ IsEverywherePos μ s := by
  refine ⟨fun H ↦ H.of_forall_exists_nhds_eq ?_, fun H ↦ H.of_forall_exists_nhds_eq h⟩
  intro x hx
  rcases h x hx with ⟨t, ht, h't⟩
  exact ⟨t, ht, fun u hu ↦ (h't u hu).symm⟩

/-- An open set is everywhere positive for a measure which is positive on open sets. -/
lemma _root_.IsOpen.isEverywherePos [IsOpenPosMeasure μ] (hs : IsOpen s) : IsEverywherePos μ s := by
  intro x xs n hn
  rcases mem_nhdsWithin.1 hn with ⟨u, u_open, xu, hu⟩
  apply lt_of_lt_of_le _ (measure_mono hu)
  exact (u_open.inter hs).measure_pos μ ⟨x, ⟨xu, xs⟩⟩

section IsTopologicalGroup

variable {G : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [MeasurableSpace G] [BorelSpace G] {μ : Measure G}
  [IsMulLeftInvariant μ] [IsFiniteMeasureOnCompacts μ] [InnerRegularCompactLTTop μ]

open scoped Pointwise

/-- If a compact closed set is everywhere positive with respect to a left-invariant measure on a
topological group, then it is a Gδ set. This is nontrivial, as there is no second-countability or
metrizability assumption in the statement, so a general compact closed set has no reason to be
a countable intersection of open sets. -/
@[to_additive
/-- If a compact closed set is everywhere positive with respect to a left-invariant measure on a
topological additive group, then it is a Gδ set. This is nontrivial, as there is no
second-countability or metrizability assumption in the statement, so a general compact closed set
has no reason to be a countable intersection of open sets. -/]
lemma IsEverywherePos.IsGdelta_of_isMulLeftInvariant
    {k : Set G} (h : μ.IsEverywherePos k) (hk : IsCompact k) (h'k : IsClosed k) :
    IsGδ k := by
  /- Consider a decreasing sequence of open neighborhoods `Vₙ` of the identity, such that `g k \ k`
  has small measure for all `g ∈ Vₙ`. We claim that `k = ⋂ Vₙ k`, which proves
  the lemma as the sets on the right are open. The inclusion `⊆` is trivial.
  Let us show the converse. Take `x` in the intersection. For each `n`, write `x = vₙ yₙ` with
  `vₙ ∈ Vₙ` and `yₙ ∈ k`. Let `z ∈ k` be a cluster value of `yₙ`, by compactness. As multiplication
  by `vₙ = x yₙ⁻¹ ∈ Vₙ` changes the measure of `k` by very little, passing to the limit we get
  `μ (x z⁻¹ k \ k) = 0`. By invariance of the measure under `z x ⁻¹`, we get `μ (k \ z x⁻¹ k) = 0`.
  Assume `x ∉ k`. Then `z ∈ k \ z x⁻¹ k`. Even more, this set is a neighborhood of `z` within `k`
  (as `z x⁻¹ k` is closed), and it has zero measure. This contradicts the fact that `k` has
  positive measure around the point `z`. -/
  obtain ⟨u, -, u_mem, u_lim⟩ : ∃ u, StrictAnti u ∧ (∀ (n : ℕ), u n ∈ Ioo 0 1)
    ∧ Tendsto u atTop (𝓝 0) := exists_seq_strictAnti_tendsto' (zero_lt_one : (0 : ℝ≥0∞) < 1)
  have : ∀ n, ∃ (W : Set G), IsOpen W ∧ 1 ∈ W ∧ ∀ g ∈ W * W, μ ((g • k) \ k) < u n :=
    fun n ↦ exists_open_nhds_one_mul_subset
      (eventually_nhds_one_measure_smul_sdiff_lt hk h'k (u_mem n).1.ne')
  choose W W_open mem_W hW using this
  let V n := ⋂ i ∈ Finset.range n, W i
  suffices ⋂ n, V n * k ⊆ k by
    replace : k = ⋂ n, V n * k := by
      apply Subset.antisymm (subset_iInter_iff.2 (fun n ↦ ?_)) this
      exact subset_mul_right k (by simp [V, mem_W])
    rw [this]
    refine .iInter_of_isOpen fun n ↦ ?_
    exact .mul_right (isOpen_biInter_finset (fun i _hi ↦ W_open i))
  intro x hx
  choose v hv y hy hvy using mem_iInter.1 hx
  obtain ⟨z, zk, hz⟩ : ∃ z ∈ k, MapClusterPt z atTop y := hk.exists_mapClusterPt (by simp [hy])
  have A n : μ (((x * z⁻¹) • k) \ k) ≤ u n := by
    apply le_of_lt (hW _ _ ?_)
    have : W n * {z} ∈ 𝓝 z := (IsOpen.mul_right (W_open n)).mem_nhds (by simp [mem_W])
    obtain ⟨i, hi, ni⟩ : ∃ i, y i ∈ W n * {z} ∧ n < i :=
      ((hz.frequently this).and_eventually (eventually_gt_atTop n)).exists
    refine ⟨x * (y i) ⁻¹, ?_, y i * z⁻¹, by simpa using hi, by group⟩
    have I : V i ⊆ W n := iInter₂_subset n (by simp [ni])
    have J : x * (y i)⁻¹ ∈ V i := by simpa [← hvy i] using hv i
    exact I J
  have B : μ (((x * z⁻¹) • k) \ k) = 0 :=
    le_antisymm (ge_of_tendsto u_lim (Eventually.of_forall A)) bot_le
  have C : μ (k \ (z * x⁻¹) • k) = 0 := by
    have : μ ((z * x⁻¹) • (((x * z⁻¹) • k) \ k)) = 0 := by rwa [measure_smul]
    rw [← this, smul_set_sdiff, smul_smul]
    group
    simp
  by_contra H
  have : k ∩ ((z * x⁻¹) • k)ᶜ ∈ 𝓝[k] z := by
    apply inter_mem_nhdsWithin k
    apply IsOpen.mem_nhds (by simpa using h'k.smul _)
    push _ ∈ _
    contrapose H
    simpa [mem_smul_set_iff_inv_smul_mem] using H
  have : 0 < μ (k \ ((z * x⁻¹) • k)) := h z zk _ this
  exact lt_irrefl _ (C.le.trans_lt this)

/-- **Halmos' theorem: Haar measure is completion regular.** More precisely, any finite measure
set can be approximated from inside by a level set of a continuous function with compact support. -/
@[to_additive innerRegularWRT_preimage_one_hasCompactSupport_measure_ne_top_of_addGroup
/-- **Halmos' theorem: Haar measure is completion regular.** More precisely, any finite measure
set can be approximated from inside by a level set of a continuous function with compact
support. -/]
theorem innerRegularWRT_preimage_one_hasCompactSupport_measure_ne_top_of_group :
    InnerRegularWRT μ (fun s ↦ ∃ (f : G → ℝ), Continuous f ∧ HasCompactSupport f ∧ s = f ⁻¹' {1})
    (fun s ↦ MeasurableSet s ∧ μ s ≠ ∞) := by
  /- First, approximate a measurable set from inside by a compact closed set `K`. Then notice that
  the everywhere positive subset of `K` is a Gδ,
  by Lemma `IsEverywherePos.IsGdelta_of_isMulLeftInvariant`, and therefore the level set of a
  continuous compactly supported function. Moreover, it has the same measure as `K`. -/
  apply InnerRegularWRT.trans _ innerRegularWRT_isCompact_isClosed_measure_ne_top_of_group
  intro K ⟨K_comp, K_closed⟩ r hr
  let L := μ.everywherePosSubset K
  have L_comp : IsCompact L := K_comp.everywherePosSubset
  have L_closed : IsClosed L := K_closed.everywherePosSubset
  refine ⟨L, everywherePosSubset_subset μ K, ?_, ?_⟩
  · have : μ.IsEverywherePos L :=
      isEverywherePos_everywherePosSubset_of_measure_ne_top K_closed.measurableSet
      K_comp.measure_lt_top.ne
    have L_Gδ : IsGδ L := this.IsGdelta_of_isMulLeftInvariant L_comp L_closed
    obtain ⟨⟨f, f_cont⟩, Lf, -, f_comp, -⟩ : ∃ f : C(G, ℝ), L = f ⁻¹' {1} ∧ EqOn f 0 ∅
        ∧ HasCompactSupport f ∧ ∀ x, f x ∈ Icc (0 : ℝ) 1 :=
      exists_continuous_one_zero_of_isCompact_of_isGδ L_comp L_Gδ isClosed_empty
        (disjoint_empty L)
    exact ⟨f, f_cont, f_comp, Lf⟩
  · convert hr using 1
    apply measure_congr
    exact everywherePosSubset_ae_eq_of_measure_ne_top K_closed.measurableSet
      K_comp.measure_lt_top.ne

end IsTopologicalGroup

section Quotient

open Cardinal TopologicalSpace

universe u v

variable {G : Type u} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [LocallyCompactSpace G] [SigmaCompactSpace G]

/-- In a σ-compact locally compact group, `κ`-many continuous functions are invariant
under a normal subgroup of index at most `𝔠 ^ κ`. -/
@[to_additive /-- In a σ-compact locally compact group, `κ`-many continuous functions are invariant
under a normal subgroup of index at most `𝔠 ^ κ`. -/]
lemma exists_normal_subgroup_forall_mul_eq {ι : Type v} {g : ι → G → ℝ}
    (hg : ∀ i, Continuous (g i)) :
    ∃ K : Subgroup G, K.Normal ∧ lift.{v} #(G ⧸ K) ≤ 𝔠 ^ lift.{u} #ι ∧
      ∀ i, ∀ x, ∀ k ∈ K, g i (x * k) = g i x := by
  let K : Subgroup G :=
    { carrier := {k | ∀ i x y, g i (x * k * y) = g i (x * y)}
      one_mem' := by simp
      mul_mem' {a b} ha hb i x y := by
        rw [← mul_assoc, hb, ha]
      inv_mem' {a} ha i x y := by simpa using (ha i (x * a⁻¹) y).symm }
  let Φ (i : ι) : C(G, C(G × G, ℝ)) :=
    ContinuousMap.curry ⟨fun p : G × G × G ↦ g i (p.2.1 * p.1 * p.2.2), by fun_prop⟩
  have hΦK {a b : G} (h : ∀ i, Φ i a = Φ i b) : a⁻¹ * b ∈ K := by
    intro i x y
    simpa [Φ, mul_assoc] using congr($((h i).symm) (x * a⁻¹, y))
  refine ⟨K, ⟨fun k hk a i x y ↦ ?_⟩, ?_, fun i x k hk ↦ by simpa using hk i x 1⟩
  · simpa [mul_assoc] using hk i (x * a) (a⁻¹ * y)
  · have key (i : ι) : ∃ e : range (Φ i) → ℕ → Bool, Function.Injective e := by
      have hsep : IsSeparable (range (Φ i)) := by
        let := metrizableSpaceMetric C(G × G, ℝ)
        rw [← image_univ, ← iUnion_compactCovering, image_iUnion]
        exact .iUnion fun n ↦
          ((isCompact_compactCovering G n).image (Φ i).continuous).isSeparable
      have := hsep.secondCountableTopology
      let : MeasurableSpace (range (Φ i)) := borel _
      have : BorelSpace (range (Φ i)) := ⟨rfl⟩
      obtain ⟨e, -, he⟩ :=
        MeasurableSpace.measurable_injection_nat_bool_of_countablySeparated (range (Φ i))
      exact ⟨e, he⟩
    choose e he using key
    have hinj : Function.Injective
        fun (q : G ⧸ K) i ↦ e i ⟨Φ i q.out, mem_range_self _⟩ := fun p q hpq ↦ by
      have := QuotientGroup.eq.2 <| hΦK fun i ↦ congrArg Subtype.val (he i (congr_fun hpq i))
      simpa using this
    simpa using lift_mk_le_lift_mk_of_injective hinj

variable [MeasurableSpace G] [BorelSpace G]

/-- In a σ-compact locally compact group, a null set is contained in a null set invariant under a
normal subgroup of index at most continuum. -/
@[to_additive /-- In a σ-compact locally compact additive group, a null set is contained in a null
set invariant under a normal subgroup of index at most continuum. -/]
theorem exists_normal_subgroup_card_quotient_le_continuum (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {N : Set G} (hN : μ N = 0) :
    ∃ (K : Subgroup G) (Z : Set G), K.Normal ∧ #(G ⧸ K) ≤ 𝔠 ∧ N ⊆ Z ∧ μ Z = 0 ∧
      ∀ z ∈ Z, ∀ k ∈ K, z * k ∈ Z := by
  let A (i : ℕ) : Set G := spanningSets μ i \ toMeasurable μ N
  have hA (i : ℕ) : MeasurableSet (A i) :=
    (measurableSet_spanningSets μ i).diff (measurableSet_toMeasurable μ N)
  have hA' (i : ℕ) : μ (A i) ≠ ∞ :=
    measure_ne_top_of_subset sdiff_subset (measure_spanningSets_lt_top μ i).ne
  have approx (p : ℕ × ℕ) : ∃ g : G → ℝ, Continuous g ∧ g ⁻¹' {1} ⊆ A p.1 ∧
      μ (A p.1 \ g ⁻¹' {1}) ≤ (p.2 : ℝ≥0∞)⁻¹ := by
    by_cases h₀ : μ (A p.1) = 0
    · exact ⟨0, continuous_const, fun x hx ↦ (zero_ne_one hx).elim, by
        rw [measure_mono_null sdiff_subset h₀]; exact zero_le⟩
    obtain ⟨_, hsub, ⟨g, hg, -, rfl⟩, hlt⟩ :=
      innerRegularWRT_preimage_one_hasCompactSupport_measure_ne_top_of_group (μ := μ)
        ⟨hA p.1, hA' p.1⟩ (μ (A p.1) - (p.2 : ℝ≥0∞)⁻¹)
        (ENNReal.sub_lt_self (hA' _) h₀ (by simp))
    refine ⟨g, hg, hsub, ?_⟩
    rw [measure_sdiff hsub (hg.measurable (measurableSet_singleton 1)).nullMeasurableSet
      (measure_ne_top_of_subset hsub (hA' _)), tsub_le_iff_left]
    exact tsub_le_iff_right.1 hlt.le
  choose g hg hgA hμg using approx
  obtain ⟨K, hK, hKc, hgK⟩ := exists_normal_subgroup_forall_mul_eq hg
  refine ⟨K, (⋃ p, g p ⁻¹' {1})ᶜ, hK, by simpa using hKc, ?_, ?_, fun z hz k hk ↦ ?_⟩
  · intro x hx h
    obtain ⟨p, hp⟩ := mem_iUnion.1 h
    exact (hgA p hp).2 (subset_toMeasurable μ N hx)
  · have hsub : (⋃ p, g p ⁻¹' {1})ᶜ ⊆ toMeasurable μ N ∪ ⋃ i, ⋂ m, (A i \ g (i, m) ⁻¹' {1}) := by
      intro x hx
      by_cases hxN : x ∈ toMeasurable μ N
      · exact .inl hxN
      · refine .inr <| mem_iUnion.2 ⟨spanningSetsIndex μ x, mem_iInter.2 fun m ↦
          ⟨⟨mem_spanningSetsIndex μ x, hxN⟩, fun h ↦ hx <| mem_iUnion.2 ⟨_, h⟩⟩⟩
    refine measure_mono_null hsub <| measure_union_null (by simpa using hN) <|
      measure_iUnion_null fun i ↦ ?_
    refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun m ↦ ?_) zero_le
    exact (measure_mono <| iInter_subset _ m).trans (hμg (i, m))
  · simp only [mem_compl_iff, mem_iUnion, mem_preimage, not_exists] at hz ⊢
    intro p
    rw [hgK p z k hk]
    exact hz p

end Quotient

end Measure

end MeasureTheory
