/-
Copyright (c) 2023 Rémy Degenne. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.Regular
public import Mathlib.Topology.Metrizable.CompletelyMetrizable

import Mathlib.Analysis.Normed.Group.Basic
import Mathlib.Topology.MetricSpace.Perfect

/-!
# Inner regularity of finite measures

The main result of this file is
`InnerRegularCompactLTTop_of_pseudoEMetricSpace_completeSpace_secondCountable`:
A finite measure `μ` on a `PseudoEMetricSpace E` and `CompleteSpace E` with
`SecondCountableTopology E` is inner regular with respect to compact sets. In other
words, a finite measure on such a space is a tight measure.

Finite measures on Polish spaces are an important special case, which makes the result
`MeasureTheory.PolishSpace.innerRegular_isCompact_isClosed_measurableSet` an important result in
probability.

We also show in `MeasureTheory.exists_not_nullMeasurableSet_preimage` that, if `μ` is inner
regular for finite measure sets with respect to compact sets, then every real function with null
fibres on a set of positive finite measure has a non-null-measurable preimage.
-/

public section

open Set TopologicalSpace

open scoped ENNReal Uniformity

namespace MeasureTheory

variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

theorem innerRegularWRT_isCompact_closure_iff [TopologicalSpace X] [R1Space X] :
    μ.InnerRegularWRT (IsCompact ∘ closure) IsClosed ↔ μ.InnerRegularWRT IsCompact IsClosed := by
  constructor <;> intro h A hA r hr
  · rcases h hA r hr with ⟨K, ⟨hK1, hK2, hK3⟩⟩
    exact ⟨closure K, closure_minimal hK1 hA, hK2, hK3.trans_le (measure_mono subset_closure)⟩
  · rcases h hA r hr with ⟨K, ⟨hK1, hK2, hK3⟩⟩
    refine ⟨closure K, closure_minimal hK1 hA, ?_, ?_⟩
    · simpa only [closure_closure, Function.comp_apply] using hK2.closure
    · exact hK3.trans_le (measure_mono subset_closure)

lemma innerRegularWRT_isCompact_isClosed_iff_innerRegularWRT_isCompact_closure
    [TopologicalSpace X] [R1Space X] :
    μ.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) IsClosed
      ↔ μ.InnerRegularWRT (IsCompact ∘ closure) IsClosed := by
  constructor <;> intro h A hA r hr
  · obtain ⟨K, hK1, ⟨hK2, -⟩, hK4⟩ := h hA r hr
    refine ⟨K, hK1, ?_, hK4⟩
    simp only [Function.comp_apply]
    exact hK2.closure
  · obtain ⟨K, hK1, hK2, hK3⟩ := h hA r hr
    refine ⟨closure K, closure_minimal hK1 hA, ?_, ?_⟩
    · simpa only [isClosed_closure, and_true]
    · exact hK3.trans_le (measure_mono subset_closure)

lemma innerRegularWRT_isCompact_isClosed_iff [TopologicalSpace X] [R1Space X] :
    μ.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) IsClosed
      ↔ μ.InnerRegularWRT IsCompact IsClosed :=
  innerRegularWRT_isCompact_isClosed_iff_innerRegularWRT_isCompact_closure.trans
    innerRegularWRT_isCompact_closure_iff

/--
If predicate `p` is preserved under intersections with sets satisfying predicate `q`, and sets
satisfying `p` cover the space arbitrarily well, then `μ` is inner regular with respect to
predicates `p` and `q`.
-/
theorem innerRegularWRT_of_exists_compl_lt {p q : Set X → Prop} (hpq : ∀ A B, p A → q B → p (A ∩ B))
    (hμ : ∀ ε, 0 < ε → ∃ K, p K ∧ μ Kᶜ < ε) :
    μ.InnerRegularWRT p q := by
  intro A hA r hr
  obtain ⟨K, hK, hK_subset, h_lt⟩ : ∃ K, p K ∧ K ⊆ A ∧ μ (A \ K) < μ A - r := by
    obtain ⟨K', hpK', hK'_lt⟩ := hμ (μ A - r) (tsub_pos_of_lt hr)
    refine ⟨K' ∩ A, hpq K' A hpK' hA, inter_subset_right, ?_⟩
    gconvert hK'_lt; simp
  refine ⟨K, hK_subset, hK, ?_⟩
  have h_lt' : μ A - μ K < μ A - r := le_measure_sdiff.trans_lt h_lt
  exact lt_of_tsub_lt_tsub_left h_lt'

theorem innerRegularWRT_isCompact_closure_of_univ [TopologicalSpace X]
    (hμ : ∀ ε, 0 < ε → ∃ K, IsCompact (closure K) ∧ μ (Kᶜ) < ε) :
    μ.InnerRegularWRT (IsCompact ∘ closure) IsClosed := by
  refine innerRegularWRT_of_exists_compl_lt (fun s t hs ht ↦ ?_) hμ
  have : IsCompact (closure s ∩ t) := hs.inter_right ht
  refine this.of_isClosed_subset isClosed_closure ?_
  refine (closure_inter_subset_inter_closure _ _).trans_eq ?_
  rw [IsClosed.closure_eq ht]

theorem exists_isCompact_closure_measure_compl_lt [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsFiniteMeasure P] (ε : ℝ≥0∞) (hε : 0 < ε) :
    ∃ K, IsCompact (closure K) ∧ P Kᶜ < ε := by
  /-
  If X is empty, the result is trivial.

  Otherwise, fix a dense sequence `seq` and an antitone basis `t` of entourages. We find a sequence
  of natural numbers `u n`, such that `interUnionBalls seq u t`, which is the intersection over
  `n` of the `t n`-neighborhood of `seq 1, ..., seq (u n)`, covers the space arbitrarily well.
  -/
  let := upgradeIsCompletelyPseudoMetrizable X
  cases isEmpty_or_nonempty X
  case inl =>
    refine ⟨∅, by simp, ?_⟩
    rwa [Set.eq_empty_of_isEmpty ∅ᶜ, measure_empty]
  case inr =>
    let seq := TopologicalSpace.denseSeq X
    have hseq_dense : DenseRange seq := TopologicalSpace.denseRange_denseSeq X
    obtain ⟨t : ℕ → SetRel X X,
        ht : ∀ i, t i ∈ 𝓤 X ∧ IsOpen (t i) ∧ (t i).IsSymm,
        h_basis : (uniformity X).HasAntitoneBasis t⟩ :=
      (@uniformity_hasBasis_open_symmetric X _).exists_antitone_subbasis
    choose htu hto _ using ht
    let f : ℕ → ℕ → Set X := fun n m ↦ (t n).ball (seq m)
    have h_univ n : (⋃ m, f n m) = univ := hseq_dense.iUnion_uniformity_ball (htu n)
    have h3 n (ε : ℝ≥0∞) (hε : 0 < ε) : ∃ m, P (⋂ m' ≤ m, (f n m')ᶜ) < ε := by
      refine exists_measure_iInter_lt (fun m ↦ ?_) hε ⟨0, measure_ne_top P _⟩ ?_
      · exact (measurable_prodMk_right (hto n).measurableSet).compl.nullMeasurableSet
      · rw [← compl_iUnion, h_univ, compl_univ]
    choose! s' s'bound using h3
    rcases ENNReal.exists_pos_sum_of_countable' (ne_of_gt hε) ℕ with ⟨δ, hδ1, hδ2⟩
    let u : ℕ → ℕ := fun n ↦ s' n (δ n)
    refine ⟨interUnionBalls seq u t, isCompact_closure_interUnionBalls h_basis.toHasBasis seq u, ?_⟩
    grw [interUnionBalls, Set.compl_iInter, measure_iUnion_le, ← hδ2]
    gcongr with n
    simpa [compl_iUnion] using (s'bound n (δ n) (hδ1 n)).le

theorem innerRegularWRT_isCompact_closure [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsFiniteMeasure P] :
    P.InnerRegularWRT (IsCompact ∘ closure) IsClosed :=
  innerRegularWRT_isCompact_closure_of_univ
    (exists_isCompact_closure_measure_compl_lt P)

theorem innerRegularWRT_isCompact_isClosed [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsFiniteMeasure P] :
    P.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) IsClosed := by
  rw [innerRegularWRT_isCompact_isClosed_iff_innerRegularWRT_isCompact_closure]
  exact innerRegularWRT_isCompact_closure P

theorem innerRegularWRT_isCompact [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsFiniteMeasure P] :
    P.InnerRegularWRT IsCompact IsClosed := by
  rw [← innerRegularWRT_isCompact_closure_iff]
  exact innerRegularWRT_isCompact_closure P

theorem innerRegularWRT_isCompact_isClosed_isOpen [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsFiniteMeasure P] :
    P.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) IsOpen :=
  (innerRegularWRT_isCompact_isClosed P).trans
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace P)

theorem innerRegularWRT_isCompact_isOpen [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [OpensMeasurableSpace X] (P : Measure X) [IsFiniteMeasure P] :
    P.InnerRegularWRT IsCompact IsOpen :=
  (innerRegularWRT_isCompact P).trans
    (Measure.InnerRegularWRT.of_pseudoMetrizableSpace P)

/--
A finite measure `μ` on a completely pseudo-metrizable space `E` with
`SecondCountableTopology E` is inner regular. In other words, a finite measure
on such a space is a tight measure.
-/
instance instInnerRegularOfIsCompletelyPseudoMetrizableSpace [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [BorelSpace X] (P : Measure X) [IsFiniteMeasure P] :
    P.InnerRegular := by
  suffices P.InnerRegularCompactLTTop from inferInstance
  refine ⟨Measure.InnerRegularWRT.measurableSet_of_isOpen ?_ ?_⟩
  · exact innerRegularWRT_isCompact_isOpen P
  · exact fun s t hs_compact ht_open ↦ hs_compact.inter_right ht_open.isClosed_compl

/--
A measure `μ` on a `PseudoEMetricSpace E` and `CompleteSpace E` with `SecondCountableTopology E`
is inner regular for finite measure sets with respect to compact sets.
-/
instance instInnerRegularCompactLTTopOfIsCompletelyPseudoMetrizableSpace
    [TopologicalSpace X] [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X]
    [BorelSpace X] (μ : Measure X) :
    μ.InnerRegularCompactLTTop := by
  constructor
  intro A ⟨hA1, hA2⟩ r hr
  have := Fact.mk hA2.lt_top
  have hA2' : (μ.restrict A) A ≠ ⊤ := by
    rwa [Measure.restrict_apply_self]
  have hr' : r < μ.restrict A A := by
    rwa [Measure.restrict_apply_self]
  obtain ⟨K, ⟨hK1, hK2, hK3⟩⟩ := MeasurableSet.exists_lt_isCompact_of_ne_top hA1 hA2' hr'
  use K, hK1, hK2
  rwa [Measure.restrict_eq_self μ hK1] at hK3

theorem innerRegular_isCompact_isClosed_measurableSet_of_finite [TopologicalSpace X]
    [SecondCountableTopology X] [IsCompletelyPseudoMetrizableSpace X] [BorelSpace X]
    (P : Measure X) [IsFiniteMeasure P] :
    P.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s) MeasurableSet := by
  suffices P.InnerRegularWRT (fun s ↦ IsCompact s ∧ IsClosed s)
      fun s ↦ MeasurableSet s ∧ P s ≠ ∞ by
    convert! this
    simp only [iff_self_and]
    exact fun _ ↦ measure_ne_top P _
  refine Measure.InnerRegularWRT.measurableSet_of_isOpen ?_ ?_
  · exact innerRegularWRT_isCompact_isClosed_isOpen P
  · rintro s t ⟨hs_compact, hs_closed⟩ ht_open
    rw [sdiff_eq]
    exact ⟨hs_compact.inter_right ht_open.isClosed_compl,
      hs_closed.inter (isClosed_compl_iff.mpr ht_open)⟩

/-- A real function with null fibres on a set of positive finite measure has a non-null-measurable
preimage. -/
theorem exists_not_nullMeasurableSet_preimage [TopologicalSpace X] [R1Space X] [BorelSpace X]
    [μ.InnerRegularCompactLTTop] {E : Set X} (hE₀ : μ E ≠ 0)
    (hE' : μ E ≠ ∞) (F : X → ℝ) (hF : ∀ r, μ (E ∩ F ⁻¹' {r}) = 0) :
    ∃ T : Set ℝ, ¬ NullMeasurableSet (E ∩ F ⁻¹' T) μ := by
  by_contra! hmeas
  have key (T : Set ℝ) (hT : ∀ P, IsClosed P → ¬ P.Countable → (P \ T).Nonempty) :
      μ (E ∩ F ⁻¹' T) = 0 := by
    by_contra hT₀
    obtain ⟨C, hCE, hC, -, hμC, hFC⟩ := exists_isCompact_isClosed_continuousOn (hmeas T)
      (measure_ne_top_of_subset inter_subset_left hE') (F := F)
      (fun O _ ↦ by simpa only [inter_assoc, ← preimage_inter] using hmeas (T ∩ O)) hT₀
    have hC₀ : μ C ≠ 0 := by
      intro h
      rw [measure_sdiff_null h] at hμC
      exact hμC.false
    obtain ⟨_, ⟨x, hxC, rfl⟩, hxT⟩ := hT (F '' C) (hC.image_of_continuousOn hFC).isClosed <| by
      intro hcount
      refine hC₀ <| measure_mono_null (fun x hx ↦ ?_) <|
        (measure_biUnion_null_iff hcount).2 fun r _ ↦ hF r
      exact mem_biUnion (mem_image_of_mem F hx) ⟨(hCE hx).1, rfl⟩
    exact hxT (hCE hxC).2
  obtain ⟨T, hT⟩ := exists_isBernsteinSet_isClosed (X := ℝ)
  refine hE₀ <| measure_mono_null (fun x hx ↦ ?_) <| measure_union_null
    (key T fun _ hP hPc ↦ hT.sdiff_nonempty hP hPc)
    (key Tᶜ fun _ hP hPc ↦ hT.compl.sdiff_nonempty hP hPc)
  by_cases h : F x ∈ T
  · exact .inl ⟨hx, h⟩
  · exact .inr ⟨hx, h⟩

end MeasureTheory
