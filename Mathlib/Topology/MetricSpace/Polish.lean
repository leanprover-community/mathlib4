/-
Copyright (c) 2022 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Justin Palumbo
-/
module

public import Mathlib.Topology.GDelta.CompletelyMetrizable
public import Mathlib.Topology.MetricSpace.PiNat
public import Mathlib.Topology.Metrizable.CompletelyMetrizable
public import Mathlib.Topology.Sets.Opens

import Mathlib.Topology.GDelta.Basic
import Mathlib.Topology.GDelta.MetrizableSpace

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Polish spaces

A topological space is Polish if its topology is second-countable and there exists a compatible
complete metric. This is the class of spaces that is well-behaved with respect to measure theory.
In this file, we establish the basic properties of Polish spaces.

## Main definitions and results

* `PolishSpace α` is a mixin typeclass on a topological space, requiring that the topology is
  second-countable and compatible with a complete metric. To endow the space with such a metric,
  use in a proof `let := upgradeIsCompletelyMetrizable α`.
* `IsClosed.polishSpace`: a closed subset of a Polish space is Polish.
* `IsGδ.polishSpace`: a countable intersection of open subsets of a Polish space is Polish.
* `IsOpen.polishSpace`: an open subset of a Polish space is Polish.
* `isGδ_iff_isCompletelyMetrizableSpace`: **Alexandrov's theorem**, a subset of a completely
  metrizable space is completely metrizable iff it is Gδ. In particular, a subset of a Polish space
  is Polish iff it is Gδ (`isGδ_iff_polishSpace`).
* `polishSpace_iff_exists_isEmbedding_hilbertCube_isGδ`: a space is Polish iff it is homeomorphic
  to a Gδ subset of the Hilbert cube `ℕ → [0, 1]`.
* `exists_nat_nat_continuous_surjective`: any nonempty Polish space is the continuous image
  of the fundamental Polish space `ℕ → ℕ`.

A fundamental property of Polish spaces is that one can put finer topologies, still Polish,
with additional properties:

* `exists_polishSpace_forall_le`: on a topological space, consider countably many topologies
  `t n`, all Polish and finer than the original topology. Then there exists another Polish
  topology which is finer than all the `t n`.
* `IsClopenable s` is a property of a subset `s` of a topological space, requiring that there
  exists a finer topology, which is Polish, for which `s` becomes open and closed. We show that
  this property is satisfied for open sets, closed sets, for complements, and for countable unions.
  Once Borel-measurable sets are defined in later files, it will follow that any Borel-measurable
  set is clopenable. Once the Lusin-Souslin theorem is proved using analytic sets, we will even
  show that a set is clopenable if and only if it is Borel-measurable, see
  `isClopenable_iff_measurableSet`.
-/

@[expose] public section

noncomputable section

open Filter Function Metric TopologicalSpace Set Topology
open scoped Uniformity

variable {α : Type*} {β : Type*}

/-! ### Basic properties of Polish spaces -/

/-- A Polish space is a topological space with second countable topology, that can be endowed
with a metric for which it is complete.

To endow a Polish space with a complete metric space structure, do
`letI := upgradeIsCompletelyMetrizable α`.
-/
class PolishSpace (α : Type*) [h : TopologicalSpace α] : Prop
    extends SecondCountableTopology α, IsCompletelyMetrizableSpace α

instance [TopologicalSpace α] [SeparableSpace α] [IsCompletelyMetrizableSpace α] :
    PolishSpace α := by
  let := upgradeIsCompletelyMetrizable α
  have := UniformSpace.secondCountable_of_separable α
  constructor

namespace PolishSpace

/-- Any nonempty Polish space is the continuous image of the fundamental space `ℕ → ℕ`. -/
theorem exists_nat_nat_continuous_surjective (α : Type*) [TopologicalSpace α] [PolishSpace α]
    [Nonempty α] : ∃ f : (ℕ → ℕ) → α, Continuous f ∧ Surjective f :=
  letI := upgradeIsCompletelyMetrizable α
  exists_nat_nat_continuous_surjective_of_completeSpace α

/-- Given a closed embedding into a Polish space, the source space is also Polish. -/
theorem _root_.Topology.IsClosedEmbedding.polishSpace [TopologicalSpace α] [TopologicalSpace β]
    [PolishSpace β] {f : α → β} (hf : IsClosedEmbedding f) : PolishSpace α := by
  let := upgradeIsCompletelyMetrizable β
  let : MetricSpace α := hf.isEmbedding.comapMetricSpace f
  have : SecondCountableTopology α := hf.isEmbedding.secondCountableTopology
  have : CompleteSpace α := by
    rw [completeSpace_iff_isComplete_range hf.isEmbedding.to_isometry.isUniformInducing]
    exact hf.isClosed_range.isComplete
  infer_instance

/-- Pulling back a Polish topology under an equiv gives again a Polish topology. -/
theorem _root_.Equiv.polishSpace_induced [t : TopologicalSpace β] [PolishSpace β] (f : α ≃ β) :
    @PolishSpace α (t.induced f) :=
  letI : TopologicalSpace α := t.induced f
  (f.toHomeomorphOfIsInducing ⟨rfl⟩).isClosedEmbedding.polishSpace

/-- A closed subset of a Polish space is also Polish. -/
theorem _root_.IsClosed.polishSpace [TopologicalSpace α] [PolishSpace α] {s : Set α}
    (hs : IsClosed s) : PolishSpace s :=
  hs.isClosedEmbedding_subtypeVal.polishSpace

protected theorem _root_.CompletePseudometrizable.iInf {ι : Type*} [Countable ι]
    {t : ι → TopologicalSpace α} (ht₀ : ∃ t₀, @T2Space α t₀ ∧ ∀ i, t i ≤ t₀)
    (ht : ∀ i, ∃ u : UniformSpace α, CompleteSpace α ∧ 𝓤[u].IsCountablyGenerated ∧
      u.toTopologicalSpace = t i) :
    ∃ u : UniformSpace α, CompleteSpace α ∧
      𝓤[u].IsCountablyGenerated ∧ u.toTopologicalSpace = ⨅ i, t i := by
  choose u hcomp hcount hut using ht
  obtain rfl : t = fun i ↦ (u i).toTopologicalSpace := (funext hut).symm
  refine ⟨⨅ i, u i, .iInf hcomp ht₀, ?_, UniformSpace.toTopologicalSpace_iInf⟩
  rw [iInf_uniformity]
  infer_instance

protected theorem iInf {ι : Type*} [Countable ι] {t : ι → TopologicalSpace α}
    (ht₀ : ∃ i₀, ∀ i, t i ≤ t i₀) (ht : ∀ i, @PolishSpace α (t i)) : @PolishSpace α (⨅ i, t i) := by
  rcases ht₀ with ⟨i₀, hi₀⟩
  rcases CompletePseudometrizable.iInf ⟨t i₀, letI := t i₀; haveI := ht i₀; inferInstance, hi₀⟩
    fun i ↦
      letI := t i; haveI := ht i; letI := upgradeIsCompletelyMetrizable α
      ⟨inferInstance, inferInstance, inferInstance, rfl⟩
    with ⟨u, hcomp, hcount, htop⟩
  rw [← htop]
  have : @SecondCountableTopology α u.toTopologicalSpace :=
    htop.symm ▸ secondCountableTopology_iInf fun i ↦ letI := t i; (ht i).toSecondCountableTopology
  have : @T1Space α u.toTopologicalSpace :=
    htop.symm ▸ t1Space_antitone (iInf_le _ i₀) (by let := t i₀; have := ht i₀; infer_instance)
  infer_instance

/-- Given a Polish space, and countably many finer Polish topologies, there exists another Polish
topology which is finer than all of them. -/
theorem exists_polishSpace_forall_le {ι : Type*} [Countable ι] [t : TopologicalSpace α]
    [p : PolishSpace α] (m : ι → TopologicalSpace α) (hm : ∀ n, m n ≤ t)
    (h'm : ∀ n, @PolishSpace α (m n)) :
    ∃ t' : TopologicalSpace α, (∀ n, t' ≤ m n) ∧ t' ≤ t ∧ @PolishSpace α t' :=
  ⟨⨅ i : Option ι, i.elim t m, fun i ↦ iInf_le _ (some i), iInf_le _ none,
    .iInf ⟨none, Option.forall.2 ⟨le_rfl, hm⟩⟩ <| Option.forall.2 ⟨p, h'm⟩⟩

instance : PolishSpace ENNReal :=
  ENNReal.orderIsoUnitIntervalBirational.toHomeomorph.isClosedEmbedding.polishSpace

end PolishSpace

namespace TopologicalSpace.Opens

variable [MetricSpace α] {s : Opens α}

/-- A type synonym for a subset `s` of a metric space, on which we will construct another metric
for which it will be complete. -/
@[deprecated "No replacement" (since := "2026-10-14")]
def CompleteCopy {α : Type*} [MetricSpace α] (s : Opens α) : Type _ := s

namespace CompleteCopy

/-- A distance on an open subset `s` of a metric space, designed to make it complete.  It is given
by `dist' x y = dist x y + |1 / dist x sᶜ - 1 / dist y sᶜ|`, where the second term blows up close to
the boundary to ensure that Cauchy sequences for `dist'` remain well inside `s`. -/
@[deprecated "No replacement" (since := "2026-10-14")]
instance instDist : Dist (CompleteCopy s) where
  dist x y := dist x.val y.val + abs (1 / infDist x.val sᶜ - 1 / infDist y.val sᶜ)

@[deprecated "No replacement" (since := "2026-10-14")]
theorem dist_eq (x y : CompleteCopy s) :
    dist x y = dist x.val y.val + abs (1 / infDist x.val sᶜ - 1 / infDist y.val sᶜ) :=
  rfl

@[deprecated "No replacement" (since := "2026-10-14")]
theorem dist_val_le_dist (x y : CompleteCopy s) : dist x.val y.val ≤ dist x y :=
  le_add_of_nonneg_right (abs_nonneg _)

@[deprecated "No replacement" (since := "2026-10-14")]
instance : TopologicalSpace (CompleteCopy s) := inferInstanceAs (TopologicalSpace s)
@[deprecated "No replacement" (since := "2026-10-14")]
instance [SecondCountableTopology α] : SecondCountableTopology (CompleteCopy s) :=
  inferInstanceAs (SecondCountableTopology s)
@[deprecated "No replacement" (since := "2026-10-14")]
instance : T0Space (CompleteCopy s) := inferInstanceAs (T0Space s)

/--
A metric space structure on a subset `s` of a metric space, designed to make it complete
if `s` is open. It is given by `dist' x y = dist x y + |1 / dist x sᶜ - 1 / dist y sᶜ|`, where the
second term blows up close to the boundary to ensure that Cauchy sequences for `dist'` remain well
inside `s`.

This definition ensures the `TopologicalSpace` structure on
`TopologicalSpace.Opens.CompleteCopy s` is definitionally equal to the original one.
-/
@[deprecated "No replacement" (since := "2026-10-14")]
instance instMetricSpace : MetricSpace (CompleteCopy s) := by
  refine @MetricSpace.ofT0PseudoMetricSpace (CompleteCopy s)
    (.ofDistTopology dist (fun _ ↦ ?_) (fun _ _ ↦ ?_) (fun x y z ↦ ?_) fun t ↦ ?_) _
  · simp only [dist_eq, dist_self, one_div, sub_self, abs_zero, add_zero]
  · simp only [dist_eq, dist_comm, abs_sub_comm]
  · calc
      dist x z = dist x.val z.val + |1 / infDist x.val sᶜ - 1 / infDist z.val sᶜ| := rfl
      _ ≤ dist x.val y.val + dist y.val z.val + (|1 / infDist x.val sᶜ - 1 / infDist y.val sᶜ| +
            |1 / infDist y.val sᶜ - 1 / infDist z.val sᶜ|) :=
        add_le_add (dist_triangle _ _ _) (dist_triangle (1 / infDist _ _) _ _)
      _ = dist x y + dist y z := add_add_add_comm ..
  · refine ⟨fun h x hx ↦ ?_, fun h ↦ isOpen_iff_mem_nhds.2 fun x hx ↦ ?_⟩
    · rcases (Metric.isOpen_iff (α := s)).1 h x hx with ⟨ε, ε0, hε⟩
      exact ⟨ε, ε0, fun y hy ↦ hε <| (dist_comm _ _).trans_lt <| (dist_val_le_dist _ _).trans_lt hy⟩
    · rcases h x hx with ⟨ε, ε0, hε⟩
      simp only [dist_eq, one_div] at hε
      have : Tendsto (fun y : s ↦ dist x.val y.val + |(infDist x.val sᶜ)⁻¹ - (infDist y.val sᶜ)⁻¹|)
          (𝓝 x) (𝓝 (dist x.val x.val + |(infDist x.val sᶜ)⁻¹ - (infDist x.val sᶜ)⁻¹|)) := by
        refine (tendsto_const_nhds.dist continuous_subtypeVal.continuousAt).add
          (tendsto_const_nhds.sub <| ?_).abs
        refine (continuousAt_inv_infDist_pt ?_).comp continuous_subtypeVal.continuousAt
        rw [s.isOpen.isClosed_compl.closure_eq, mem_compl_iff, not_not]
        exact x.property
      simp only [dist_self, sub_self, abs_zero, zero_add] at this
      exact mem_of_superset (this <| gt_mem_nhds ε0) hε

@[deprecated "No replacement" (since := "2026-10-14")]
instance instCompleteSpace [CompleteSpace α] : CompleteSpace (CompleteCopy s) := by
  refine Metric.complete_of_convergent_controlled_sequences ((1 / 2) ^ ·) (by simp) fun u hu ↦ ?_
  have A : CauchySeq fun n => (u n).val := by
    refine cauchySeq_of_le_tendsto_0 (fun n : ℕ => (1 / 2) ^ n) (fun n m N hNn hNm => ?_) ?_
    · exact (dist_val_le_dist (u n) (u m)).trans (hu N n m hNn hNm).le
    · exact tendsto_pow_atTop_nhds_zero_of_lt_one (by simp) (by norm_num)
  obtain ⟨x, xlim⟩ : ∃ x, Tendsto (fun n => (u n).val) atTop (𝓝 x) :=
    cauchySeq_tendsto_of_complete A
  by_cases xs : x ∈ s
  · exact ⟨⟨x, xs⟩, tendsto_subtype_rng.2 xlim⟩
  obtain ⟨C, hC⟩ : ∃ C, ∀ n, 1 / infDist (u n).val sᶜ < C := by
    refine ⟨(1 / 2) ^ 0 + 1 / infDist (u 0).val sᶜ, fun n ↦ ?_⟩
    rw [← sub_lt_iff_lt_add]
    calc
      _ ≤ |1 / infDist (u n).val sᶜ - 1 / infDist (u 0).val sᶜ| := le_abs_self _
      _ = |1 / infDist (u 0).val sᶜ - 1 / infDist (u n).val sᶜ| := abs_sub_comm _ _
      _ ≤ dist (u 0) (u n) := le_add_of_nonneg_left dist_nonneg
      _ < (1 / 2) ^ 0 := hu 0 0 n le_rfl n.zero_le
  have Cpos : 0 < C := lt_of_le_of_lt (div_nonneg zero_le_one infDist_nonneg) (hC 0)
  have Hmem : ∀ {y}, y ∈ s ↔ 0 < infDist y sᶜ := fun {y} ↦ by
    rw [← s.isOpen.isClosed_compl.notMem_iff_infDist_pos ⟨x, xs⟩]; exact not_not.symm
  have I : ∀ n, 1 / C ≤ infDist (u n).val sᶜ := fun n ↦ by
    have : 0 < infDist (u n).val sᶜ := Hmem.1 (u n).property
    rw [div_le_iff₀' Cpos]
    exact (div_le_iff₀ this).1 (hC n).le
  have I' : 1 / C ≤ infDist x sᶜ :=
    have : Tendsto (fun n => infDist (u n).val sᶜ) atTop (𝓝 (infDist x sᶜ)) :=
      ((continuous_infDist_pt (sᶜ : Set α)).tendsto x).comp xlim
    ge_of_tendsto' this I
  exact absurd (Hmem.2 <| lt_of_lt_of_le (div_pos one_pos Cpos) I') xs

end CompleteCopy

end TopologicalSpace.Opens

/-!
### A Gδ subset of a Polish space is Polish

In particular, an open subset of a Polish space is Polish.

To prove this fact, we follow a proof attributed to A. Bernshteyn. We homeomorphically map a Gδ
subset of `α` to a subset of `α × (ℕ → ℝ≥0)`, which is closed and thus Polish.
-/

namespace GδEmbedding

open scoped NNReal ENNReal

variable [MetricSpace α] {ι : Type*} {U : ι → Set α}

/-- The map `x ↦ (x, fun i ↦ d(x, U iᶜ)⁻¹)` from `⋂ i, U i` into `α × (ι → ℝ≥0)`. When the `U i`
are open, this is a closed embedding: the `i`-th coordinate of the second component blows up as
`x` approaches the boundary of `U i`, so that the boundary is sent "to infinity". This guarantees
limit points will have their first coordinates within all of the `U i`. -/
def gδEmbedding (U : ι → Set α) (x : ↥(⋂ i, U i)) : α × (ι → ℝ≥0) :=
  (x.val, fun i ↦ (infEDist x.val (U i)ᶜ)⁻¹.toNNReal)

theorem inv_infEDist_compl_ne_top (hUo : ∀ i, IsOpen (U i)) (x : ↥(⋂ i, U i)) (i : ι) :
    (infEDist x.val (U i)ᶜ)⁻¹ ≠ ∞ := by
  simpa [← mem_iff_infEDist_zero_of_closed (hUo i).isClosed_compl] using mem_iInter.mp x.property i

theorem continuous_gδEmbedding (hUo : ∀ i, IsOpen (U i)) : Continuous (gδEmbedding U) :=
  continuous_subtypeVal.prodMk <| continuous_pi fun i ↦
    ENNReal.continuousOn_toNNReal.comp_continuous (by fun_prop) (inv_infEDist_compl_ne_top hUo · i)

/-- This characterization of the range of `gδEmbedding` as an intersection makes it easy to
show that the range is closed. -/
theorem range_gδEmbedding (hUo : ∀ i, IsOpen (U i)) :
    range (gδEmbedding U) = {q | ∀ i, (infEDist q.1 (U i)ᶜ)⁻¹ = q.2 i} := by
  ext q
  refine ⟨?_, fun h ↦ ?_⟩
  · rintro ⟨x, rfl⟩ i
    simp only [gδEmbedding, ENNReal.coe_toNNReal (inv_infEDist_compl_ne_top hUo x i)]
  · have hmem (i : ι) : q.1 ∈ U i := by
      by_contra hq
      simpa [infEDist_zero_of_mem (mem_compl hq)] using h i
    exact ⟨⟨q.1, by simpa⟩, Prod.ext rfl <| funext fun i ↦ congr($(h i).toNNReal)⟩

theorem isClosedEmbedding_gδEmbedding (hUo : ∀ i, IsOpen (U i)) :
    IsClosedEmbedding (gδEmbedding U) where
  toIsInducing := .of_comp (continuous_gδEmbedding hUo) continuous_fst .subtypeVal
  injective _ _ h := Subtype.ext congr(($h).1)
  isClosed_range := by
    rw [range_gδEmbedding hUo, ofPred_forall]
    exact isClosed_iInter fun i ↦ isClosed_eq (by fun_prop) (by fun_prop)

/-- A Gδ subset of a completely metrizable space is also completely metrizable. -/
theorem _root_.IsGδ.isCompletelyMetrizableSpace {α : Type*} [TopologicalSpace α]
    [IsCompletelyMetrizableSpace α] {s : Set α} (hs : IsGδ s) : IsCompletelyMetrizableSpace s := by
  let := upgradeIsCompletelyMetrizable α
  obtain ⟨V, V_open, rfl⟩ := hs.eq_iInter_nat
  exact (isClosedEmbedding_gδEmbedding V_open).IsCompletelyMetrizableSpace

/-- A Gδ subset of a Polish space is also Polish. -/
theorem _root_.IsGδ.polishSpace {α : Type*} [TopologicalSpace α] [PolishSpace α] {s : Set α}
    (hs : IsGδ s) : PolishSpace s where
  __ := hs.isCompletelyMetrizableSpace

/-- An open subset of a completely metrizable space is also completely metrizable. -/
theorem _root_.IsOpen.isCompletelyMetrizableSpace {α : Type*} [TopologicalSpace α]
    [IsCompletelyMetrizableSpace α] {s : Set α} (hs : IsOpen s) : IsCompletelyMetrizableSpace s :=
  hs.isGδ.isCompletelyMetrizableSpace

/-- An open subset of a Polish space is also Polish. -/
theorem _root_.IsOpen.polishSpace {α : Type*} [TopologicalSpace α] [PolishSpace α] {s : Set α}
    (hs : IsOpen s) : PolishSpace s :=
  hs.isGδ.polishSpace

end GδEmbedding

/-! ### Alexandrov's theorem -/

/-- **Alexandrov's theorem**: a subset of a completely metrizable space is completely metrizable
for the subspace topology iff it is Gδ. The two directions are `IsGδ.isCompletelyMetrizableSpace`
and `IsCompletelyMetrizableSpace.isGδ`. -/
theorem isGδ_iff_isCompletelyMetrizableSpace [TopologicalSpace α] [IsCompletelyMetrizableSpace α]
    {s : Set α} : IsGδ s ↔ IsCompletelyMetrizableSpace s :=
  ⟨IsGδ.isCompletelyMetrizableSpace, IsCompletelyMetrizableSpace.isGδ⟩

/-- A subset of a Polish space is Polish iff it is Gδ. This is the Polish-space version of
Alexandrov's theorem, `isGδ_iff_isCompletelyMetrizableSpace`. -/
theorem isGδ_iff_polishSpace [TopologicalSpace α] [PolishSpace α] {s : Set α} :
    IsGδ s ↔ PolishSpace s :=
  ⟨IsGδ.polishSpace, fun _ ↦ IsCompletelyMetrizableSpace.isGδ inferInstance⟩

open scoped unitInterval in
/-- Every Polish space is homeomorphic to a Gδ subset of the Hilbert cube `ℕ → [0, 1]`. -/
theorem PolishSpace.exists_isEmbedding_hilbertCube_isGδ (α : Type*) [TopologicalSpace α]
    [PolishSpace α] : ∃ F : α → ℕ → I, IsEmbedding F ∧ IsGδ (range F) := by
  let := upgradeIsCompletelyMetrizable α
  obtain ⟨F, hF⟩ := Metric.PiNatEmbed.exists_embedding_to_hilbert_cube (X := α)
  exact ⟨F, hF, IsCompletelyMetrizableSpace.isGδ
    hF.toHomeomorph.symm.isClosedEmbedding.IsCompletelyMetrizableSpace⟩

open scoped unitInterval in
/-- A topological space is Polish iff it is homeomorphic to a Gδ subset of the Hilbert cube
`ℕ → [0, 1]`. -/
theorem polishSpace_iff_exists_isEmbedding_hilbertCube_isGδ [TopologicalSpace α] :
    PolishSpace α ↔ ∃ F : α → ℕ → I, IsEmbedding F ∧ IsGδ (range F) := by
  refine ⟨fun _ ↦ PolishSpace.exists_isEmbedding_hilbertCube_isGδ α, ?_⟩
  rintro ⟨F, hF, hG⟩
  have := hG.polishSpace
  exact hF.toHomeomorph.isClosedEmbedding.polishSpace

namespace PolishSpace

/-! ### Clopenable sets in Polish spaces -/

/-- A set in a topological space is clopenable if there exists a finer Polish topology for which
this set is open and closed. It turns out that this notion is equivalent to being Borel-measurable,
but this is nontrivial (see `isClopenable_iff_measurableSet`). -/
def IsClopenable [t : TopologicalSpace α] (s : Set α) : Prop :=
  ∃ t' : TopologicalSpace α, t' ≤ t ∧ @PolishSpace α t' ∧ IsClosed[t'] s ∧ IsOpen[t'] s

/-- Given a closed set `s` in a Polish space, one can construct a finer Polish topology for
which `s` is both open and closed. -/
theorem _root_.IsClosed.isClopenable [TopologicalSpace α] [PolishSpace α] {s : Set α}
    (hs : IsClosed s) : IsClopenable s := by
  /- Both sets `s` and `sᶜ` admit a Polish topology. So does their disjoint union `s ⊕ sᶜ`.
    Pulling back this topology by the canonical bijection with `α` gives the desired Polish
    topology in which `s` is both open and closed. -/
  classical
  have : PolishSpace s := hs.polishSpace
  let t : Set α := sᶜ
  have : PolishSpace t := hs.isOpen_compl.polishSpace
  let f : s ⊕ t ≃ α := Equiv.Set.sumCompl s
  have hle : TopologicalSpace.coinduced f instTopologicalSpaceSum ≤ ‹_› := by
    simp only [instTopologicalSpaceSum, coinduced_sup, coinduced_compose, sup_le_iff,
      ← continuous_iff_coinduced_le]
    exact ⟨continuous_subtypeVal, continuous_subtypeVal⟩
  refine ⟨.coinduced f instTopologicalSpaceSum, hle, ?_, hs.mono hle, ?_⟩
  · rw [← f.induced_symm]
    exact f.symm.polishSpace_induced
  · rw [isOpen_coinduced, isOpen_sum_iff]
    simp [preimage_preimage, f, t]

theorem IsClopenable.compl [TopologicalSpace α] {s : Set α} (hs : IsClopenable s) :
    IsClopenable sᶜ := by
  rcases hs with ⟨t, t_le, t_polish, h, h'⟩
  exact ⟨t, t_le, t_polish, @IsOpen.isClosed_compl α t s h', @IsClosed.isOpen_compl α t s h⟩

theorem _root_.IsOpen.isClopenable [TopologicalSpace α] [PolishSpace α] {s : Set α}
    (hs : IsOpen s) : IsClopenable s := by
  simpa using hs.isClosed_compl.isClopenable.compl

-- TODO: generalize for free to `[Countable ι] {s : ι → Set α}`
theorem IsClopenable.iUnion [t : TopologicalSpace α] [PolishSpace α] {s : ℕ → Set α}
    (hs : ∀ n, IsClopenable (s n)) : IsClopenable (⋃ n, s n) := by
  choose m mt m_polish _ m_open using hs
  obtain ⟨t', t'm, -, t'_polish⟩ :
      ∃ t' : TopologicalSpace α, (∀ n : ℕ, t' ≤ m n) ∧ t' ≤ t ∧ @PolishSpace α t' :=
    exists_polishSpace_forall_le m mt m_polish
  have A : IsOpen[t'] (⋃ n, s n) := by
    apply isOpen_iUnion
    intro n
    apply t'm n
    exact m_open n
  obtain ⟨t'', t''_le, t''_polish, h1, h2⟩ : ∃ t'' : TopologicalSpace α,
      t'' ≤ t' ∧ @PolishSpace α t'' ∧ IsClosed[t''] (⋃ n, s n) ∧ IsOpen[t''] (⋃ n, s n) :=
    @IsOpen.isClopenable α t' t'_polish _ A
  exact ⟨t'', t''_le.trans ((t'm 0).trans (mt 0)), t''_polish, h1, h2⟩

end PolishSpace
