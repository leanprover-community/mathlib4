/-
Copyright (c) 2021 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Anatole Dedecker, Bhavik Mehta
-/
module

public import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts
public import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
public import Mathlib.MeasureTheory.Measure.Haar.Unique

/-!
# Links between an integral and its "improper" version

In its current state, mathlib only knows how to talk about definite ("proper") integrals,
in the sense that it treats integrals over `[x, +∞)` the same as it treats integrals over
`[y, z]`. For example, the integral over `[1, +∞)` is *not* defined to be the limit of
the integral over `[1, x]` as `x` tends to `+∞`, which is known as an *improper integral*.

Indeed, the "proper" definition is stronger than the "improper" one. The usual counterexample
is `x ↦ sin(x)/x`, which has an improper integral over `[1, +∞)` but no definite integral.

Although definite integrals have better properties, they are hardly usable when it comes to
computing integrals on unbounded sets, which is much easier using limits. Thus, in this file,
we prove various ways of studying the proper integral by studying the improper one.

## Definitions

The main definition of this file is `MeasureTheory.AECover`. It is a rather technical definition
whose sole purpose is generalizing and factoring proofs. Given an index type `ι`, a countably
generated filter `l` over `ι`, and an `ι`-indexed family `φ` of subsets of a measurable space `α`
equipped with a measure `μ`, one should think of a hypothesis `hφ : MeasureTheory.AECover μ l φ` as
a sufficient condition for being able to interpret `∫ x, f x ∂μ` (if it exists) as the limit of `∫ x
in φ i, f x ∂μ` as `i` tends to `l`.

When using this definition with a measure restricted to a set `s`, which happens fairly often, one
should not try too hard to use a `MeasureTheory.AECover` of subsets of `s`, as it often makes proofs
more complicated than necessary. See for example the proof of
`MeasureTheory.integrableOn_Iic_of_intervalIntegral_norm_tendsto` where we use `(fun x ↦ oi x)` as a
`MeasureTheory.AECover` w.r.t. `μ.restrict (Iic b)`, instead of using `(fun x ↦ Ioc x b)`.

## Main statements

* `MeasureTheory.AECover.lintegral_tendsto_of_countably_generated` : if `φ` is a
  `MeasureTheory.AECover μ l`, where `l` is a countably generated filter, and if `f` is a measurable
  `ENNReal`-valued function, then `∫⁻ x in φ n, f x ∂μ` tends to `∫⁻ x, f x ∂μ` as `n` tends to `l`

* `MeasureTheory.AECover.integrable_of_integral_norm_tendsto` : if `φ` is a
  `MeasureTheory.AECover μ l`, where `l` is a countably generated filter, if `f` is measurable and
  integrable on each `φ n`, and if `∫ x in φ n, ‖f x‖ ∂μ` tends to some `I : ℝ` as n tends to `l`,
  then `f` is integrable

* `MeasureTheory.AECover.integral_tendsto_of_countably_generated` : if `φ` is a
  `MeasureTheory.AECover μ l`, where `l` is a countably generated filter, and if `f` is measurable
  and integrable (globally), then `∫ x in φ n, f x ∂μ` tends to `∫ x, f x ∂μ` as `n` tends to `+∞`.

We then specialize these lemmas to various use cases involving intervals, which are frequent
in analysis. In particular,

* `MeasureTheory.hasDerivWithinAt_integral_Ioi`, `MeasureTheory.hasStrictDerivAt_integral_Ioi`,
  `MeasureTheory.hasDerivAt_integral_Ioi`, `MeasureTheory.deriv_integral_Ioi`, and
  `MeasureTheory.differentiableAt_integral_Ioi` (together with their `Ici`, `Iic`, and `Iio`
  counterparts) give versions of FTC-1 for tail integrals as functions of their finite endpoints.
* `MeasureTheory.integral_Ioi_of_hasDerivAt_of_tendsto` is a version of FTC-2 on the interval
  `(a, +∞)`, giving the formula `∫ x in (a, +∞), g' x = l - g a` if `g'` is integrable and
  `g` tends to `l` at `+∞`.
* `MeasureTheory.integral_Ioi_of_hasDerivAt_of_nonneg` gives the same result assuming that
  `g'` is nonnegative instead of integrable. Its automatic integrability in this context is proved
  in `MeasureTheory.integrableOn_Ioi_deriv_of_nonneg`.
* `MeasureTheory.integral_deriv_smul_comp_Ioi` is a version of the change of variables formula
  on semi-infinite intervals.
* `MeasureTheory.tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi` shows that a function whose
  derivative is integrable on `(a, +∞)` has a limit at `+∞`.
* `MeasureTheory.tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi` shows that an integrable function
  whose derivative is integrable on `(a, +∞)` tends to `0` at `+∞`.

Versions of these results are also given on the intervals `(-∞, a]` and `(-∞, +∞)`, as well as
the corresponding versions of integration by parts.
-/

public section

set_option linter.style.longFile 2200

open MeasureTheory Filter Set TopologicalSpace Topology
open scoped ENNReal NNReal

namespace MeasureTheory

section AECover

variable {X ι : Type*} [MeasurableSpace X] (μ : Measure X) (l : Filter ι)

/-- A sequence `φ` of subsets of `X` is a `MeasureTheory.AECover` w.r.t. a measure `μ` and a filter
`l` if almost every point (w.r.t. `μ`) of `X` eventually belongs to `φ n` (w.r.t. `l`), and if
each `φ n` is measurable.  This definition is a technical way to avoid duplicating a lot of
proofs.  It should be thought of as a sufficient condition for being able to interpret
`∫ x, f x ∂μ` (if it exists) as the limit of `∫ x in φ n, f x ∂μ` as `n` tends to `l`.
See for example `MeasureTheory.AECover.lintegral_tendsto_of_countably_generated`,
`MeasureTheory.AECover.integrable_of_integral_norm_tendsto` and
`MeasureTheory.AECover.integral_tendsto_of_countably_generated`. -/
structure AECover (φ : ι → Set X) : Prop where
  ae_eventually_mem : ∀ᵐ x ∂μ, ∀ᶠ i in l, x ∈ φ i
  protected measurableSet : ∀ i, MeasurableSet <| φ i

variable {μ} {l}

namespace AECover

/-!
## Operations on `AECover`s
-/

/-- Elementwise intersection of two `AECover`s is an `AECover`. -/
theorem inter {φ ψ : ι → Set X} (hφ : AECover μ l φ) (hψ : AECover μ l ψ) :
    AECover μ l (fun i ↦ φ i ∩ ψ i) where
  ae_eventually_mem := hψ.ae_eventually_mem.mp <| hφ.ae_eventually_mem.mono fun _ ↦ Eventually.and
  measurableSet _ := (hφ.measurableSet _).inter (hψ.measurableSet _)

theorem superset {φ ψ : ι → Set X} (hφ : AECover μ l φ) (hsub : ∀ i, φ i ⊆ ψ i)
    (hmeas : ∀ i, MeasurableSet (ψ i)) : AECover μ l ψ :=
  ⟨hφ.ae_eventually_mem.mono fun _x hx ↦ hx.mono fun i hi ↦ hsub i hi, hmeas⟩

theorem mono_ac {ν : Measure X} {φ : ι → Set X} (hφ : AECover μ l φ) (hle : ν ≪ μ) :
    AECover ν l φ := ⟨hle hφ.ae_eventually_mem, hφ.measurableSet⟩

theorem mono {ν : Measure X} {φ : ι → Set X} (hφ : AECover μ l φ) (hle : ν ≤ μ) :
    AECover ν l φ := hφ.mono_ac hle.absolutelyContinuous

end AECover

section MetricSpace

variable [PseudoMetricSpace X] [OpensMeasurableSpace X]

theorem aecover_ball {x : X} {r : ι → ℝ} (hr : Tendsto r l atTop) :
    AECover μ l (fun i ↦ Metric.ball x (r i)) where
  measurableSet _ := Metric.isOpen_ball.measurableSet
  ae_eventually_mem := by
    filter_upwards with y
    filter_upwards [hr (Ioi_mem_atTop (dist x y))] with a ha using by simpa [dist_comm] using ha

theorem aecover_closedBall {x : X} {r : ι → ℝ} (hr : Tendsto r l atTop) :
    AECover μ l (fun i ↦ Metric.closedBall x (r i)) where
  measurableSet _ := Metric.isClosed_closedBall.measurableSet
  ae_eventually_mem := by
    filter_upwards with y
    filter_upwards [hr (Ici_mem_atTop (dist x y))] with a ha using by simpa [dist_comm] using ha

end MetricSpace

section Preorderα

variable [Preorder X] [TopologicalSpace X] [OrderClosedTopology X] [OpensMeasurableSpace X]
  {a b : ι → X}

theorem aecover_Ici (ha : Tendsto a l atBot) : AECover μ l fun i => Ici (a i) where
  ae_eventually_mem := ae_of_all μ ha.eventually_le_atBot
  measurableSet _ := measurableSet_Ici

theorem aecover_Iic (hb : Tendsto b l atTop) : AECover μ l fun i => Iic <| b i :=
  aecover_Ici (X := Xᵒᵈ) hb

theorem aecover_Icc (ha : Tendsto a l atBot) (hb : Tendsto b l atTop) :
    AECover μ l fun i => Icc (a i) (b i) :=
  (aecover_Ici ha).inter (aecover_Iic hb)

end Preorderα

section LinearOrderα

variable [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X] [OpensMeasurableSpace X]
  {a b : ι → X} (ha : Tendsto a l atBot) (hb : Tendsto b l atTop)

include ha in
theorem aecover_Ioi [NoMinOrder X] : AECover μ l fun i => Ioi (a i) where
  ae_eventually_mem := ae_of_all μ ha.eventually_lt_atBot
  measurableSet _ := measurableSet_Ioi

include hb in
theorem aecover_Iio [NoMaxOrder X] : AECover μ l fun i => Iio (b i) := aecover_Ioi (X := Xᵒᵈ) hb

include ha hb

theorem aecover_Ioo [NoMinOrder X] [NoMaxOrder X] : AECover μ l fun i => Ioo (a i) (b i) :=
  (aecover_Ioi ha).inter (aecover_Iio hb)

theorem aecover_Ioc [NoMinOrder X] : AECover μ l fun i => Ioc (a i) (b i) :=
  (aecover_Ioi ha).inter (aecover_Iic hb)

theorem aecover_Ico [NoMaxOrder X] : AECover μ l fun i => Ico (a i) (b i) :=
  (aecover_Ici ha).inter (aecover_Iio hb)

end LinearOrderα

section FiniteIntervals

variable [LinearOrder X] [TopologicalSpace X] [OrderClosedTopology X] [OpensMeasurableSpace X]
  {a b c d : ι → X} {A B : X} (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B))
  (hc : Tendsto c l atBot) (hd : Tendsto d l atTop)

include ha in
theorem aecover_Ioi_of_Ioi : AECover (μ.restrict (Ioi A)) l fun i ↦ Ioi (a i) where
  ae_eventually_mem := (ae_restrict_mem measurableSet_Ioi).mono fun _x hx ↦ ha.eventually <|
    eventually_lt_nhds hx
  measurableSet _ := measurableSet_Ioi

include hb in
theorem aecover_Iio_of_Iio : AECover (μ.restrict (Iio B)) l fun i ↦ Iio (b i) :=
  aecover_Ioi_of_Ioi (X := Xᵒᵈ) hb

include ha in
theorem aecover_Ioi_of_Ici : AECover (μ.restrict (Ioi A)) l fun i ↦ Ici (a i) :=
  (aecover_Ioi_of_Ioi ha).superset (fun _ ↦ Ioi_subset_Ici_self) fun _ ↦ measurableSet_Ici

include hb in
theorem aecover_Iio_of_Iic : AECover (μ.restrict (Iio B)) l fun i ↦ Iic (b i) :=
  aecover_Ioi_of_Ici (X := Xᵒᵈ) hb

include hb hc in
theorem aecover_Iio_of_Ico : AECover (μ.restrict (Iio B)) l fun i ↦ Ico (c i) (b i) where
  ae_eventually_mem := by
    refine (ae_restrict_mem measurableSet_Iio).mono fun _x hx ↦ ?_
    simp only [mem_Ico, eventually_and]
    exact ⟨hc.eventually (eventually_le_atBot _x), hb.eventually (eventually_gt_nhds hx)⟩
  measurableSet _ := measurableSet_Ico

include hd in
theorem aecover_Ici_of_Ico [NoMaxOrder X] : AECover (μ.restrict (Ici B)) l fun i ↦ Ico B (d i) where
  ae_eventually_mem := by
    refine (ae_restrict_mem measurableSet_Ici).mono fun _x hx ↦ ?_
    simp only [mem_Ico, eventually_and]
    exact⟨.of_forall fun i => hx, hd.eventually (eventually_gt_atTop _x)⟩
  measurableSet _ := measurableSet_Ico

include ha hb in
theorem aecover_Ioo_of_Ioo : AECover (μ.restrict <| Ioo A B) l fun i => Ioo (a i) (b i) :=
  ((aecover_Ioi_of_Ioi ha).mono <| Measure.restrict_mono Ioo_subset_Ioi_self le_rfl).inter
    ((aecover_Iio_of_Iio hb).mono <| Measure.restrict_mono Ioo_subset_Iio_self le_rfl)

include ha hb in
theorem aecover_Ioo_of_Icc : AECover (μ.restrict <| Ioo A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).superset (fun _ ↦ Ioo_subset_Icc_self) fun _ ↦ measurableSet_Icc

include ha hb in
theorem aecover_Ioo_of_Ico : AECover (μ.restrict <| Ioo A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).superset (fun _ ↦ Ioo_subset_Ico_self) fun _ ↦ measurableSet_Ico

include ha hb in
theorem aecover_Ioo_of_Ioc : AECover (μ.restrict <| Ioo A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).superset (fun _ ↦ Ioo_subset_Ioc_self) fun _ ↦ measurableSet_Ioc

variable [NullSingletonClass μ]

theorem aecover_Ioc_of_Icc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Icc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ioc_of_Ico (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ico ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ioc_of_Ioc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ioc_of_Ioo (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ioc A B) l fun i => Ioo (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ioc).ge

theorem aecover_Ico_of_Icc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Icc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Ico_of_Ico (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ico ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Ico_of_Ioc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Ico_of_Ioo (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Ico A B) l fun i => Ioo (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Ico).ge

theorem aecover_Icc_of_Icc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Icc (a i) (b i) :=
  (aecover_Ioo_of_Icc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

theorem aecover_Icc_of_Ico (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Ico (a i) (b i) :=
  (aecover_Ioo_of_Ico ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

theorem aecover_Icc_of_Ioc (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Ioc (a i) (b i) :=
  (aecover_Ioo_of_Ioc ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

theorem aecover_Icc_of_Ioo (ha : Tendsto a l (𝓝 A)) (hb : Tendsto b l (𝓝 B)) :
    AECover (μ.restrict <| Icc A B) l fun i => Ioo (a i) (b i) :=
  (aecover_Ioo_of_Ioo ha hb).mono (Measure.restrict_congr_set Ioo_ae_eq_Icc).ge

end FiniteIntervals

protected theorem AECover.restrict {φ : ι → Set X} (hφ : AECover μ l φ) {s : Set X} :
    AECover (μ.restrict s) l φ :=
  hφ.mono Measure.restrict_le_self

theorem aecover_restrict_of_ae_imp {s : Set X} {φ : ι → Set X} (hs : MeasurableSet s)
    (ae_eventually_mem : ∀ᵐ x ∂μ, x ∈ s → ∀ᶠ n in l, x ∈ φ n)
    (measurable : ∀ n, MeasurableSet <| φ n) : AECover (μ.restrict s) l φ where
  ae_eventually_mem := by rwa [ae_restrict_iff' hs]
  measurableSet := measurable

theorem AECover.inter_restrict {φ : ι → Set X} (hφ : AECover μ l φ) {s : Set X}
    (hs : MeasurableSet s) : AECover (μ.restrict s) l fun i => φ i ∩ s :=
  aecover_restrict_of_ae_imp hs
    (hφ.ae_eventually_mem.mono fun _x hx hxs => hx.mono fun _i hi => ⟨hi, hxs⟩) fun i =>
    (hφ.measurableSet i).inter hs

theorem AECover.ae_tendsto_indicator {β : Type*} [Zero β] [TopologicalSpace β] (f : X → β)
    {φ : ι → Set X} (hφ : AECover μ l φ) :
    ∀ᵐ x ∂μ, Tendsto (fun i => (φ i).indicator f x) l (𝓝 <| f x) :=
  hφ.ae_eventually_mem.mono fun _x hx =>
    tendsto_const_nhds.congr' <| hx.mono fun _n hn => (indicator_of_mem hn _).symm

theorem AECover.aemeasurable {β : Type*} [MeasurableSpace β] [l.IsCountablyGenerated] [l.NeBot]
    {f : X → β} {φ : ι → Set X} (hφ : AECover μ l φ)
    (hfm : ∀ i, AEMeasurable f (μ.restrict <| φ i)) : AEMeasurable f μ := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have := aemeasurable_iUnion_iff.mpr fun n : ℕ => hfm (u n)
  rwa [Measure.restrict_eq_self_of_ae_mem] at this
  filter_upwards [hφ.ae_eventually_mem] with x hx using
    mem_iUnion.mpr (hu.eventually hx).exists

theorem AECover.aestronglyMeasurable {Y : Type*} [TopologicalSpace Y] [PseudoMetrizableSpace Y]
    [l.IsCountablyGenerated] [l.NeBot] {f : X → Y} {φ : ι → Set X} (hφ : AECover μ l φ)
    (hfm : ∀ i, AEStronglyMeasurable f (μ.restrict <| φ i)) : AEStronglyMeasurable f μ := by
  obtain ⟨u, hu⟩ := l.exists_seq_tendsto
  have := aestronglyMeasurable_iUnion_iff.mpr fun n : ℕ => hfm (u n)
  rwa [Measure.restrict_eq_self_of_ae_mem] at this
  filter_upwards [hφ.ae_eventually_mem] with x hx using mem_iUnion.mpr (hu.eventually hx).exists

end AECover

theorem AECover.comp_tendsto {α ι ι' : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}
    {l' : Filter ι'} {φ : ι → Set α} (hφ : AECover μ l φ) {u : ι' → ι} (hu : Tendsto u l' l) :
    AECover μ l' (φ ∘ u) where
  ae_eventually_mem := hφ.ae_eventually_mem.mono fun _x hx => hu.eventually hx
  measurableSet i := hφ.measurableSet (u i)

section AECoverUnionInterCountable

variable {α ι : Type*} [Countable ι] [MeasurableSpace α] {μ : Measure α}

theorem AECover.biUnion_Iic_aecover [Preorder ι] {φ : ι → Set α} (hφ : AECover μ atTop φ) :
    AECover μ atTop fun n : ι => ⋃ (k) (_h : k ∈ Iic n), φ k :=
  hφ.superset (fun _ ↦ subset_biUnion_of_mem self_mem_Iic) fun _ ↦ .biUnion (to_countable _)
    fun _ _ ↦ (hφ.measurableSet _)

theorem AECover.biInter_Ici_aecover [Preorder ι] {φ : ι → Set α}
    (hφ : AECover μ atTop φ) : AECover μ atTop fun n : ι => ⋂ (k) (_h : k ∈ Ici n), φ k where
  ae_eventually_mem := hφ.ae_eventually_mem.mono fun x h ↦ by
    simpa only [mem_iInter, mem_Ici, eventually_forall_ge_atTop]
  measurableSet _ := .biInter (to_countable _) fun n _ => hφ.measurableSet n

end AECoverUnionInterCountable

section Lintegral

variable {α ι : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι}

private theorem lintegral_tendsto_of_monotone_of_nat {φ : ℕ → Set α} (hφ : AECover μ atTop φ)
    (hmono : Monotone φ) {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ) :
    Tendsto (fun i => ∫⁻ x in φ i, f x ∂μ) atTop (𝓝 <| ∫⁻ x, f x ∂μ) :=
  let F n := (φ n).indicator f
  have key₁ : ∀ n, AEMeasurable (F n) μ := fun n => hfm.indicator (hφ.measurableSet n)
  have key₂ : ∀ᵐ x : α ∂μ, Monotone fun n => F n x := ae_of_all _ fun x _i _j hij => by
    dsimp [F]; grw [hmono hij]
  have key₃ : ∀ᵐ x : α ∂μ, Tendsto (fun n => F n x) atTop (𝓝 (f x)) := hφ.ae_tendsto_indicator f
  (lintegral_tendsto_of_tendsto_of_monotone key₁ key₂ key₃).congr fun n =>
    lintegral_indicator (hφ.measurableSet n) _

theorem AECover.lintegral_tendsto_of_nat {φ : ℕ → Set α} (hφ : AECover μ atTop φ) {f : α → ℝ≥0∞}
    (hfm : AEMeasurable f μ) : Tendsto (∫⁻ x in φ ·, f x ∂μ) atTop (𝓝 <| ∫⁻ x, f x ∂μ) := by
  have lim₁ := lintegral_tendsto_of_monotone_of_nat hφ.biInter_Ici_aecover
    (fun i j hij => biInter_subset_biInter_left (Ici_subset_Ici.mpr hij)) hfm
  have lim₂ := lintegral_tendsto_of_monotone_of_nat hφ.biUnion_Iic_aecover
    (fun i j hij => biUnion_subset_biUnion_left (Iic_subset_Iic.mpr hij)) hfm
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le lim₁ lim₂ (fun n ↦ ?_) fun n ↦ ?_
  exacts [lintegral_mono_set (biInter_subset_of_mem self_mem_Ici),
    lintegral_mono_set (subset_biUnion_of_mem self_mem_Iic)]

theorem AECover.lintegral_tendsto_of_countably_generated [l.IsCountablyGenerated] {φ : ι → Set α}
    (hφ : AECover μ l φ) {f : α → ℝ≥0∞} (hfm : AEMeasurable f μ) :
    Tendsto (fun i => ∫⁻ x in φ i, f x ∂μ) l (𝓝 <| ∫⁻ x, f x ∂μ) :=
  tendsto_of_seq_tendsto fun _u hu => (hφ.comp_tendsto hu).lintegral_tendsto_of_nat hfm

theorem AECover.lintegral_eq_of_tendsto [l.NeBot] [l.IsCountablyGenerated] {φ : ι → Set α}
    (hφ : AECover μ l φ) {f : α → ℝ≥0∞} (I : ℝ≥0∞) (hfm : AEMeasurable f μ)
    (htendsto : Tendsto (fun i => ∫⁻ x in φ i, f x ∂μ) l (𝓝 I)) : ∫⁻ x, f x ∂μ = I :=
  tendsto_nhds_unique (hφ.lintegral_tendsto_of_countably_generated hfm) htendsto

theorem AECover.iSup_lintegral_eq_of_countably_generated [Nonempty ι] [l.NeBot]
    [l.IsCountablyGenerated] {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → ℝ≥0∞}
    (hfm : AEMeasurable f μ) : ⨆ i : ι, ∫⁻ x in φ i, f x ∂μ = ∫⁻ x, f x ∂μ := by
  have := hφ.lintegral_tendsto_of_countably_generated hfm
  refine ciSup_eq_of_forall_le_of_forall_lt_exists_gt
    (fun i => lintegral_mono' Measure.restrict_le_self le_rfl) fun w hw => ?_
  exact (this.eventually_const_lt hw).exists

end Lintegral

section Integrable

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} [NormedAddCommGroup E]

theorem AECover.integrable_of_lintegral_eNorm_bounded [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfm : AEStronglyMeasurable f μ)
    (hbounded : ∀ᶠ i in l, ∫⁻ x in φ i, ‖f x‖ₑ ∂μ ≤ ENNReal.ofReal I) : Integrable f μ := by
  refine ⟨hfm, (le_of_tendsto ?_ hbounded).trans_lt ENNReal.ofReal_lt_top⟩
  exact hφ.lintegral_tendsto_of_countably_generated hfm.eNorm

@[deprecated (since := "2026-11-06")]
alias AECover.integrable_of_lintegral_enorm_bounded := AECover.integrable_of_lintegral_eNorm_bounded

theorem AECover.integrable_of_lintegral_eNorm_tendsto [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfm : AEStronglyMeasurable f μ)
    (htendsto : Tendsto (fun i => ∫⁻ x in φ i, ‖f x‖ₑ ∂μ) l (𝓝 <| .ofReal I)) :
    Integrable f μ := by
  refine hφ.integrable_of_lintegral_eNorm_bounded (max 1 (I + 1)) hfm ?_
  refine htendsto.eventually (ge_mem_nhds ?_)
  refine (ENNReal.ofReal_lt_ofReal_iff (lt_max_of_lt_left zero_lt_one)).2 ?_
  exact lt_max_of_lt_right (lt_add_one I)

@[deprecated (since := "2026-11-06")]
alias AECover.integrable_of_lintegral_enorm_tendsto := AECover.integrable_of_lintegral_eNorm_tendsto

theorem AECover.integrable_of_lintegral_eNorm_bounded' [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ≥0) (hfm : AEStronglyMeasurable f μ)
    (hbounded : ∀ᶠ i in l, ∫⁻ x in φ i, ‖f x‖ₑ ∂μ ≤ I) : Integrable f μ :=
  hφ.integrable_of_lintegral_eNorm_bounded I hfm
    (by simpa only [ENNReal.ofReal_coe_nnreal] using hbounded)

@[deprecated (since := "2026-11-06")]
alias AECover.integrable_of_lintegral_enorm_bounded' :=
  AECover.integrable_of_lintegral_eNorm_bounded'

theorem AECover.integrable_of_lintegral_eNorm_tendsto' [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ≥0) (hfm : AEStronglyMeasurable f μ)
    (htendsto : Tendsto (fun i => ∫⁻ x in φ i, ‖f x‖ₑ ∂μ) l (𝓝 I)) : Integrable f μ :=
  hφ.integrable_of_lintegral_eNorm_tendsto I hfm
    (by simpa only [ENNReal.ofReal_coe_nnreal] using htendsto)

@[deprecated (since := "2026-11-06")]
alias AECover.integrable_of_lintegral_enorm_tendsto' :=
  AECover.integrable_of_lintegral_eNorm_tendsto'

theorem AECover.integrable_of_integral_norm_bounded [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (hbounded : ∀ᶠ i in l, (∫ x in φ i, ‖f x‖ ∂μ) ≤ I) : Integrable f μ := by
  have hfm : AEStronglyMeasurable f μ :=
    hφ.aestronglyMeasurable fun i => (hfi i).aestronglyMeasurable
  refine hφ.integrable_of_lintegral_eNorm_bounded I hfm ?_
  conv at hbounded in integral _ _ =>
    rw [integral_eq_lintegral_of_nonneg_ae (ae_of_all _ fun x => @norm_nonneg E _ (f x))
        hfm.norm.restrict]
  conv at hbounded in ENNReal.ofReal _ =>
    rw [← coe_nnNorm, ENNReal.ofReal_coe_nnreal]
  refine hbounded.mono fun i hi => ?_
  rw [← ENNReal.ofReal_toReal <| ne_top_of_lt <| hasFiniteIntegral_iff_eNorm.mp (hfi i).2]
  apply ENNReal.ofReal_le_ofReal hi

theorem AECover.integrable_of_integral_norm_tendsto [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → E} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (htendsto : Tendsto (fun i => ∫ x in φ i, ‖f x‖ ∂μ) l (𝓝 I)) : Integrable f μ :=
  let ⟨I', hI'⟩ := htendsto.isBoundedUnder_le
  hφ.integrable_of_integral_norm_bounded I' hfi hI'

theorem AECover.integrable_of_integral_bounded_of_nonneg_ae [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → ℝ} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (hnng : ∀ᵐ x ∂μ, 0 ≤ f x) (hbounded : ∀ᶠ i in l, (∫ x in φ i, f x ∂μ) ≤ I) : Integrable f μ :=
  hφ.integrable_of_integral_norm_bounded I hfi <| hbounded.mono fun _i hi =>
    (integral_congr_ae <| ae_restrict_of_ae <| hnng.mono fun _ => Real.norm_of_nonneg).le.trans hi

theorem AECover.integrable_of_integral_tendsto_of_nonneg_ae [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → ℝ} (I : ℝ) (hfi : ∀ i, IntegrableOn f (φ i) μ)
    (hnng : ∀ᵐ x ∂μ, 0 ≤ f x) (htendsto : Tendsto (fun i => ∫ x in φ i, f x ∂μ) l (𝓝 I)) :
    Integrable f μ :=
  let ⟨I', hI'⟩ := htendsto.isBoundedUnder_le
  hφ.integrable_of_integral_bounded_of_nonneg_ae I' hfi hnng hI'

end Integrable

section Integral

variable {α ι E : Type*} [MeasurableSpace α] {μ : Measure α} {l : Filter ι} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

theorem AECover.integral_tendsto_of_countably_generated [l.IsCountablyGenerated] {φ : ι → Set α}
    (hφ : AECover μ l φ) {f : α → E} (hfi : Integrable f μ) :
    Tendsto (fun i => ∫ x in φ i, f x ∂μ) l (𝓝 <| ∫ x, f x ∂μ) :=
  suffices h : Tendsto (fun i => ∫ x : α, (φ i).indicator f x ∂μ) l (𝓝 (∫ x : α, f x ∂μ)) from by
    convert! h using 2; rw [integral_indicator (hφ.measurableSet _)]
  tendsto_integral_filter_of_dominated_convergence (fun x => ‖f x‖)
    (Eventually.of_forall fun i => hfi.aestronglyMeasurable.indicator <| hφ.measurableSet i)
    (Eventually.of_forall fun _ => ae_of_all _ fun _ => norm_indicator_le_norm_self _ _) hfi.norm
    (hφ.ae_tendsto_indicator f)

/-- Slight reformulation of `MeasureTheory.AECover.integral_tendsto_of_countably_generated`. -/
theorem AECover.integral_eq_of_tendsto [l.NeBot] [l.IsCountablyGenerated] {φ : ι → Set α}
    (hφ : AECover μ l φ) {f : α → E} (I : E) (hfi : Integrable f μ)
    (h : Tendsto (fun n => ∫ x in φ n, f x ∂μ) l (𝓝 I)) : ∫ x, f x ∂μ = I :=
  tendsto_nhds_unique (hφ.integral_tendsto_of_countably_generated hfi) h

theorem AECover.integral_eq_of_tendsto_of_nonneg_ae [l.NeBot] [l.IsCountablyGenerated]
    {φ : ι → Set α} (hφ : AECover μ l φ) {f : α → ℝ} (I : ℝ) (hnng : 0 ≤ᵐ[μ] f)
    (hfi : ∀ n, IntegrableOn f (φ n) μ) (htendsto : Tendsto (fun n => ∫ x in φ n, f x ∂μ) l (𝓝 I)) :
    ∫ x, f x ∂μ = I :=
  have hfi' : Integrable f μ := hφ.integrable_of_integral_tendsto_of_nonneg_ae I hfi hnng htendsto
  hφ.integral_eq_of_tendsto I hfi' htendsto

/-- If `f` vanishes in a neighborhood of `a`, then `∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ`
for all `b` close enough to `a`. -/
theorem eventually_setIntegral_Ioi_eq_of_eventuallyEq_zero [LinearOrder α] [TopologicalSpace α]
    [OrderTopology α] [OpensMeasurableSpace α] {f : α → E} {a : α} (hf : f =ᶠ[𝓝 a] 0) :
    ∀ᶠ b in 𝓝 a, ∫ x in Ioi b, f x ∂μ = ∫ x in Ioi a, f x ∂μ := by
  filter_upwards [tendsto_smallSets_iff.mp (tendsto_const_nhds.uIcc tendsto_id) _ hf] with b hb
  rw [← integral_indicator measurableSet_Ioi, ← integral_indicator measurableSet_Ioi]
  congr 1 with x
  simp only [indicator_apply, mem_Ioi]
  by_cases hx : x ∈ uIcc a b
  · simp [show f x = 0 from hb hx]
  split_ifs with h₁ h₂ h₂ <;> first
    | rfl
    | exact (hx (mem_uIcc.mpr (.inr ⟨h₁.le, not_lt.mp h₂⟩))).elim
    | exact (hx (mem_uIcc.mpr (.inl ⟨h₂.le, not_lt.mp h₁⟩))).elim

end Integral

section IntegrableOfIntervalIntegral

variable {ι E : Type*} {μ : Measure ℝ} {l : Filter ι} [Filter.NeBot l] [IsCountablyGenerated l]
  [NormedAddCommGroup E] {a b : ι → ℝ} {f : ℝ → E}

theorem integrable_of_intervalIntegral_norm_bounded (I : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) (b i)) μ) (ha : Tendsto a l atBot)
    (hb : Tendsto b l atTop) (h : ∀ᶠ i in l, (∫ x in a i..b i, ‖f x‖ ∂μ) ≤ I) : Integrable f μ := by
  have hφ : AECover μ l _ := aecover_Ioc ha hb
  refine hφ.integrable_of_integral_norm_bounded I hfi (h.mp ?_)
  filter_upwards [ha.eventually (eventually_le_atBot 0),
    hb.eventually (eventually_ge_atTop 0)] with i hai hbi ht
  rwa [← intervalIntegral.integral_of_le (hai.trans hbi)]

/-- If `f` is integrable on intervals `Ioc (a i) (b i)`,
where `a i` tends to -∞ and `b i` tends to ∞, and
`∫ x in a i .. b i, ‖f x‖ ∂μ` converges to `I : ℝ` along a filter `l`,
then `f` is integrable on the interval (-∞, ∞) -/
theorem integrable_of_intervalIntegral_norm_tendsto (I : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) (b i)) μ) (ha : Tendsto a l atBot)
    (hb : Tendsto b l atTop) (h : Tendsto (fun i => ∫ x in a i..b i, ‖f x‖ ∂μ) l (𝓝 I)) :
    Integrable f μ :=
  let ⟨I', hI'⟩ := h.isBoundedUnder_le
  integrable_of_intervalIntegral_norm_bounded I' hfi ha hb hI'

theorem integrableOn_Iic_of_intervalIntegral_norm_bounded (I b : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) b) μ) (ha : Tendsto a l atBot)
    (h : ∀ᶠ i in l, (∫ x in a i..b, ‖f x‖ ∂μ) ≤ I) : IntegrableOn f (Iic b) μ := by
  have hφ : AECover (μ.restrict <| Iic b) l _ := aecover_Ioi ha
  have hfi : ∀ i, IntegrableOn f (Ioi (a i)) (μ.restrict <| Iic b) := by
    intro i
    rw [IntegrableOn, Measure.restrict_restrict (hφ.measurableSet i)]
    exact hfi i
  refine hφ.integrable_of_integral_norm_bounded I hfi (h.mp ?_)
  filter_upwards [ha.eventually (eventually_le_atBot b)] with i hai
  rw [intervalIntegral.integral_of_le hai, Measure.restrict_restrict (hφ.measurableSet i)]
  exact id

/-- If `f` is integrable on intervals `Ioc (a i) b`,
where `a i` tends to -∞, and
`∫ x in a i .. b, ‖f x‖ ∂μ` converges to `I : ℝ` along a filter `l`,
then `f` is integrable on the interval (-∞, b) -/
theorem integrableOn_Iic_of_intervalIntegral_norm_tendsto (I b : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc (a i) b) μ) (ha : Tendsto a l atBot)
    (h : Tendsto (fun i => ∫ x in a i..b, ‖f x‖ ∂μ) l (𝓝 I)) : IntegrableOn f (Iic b) μ :=
  let ⟨I', hI'⟩ := h.isBoundedUnder_le
  integrableOn_Iic_of_intervalIntegral_norm_bounded I' b hfi ha hI'

theorem integrableOn_Ioi_of_intervalIntegral_norm_bounded (I a : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc a (b i)) μ) (hb : Tendsto b l atTop)
    (h : ∀ᶠ i in l, (∫ x in a..b i, ‖f x‖ ∂μ) ≤ I) : IntegrableOn f (Ioi a) μ := by
  have hφ : AECover (μ.restrict <| Ioi a) l _ := aecover_Iic hb
  have hfi : ∀ i, IntegrableOn f (Iic (b i)) (μ.restrict <| Ioi a) := by
    intro i
    rw [IntegrableOn, Measure.restrict_restrict (hφ.measurableSet i), inter_comm]
    exact hfi i
  refine hφ.integrable_of_integral_norm_bounded I hfi (h.mp ?_)
  filter_upwards [hb.eventually (eventually_ge_atTop a)] with i hbi
  rw [intervalIntegral.integral_of_le hbi, Measure.restrict_restrict (hφ.measurableSet i),
    inter_comm]
  exact id

/-- If `f` is integrable on intervals `Ioc a (b i)`,
where `b i` tends to ∞, and
`∫ x in a .. b i, ‖f x‖ ∂μ` converges to `I : ℝ` along a filter `l`,
then `f` is integrable on the interval (a, ∞) -/
theorem integrableOn_Ioi_of_intervalIntegral_norm_tendsto (I a : ℝ)
    (hfi : ∀ i, IntegrableOn f (Ioc a (b i)) μ) (hb : Tendsto b l atTop)
    (h : Tendsto (fun i => ∫ x in a..b i, ‖f x‖ ∂μ) l (𝓝 I)) : IntegrableOn f (Ioi a) μ :=
  let ⟨I', hI'⟩ := h.isBoundedUnder_le
  integrableOn_Ioi_of_intervalIntegral_norm_bounded I' a hfi hb hI'

theorem integrableOn_Ioc_of_intervalIntegral_norm_bounded {I a₀ b₀ : ℝ}
    (hfi : ∀ i, IntegrableOn f <| Ioc (a i) (b i)) (ha : Tendsto a l <| 𝓝 a₀)
    (hb : Tendsto b l <| 𝓝 b₀) (h : ∀ᶠ i in l, (∫ x in Ioc (a i) (b i), ‖f x‖) ≤ I) :
    IntegrableOn f (Ioc a₀ b₀) := by
  refine (aecover_Ioc_of_Ioc ha hb).integrable_of_integral_norm_bounded I
    (fun i => (hfi i).restrict) (h.mono fun i hi ↦ ?_)
  rw [Measure.restrict_restrict measurableSet_Ioc]
  grw [← hi]
  gcongr
  · apply ae_of_all
    simp
  · exact (hfi i).norm
  · exact inter_subset_left

theorem integrableOn_Ioc_of_intervalIntegral_norm_bounded_left {I a₀ b : ℝ}
    (hfi : ∀ i, IntegrableOn f <| Ioc (a i) b) (ha : Tendsto a l <| 𝓝 a₀)
    (h : ∀ᶠ i in l, (∫ x in Ioc (a i) b, ‖f x‖) ≤ I) : IntegrableOn f (Ioc a₀ b) :=
  integrableOn_Ioc_of_intervalIntegral_norm_bounded hfi ha tendsto_const_nhds h

theorem integrableOn_Ioc_of_intervalIntegral_norm_bounded_right {I a b₀ : ℝ}
    (hfi : ∀ i, IntegrableOn f <| Ioc a (b i)) (hb : Tendsto b l <| 𝓝 b₀)
    (h : ∀ᶠ i in l, (∫ x in Ioc a (b i), ‖f x‖) ≤ I) : IntegrableOn f (Ioc a b₀) :=
  integrableOn_Ioc_of_intervalIntegral_norm_bounded hfi tendsto_const_nhds hb h

end IntegrableOfIntervalIntegral

section IntegralOfIntervalIntegral

variable {ι E : Type*} {μ : Measure ℝ} {l : Filter ι} [IsCountablyGenerated l]
  [NormedAddCommGroup E] [NormedSpace ℝ E] {a b : ι → ℝ} {f : ℝ → E}

theorem intervalIntegral_tendsto_integral (hfi : Integrable f μ) (ha : Tendsto a l atBot)
    (hb : Tendsto b l atTop) : Tendsto (fun i => ∫ x in a i..b i, f x ∂μ) l (𝓝 <| ∫ x, f x ∂μ) := by
  let φ i := Ioc (a i) (b i)
  have hφ : AECover μ l φ := aecover_Ioc ha hb
  refine (hφ.integral_tendsto_of_countably_generated hfi).congr' ?_
  filter_upwards [ha.eventually (eventually_le_atBot 0),
    hb.eventually (eventually_ge_atTop 0)] with i hai hbi
  exact (intervalIntegral.integral_of_le (hai.trans hbi)).symm

theorem intervalIntegral_tendsto_integral_Iic (b : ℝ) (hfi : IntegrableOn f (Iic b) μ)
    (ha : Tendsto a l atBot) :
    Tendsto (fun i => ∫ x in a i..b, f x ∂μ) l (𝓝 <| ∫ x in Iic b, f x ∂μ) := by
  let φ i := Ioi (a i)
  have hφ : AECover (μ.restrict <| Iic b) l φ := aecover_Ioi ha
  refine (hφ.integral_tendsto_of_countably_generated hfi).congr' ?_
  filter_upwards [ha.eventually (eventually_le_atBot b)] with i hai
  rw [intervalIntegral.integral_of_le hai, Measure.restrict_restrict (hφ.measurableSet i)]
  rfl

theorem tendsto_integral_Iic_zero (ha : Tendsto a l atBot) :
    Tendsto (fun i => ∫ x in Iic (a i), f x ∂μ) l (𝓝 0) := by
  by_cases! h : ∀ b, ¬ IntegrableOn f (Iic b) μ
  · exact tendsto_const_nhds.congr (fun i => (integral_undef (h (a i))).symm)
  obtain ⟨b, hb⟩ := h
  have : ∀ᶠ i in l, ∫ x in Iic b, f x ∂μ - ∫ x in a i..b, f x ∂μ = ∫ x in Iic (a i), f x ∂μ := by
    filter_upwards [ha.eventually_mem (Iic_mem_atBot b)] with i hi
    rw [sub_eq_iff_comm,
      intervalIntegral.integral_Iic_sub_Iic (hb.mono_set (Iic_subset_Iic.2 hi)) hb]
  rw [← sub_self (∫ x in Iic b, f x ∂μ)]
  exact Tendsto.congr' this (Tendsto.const_sub _ <| intervalIntegral_tendsto_integral_Iic b hb ha)

theorem tendsto_integral_Ico_integral_Iio (b : ℝ) (hfi : IntegrableOn f (Iio b) μ)
    (ha : Tendsto a l atBot) :
    Tendsto (fun i => ∫ x in Ico (a i) b, f x ∂μ) l (𝓝 <| ∫ x in Iio b, f x ∂μ) :=
  ((aecover_Iio_of_Ico tendsto_const_nhds ha).integral_tendsto_of_countably_generated hfi).congr'
    (by simp)

theorem tendsto_integral_Iio_zero (ha : Tendsto a l atBot) :
    Tendsto (fun i => ∫ x in Iio (a i), f x ∂μ) l (𝓝 0) := by
  by_cases! h : ∀ b, ¬ IntegrableOn f (Iio b) μ
  · exact tendsto_const_nhds.congr (fun i => (integral_undef (h (a i))).symm)
  obtain ⟨b, hb⟩ := h
  have : ∀ᶠ i in l, ∫ x in Iio b, f x ∂μ - ∫ x in Ico (a i) b, f x ∂μ =
      ∫ x in Iio (a i), f x ∂μ := by
    filter_upwards [ha.eventually_mem (Iic_mem_atBot b)] with i hi
    rw [sub_eq_iff_comm, intervalIntegral.integral_Iio_sub_Iio hb hi]
  rw [← sub_self (∫ x in Iio b, f x ∂μ)]
  exact Tendsto.congr' this (Tendsto.const_sub _ <| tendsto_integral_Ico_integral_Iio b hb ha)

theorem intervalIntegral_tendsto_integral_Ioi (a : ℝ) (hfi : IntegrableOn f (Ioi a) μ)
    (hb : Tendsto b l atTop) :
    Tendsto (fun i => ∫ x in a..b i, f x ∂μ) l (𝓝 <| ∫ x in Ioi a, f x ∂μ) := by
  let φ i := Iic (b i)
  have hφ : AECover (μ.restrict <| Ioi a) l φ := aecover_Iic hb
  refine (hφ.integral_tendsto_of_countably_generated hfi).congr' ?_
  filter_upwards [hb.eventually (eventually_ge_atTop a)] with i hbi
  rw [intervalIntegral.integral_of_le hbi, Measure.restrict_restrict (hφ.measurableSet i),
    inter_comm]
  rfl

theorem tendsto_integral_Ioi_zero (hb : Tendsto b l atTop) :
    Tendsto (fun i => ∫ x in Ioi (b i), f x ∂μ) l (𝓝 0) := by
  by_cases! h : ∀ a, ¬ IntegrableOn f (Ioi a) μ
  · exact tendsto_const_nhds.congr (fun i => (integral_undef (h (b i))).symm)
  obtain ⟨a, ha⟩ := h
  have : ∀ᶠ i in l, ∫ x in Ioi a, f x ∂μ - ∫ x in a..b i, f x ∂μ = ∫ x in Ioi (b i), f x ∂μ := by
    filter_upwards [hb.eventually_mem (Ici_mem_atTop a)] with i hi
    rw [sub_eq_iff_eq_add',
      intervalIntegral.integral_interval_add_Ioi ha (ha.mono_set (Ioi_subset_Ioi hi))]
  rw [← sub_self (∫ x in Ioi a, f x ∂μ)]
  exact Tendsto.congr' this (Tendsto.const_sub _ <| intervalIntegral_tendsto_integral_Ioi a ha hb)

theorem tendsto_integral_Ico_integral_Ici (b : ℝ) (hfi : IntegrableOn f (Ici b) μ)
    (ha : Tendsto a l atTop) :
    Tendsto (fun i => ∫ x in Ico b (a i), f x ∂μ) l (𝓝 <| ∫ x in Ici b, f x ∂μ) :=
  ((aecover_Ici_of_Ico ha).integral_tendsto_of_countably_generated hfi).congr' (by simp)

theorem tendsto_integral_Ici_zero (ha : Tendsto a l atTop) :
    Tendsto (fun i => ∫ x in Ici (a i), f x ∂μ) l (𝓝 0) := by
  by_cases! h : ∀ b, ¬ IntegrableOn f (Ici b) μ
  · exact tendsto_const_nhds.congr (fun i => (integral_undef (h (a i))).symm)
  obtain ⟨b, hb⟩ := h
  have : ∀ᶠ i in l, ∫ x in Ici b, f x ∂μ - ∫ x in Ico b (a i), f x ∂μ =
      ∫ x in Ici (a i), f x ∂μ := by
    filter_upwards [ha.eventually_mem (Ici_mem_atTop b)] with i hi
    rw [sub_eq_iff_comm, intervalIntegral.integral_Ici_sub_Ici hb hi]
  rw [← sub_self (∫ x in Ici b, f x ∂μ)]
  exact Tendsto.congr' this (Tendsto.const_sub _ <| tendsto_integral_Ico_integral_Ici b hb ha)

end IntegralOfIntervalIntegral

open Real

open scoped Interval

section IoiFTC1

open Asymptotics

variable {E : Type*} {f : ℝ → E} [NormedAddCommGroup E]

/-- If `f` is integrable on `(a, +∞)` and `a < x`, then `f` is integrable on `(y, +∞)` for all `y`
in a neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhds_Ioi {μ : Measure ℝ} {a x : ℝ}
    (hf : IntegrableOn f (Ioi a) μ) (hax : a < x) :
    ∀ᶠ y in 𝓝 x, IntegrableOn f (Ioi y) μ :=
  eventually_of_mem (Ioi_mem_nhds hax) fun _ hy ↦ hf.mono_set (Ioi_subset_Ioi hy.le)

/-- If `f` is integrable on `[a, +∞)` and `a < x`, then `f` is integrable on `[y, +∞)` for all `y`
in a neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhds_Ici {μ : Measure ℝ} {a x : ℝ}
    (hf : IntegrableOn f (Ici a) μ) (hax : a < x) :
    ∀ᶠ y in 𝓝 x, IntegrableOn f (Ici y) μ :=
  eventually_of_mem (Ioi_mem_nhds hax) fun _ hy ↦ hf.mono_set (Ici_subset_Ici.2 hy.le)

/-- If `f` is integrable on `(x, +∞)`, then `f` is integrable on `(y, +∞)` for all `y` in a
right-neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhdsGE_Ioi {μ : Measure ℝ} {x : ℝ}
    (hf : IntegrableOn f (Ioi x) μ) :
    ∀ᶠ y in 𝓝[≥] x, IntegrableOn f (Ioi y) μ :=
  eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ hf.mono_set (Ioi_subset_Ioi hy)

/-- If `f` is integrable on `[x, +∞)`, then `f` is integrable on `[y, +∞)` for all `y` in a
right-neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhdsGE_Ici {μ : Measure ℝ} {x : ℝ}
    (hf : IntegrableOn f (Ici x) μ) :
    ∀ᶠ y in 𝓝[≥] x, IntegrableOn f (Ici y) μ :=
  eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ hf.mono_set (Ici_subset_Ici.2 hy)

private lemma integrableOn_Ioi_iff_of_intervalIntegrable {x y : ℝ}
    (hxy : IntervalIntegrable f volume x y) :
    IntegrableOn f (Ioi y) ↔ IntegrableOn f (Ioi x) := by
  rcases le_total x y with h | h
  · rw [← Ioc_union_Ioi_eq_Ioi h, integrableOn_union, and_iff_right hxy.1]
  · rw [← Ioc_union_Ioi_eq_Ioi h, integrableOn_union, and_iff_right hxy.2]

variable [NormedSpace ℝ E]

private lemma integral_Ioi_sub_linear_isLittleO_of_tendsto_ae_aux [CompleteSpace E]
    {ι : Type*} {x : ℝ} {c : E} {l l' : Filter ℝ} {lt : Filter ι} {u v : ι → ℝ}
    (hftc : intervalIntegral.FTCFilter x l l') (hf : ∀ᶠ y in l, IntegrableOn f (Ioi y))
    (hmeas : StronglyMeasurableAtFilter f l') (hlim : Tendsto f (l' ⊓ ae volume) (𝓝 c))
    (hu : Tendsto u lt l) (hv : Tendsto v lt l) :
    (fun i ↦ ((∫ t in Ioi (v i), f t) - ∫ t in Ioi (u i), f t) - (v i - u i) • (-c))
      =o[lt] (v - u) := by
  have := hftc
  refine ((intervalIntegral.integral_sub_linear_isLittleO_of_tendsto_ae hmeas hlim hu hv).neg_left
    ).congr' ?_ EventuallyEq.rfl
  filter_upwards [hu.eventually hf, hv.eventually hf] with i hui hvi
  rw [← intervalIntegral.integral_Ioi_sub_Ioi' hui hvi]
  simp [smul_neg, sub_eq_add_neg, add_comm]

section Complete

variable [CompleteSpace E]

/-- *Fundamental theorem of calculus-1* for right tail integrals over `(y, +∞)`, filter version.
If `(l, l')` is an `intervalIntegral.FTCFilter` pair around `x`, `f` is integrable on `(y, +∞)`
eventually along `l`, and `f` has a finite limit `c` almost surely along `l'`, then
`(∫ t in Ioi (v i), f t) - (∫ t in Ioi (u i), f t) = (v i - u i) • (-c) + o(v i - u i)`. -/
theorem integral_Ioi_sub_linear_isLittleO_of_tendsto_ae {ι : Type*} {x : ℝ} {c : E}
    {l l' : Filter ℝ} {lt : Filter ι} {u v : ι → ℝ} [hftc : intervalIntegral.FTCFilter x l l']
    (hf : ∀ᶠ y in l, IntegrableOn f (Ioi y))
    (hlim : Tendsto f (l' ⊓ ae volume) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l) :
    (fun i ↦ ((∫ t in Ioi (v i), f t) - ∫ t in Ioi (u i), f t) - (v i - u i) • (-c))
      =o[lt] (v - u) := by
  by_cases hmem : Ici x ∈ l
  · have hfx : IntegrableOn f (Ioi x) := hf.filter_mono hftc.pure_le
    have := hftc.meas_gen
    have := (measurableSet_Ioi : MeasurableSet (Ioi x)).principal_isMeasurablyGenerated
    have hftc' : intervalIntegral.FTCFilter x l (l' ⊓ 𝓟 (Ioi x)) :=
      { tendsto_Ixx := by
          rw [smallSets_inf, tendsto_inf]
          refine ⟨TendstoIxxClass.tendsto_Ixx, ?_⟩
          rw [tendsto_smallSets_iff]
          intro s hs
          filter_upwards [prod_mem_prod hmem univ_mem] with p hp t ht
          exact hs (lt_of_le_of_lt hp.1 ht.1)
        pure_le := hftc.pure_le
        le_nhds := inf_le_left.trans hftc.le_nhds }
    exact integral_Ioi_sub_linear_isLittleO_of_tendsto_ae_aux hftc' hf
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hfx.aestronglyMeasurable
        (mem_inf_of_right (mem_principal_self _)))
      (hlim.mono_left (inf_le_inf_right _ inf_le_left)) hu hv
  · have hlt : ∃ᶠ y in l, y < x := fun h ↦ hmem (h.mono fun _ ↦ not_lt.1)
    obtain ⟨a, hax, hfa⟩ := (hlt.and_eventually hf).exists
    exact integral_Ioi_sub_linear_isLittleO_of_tendsto_ae_aux hftc hf
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hfa.aestronglyMeasurable
        (hftc.le_nhds (Ioi_mem_nhds hax))) hlim hu hv

/-- *Fundamental theorem of calculus-1* for right tail integrals over `[y, +∞)`, filter version. -/
theorem integral_Ici_sub_linear_isLittleO_of_tendsto_ae {ι : Type*} {x : ℝ} {c : E}
    {l l' : Filter ℝ} {lt : Filter ι} {u v : ι → ℝ} [intervalIntegral.FTCFilter x l l']
    (hf : ∀ᶠ y in l, IntegrableOn f (Ici y))
    (hlim : Tendsto f (l' ⊓ ae volume) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l) :
    (fun i ↦ ((∫ t in Ici (v i), f t) - ∫ t in Ici (u i), f t) - (v i - u i) • (-c))
      =o[lt] (v - u) := by
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact integral_Ioi_sub_linear_isLittleO_of_tendsto_ae
    (hf.mono fun _ ↦ (integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).1) hlim hu hv

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Ioi y, f t` assuming an
almost-everywhere limit along the inner filter `l`. -/
theorem hasDerivWithinAt_integral_Ioi_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ioi y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    HasDerivWithinAt (fun y ↦ ∫ t in Ioi y, f t) (-c) s x :=
  .of_isLittleO <| integral_Ioi_sub_linear_isLittleO_of_tendsto_ae hf hlim
    (tendsto_const_pure.mono_right intervalIntegral.FTCFilter.pure_le) tendsto_id

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Ioi y, f t`. -/
theorem hasDerivWithinAt_integral_Ioi {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ioi y))
    (hcont : Tendsto f l (𝓝 (f x))) :
    HasDerivWithinAt (fun y ↦ ∫ t in Ioi y, f t) (-f x) s x :=
  hasDerivWithinAt_integral_Ioi_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Ioi y, f t`
assuming an almost-everywhere limit along `l`. -/
theorem derivWithin_integral_Ioi_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ioi y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Ioi y, f t) s x = -c :=
  (hasDerivWithinAt_integral_Ioi_of_tendsto_ae hf hlim).derivWithin hs

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Ioi y, f t`. -/
theorem derivWithin_integral_Ioi {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ioi y))
    (hcont : Tendsto f l (𝓝 (f x)))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Ioi y, f t) s x = -f x :=
  (hasDerivWithinAt_integral_Ioi hf hcont).derivWithin hs

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Ici y, f t` assuming an
almost-everywhere limit along the inner filter `l`. -/
theorem hasDerivWithinAt_integral_Ici_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ici y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    HasDerivWithinAt (fun y ↦ ∫ t in Ici y, f t) (-c) s x := by
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact hasDerivWithinAt_integral_Ioi_of_tendsto_ae
    (hf.mono fun _ ↦ (integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).1) hlim

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Ici y, f t`. -/
theorem hasDerivWithinAt_integral_Ici {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ici y))
    (hcont : Tendsto f l (𝓝 (f x))) :
    HasDerivWithinAt (fun y ↦ ∫ t in Ici y, f t) (-f x) s x :=
  hasDerivWithinAt_integral_Ici_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Ici y, f t`
assuming an almost-everywhere limit along `l`. -/
theorem derivWithin_integral_Ici_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ici y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Ici y, f t) s x = -c :=
  (hasDerivWithinAt_integral_Ici_of_tendsto_ae hf hlim).derivWithin hs

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Ici y, f t`. -/
theorem derivWithin_integral_Ici {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ici y))
    (hcont : Tendsto f l (𝓝 (f x)))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Ici y, f t) s x = -f x :=
  (hasDerivWithinAt_integral_Ici hf hcont).derivWithin hs

/-- The integral over `(y, +∞)` is strictly differentiable at `x` with derivative `-c` when `f` is
integrable on `(y, +∞)` near `x` and tends to `c` almost surely at `x`. -/
theorem hasStrictDerivAt_integral_Ioi_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ioi y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasStrictDerivAt (fun y ↦ ∫ t in Ioi y, f t) (-c) x :=
  .of_isLittleO <| integral_Ioi_sub_linear_isLittleO_of_tendsto_ae hf hlim
    continuousAt_snd continuousAt_fst

/-- The integral over `(y, +∞)` is strictly differentiable at `x` with derivative `-f x` when `f`
is integrable on `(y, +∞)` near `x` and continuous at `x`. -/
theorem hasStrictDerivAt_integral_Ioi {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ioi y))
    (hcont : ContinuousAt f x) :
    HasStrictDerivAt (fun y ↦ ∫ t in Ioi y, f t) (-f x) x :=
  hasStrictDerivAt_integral_Ioi_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- The integral over `(y, +∞)` has derivative `-c` at `x` when `f` is integrable on `(y, +∞)` near
`x` and tends to `c` almost surely at `x`. -/
theorem hasDerivAt_integral_Ioi_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ioi y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasDerivAt (fun y ↦ ∫ t in Ioi y, f t) (-c) x :=
  (hasStrictDerivAt_integral_Ioi_of_tendsto_ae hf hlim).hasDerivAt

/-- The integral over `(y, +∞)` has derivative `-f x` at `x` when `f` is integrable on `(y, +∞)`
near `x` and continuous at `x`. -/
theorem hasDerivAt_integral_Ioi {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ioi y))
    (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ t in Ioi y, f t) (-f x) x :=
  (hasStrictDerivAt_integral_Ioi hf hcont).hasDerivAt

/-- The derivative of `y ↦ ∫ t in Ioi y, f t` at `x` equals `-c` when `f` is integrable on
`(y, +∞)` near `x` and tends to `c` almost surely at `x`. -/
theorem deriv_integral_Ioi_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ioi y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    deriv (fun y ↦ ∫ t in Ioi y, f t) x = -c :=
  (hasDerivAt_integral_Ioi_of_tendsto_ae hf hlim).deriv

/-- The derivative of `y ↦ ∫ t in Ioi y, f t` at `x` equals `-f x` when `f` is integrable on
`(y, +∞)` near `x` and continuous at `x`. -/
theorem deriv_integral_Ioi {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ioi y))
    (hcont : ContinuousAt f x) :
    deriv (fun y ↦ ∫ t in Ioi y, f t) x = -f x :=
  (hasDerivAt_integral_Ioi hf hcont).deriv

/-- The integral over `[y, +∞)` is strictly differentiable at `x` with derivative `-c` when `f` is
integrable on `[y, +∞)` near `x` and tends to `c` almost surely at `x`. -/
theorem hasStrictDerivAt_integral_Ici_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ici y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasStrictDerivAt (fun y ↦ ∫ t in Ici y, f t) (-c) x := by
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact hasStrictDerivAt_integral_Ioi_of_tendsto_ae
    (hf.mono fun _ ↦ (integrableOn_Ici_iff_integrableOn_Ioi eNorm_ne_top).1) hlim

/-- The integral over `[y, +∞)` is strictly differentiable at `x` with derivative `-f x` when `f`
is integrable on `[y, +∞)` near `x` and continuous at `x`. -/
theorem hasStrictDerivAt_integral_Ici {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ici y))
    (hcont : ContinuousAt f x) :
    HasStrictDerivAt (fun y ↦ ∫ t in Ici y, f t) (-f x) x :=
  hasStrictDerivAt_integral_Ici_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- The integral over `[y, +∞)` has derivative `-c` at `x` when `f` is integrable on `[y, +∞)` near
`x` and tends to `c` almost surely at `x`. -/
theorem hasDerivAt_integral_Ici_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ici y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasDerivAt (fun y ↦ ∫ t in Ici y, f t) (-c) x :=
  (hasStrictDerivAt_integral_Ici_of_tendsto_ae hf hlim).hasDerivAt

/-- The integral over `[y, +∞)` has derivative `-f x` at `x` when `f` is integrable on `[y, +∞)`
near `x` and continuous at `x`. -/
theorem hasDerivAt_integral_Ici {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ici y))
    (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ t in Ici y, f t) (-f x) x :=
  (hasStrictDerivAt_integral_Ici hf hcont).hasDerivAt

/-- The derivative of `y ↦ ∫ t in Ici y, f t` at `x` equals `-c` when `f` is integrable on
`[y, +∞)` near `x` and tends to `c` almost surely at `x`. -/
theorem deriv_integral_Ici_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ici y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    deriv (fun y ↦ ∫ t in Ici y, f t) x = -c :=
  (hasDerivAt_integral_Ici_of_tendsto_ae hf hlim).deriv

/-- The derivative of `y ↦ ∫ t in Ici y, f t` at `x` equals `-f x` when `f` is integrable on
`[y, +∞)` near `x` and continuous at `x`. -/
theorem deriv_integral_Ici {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Ici y))
    (hcont : ContinuousAt f x) :
    deriv (fun y ↦ ∫ t in Ici y, f t) x = -f x :=
  (hasDerivAt_integral_Ici hf hcont).deriv

end Complete

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Ioi y, f t` without
assuming `[CompleteSpace E]` or integrability on `(x, +∞)`. -/
theorem differentiableWithinAt_integral_Ioi_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ}
    {l : Filter ℝ} [intervalIntegral.FTCFilter x (𝓝[s] x) l]
    (hmeas : StronglyMeasurableAtFilter f l) (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Ioi y, f t) s x := by
  by_cases hE : CompleteSpace E; swap
  · simpa [integral_of_not_completeSpace hE] using differentiableWithinAt_const (0 : E)
  have := intervalIntegral.FTCFilter.meas_gen (𝓝[s] x)
  have hint : ∀ᶠ y in 𝓝[s] x, IntervalIntegrable f volume x y :=
    hlim.eventually_intervalIntegrable_ae hmeas
      (intervalIntegral.FTCFilter.finiteAt_inner (𝓝[s] x))
      (tendsto_const_pure.mono_right intervalIntegral.FTCFilter.pure_le) tendsto_id
  by_cases hx : IntegrableOn f (Ioi x)
  · have hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Ioi y) :=
      hint.mono fun _ hxy ↦ (integrableOn_Ioi_iff_of_intervalIntegrable hxy).2 hx
    exact (hasDerivWithinAt_integral_Ioi_of_tendsto_ae hf hlim).differentiableWithinAt
  · refine (differentiableWithinAt_const (0 : E)).congr_of_eventuallyEq ?_ (integral_undef hx)
    exact hint.mono fun _ hxy ↦
      integral_undef fun hy ↦ hx ((integrableOn_Ioi_iff_of_intervalIntegrable hxy).1 hy)

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Ioi y, f t` without
assuming `[CompleteSpace E]` or integrability. -/
theorem differentiableWithinAt_integral_Ioi {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hmeas : StronglyMeasurableAtFilter f l)
    (hcont : Tendsto f l (𝓝 (f x))) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Ioi y, f t) s x :=
  differentiableWithinAt_integral_Ioi_of_tendsto_ae hmeas (hcont.mono_left inf_le_left)

/-- Differentiability of `y ↦ ∫ t in Ioi y, f t` at `x` without `[CompleteSpace E]` or
integrability assumptions. -/
theorem differentiableAt_integral_Ioi {x : ℝ} (hmeas : StronglyMeasurableAtFilter f (𝓝 x))
    (hcont : ContinuousAt f x) :
    DifferentiableAt ℝ (fun y ↦ ∫ t in Ioi y, f t) x :=
  differentiableWithinAt_univ.1 <| differentiableWithinAt_integral_Ioi (s := univ) hmeas hcont

/-- For any continuous function `f : ℝ → E`, the right tail integral `y ↦ ∫ t in Ioi y, f t` is
globally differentiable without completeness or integrability assumptions. -/
theorem _root_.Continuous.differentiable_integral_Ioi (hcont : Continuous f) :
    Differentiable ℝ (fun y ↦ ∫ t in Ioi y, f t) := fun _ ↦
  differentiableAt_integral_Ioi hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Ici y, f t` without
assuming `[CompleteSpace E]` or integrability. -/
theorem differentiableWithinAt_integral_Ici_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ}
    {l : Filter ℝ} [intervalIntegral.FTCFilter x (𝓝[s] x) l]
    (hmeas : StronglyMeasurableAtFilter f l) (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Ici y, f t) s x := by
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact differentiableWithinAt_integral_Ioi_of_tendsto_ae hmeas hlim

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Ici y, f t` without
assuming `[CompleteSpace E]` or integrability. -/
theorem differentiableWithinAt_integral_Ici {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hmeas : StronglyMeasurableAtFilter f l)
    (hcont : Tendsto f l (𝓝 (f x))) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Ici y, f t) s x :=
  differentiableWithinAt_integral_Ici_of_tendsto_ae hmeas (hcont.mono_left inf_le_left)

/-- Differentiability of `y ↦ ∫ t in Ici y, f t` at `x` without `[CompleteSpace E]` or
integrability assumptions. -/
theorem differentiableAt_integral_Ici {x : ℝ} (hmeas : StronglyMeasurableAtFilter f (𝓝 x))
    (hcont : ContinuousAt f x) :
    DifferentiableAt ℝ (fun y ↦ ∫ t in Ici y, f t) x := by
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact differentiableAt_integral_Ioi hmeas hcont

/-- For any continuous function `f : ℝ → E`, the right tail integral `y ↦ ∫ t in Ici y, f t` is
globally differentiable without completeness or integrability assumptions. -/
theorem _root_.Continuous.differentiable_integral_Ici (hcont : Continuous f) :
    Differentiable ℝ (fun y ↦ ∫ t in Ici y, f t) := by
  simp_rw [integral_Ici_eq_integral_Ioi]
  exact hcont.differentiable_integral_Ioi

end IoiFTC1

section IoiFTC

variable {E : Type*} {f f' : ℝ → E} {g g' : ℝ → ℝ} {a l : ℝ} {m : E} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If the derivative of a function defined on the real line is integrable close to `+∞`, then
the function has a limit at `+∞`. -/
theorem tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi [CompleteSpace E]
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Ioi a)) :
    Tendsto f atTop (𝓝 (limUnder atTop f)) := by
  suffices ∃ a, Tendsto f atTop (𝓝 a) from tendsto_nhds_limUnder this
  suffices CauchySeq f from cauchySeq_tendsto_of_complete this
  apply Metric.cauchySeq_iff'.2 (fun ε εpos ↦ ?_)
  have A : ∀ᶠ (n : ℕ) in atTop, ∫ (x : ℝ) in Ici ↑n, ‖f' x‖ < ε := by
    have L : Tendsto (fun (n : ℕ) ↦ ∫ x in Ici (n : ℝ), ‖f' x‖) atTop
        (𝓝 (∫ x in ⋂ (n : ℕ), Ici (n : ℝ), ‖f' x‖)) := by
      apply tendsto_setIntegral_of_antitone (fun n ↦ measurableSet_Ici)
      · intro m n hmn
        exact Ici_subset_Ici.2 (Nat.cast_le.mpr hmn)
      · rcases exists_nat_gt a with ⟨n, hn⟩
        exact ⟨n, IntegrableOn.mono_set f'int.norm (Ici_subset_Ioi.2 hn)⟩
    have B : ⋂ (n : ℕ), Ici (n : ℝ) = ∅ := by
      apply eq_empty_of_forall_notMem (fun x ↦ ?_)
      simpa only [mem_iInter, mem_Ici, not_forall, not_le] using exists_nat_gt x
    simp only [B, Measure.restrict_empty, integral_zero_measure] at L
    exact (tendsto_order.1 L).2 _ εpos
  have B : ∀ᶠ (n : ℕ) in atTop, a < n := by
    rcases exists_nat_gt a with ⟨n, hn⟩
    filter_upwards [Ioi_mem_atTop n] with m (hm : n < m) using hn.trans (Nat.cast_lt.mpr hm)
  rcases (A.and B).exists with ⟨N, hN, h'N⟩
  refine ⟨N, fun x hx ↦ ?_⟩
  calc
  dist (f x) (f ↑N)
    = ‖f x - f N‖ := dist_eq_norm _ _
  _ = ‖∫ t in Ioc ↑N x, f' t‖ := by
      rw [← intervalIntegral.integral_of_le hx, intervalIntegral.integral_eq_sub_of_hasDerivAt]
      · intro y hy
        simp only [hx, uIcc_of_le, mem_Icc] at hy
        exact hderiv _ (h'N.trans_le hy.1)
      · rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
        exact f'int.mono_set (Ioc_subset_Ioi_self.trans (Ioi_subset_Ioi h'N.le))
  _ ≤ ∫ t in Ioc ↑N x, ‖f' t‖ := norm_integral_le_integral_norm fun a ↦ f' a
  _ ≤ ∫ t in Ici ↑N, ‖f' t‖ := by
      apply setIntegral_mono_set
      · apply IntegrableOn.mono_set f'int.norm (Ici_subset_Ioi.2 h'N)
      · filter_upwards with x using norm_nonneg _
      · exact (Ioc_subset_Ioi_self.trans Ioi_subset_Ici_self).eventuallySubset
  _ < ε := hN

open UniformSpace in
/-- If a function and its derivative are integrable on `(a, +∞)`, then the function tends to zero
at `+∞`. -/
theorem tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Ioi a)) (fint : IntegrableOn f (Ioi a)) :
    Tendsto f atTop (𝓝 0) := by
  let F : E →L[ℝ] Completion E := Completion.toComplL
  have Fderiv : ∀ x ∈ Ioi a, HasDerivAt (F ∘ f) (F (f' x)) x :=
    fun x hx ↦ F.hasFDerivAt.comp_hasDerivAt _ (hderiv x hx)
  have Fint : IntegrableOn (F ∘ f) (Ioi a) := by apply F.integrable_comp fint
  have F'int : IntegrableOn (F ∘ f') (Ioi a) := by apply F.integrable_comp f'int
  have A : Tendsto (F ∘ f) atTop (𝓝 (limUnder atTop (F ∘ f))) := by
    apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi Fderiv F'int
  have B : limUnder atTop (F ∘ f) = F 0 := by
    have : IntegrableAtFilter (F ∘ f) atTop := by exact ⟨Ioi a, Ioi_mem_atTop _, Fint⟩
    apply IntegrableAtFilter.eq_zero_of_tendsto this ?_ A
    intro s hs
    rcases mem_atTop_sets.1 hs with ⟨b, hb⟩
    rw [← top_le_iff, ← volume_Ici (a := b)]
    exact measure_mono hb
  rwa [B, ← IsEmbedding.tendsto_nhds_iff] at A
  exact (Completion.isUniformEmbedding_coe E).isEmbedding

variable [CompleteSpace E]

/-- *Fundamental theorem of calculus-2*, on semi-infinite intervals `(a, +∞)`.
When a function has a limit at infinity `m`, and its derivative is integrable, then the
integral of the derivative on `(a, +∞)` is `m - f a`. Version assuming differentiability
on `(a, +∞)` and continuity at `a⁺`.

Note that such a function always has a limit at infinity,
see `tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`. -/
theorem integral_Ioi_of_hasDerivAt_of_tendsto (hcont : ContinuousWithinAt f (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Ioi a))
    (hf : Tendsto f atTop (𝓝 m)) : ∫ x in Ioi a, f' x = m - f a := by
  have hcont : ContinuousOn f (Ici a) := by
    intro x hx
    rcases hx.out.eq_or_lt with rfl | hx
    · exact hcont
    · exact (hderiv x hx).continuousAt.continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Ioi a f'int tendsto_id) (hf.sub_const _) ?_
  filter_upwards [Ioi_mem_atTop a] with x hx
  have h'x : a ≤ id x := le_of_lt hx
  apply
    intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h'x (hcont.mono Icc_subset_Ici_self)
      fun y hy => hderiv y hy.1
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h'x]
  exact f'int.mono (fun y hy => hy.1) le_rfl

/-- *Fundamental theorem of calculus-2*, on semi-infinite intervals `(a, +∞)`.
When a function has a limit at infinity `m`, and its derivative is integrable, then the
integral of the derivative on `(a, +∞)` is `m - f a`. Version assuming differentiability
on `[a, +∞)`.

Note that such a function always has a limit at infinity,
see `tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`. -/
theorem integral_Ioi_of_hasDerivAt_of_tendsto' (hderiv : ∀ x ∈ Ici a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Ioi a)) (hf : Tendsto f atTop (𝓝 m)) :
    ∫ x in Ioi a, f' x = m - f a := by
  refine integral_Ioi_of_hasDerivAt_of_tendsto ?_ (fun x hx => hderiv x hx.out.le)
    f'int hf
  exact (hderiv a self_mem_Ici).continuousAt.continuousWithinAt

/-- A special case of `integral_Ioi_of_hasDerivAt_of_tendsto` where we assume that `f` is C^1 with
compact support. -/
theorem _root_.HasCompactSupport.integral_Ioi_deriv_eq (hf : ContDiff ℝ 1 f)
    (h2f : HasCompactSupport f) (b : ℝ) : ∫ x in Ioi b, deriv f x = - f b := by
  have := fun x (_ : x ∈ Ioi b) ↦ hf.differentiable one_ne_zero x |>.hasDerivAt
  rw [integral_Ioi_of_hasDerivAt_of_tendsto hf.continuous.continuousWithinAt this, zero_sub]
  · refine hf.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport h2f.deriv |>.integrableOn
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h2f
  exact h2f.filter_mono _root_.atTop_le_cocompact |>.tendsto

/-- When a function has a limit at infinity, and its derivative is nonnegative, then the derivative
is automatically integrable on `(a, +∞)`. Version assuming differentiability
on `(a, +∞)` and continuity at `a⁺`. -/
theorem integrableOn_Ioi_deriv_of_nonneg (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x)
    (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  have hcont : ContinuousOn g (Ici a) := by
    intro x hx
    rcases hx.out.eq_or_lt with rfl | hx
    · exact hcont
    · exact (hderiv x hx).continuousAt.continuousWithinAt
  refine integrableOn_Ioi_of_intervalIntegral_norm_tendsto (l - g a) a (fun x => ?_) tendsto_id ?_
  · exact intervalIntegral.integrableOn_deriv_of_nonneg (hcont.mono Icc_subset_Ici_self)
      (fun y hy => hderiv y hy.1) fun y hy => g'pos y hy.1
  apply Tendsto.congr' _ (hg.sub_const _)
  filter_upwards [Ioi_mem_atTop a] with x hx
  have h'x : a ≤ id x := le_of_lt hx
  calc
    g x - g a = ∫ y in a..id x, g' y := by
      symm
      apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le h'x
        (hcont.mono Icc_subset_Ici_self) fun y hy => hderiv y hy.1
      rw [intervalIntegrable_iff_integrableOn_Ioc_of_le h'x]
      exact intervalIntegral.integrableOn_deriv_of_nonneg (hcont.mono Icc_subset_Ici_self)
        (fun y hy => hderiv y hy.1) fun y hy => g'pos y hy.1
    _ = ∫ y in a..id x, ‖g' y‖ := by
      simp_rw [intervalIntegral.integral_of_le h'x]
      refine setIntegral_congr_fun measurableSet_Ioc fun y hy => ?_
      dsimp
      rw [abs_of_nonneg]
      exact g'pos _ hy.1

/-- When a function has a limit at infinity, and its derivative is nonnegative, then the derivative
is automatically integrable on `(a, +∞)`. Version assuming differentiability
on `[a, +∞)`. -/
theorem integrableOn_Ioi_deriv_of_nonneg' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x) (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  refine integrableOn_Ioi_deriv_of_nonneg ?_ (fun x hx => hderiv x hx.out.le) g'pos hg
  exact (hderiv a self_mem_Ici).continuousAt.continuousWithinAt

/-- When a function has a limit at infinity `l`, and its derivative is nonnegative, then the
integral of the derivative on `(a, +∞)` is `l - g a` (and the derivative is integrable, see
`integrable_on_Ioi_deriv_of_nonneg`). Version assuming differentiability on `(a, +∞)` and
continuity at `a⁺`. -/
theorem integral_Ioi_of_hasDerivAt_of_nonneg (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x)
    (hg : Tendsto g atTop (𝓝 l)) : ∫ x in Ioi a, g' x = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_deriv_of_nonneg hcont hderiv g'pos hg) hg

/-- When a function has a limit at infinity `l`, and its derivative is nonnegative, then the
integral of the derivative on `(a, +∞)` is `l - g a` (and the derivative is integrable, see
`integrable_on_Ioi_deriv_of_nonneg'`). Version assuming differentiability on `[a, +∞)`. -/
theorem integral_Ioi_of_hasDerivAt_of_nonneg' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'pos : ∀ x ∈ Ioi a, 0 ≤ g' x) (hg : Tendsto g atTop (𝓝 l)) : ∫ x in Ioi a, g' x = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_deriv_of_nonneg' hderiv g'pos hg)
    hg

/-- When a function has a limit at infinity, and its derivative is nonpositive, then the derivative
is automatically integrable on `(a, +∞)`. Version assuming differentiability
on `(a, +∞)` and continuity at `a⁺`. -/
theorem integrableOn_Ioi_deriv_of_nonpos (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0)
    (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  apply integrable_neg_iff.1
  exact integrableOn_Ioi_deriv_of_nonneg hcont.neg (fun x hx => (hderiv x hx).neg)
    (fun x hx => neg_nonneg_of_nonpos (g'neg x hx)) hg.neg

/-- When a function has a limit at infinity, and its derivative is nonpositive, then the derivative
is automatically integrable on `(a, +∞)`. Version assuming differentiability
on `[a, +∞)`. -/
theorem integrableOn_Ioi_deriv_of_nonpos' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0) (hg : Tendsto g atTop (𝓝 l)) : IntegrableOn g' (Ioi a) := by
  refine integrableOn_Ioi_deriv_of_nonpos ?_ (fun x hx ↦ hderiv x hx.out.le) g'neg hg
  exact (hderiv a self_mem_Ici).continuousAt.continuousWithinAt

/-- When a function has a limit at infinity `l`, and its derivative is nonpositive, then the
integral of the derivative on `(a, +∞)` is `l - g a` (and the derivative is integrable, see
`integrable_on_Ioi_deriv_of_nonneg`). Version assuming differentiability on `(a, +∞)` and
continuity at `a⁺`. -/
theorem integral_Ioi_of_hasDerivAt_of_nonpos (hcont : ContinuousWithinAt g (Ici a) a)
    (hderiv : ∀ x ∈ Ioi a, HasDerivAt g (g' x) x) (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0)
    (hg : Tendsto g atTop (𝓝 l)) : ∫ x in Ioi a, g' x = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto hcont hderiv
    (integrableOn_Ioi_deriv_of_nonpos hcont hderiv g'neg hg) hg

/-- When a function has a limit at infinity `l`, and its derivative is nonpositive, then the
integral of the derivative on `(a, +∞)` is `l - g a` (and the derivative is integrable, see
`integrable_on_Ioi_deriv_of_nonneg'`). Version assuming differentiability on `[a, +∞)`. -/
theorem integral_Ioi_of_hasDerivAt_of_nonpos' (hderiv : ∀ x ∈ Ici a, HasDerivAt g (g' x) x)
    (g'neg : ∀ x ∈ Ioi a, g' x ≤ 0) (hg : Tendsto g atTop (𝓝 l)) : ∫ x in Ioi a, g' x = l - g a :=
  integral_Ioi_of_hasDerivAt_of_tendsto' hderiv (integrableOn_Ioi_deriv_of_nonpos' hderiv g'neg hg)
    hg

end IoiFTC

section IicFTC1

open Asymptotics

variable {E : Type*} {f : ℝ → E} [NormedAddCommGroup E]

/-- If `f` is integrable on `(-∞, a]` and `x < a`, then `f` is integrable on `(-∞, y]` for all `y`
in a neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhds_Iic {μ : Measure ℝ} {a x : ℝ}
    (hf : IntegrableOn f (Iic a) μ) (hxa : x < a) :
    ∀ᶠ y in 𝓝 x, IntegrableOn f (Iic y) μ :=
  eventually_of_mem (Iio_mem_nhds hxa) fun _ hy ↦ hf.mono_set (Iic_subset_Iic.2 hy.le)

/-- If `f` is integrable on `(-∞, a)` and `x < a`, then `f` is integrable on `(-∞, y)` for all `y`
in a neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhds_Iio {μ : Measure ℝ} {a x : ℝ}
    (hf : IntegrableOn f (Iio a) μ) (hxa : x < a) :
    ∀ᶠ y in 𝓝 x, IntegrableOn f (Iio y) μ :=
  eventually_of_mem (Iio_mem_nhds hxa) fun _ hy ↦ hf.mono_set (Iio_subset_Iio hy.le)

/-- If `f` is integrable on `(-∞, x]`, then `f` is integrable on `(-∞, y]` for all `y` in a
left-neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhdsLE_Iic {μ : Measure ℝ} {x : ℝ}
    (hf : IntegrableOn f (Iic x) μ) :
    ∀ᶠ y in 𝓝[≤] x, IntegrableOn f (Iic y) μ :=
  eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ hf.mono_set (Iic_subset_Iic.2 hy)

/-- If `f` is integrable on `(-∞, x)`, then `f` is integrable on `(-∞, y)` for all `y` in a
left-neighborhood of `x`. -/
theorem IntegrableOn.eventually_nhdsLE_Iio {μ : Measure ℝ} {x : ℝ}
    (hf : IntegrableOn f (Iio x) μ) :
    ∀ᶠ y in 𝓝[≤] x, IntegrableOn f (Iio y) μ :=
  eventually_of_mem self_mem_nhdsWithin fun _ hy ↦ hf.mono_set (Iio_subset_Iio hy)

private lemma integrableOn_Iic_iff_of_intervalIntegrable {x y : ℝ}
    (hxy : IntervalIntegrable f volume x y) :
    IntegrableOn f (Iic y) ↔ IntegrableOn f (Iic x) := by
  rcases le_total x y with h | h
  · rw [← Iic_union_Ioc_eq_Iic h, integrableOn_union, and_iff_left hxy.1]
  · rw [← Iic_union_Ioc_eq_Iic h, integrableOn_union, and_iff_left hxy.2]

variable [NormedSpace ℝ E]

private lemma integral_Iic_sub_linear_isLittleO_of_tendsto_ae_aux [CompleteSpace E]
    {ι : Type*} {x : ℝ} {c : E} {l l' : Filter ℝ} {lt : Filter ι} {u v : ι → ℝ}
    (hftc : intervalIntegral.FTCFilter x l l') (hf : ∀ᶠ y in l, IntegrableOn f (Iic y))
    (hmeas : StronglyMeasurableAtFilter f l') (hlim : Tendsto f (l' ⊓ ae volume) (𝓝 c))
    (hu : Tendsto u lt l) (hv : Tendsto v lt l) :
    (fun i ↦ ((∫ t in Iic (v i), f t) - ∫ t in Iic (u i), f t) - (v i - u i) • c)
      =o[lt] (v - u) := by
  have := hftc
  refine (intervalIntegral.integral_sub_linear_isLittleO_of_tendsto_ae hmeas hlim hu hv).congr'
    ?_ EventuallyEq.rfl
  filter_upwards [hu.eventually hf, hv.eventually hf] with i hui hvi
  rw [intervalIntegral.integral_Iic_sub_Iic hui hvi]

section Complete

variable [CompleteSpace E]

/-- *Fundamental theorem of calculus-1* for left tail integrals over `(-∞, y]`, filter version.
If `(l, l')` is an `intervalIntegral.FTCFilter` pair around `x`, `f` is integrable on `(-∞, y]`
eventually along `l`, and `f` has a finite limit `c` almost surely along `l'`, then
`(∫ t in Iic (v i), f t) - (∫ t in Iic (u i), f t) = (v i - u i) • c + o(v i - u i)`. -/
theorem integral_Iic_sub_linear_isLittleO_of_tendsto_ae {ι : Type*} {x : ℝ} {c : E}
    {l l' : Filter ℝ} {lt : Filter ι} {u v : ι → ℝ} [hftc : intervalIntegral.FTCFilter x l l']
    (hf : ∀ᶠ y in l, IntegrableOn f (Iic y))
    (hlim : Tendsto f (l' ⊓ ae volume) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l) :
    (fun i ↦ ((∫ t in Iic (v i), f t) - ∫ t in Iic (u i), f t) - (v i - u i) • c)
      =o[lt] (v - u) := by
  by_cases hmem : Iic x ∈ l
  · have hfx : IntegrableOn f (Iic x) := hf.filter_mono hftc.pure_le
    have := hftc.meas_gen
    have := (measurableSet_Iic : MeasurableSet (Iic x)).principal_isMeasurablyGenerated
    have hftc' : intervalIntegral.FTCFilter x l (l' ⊓ 𝓟 (Iic x)) :=
      { tendsto_Ixx := by
          rw [smallSets_inf, tendsto_inf]
          refine ⟨TendstoIxxClass.tendsto_Ixx, ?_⟩
          rw [tendsto_smallSets_iff]
          intro s hs
          filter_upwards [prod_mem_prod univ_mem hmem] with p hp t ht
          exact hs (ht.2.trans hp.2)
        pure_le := hftc.pure_le
        le_nhds := inf_le_left.trans hftc.le_nhds }
    exact integral_Iic_sub_linear_isLittleO_of_tendsto_ae_aux hftc' hf
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hfx.aestronglyMeasurable
        (mem_inf_of_right (mem_principal_self _)))
      (hlim.mono_left (inf_le_inf_right _ inf_le_left)) hu hv
  · have hgt : ∃ᶠ y in l, x < y := fun h ↦ hmem (h.mono fun _ ↦ not_lt.1)
    obtain ⟨a, hxa, hfa⟩ := (hgt.and_eventually hf).exists
    exact integral_Iic_sub_linear_isLittleO_of_tendsto_ae_aux hftc hf
      (AEStronglyMeasurable.stronglyMeasurableAtFilter_of_mem hfa.aestronglyMeasurable
        (hftc.le_nhds (Iic_mem_nhds hxa))) hlim hu hv

/-- *Fundamental theorem of calculus-1* for left tail integrals over `(-∞, y)`, filter version. -/
theorem integral_Iio_sub_linear_isLittleO_of_tendsto_ae {ι : Type*} {x : ℝ} {c : E}
    {l l' : Filter ℝ} {lt : Filter ι} {u v : ι → ℝ} [intervalIntegral.FTCFilter x l l']
    (hf : ∀ᶠ y in l, IntegrableOn f (Iio y))
    (hlim : Tendsto f (l' ⊓ ae volume) (𝓝 c)) (hu : Tendsto u lt l) (hv : Tendsto v lt l) :
    (fun i ↦ ((∫ t in Iio (v i), f t) - ∫ t in Iio (u i), f t) - (v i - u i) • c)
      =o[lt] (v - u) := by
  simp_rw [← integral_Iic_eq_integral_Iio]
  exact integral_Iic_sub_linear_isLittleO_of_tendsto_ae
    (hf.mono fun _ ↦ (integrableOn_Iic_iff_integrableOn_Iio eNorm_ne_top).2) hlim hu hv

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Iic y, f t` assuming an
almost-everywhere limit along the inner filter `l`. -/
theorem hasDerivWithinAt_integral_Iic_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iic y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    HasDerivWithinAt (fun y ↦ ∫ t in Iic y, f t) c s x :=
  .of_isLittleO <| integral_Iic_sub_linear_isLittleO_of_tendsto_ae hf hlim
    (tendsto_const_pure.mono_right intervalIntegral.FTCFilter.pure_le) tendsto_id

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Iic y, f t`. -/
theorem hasDerivWithinAt_integral_Iic {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iic y))
    (hcont : Tendsto f l (𝓝 (f x))) :
    HasDerivWithinAt (fun y ↦ ∫ t in Iic y, f t) (f x) s x :=
  hasDerivWithinAt_integral_Iic_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Iic y, f t`
assuming an almost-everywhere limit along `l`. -/
theorem derivWithin_integral_Iic_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iic y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Iic y, f t) s x = c :=
  (hasDerivWithinAt_integral_Iic_of_tendsto_ae hf hlim).derivWithin hs

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Iic y, f t`. -/
theorem derivWithin_integral_Iic {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iic y))
    (hcont : Tendsto f l (𝓝 (f x)))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Iic y, f t) s x = f x :=
  (hasDerivWithinAt_integral_Iic hf hcont).derivWithin hs

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Iio y, f t` assuming an
almost-everywhere limit along the inner filter `l`. -/
theorem hasDerivWithinAt_integral_Iio_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iio y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    HasDerivWithinAt (fun y ↦ ∫ t in Iio y, f t) c s x := by
  simp_rw [← integral_Iic_eq_integral_Iio]
  exact hasDerivWithinAt_integral_Iic_of_tendsto_ae
    (hf.mono fun _ ↦ (integrableOn_Iic_iff_integrableOn_Iio eNorm_ne_top).2) hlim

/-- Unified `intervalIntegral.FTCFilter` version of FTC-1 for `y ↦ ∫ t in Iio y, f t`. -/
theorem hasDerivWithinAt_integral_Iio {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iio y))
    (hcont : Tendsto f l (𝓝 (f x))) :
    HasDerivWithinAt (fun y ↦ ∫ t in Iio y, f t) (f x) s x :=
  hasDerivWithinAt_integral_Iio_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Iio y, f t`
assuming an almost-everywhere limit along `l`. -/
theorem derivWithin_integral_Iio_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iio y))
    (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Iio y, f t) s x = c :=
  (hasDerivWithinAt_integral_Iio_of_tendsto_ae hf hlim).derivWithin hs

/-- Unified `intervalIntegral.FTCFilter` formula for `derivWithin` of `y ↦ ∫ t in Iio y, f t`. -/
theorem derivWithin_integral_Iio {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iio y))
    (hcont : Tendsto f l (𝓝 (f x)))
    (hs : UniqueDiffWithinAt ℝ s x := by uniqueDiffWithinAt_Ici_Iic_univ) :
    derivWithin (fun y ↦ ∫ t in Iio y, f t) s x = f x :=
  (hasDerivWithinAt_integral_Iio hf hcont).derivWithin hs

/-- The integral over `(-∞, y]` is strictly differentiable at `x` with derivative `c` when `f` is
integrable on `(-∞, y]` near `x` and tends to `c` almost surely at `x`. -/
theorem hasStrictDerivAt_integral_Iic_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iic y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasStrictDerivAt (fun y ↦ ∫ t in Iic y, f t) c x :=
  .of_isLittleO <| integral_Iic_sub_linear_isLittleO_of_tendsto_ae hf hlim
    continuousAt_snd continuousAt_fst

/-- The integral over `(-∞, y]` is strictly differentiable at `x` with derivative `f x` when `f`
is integrable on `(-∞, y]` near `x` and continuous at `x`. -/
theorem hasStrictDerivAt_integral_Iic {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iic y))
    (hcont : ContinuousAt f x) :
    HasStrictDerivAt (fun y ↦ ∫ t in Iic y, f t) (f x) x :=
  hasStrictDerivAt_integral_Iic_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- The integral over `(-∞, y]` has derivative `c` at `x` when `f` is integrable on `(-∞, y]` near
`x` and tends to `c` almost surely at `x`. -/
theorem hasDerivAt_integral_Iic_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iic y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasDerivAt (fun y ↦ ∫ t in Iic y, f t) c x :=
  (hasStrictDerivAt_integral_Iic_of_tendsto_ae hf hlim).hasDerivAt

/-- The integral over `(-∞, y]` has derivative `f x` at `x` when `f` is integrable on `(-∞, y]`
near `x` and continuous at `x`. -/
theorem hasDerivAt_integral_Iic {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iic y))
    (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ t in Iic y, f t) (f x) x :=
  (hasStrictDerivAt_integral_Iic hf hcont).hasDerivAt

/-- The derivative of `y ↦ ∫ t in Iic y, f t` at `x` equals `c` when `f` is integrable on
`(-∞, y]` near `x` and tends to `c` almost surely at `x`. -/
theorem deriv_integral_Iic_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iic y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    deriv (fun y ↦ ∫ t in Iic y, f t) x = c :=
  (hasDerivAt_integral_Iic_of_tendsto_ae hf hlim).deriv

/-- The derivative of `y ↦ ∫ t in Iic y, f t` at `x` equals `f x` when `f` is integrable on
`(-∞, y]` near `x` and continuous at `x`. -/
theorem deriv_integral_Iic {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iic y))
    (hcont : ContinuousAt f x) :
    deriv (fun y ↦ ∫ t in Iic y, f t) x = f x :=
  (hasDerivAt_integral_Iic hf hcont).deriv

/-- The integral over `(-∞, y)` is strictly differentiable at `x` with derivative `c` when `f` is
integrable on `(-∞, y)` near `x` and tends to `c` almost surely at `x`. -/
theorem hasStrictDerivAt_integral_Iio_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iio y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasStrictDerivAt (fun y ↦ ∫ t in Iio y, f t) c x := by
  simp_rw [← integral_Iic_eq_integral_Iio]
  exact hasStrictDerivAt_integral_Iic_of_tendsto_ae
    (hf.mono fun _ ↦ (integrableOn_Iic_iff_integrableOn_Iio eNorm_ne_top).2) hlim

/-- The integral over `(-∞, y)` is strictly differentiable at `x` with derivative `f x` when `f`
is integrable on `(-∞, y)` near `x` and continuous at `x`. -/
theorem hasStrictDerivAt_integral_Iio {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iio y))
    (hcont : ContinuousAt f x) :
    HasStrictDerivAt (fun y ↦ ∫ t in Iio y, f t) (f x) x :=
  hasStrictDerivAt_integral_Iio_of_tendsto_ae hf (hcont.mono_left inf_le_left)

/-- The integral over `(-∞, y)` has derivative `c` at `x` when `f` is integrable on `(-∞, y)` near
`x` and tends to `c` almost surely at `x`. -/
theorem hasDerivAt_integral_Iio_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iio y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    HasDerivAt (fun y ↦ ∫ t in Iio y, f t) c x :=
  (hasStrictDerivAt_integral_Iio_of_tendsto_ae hf hlim).hasDerivAt

/-- The integral over `(-∞, y)` has derivative `f x` at `x` when `f` is integrable on `(-∞, y)`
near `x` and continuous at `x`. -/
theorem hasDerivAt_integral_Iio {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iio y))
    (hcont : ContinuousAt f x) :
    HasDerivAt (fun y ↦ ∫ t in Iio y, f t) (f x) x :=
  (hasStrictDerivAt_integral_Iio hf hcont).hasDerivAt

/-- The derivative of `y ↦ ∫ t in Iio y, f t` at `x` equals `c` when `f` is integrable on
`(-∞, y)` near `x` and tends to `c` almost surely at `x`. -/
theorem deriv_integral_Iio_of_tendsto_ae {x : ℝ} {c : E}
    (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iio y)) (hlim : Tendsto f (𝓝 x ⊓ ae volume) (𝓝 c)) :
    deriv (fun y ↦ ∫ t in Iio y, f t) x = c :=
  (hasDerivAt_integral_Iio_of_tendsto_ae hf hlim).deriv

/-- The derivative of `y ↦ ∫ t in Iio y, f t` at `x` equals `f x` when `f` is integrable on
`(-∞, y)` near `x` and continuous at `x`. -/
theorem deriv_integral_Iio {x : ℝ} (hf : ∀ᶠ y in 𝓝 x, IntegrableOn f (Iio y))
    (hcont : ContinuousAt f x) :
    deriv (fun y ↦ ∫ t in Iio y, f t) x = f x :=
  (hasDerivAt_integral_Iio hf hcont).deriv

end Complete

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Iic y, f t` without
assuming `[CompleteSpace E]` or integrability on `(-∞, x]`. -/
theorem differentiableWithinAt_integral_Iic_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ}
    {l : Filter ℝ} [intervalIntegral.FTCFilter x (𝓝[s] x) l]
    (hmeas : StronglyMeasurableAtFilter f l) (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Iic y, f t) s x := by
  by_cases hE : CompleteSpace E; swap
  · simpa [integral_of_not_completeSpace hE] using differentiableWithinAt_const (0 : E)
  have := intervalIntegral.FTCFilter.meas_gen (𝓝[s] x)
  have hint : ∀ᶠ y in 𝓝[s] x, IntervalIntegrable f volume x y :=
    hlim.eventually_intervalIntegrable_ae hmeas
      (intervalIntegral.FTCFilter.finiteAt_inner (𝓝[s] x))
      (tendsto_const_pure.mono_right intervalIntegral.FTCFilter.pure_le) tendsto_id
  by_cases hx : IntegrableOn f (Iic x)
  · have hf : ∀ᶠ y in 𝓝[s] x, IntegrableOn f (Iic y) :=
      hint.mono fun _ hxy ↦ (integrableOn_Iic_iff_of_intervalIntegrable hxy).2 hx
    exact (hasDerivWithinAt_integral_Iic_of_tendsto_ae hf hlim).differentiableWithinAt
  · refine (differentiableWithinAt_const (0 : E)).congr_of_eventuallyEq ?_ (integral_undef hx)
    exact hint.mono fun _ hxy ↦
      integral_undef fun hy ↦ hx ((integrableOn_Iic_iff_of_intervalIntegrable hxy).1 hy)

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Iic y, f t` without
assuming `[CompleteSpace E]` or integrability. -/
theorem differentiableWithinAt_integral_Iic {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hmeas : StronglyMeasurableAtFilter f l)
    (hcont : Tendsto f l (𝓝 (f x))) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Iic y, f t) s x :=
  differentiableWithinAt_integral_Iic_of_tendsto_ae hmeas (hcont.mono_left inf_le_left)

/-- Differentiability of `y ↦ ∫ t in Iic y, f t` at `x` without `[CompleteSpace E]` or
integrability assumptions. -/
theorem differentiableAt_integral_Iic {x : ℝ} (hmeas : StronglyMeasurableAtFilter f (𝓝 x))
    (hcont : ContinuousAt f x) :
    DifferentiableAt ℝ (fun y ↦ ∫ t in Iic y, f t) x :=
  differentiableWithinAt_univ.1 <| differentiableWithinAt_integral_Iic (s := univ) hmeas hcont

/-- For any continuous function `f : ℝ → E`, the left tail integral `y ↦ ∫ t in Iic y, f t` is
globally differentiable without completeness or integrability assumptions. -/
theorem _root_.Continuous.differentiable_integral_Iic (hcont : Continuous f) :
    Differentiable ℝ (fun y ↦ ∫ t in Iic y, f t) := fun _ ↦
  differentiableAt_integral_Iic hcont.aestronglyMeasurable.stronglyMeasurableAtFilter
    hcont.continuousAt

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Iio y, f t` without
assuming `[CompleteSpace E]` or integrability. -/
theorem differentiableWithinAt_integral_Iio_of_tendsto_ae {x : ℝ} {c : E} {s : Set ℝ}
    {l : Filter ℝ} [intervalIntegral.FTCFilter x (𝓝[s] x) l]
    (hmeas : StronglyMeasurableAtFilter f l) (hlim : Tendsto f (l ⊓ ae volume) (𝓝 c)) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Iio y, f t) s x := by
  simp_rw [← integral_Iic_eq_integral_Iio]
  exact differentiableWithinAt_integral_Iic_of_tendsto_ae hmeas hlim

/-- Unified `intervalIntegral.FTCFilter` differentiability of `y ↦ ∫ t in Iio y, f t` without
assuming `[CompleteSpace E]` or integrability. -/
theorem differentiableWithinAt_integral_Iio {x : ℝ} {s : Set ℝ} {l : Filter ℝ}
    [intervalIntegral.FTCFilter x (𝓝[s] x) l] (hmeas : StronglyMeasurableAtFilter f l)
    (hcont : Tendsto f l (𝓝 (f x))) :
    DifferentiableWithinAt ℝ (fun y ↦ ∫ t in Iio y, f t) s x :=
  differentiableWithinAt_integral_Iio_of_tendsto_ae hmeas (hcont.mono_left inf_le_left)

/-- Differentiability of `y ↦ ∫ t in Iio y, f t` at `x` without `[CompleteSpace E]` or
integrability assumptions. -/
theorem differentiableAt_integral_Iio {x : ℝ} (hmeas : StronglyMeasurableAtFilter f (𝓝 x))
    (hcont : ContinuousAt f x) :
    DifferentiableAt ℝ (fun y ↦ ∫ t in Iio y, f t) x := by
  simp_rw [← integral_Iic_eq_integral_Iio]
  exact differentiableAt_integral_Iic hmeas hcont

/-- For any continuous function `f : ℝ → E`, the left tail integral `y ↦ ∫ t in Iio y, f t` is
globally differentiable without completeness or integrability assumptions. -/
theorem _root_.Continuous.differentiable_integral_Iio (hcont : Continuous f) :
    Differentiable ℝ (fun y ↦ ∫ t in Iio y, f t) := by
  simp_rw [← integral_Iic_eq_integral_Iio]
  exact hcont.differentiable_integral_Iic

end IicFTC1

section IicFTC

variable {E : Type*} {f f' : ℝ → E} {a : ℝ} {m : E} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- If the derivative of a function defined on the real line is integrable close to `-∞`, then
the function has a limit at `-∞`. -/
theorem tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic [CompleteSpace E]
    (hderiv : ∀ x ∈ Iic a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Iic a)) :
    Tendsto f atBot (𝓝 (limUnder atBot f)) := by
  suffices ∃ a, Tendsto f atBot (𝓝 a) from tendsto_nhds_limUnder this
  let g := f ∘ (fun x ↦ -x)
  have hdg : ∀ x ∈ Ioi (-a), HasDerivAt g (-f' (-x)) x := by
    intro x hx
    have : -x ∈ Iic a := by grind
    simpa using HasDerivAt.scomp x (hderiv (-x) this) (hasDerivAt_neg' x)
  have L : Tendsto g atTop (𝓝 (limUnder atTop g)) := by
    apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi hdg
    exact ((MeasurePreserving.integrableOn_comp_preimage (Measure.measurePreserving_neg _)
      (Homeomorph.neg ℝ).measurableEmbedding).2 f'int.neg).mono_set (by simp)
  refine ⟨limUnder atTop g, ?_⟩
  have : Tendsto (fun x ↦ g (-x)) atBot (𝓝 (limUnder atTop g)) := L.comp tendsto_neg_atBot_atTop
  simpa [g] using this

open UniformSpace in
/-- If a function and its derivative are integrable on `(-∞, a]`, then the function tends to zero
at `-∞`. -/
theorem tendsto_zero_of_hasDerivAt_of_integrableOn_Iic
    (hderiv : ∀ x ∈ Iic a, HasDerivAt f (f' x) x)
    (f'int : IntegrableOn f' (Iic a)) (fint : IntegrableOn f (Iic a)) :
    Tendsto f atBot (𝓝 0) := by
  let F : E →L[ℝ] Completion E := Completion.toComplL
  have Fderiv : ∀ x ∈ Iic a, HasDerivAt (F ∘ f) (F (f' x)) x :=
    fun x hx ↦ F.hasFDerivAt.comp_hasDerivAt _ (hderiv x hx)
  have Fint : IntegrableOn (F ∘ f) (Iic a) := by apply F.integrable_comp fint
  have F'int : IntegrableOn (F ∘ f') (Iic a) := by apply F.integrable_comp f'int
  have A : Tendsto (F ∘ f) atBot (𝓝 (limUnder atBot (F ∘ f))) := by
    apply tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic Fderiv F'int
  have B : limUnder atBot (F ∘ f) = F 0 := by
    have : IntegrableAtFilter (F ∘ f) atBot := by exact ⟨Iic a, Iic_mem_atBot _, Fint⟩
    apply IntegrableAtFilter.eq_zero_of_tendsto this ?_ A
    intro s hs
    rcases mem_atBot_sets.1 hs with ⟨b, hb⟩
    apply le_antisymm (le_top)
    rw [← volume_Iic (a := b)]
    exact measure_mono hb
  rwa [B, ← IsEmbedding.tendsto_nhds_iff] at A
  exact (Completion.isUniformEmbedding_coe E).isEmbedding

variable [CompleteSpace E]

/-- *Fundamental theorem of calculus-2*, on semi-infinite intervals `(-∞, a)`.
When a function has a limit `m` at `-∞`, and its derivative is integrable, then the
integral of the derivative on `(-∞, a)` is `f a - m`. Version assuming differentiability
on `(-∞, a)` and continuity at `a⁻`.

Note that such a function always has a limit at minus infinity,
see `tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic`. -/
theorem integral_Iic_of_hasDerivAt_of_tendsto (hcont : ContinuousWithinAt f (Iic a) a)
    (hderiv : ∀ x ∈ Iio a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Iic a))
    (hf : Tendsto f atBot (𝓝 m)) : ∫ x in Iic a, f' x = f a - m := by
  have hcont : ContinuousOn f (Iic a) := by
    intro x hx
    rcases hx.out.eq_or_lt with rfl | hx
    · exact hcont
    · exact (hderiv x hx).continuousAt.continuousWithinAt
  refine tendsto_nhds_unique_of_eventuallyEq
    (intervalIntegral_tendsto_integral_Iic a f'int tendsto_id) (hf.const_sub _) ?_
  filter_upwards [Iic_mem_atBot a] with x hx
  apply intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hx
    (hcont.mono Icc_subset_Iic_self) fun y hy => hderiv y hy.2
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le hx]
  exact f'int.mono (fun y hy => hy.2) le_rfl

/-- *Fundamental theorem of calculus-2*, on semi-infinite intervals `(-∞, a)`.
When a function has a limit `m` at `-∞`, and its derivative is integrable, then the
integral of the derivative on `(-∞, a)` is `f a - m`. Version assuming differentiability
on `(-∞, a]`.

Note that such a function always has a limit at minus infinity,
see `tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic`. -/
theorem integral_Iic_of_hasDerivAt_of_tendsto'
    (hderiv : ∀ x ∈ Iic a, HasDerivAt f (f' x) x) (f'int : IntegrableOn f' (Iic a))
    (hf : Tendsto f atBot (𝓝 m)) : ∫ x in Iic a, f' x = f a - m := by
  refine integral_Iic_of_hasDerivAt_of_tendsto ?_ (fun x hx => hderiv x hx.out.le)
    f'int hf
  exact (hderiv a self_mem_Iic).continuousAt.continuousWithinAt

/-- A special case of `integral_Iic_of_hasDerivAt_of_tendsto` where we assume that `f` is C^1 with
compact support. -/
theorem _root_.HasCompactSupport.integral_Iic_deriv_eq (hf : ContDiff ℝ 1 f)
    (h2f : HasCompactSupport f) (b : ℝ) : ∫ x in Iic b, deriv f x = f b := by
  have := fun x (_ : x ∈ Iio b) ↦ hf.differentiable one_ne_zero x |>.hasDerivAt
  rw [integral_Iic_of_hasDerivAt_of_tendsto hf.continuous.continuousWithinAt this, sub_zero]
  · refine hf.continuous_deriv le_rfl |>.integrable_of_hasCompactSupport h2f.deriv |>.integrableOn
  rw [hasCompactSupport_iff_eventuallyEq, Filter.coclosedCompact_eq_cocompact] at h2f
  exact h2f.filter_mono _root_.atBot_le_cocompact |>.tendsto

open UniformSpace in
lemma _root_.HasCompactSupport.eNorm_le_lintegral_Ici_deriv
    {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
    {f : ℝ → F} (hf : ContDiff ℝ 1 f) (h'f : HasCompactSupport f) (x : ℝ) :
    ‖f x‖ₑ ≤ ∫⁻ y in Iic x, ‖deriv f y‖ₑ := by
  let I : F →L[ℝ] Completion F := Completion.toComplL
  let f' : ℝ → Completion F := I ∘ f
  have hf' : ContDiff ℝ 1 f' := hf.continuousLinearMap_comp I
  have h'f' : HasCompactSupport f' := h'f.comp_left rfl
  have : ‖f' x‖ₑ ≤ ∫⁻ y in Iic x, ‖deriv f' y‖ₑ := by
    rw [← HasCompactSupport.integral_Iic_deriv_eq hf' h'f' x]
    exact eNorm_integral_le_lintegral_eNorm _
  convert! this with y
  · simp [f', I, Completion.eNorm_coe]
  · rw [fderiv_comp_deriv _ I.differentiableAt (hf.differentiable one_ne_zero _)]
    simp only [ContinuousLinearMap.fderiv]
    simp [I]

@[deprecated (since := "2026-11-06")]
alias _root_.HasCompactSupport.enorm_le_lintegral_Ici_deriv :=
  _root_.HasCompactSupport.eNorm_le_lintegral_Ici_deriv

end IicFTC

section UnivFTC

variable {E : Type*} {f f' : ℝ → E} {m n : E} [NormedAddCommGroup E]
  [NormedSpace ℝ E]

/-- *Fundamental theorem of calculus-2*, on the whole real line
When a function has a limit `m` at `-∞` and `n` at `+∞`, and its derivative is integrable, then the
integral of the derivative is `n - m`.

Note that such a function always has a limit at `-∞` and `+∞`,
see `tendsto_limUnder_of_hasDerivAt_of_integrableOn_Iic` and
`tendsto_limUnder_of_hasDerivAt_of_integrableOn_Ioi`. -/
theorem integral_of_hasDerivAt_of_tendsto [CompleteSpace E]
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : Integrable f')
    (hbot : Tendsto f atBot (𝓝 m)) (htop : Tendsto f atTop (𝓝 n)) : ∫ x, f' x = n - m := by
  rw [← setIntegral_univ, ← Set.Iic_union_Ioi (a := 0),
    setIntegral_union (Iic_disjoint_Ioi le_rfl) measurableSet_Ioi hf'.integrableOn hf'.integrableOn,
    integral_Iic_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hf'.integrableOn hbot,
    integral_Ioi_of_hasDerivAt_of_tendsto' (fun x _ ↦ hderiv x) hf'.integrableOn htop]
  abel

/-- If a function and its derivative are integrable on the real line, then the integral of the
derivative is zero. -/
theorem integral_eq_zero_of_hasDerivAt_of_integrable
    (hderiv : ∀ x, HasDerivAt f (f' x) x) (hf' : Integrable f') (hf : Integrable f) :
    ∫ x, f' x = 0 := by
  by_cases hE : CompleteSpace E; swap
  · simp [integral_of_not_completeSpace hE]
  have A : Tendsto f atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0) (fun x _hx ↦ hderiv x)
      hf'.integrableOn hf.integrableOn
  have B : Tendsto f atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0) (fun x _hx ↦ hderiv x)
      hf'.integrableOn hf.integrableOn
  simpa using integral_of_hasDerivAt_of_tendsto hderiv hf' A B

end UnivFTC

section IoiChangeVariables

open Real

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-- Change-of-variables formula for `Ioi` integrals of vector-valued functions, proved by taking
limits from the result for finite intervals. -/
theorem integral_deriv_smul_comp_Ioi {f f' : ℝ → ℝ} {g : ℝ → E} {a : ℝ}
    (hf : ContinuousOn f <| Ici a) (hft : Tendsto f atTop atTop)
    (hff' : ∀ x ∈ Ioi a, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g <| f '' Ioi a) (hg1 : IntegrableOn g <| f '' Ici a)
    (hg2 : IntegrableOn (fun x => f' x • (g ∘ f) x) (Ici a)) :
    (∫ x in Ioi a, f' x • (g ∘ f) x) = ∫ u in Ioi (f a), g u := by
  have eq : ∀ b : ℝ, a < b → (∫ x in a..b, f' x • (g ∘ f) x) = ∫ u in f a..f b, g u := fun b hb ↦ by
    have i1 : Ioo (min a b) (max a b) ⊆ Ioi a := by
      rw [min_eq_left hb.le]
      exact Ioo_subset_Ioi_self
    have i2 : [[a, b]] ⊆ Ici a := by rw [uIcc_of_le hb.le]; exact Icc_subset_Ici_self
    refine
      intervalIntegral.integral_deriv_smul_comp''' (hf.mono i2)
        (fun x hx => hff' x <| mem_of_mem_of_subset hx i1) (hg_cont.mono <| image_mono ?_)
        (hg1.mono_set <| image_mono ?_) (hg2.mono_set i2) <;> assumption
  rw [integrableOn_Ici_iff_integrableOn_Ioi] at hg2
  have t2 := intervalIntegral_tendsto_integral_Ioi _ hg2 tendsto_id
  have : Ioi (f a) ⊆ f '' Ici a :=
    Ioi_subset_Ici_self.trans <|
      IsPreconnected.intermediate_value_Ici isPreconnected_Ici self_mem_Ici
        (le_principal_iff.mpr <| Ici_mem_atTop _) hf hft
  have t1 := (intervalIntegral_tendsto_integral_Ioi _ (hg1.mono_set this) tendsto_id).comp hft
  exact tendsto_nhds_unique_of_eventuallyEq t2 t1 (eventuallyEq_of_mem (Ioi_mem_atTop a) eq)

/-- Change-of-variables formula for `Ioi` integrals of scalar-valued functions -/
theorem integral_comp_mul_deriv_Ioi {f f' : ℝ → ℝ} {g : ℝ → ℝ} {a : ℝ}
    (hf : ContinuousOn f <| Ici a) (hft : Tendsto f atTop atTop)
    (hff' : ∀ x ∈ Ioi a, HasDerivWithinAt f (f' x) (Ioi x) x)
    (hg_cont : ContinuousOn g <| f '' Ioi a) (hg1 : IntegrableOn g <| f '' Ici a)
    (hg2 : IntegrableOn (fun x => (g ∘ f) x * f' x) (Ici a)) :
    (∫ x in Ioi a, (g ∘ f) x * f' x) = ∫ u in Ioi (f a), g u := by
  have hg2' : IntegrableOn (fun x => f' x • (g ∘ f) x) (Ici a) := by simpa [mul_comm] using hg2
  simpa [mul_comm] using integral_deriv_smul_comp_Ioi hf hft hff' hg_cont hg1 hg2'

/-- Substitution `y = x ^ p` in integrals over `Ioi 0` -/
theorem integral_comp_rpow_Ioi (g : ℝ → E) {p : ℝ} (hp : p ≠ 0) :
    ∫ x in Ioi 0, (|p| * x ^ (p - 1)) • g (x ^ p) = ∫ y in Ioi 0, g y := by
  have a : (· ^ p) '' (Ioi 0) = Ioi (0 : ℝ) := by
    ext1 x; rw [mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact rpow_pos_of_pos hy p
    · exact fun hx ↦ ⟨x ^ (1 / p), rpow_pos_of_pos hx _, by simp [← rpow_mul (le_of_lt hx), hp]⟩
  have := integral_image_eq_integral_abs_deriv_smul measurableSet_Ioi
    (fun x hx ↦ (hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt)
    ((rpow_left_injOn hp).mono (by grind)) g
  rw [a] at this; rw [this]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x hx ↦ ?_)
  rw [abs_mul, abs_of_nonneg (rpow_nonneg (le_of_lt hx) _)]

theorem integral_comp_rpow_Ioi_of_pos {g : ℝ → E} {p : ℝ} (hp : 0 < p) :
    ∫ x in Ioi 0, (p * x ^ (p - 1)) • g (x ^ p) = ∫ y in Ioi 0, g y := by
  simpa [abs_of_nonneg hp.le] using integral_comp_rpow_Ioi g hp.ne'

theorem integral_comp_rpow_Ioi_of_pos' {g : ℝ → E} {p : ℝ} (hp : 0 < p) {c : ℝ} (hc : 0 ≤ c) :
    ∫ x in Ioi (c ^ p⁻¹), (p * x ^ (p - 1)) • g (x ^ p) = ∫ y in Ioi c, g y := by
  have : 0 ≤ c ^ p⁻¹ := by positivity
  have : Ioi c = (· ^ p) '' Ioi (c ^ p⁻¹) := by
    rw [(continuous_rpow_const hp.le).continuousOn.image_Ioi_of_strictMonoOn
          ((strictMonoOn_rpow_Ici_of_exponent_pos hp).mono (by grind)) (tendsto_rpow_atTop hp)]
    simp [← rpow_mul hc, hp.ne.symm]
  rw [this, integral_image_eq_integral_abs_deriv_smul (measurableSet_Ioi (a := c ^ p⁻¹))
      (fun _ _ ↦ (hasDerivAt_rpow_const (by grind)).hasDerivWithinAt)
      ((rpow_left_injOn hp.ne.symm).mono (Set.Ioi_subset_Ici (by positivity)))]
  refine setIntegral_congr_fun measurableSet_Ioi (fun x _ ↦ ?_)
  have : 0 ≤ x := by grind
  rw [abs_of_nonneg (by positivity)]

/-- Substitution `y = exp x` in integrals over `Ioi a` -/
theorem integral_comp_exp_Ioi (g : ℝ → E) (a : ℝ) :
    ∫ x in Ioi a, exp x • g (exp x) = ∫ y in Ioi (exp a), g y := by
  symm; rw [← image_exp_Ioi]
  simpa [abs_of_pos (exp_pos _)] using integral_image_eq_integral_abs_deriv_smul
      (measurableSet_Ioi (a := a)) (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ exp_injective hxy) g

theorem integrableOn_comp_exp_Ioi (g : ℝ → E) (a : ℝ) :
    IntegrableOn (fun x ↦ exp x • g (exp x)) (Ioi a) ↔ IntegrableOn g (Ioi (exp a)) := by
  symm; rw [← image_exp_Ioi]
  simpa [abs_of_pos (exp_pos _)] using integrableOn_image_iff_integrableOn_abs_deriv_smul
      (measurableSet_Ioi (a := a)) (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt)
      (fun x _ y _ hxy ↦ exp_injective hxy) g

/-- Substitution `y = exp x` in integrals over the whole line. -/
theorem integral_comp_exp (g : ℝ → E) :
    ∫ x, exp x • g (exp x) = ∫ y in Ioi 0, g y := by
  symm
  rw [← range_exp, ← image_univ]
  simpa using integral_image_eq_integral_abs_deriv_smul .univ
    (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

theorem integrable_comp_exp (g : ℝ → E) :
    Integrable (fun x ↦ exp x • g (exp x)) ↔ IntegrableOn g (Ioi 0) := by
  rw [← integrableOn_univ, ← range_exp, ← image_univ]
  symm
  simpa using integrableOn_image_iff_integrableOn_abs_deriv_smul
    .univ (fun x _ ↦ (hasDerivAt_exp x).hasDerivWithinAt) exp_injective.injOn g

/-- Substitution `y = log x` in integrals over `Ioi a` -/
theorem integral_comp_log_Ioi (g : ℝ → E) {a : ℝ} (ha : 0 < a) :
    ∫ x in Ioi a, x⁻¹ • g (log x) = ∫ y in Ioi (log a), g y := by
  simpa [exp_log ha] using (integral_comp_exp_Ioi (fun x ↦ x⁻¹ • g (log x)) (log a)).symm

theorem integrableOn_comp_log_Ioi (g : ℝ → E) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x ↦ x⁻¹ • g (log x)) (Ioi a) ↔ IntegrableOn g (Ioi (log a)) := by
  symm
  simpa  [exp_log ha] using integrableOn_comp_exp_Ioi (fun x ↦ x⁻¹ • g (log x)) (log a)

/-- Substitution `y = log x` in integrals over `Ioi 0`. -/
theorem integral_comp_log_Ioi_zero (g : ℝ → E) :
    ∫ x in Ioi 0, x⁻¹ • g (log x) = ∫ y, g y := by
  simpa using (integral_comp_exp (fun x ↦ x⁻¹ • g (log x))).symm

theorem integrableOn_comp_log_Ioi_zero (g : ℝ → E) :
    IntegrableOn (fun x ↦ x⁻¹ • g (log x)) (Ioi 0) ↔ Integrable g := by
  simpa using (integrable_comp_exp (fun x ↦ x⁻¹ • g (log x))).symm

theorem integral_comp_mul_left_Ioi (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi a, g (b * x) = b⁻¹ • ∫ x in Ioi (b * a), g x := by
  have : ∀ c : ℝ, MeasurableSet (Ioi c) := fun c => measurableSet_Ioi
  rw [← integral_indicator (this _), ← integral_indicator (this _),
    ← abs_of_pos (inv_pos.mpr hb), ← Measure.integral_comp_mul_left]
  congr
  ext1 x
  rw [← indicator_comp_right, preimage_const_mul_Ioi₀ _ hb, mul_div_cancel_left₀ _ hb.ne',
    Function.comp_def]

theorem integral_comp_mul_left_Ioi' (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    b • ∫ x in Ioi a, g (b * x) = ∫ x in Ioi (b * a), g x := by
  simp [integral_comp_mul_left_Ioi g a hb, smul_smul, mul_inv_cancel₀ hb.ne']

theorem integral_comp_mul_right_Ioi (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    ∫ x in Ioi a, g (x * b) = b⁻¹ • ∫ x in Ioi (a * b), g x := by
  simpa [mul_comm] using integral_comp_mul_left_Ioi g a hb

theorem integral_comp_mul_right_Ioi' (g : ℝ → E) (a : ℝ) {b : ℝ} (hb : 0 < b) :
    b • ∫ x in Ioi a, g (x * b) = ∫ x in Ioi (a * b), g x := by
  simp [integral_comp_mul_right_Ioi g a hb, smul_smul, mul_inv_cancel₀ hb.ne']

end IoiChangeVariables

section IoiIntegrability

open Real

open scoped Interval

variable {E : Type*} [NormedAddCommGroup E]

/-- The substitution `y = x ^ p` in integrals over `Ioi 0` preserves integrability. -/
theorem integrableOn_Ioi_comp_rpow_iff [NormedSpace ℝ E] (f : ℝ → E) {p : ℝ} (hp : p ≠ 0) :
    IntegrableOn (fun x => (|p| * x ^ (p - 1)) • f (x ^ p)) (Ioi 0) ↔ IntegrableOn f (Ioi 0) := by
  let S := Ioi (0 : ℝ)
  have a1 : ∀ x : ℝ, x ∈ S → HasDerivWithinAt (fun t : ℝ => t ^ p) (p * x ^ (p - 1)) S x :=
    fun x hx => (hasDerivAt_rpow_const (Or.inl (mem_Ioi.mp hx).ne')).hasDerivWithinAt
  have a2 : InjOn (fun x : ℝ => x ^ p) S := by
    rcases lt_or_gt_of_ne hp with (h | h)
    · apply StrictAntiOn.injOn
      intro x hx y hy hxy
      rw [← inv_lt_inv₀ (rpow_pos_of_pos hx p) (rpow_pos_of_pos hy p), ← rpow_neg (le_of_lt hx), ←
        rpow_neg (le_of_lt hy)]
      exact rpow_lt_rpow (le_of_lt hx) hxy (neg_pos.mpr h)
    exact StrictMonoOn.injOn fun x hx y _hy hxy => rpow_lt_rpow (mem_Ioi.mp hx).le hxy h
  have a3 : (fun t : ℝ => t ^ p) '' S = S := by
    ext1 x; rw [mem_image]; constructor
    · rintro ⟨y, hy, rfl⟩; exact rpow_pos_of_pos hy p
    · intro hx; refine ⟨x ^ (1 / p), rpow_pos_of_pos hx _, ?_⟩
      rw [← rpow_mul (le_of_lt hx), one_div_mul_cancel hp, rpow_one]
  have := integrableOn_image_iff_integrableOn_abs_deriv_smul measurableSet_Ioi a1 a2 f
  rw [a3] at this
  rw [this]
  refine integrableOn_congr_fun (fun x hx => ?_) measurableSet_Ioi
  simp_rw [abs_mul, abs_of_nonneg (rpow_nonneg (le_of_lt hx) _)]

/-- The substitution `y = x ^ p` in integrals over `Ioi 0` preserves integrability (version
without `|p|` factor) -/
theorem integrableOn_Ioi_comp_rpow_iff' [NormedSpace ℝ E] (f : ℝ → E) {p : ℝ} (hp : p ≠ 0) :
    IntegrableOn (fun x => x ^ (p - 1) • f (x ^ p)) (Ioi 0) ↔ IntegrableOn f (Ioi 0) := by
  simpa only [← integrableOn_Ioi_comp_rpow_iff f hp, mul_smul] using!
    (integrable_smul_iff (abs_pos.mpr hp).ne' _).symm

theorem integrableOn_Ioi_comp_mul_left_iff (f : ℝ → E) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => f (a * x)) (Ioi c) ↔ IntegrableOn f (Ioi <| a * c) := by
  rw [← integrable_indicator_iff (measurableSet_Ioi : MeasurableSet <| Ioi c)]
  rw [← integrable_indicator_iff (measurableSet_Ioi : MeasurableSet <| Ioi <| a * c)]
  convert integrable_comp_mul_left_iff ((Ioi (a * c)).indicator f) ha.ne' using 2
  ext1 x
  rw [← indicator_comp_right, preimage_const_mul_Ioi₀ _ ha, mul_comm a c,
    mul_div_cancel_right₀ _ ha.ne', Function.comp_def]

theorem integrableOn_Ioi_comp_mul_right_iff (f : ℝ → E) (c : ℝ) {a : ℝ} (ha : 0 < a) :
    IntegrableOn (fun x => f (x * a)) (Ioi c) ↔ IntegrableOn f (Ioi <| c * a) := by
  simpa only [mul_comm, mul_zero] using integrableOn_Ioi_comp_mul_left_iff f c ha

end IoiIntegrability

/-!
## Integration by parts
-/

section IntegrationByPartsBilinear

variable {E F G : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]
  {L : E →L[ℝ] F →L[ℝ] G} {u : ℝ → E} {v : ℝ → F} {u' : ℝ → E} {v' : ℝ → F}
  {m n : G}

theorem integral_bilinear_hasDerivAt_eq_sub [CompleteSpace G]
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv : Integrable (fun x ↦ L (u x) (v' x) + L (u' x) (v x)))
    (h_bot : Tendsto (fun x ↦ L (u x) (v x)) atBot (𝓝 m))
    (h_top : Tendsto (fun x ↦ L (u x) (v x)) atTop (𝓝 n)) :
    ∫ (x : ℝ), L (u x) (v' x) + L (u' x) (v x) = n - m :=
  integral_of_hasDerivAt_of_tendsto (fun x ↦ L.hasDerivAt_of_bilinear (hu x) (hv x))
    huv h_bot h_top

/-- *Integration by parts on (-∞, ∞).*
With respect to a general bilinear form. For the specific case of multiplication, see
`integral_mul_deriv_eq_deriv_mul`. -/
theorem integral_bilinear_hasDerivAt_right_eq_sub [CompleteSpace G]
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (fun x ↦ L (u x) (v' x))) (hu'v : Integrable (fun x ↦ L (u' x) (v x)))
    (h_bot : Tendsto (fun x ↦ L (u x) (v x)) atBot (𝓝 m))
    (h_top : Tendsto (fun x ↦ L (u x) (v x)) atTop (𝓝 n)) :
    ∫ (x : ℝ), L (u x) (v' x) = n - m - ∫ (x : ℝ), L (u' x) (v x) := by
  rw [eq_sub_iff_add_eq, ← integral_add huv' hu'v]
  exact integral_bilinear_hasDerivAt_eq_sub hu hv (huv'.add hu'v) h_bot h_top

/-- *Integration by parts on (-∞, ∞).*
With respect to a general bilinear form, assuming moreover that the total function is integrable.
-/
theorem integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (fun x ↦ L (u x) (v' x))) (hu'v : Integrable (fun x ↦ L (u' x) (v x)))
    (huv : Integrable (fun x ↦ L (u x) (v x))) :
    ∫ (x : ℝ), L (u x) (v' x) = - ∫ (x : ℝ), L (u' x) (v x) := by
  by_cases hG : CompleteSpace G; swap
  · simp [integral_of_not_completeSpace hG]
  have I : Tendsto (fun x ↦ L (u x) (v x)) atBot (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Iic (a := 0)
      (fun x _hx ↦ L.hasDerivAt_of_bilinear (hu x) (hv x))
      (huv'.add hu'v).integrableOn huv.integrableOn
  have J : Tendsto (fun x ↦ L (u x) (v x)) atTop (𝓝 0) :=
    tendsto_zero_of_hasDerivAt_of_integrableOn_Ioi (a := 0)
      (fun x _hx ↦ L.hasDerivAt_of_bilinear (hu x) (hv x))
      (huv'.add hu'v).integrableOn huv.integrableOn
  simp [integral_bilinear_hasDerivAt_right_eq_sub hu hv huv' hu'v I J]

end IntegrationByPartsBilinear

section IntegrationByPartsAlgebra

variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
  {a : ℝ} {a' b' : A} {u : ℝ → A} {v : ℝ → A} {u' : ℝ → A} {v' : ℝ → A}

/-- For finite intervals, see: `intervalIntegral.integral_deriv_mul_eq_sub`. -/
theorem integral_deriv_mul_eq_sub [CompleteSpace A]
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv : Integrable (u' * v + u * v'))
    (h_bot : Tendsto (u * v) atBot (𝓝 a')) (h_top : Tendsto (u * v) atTop (𝓝 b')) :
    ∫ (x : ℝ), u' x * v x + u x * v' x = b' - a' := by
  refine integral_of_hasDerivAt_of_tendsto (fun x ↦ ?_) huv h_bot h_top
  simpa [add_comm] using! (ContinuousLinearMap.mul ℝ A).hasDerivAt_of_bilinear (hu x) (hv x)

/-- *Integration by parts on (-∞, ∞).*
For finite intervals, see: `intervalIntegral.integral_mul_deriv_eq_deriv_mul`. -/
theorem integral_mul_deriv_eq_deriv_mul [CompleteSpace A]
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (u * v')) (hu'v : Integrable (u' * v))
    (h_bot : Tendsto (u * v) atBot (𝓝 a')) (h_top : Tendsto (u * v) atTop (𝓝 b')) :
    ∫ (x : ℝ), u x * v' x = b' - a' - ∫ (x : ℝ), u' x * v x :=
  integral_bilinear_hasDerivAt_right_eq_sub (L := ContinuousLinearMap.mul ℝ A)
    hu hv huv' hu'v h_bot h_top

/-- *Integration by parts on (-∞, ∞).*
Version assuming that the total function is integrable -/
theorem integral_mul_deriv_eq_deriv_mul_of_integrable
    (hu : ∀ x ∈ tsupport v, HasDerivAt u (u' x) x)
    (hv : ∀ x ∈ tsupport u, HasDerivAt v (v' x) x)
    (huv' : Integrable (u * v')) (hu'v : Integrable (u' * v)) (huv : Integrable (u * v)) :
    ∫ (x : ℝ), u x * v' x = - ∫ (x : ℝ), u' x * v x :=
  integral_bilinear_hasDerivAt_right_eq_neg_left_of_integrable (L := ContinuousLinearMap.mul ℝ A)
    hu hv huv' hu'v huv

variable [CompleteSpace A]

-- TODO: also apply `Tendsto _ (𝓝[>] a) (𝓝 a')` generalization to
-- `integral_Ioi_of_hasDerivAt_of_tendsto` and `integral_Iic_of_hasDerivAt_of_tendsto`
/-- For finite intervals, see: `intervalIntegral.integral_deriv_mul_eq_sub`. -/
theorem integral_Ioi_deriv_mul_eq_sub
    (hu : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (huv : IntegrableOn (u' * v + u * v') (Ioi a))
    (h_zero : Tendsto (u * v) (𝓝[>] a) (𝓝 a')) (h_infty : Tendsto (u * v) atTop (𝓝 b')) :
    ∫ (x : ℝ) in Ioi a, u' x * v x + u x * v' x = b' - a' := by
  rw [← Ici_sdiff_left] at h_zero
  let f := Function.update (u * v) a a'
  have hderiv : ∀ x ∈ Ioi a, HasDerivAt f (u' x * v x + u x * v' x) x := by
    intro x (hx : a < x)
    apply ((hu x hx).mul (hv x hx)).congr_of_eventuallyEq
    filter_upwards [eventually_ne_nhds hx.ne.symm] with y hy
    exact Function.update_of_ne hy a' (u * v)
  have htendsto : Tendsto f atTop (𝓝 b') := by
    apply h_infty.congr'
    filter_upwards [eventually_ne_atTop a] with x hx
    exact (Function.update_of_ne hx a' (u * v)).symm
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto
    (continuousWithinAt_update_same.mpr h_zero) hderiv huv htendsto

/-- *Integration by parts on (a, ∞).*
For finite intervals, see: `intervalIntegral.integral_mul_deriv_eq_deriv_mul`. -/
theorem integral_Ioi_mul_deriv_eq_deriv_mul
    (hu : ∀ x ∈ Ioi a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Ioi a, HasDerivAt v (v' x) x)
    (huv' : IntegrableOn (u * v') (Ioi a)) (hu'v : IntegrableOn (u' * v) (Ioi a))
    (h_zero : Tendsto (u * v) (𝓝[>] a) (𝓝 a')) (h_infty : Tendsto (u * v) atTop (𝓝 b')) :
    ∫ (x : ℝ) in Ioi a, u x * v' x = b' - a' - ∫ (x : ℝ) in Ioi a, u' x * v x := by
  rw [Pi.mul_def] at huv' hu'v
  rw [eq_sub_iff_add_eq, ← integral_add huv' hu'v]
  simpa only [add_comm] using integral_Ioi_deriv_mul_eq_sub hu hv (hu'v.add huv') h_zero h_infty

/-- For finite intervals, see: `intervalIntegral.integral_deriv_mul_eq_sub`. -/
theorem integral_Iic_deriv_mul_eq_sub
    (hu : ∀ x ∈ Iio a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Iio a, HasDerivAt v (v' x) x)
    (huv : IntegrableOn (u' * v + u * v') (Iic a))
    (h_zero : Tendsto (u * v) (𝓝[<] a) (𝓝 a')) (h_infty : Tendsto (u * v) atBot (𝓝 b')) :
    ∫ (x : ℝ) in Iic a, u' x * v x + u x * v' x = a' - b' := by
  rw [← Iic_sdiff_right] at h_zero
  let f := Function.update (u * v) a a'
  have hderiv : ∀ x ∈ Iio a, HasDerivAt f (u' x * v x + u x * v' x) x := by
    intro x hx
    apply ((hu x hx).mul (hv x hx)).congr_of_eventuallyEq
    filter_upwards [Iio_mem_nhds hx] with x (hx : x < a)
    exact Function.update_of_ne (ne_of_lt hx) a' (u * v)
  have htendsto : Tendsto f atBot (𝓝 b') := by
    apply h_infty.congr'
    filter_upwards [Iio_mem_atBot a] with x (hx : x < a)
    exact (Function.update_of_ne (ne_of_lt hx) a' (u * v)).symm
  simpa using integral_Iic_of_hasDerivAt_of_tendsto
    (continuousWithinAt_update_same.mpr h_zero) hderiv huv htendsto

/-- *Integration by parts on `(∞, a]`.*
For finite intervals, see: `intervalIntegral.integral_mul_deriv_eq_deriv_mul`. -/
theorem integral_Iic_mul_deriv_eq_deriv_mul
    (hu : ∀ x ∈ Iio a, HasDerivAt u (u' x) x) (hv : ∀ x ∈ Iio a, HasDerivAt v (v' x) x)
    (huv' : IntegrableOn (u * v') (Iic a)) (hu'v : IntegrableOn (u' * v) (Iic a))
    (h_zero : Tendsto (u * v) (𝓝[<] a) (𝓝 a')) (h_infty : Tendsto (u * v) atBot (𝓝 b')) :
    ∫ (x : ℝ) in Iic a, u x * v' x = a' - b' - ∫ (x : ℝ) in Iic a, u' x * v x := by
  rw [Pi.mul_def] at huv' hu'v
  rw [eq_sub_iff_add_eq, ← integral_add huv' hu'v]
  simpa only [add_comm] using integral_Iic_deriv_mul_eq_sub hu hv (hu'v.add huv') h_zero h_infty

end IntegrationByPartsAlgebra

end MeasureTheory
