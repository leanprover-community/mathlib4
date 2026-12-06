/-
Copyright (c) 2021 Kalle Kytölä. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kalle Kytölä
-/
module

public import Mathlib.MeasureTheory.Measure.HasOuterApproxClosed
public import Mathlib.Topology.Algebra.Module.Spaces.WeakDual

import Mathlib.Analysis.RCLike.Lemmas
import Mathlib.MeasureTheory.Function.AlmostCompactRange
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Topology.EMetricSpace.Paracompact
import Mathlib.Topology.PartitionOfUnity
import Mathlib.Topology.TietzeExtension

/-!
# Finite measures

This file defines the type of finite measures on a given measurable space. When the underlying
space has a topology and the measurable space structure (sigma algebra) is finer than the Borel
sigma algebra, then the type of finite measures is equipped with the topology of weak convergence
of measures. The topology of weak convergence is the coarsest topology w.r.t. which
for every bounded continuous `ℝ≥0`-valued function `f`, the integration of `f` against the
measure is continuous.

## Main definitions

The main definitions are
* `MeasureTheory.FiniteMeasure Ω`: The type of finite measures on `Ω` with the topology of weak
  convergence of measures.
* `MeasureTheory.FiniteMeasure.toWeakDualBCNN : FiniteMeasure Ω → (WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0))`:
  Interpret a finite measure as a continuous linear functional on the space of
  bounded continuous nonnegative functions on `Ω`. This is used for the definition of the
  topology of weak convergence.
* `MeasureTheory.FiniteMeasure.map`: The push-forward `f* μ` of a finite measure `μ` on `Ω`
  along a measurable function `f : Ω → Ω'`.
* `MeasureTheory.FiniteMeasure.mapCLM`: The push-forward along a given continuous `f : Ω → Ω'`
  as a continuous linear map `f* : FiniteMeasure Ω →L[ℝ≥0] FiniteMeasure Ω'`.

## Main results

* Finite measures `μ` on `Ω` give rise to continuous linear functionals on the space of
  bounded continuous nonnegative functions on `Ω` via integration:
  `MeasureTheory.FiniteMeasure.toWeakDualBCNN : FiniteMeasure Ω → (WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0))`
* `MeasureTheory.FiniteMeasure.tendsto_iff_forall_integral_tendsto`: Convergence of finite
  measures is characterized by the convergence of integrals of all bounded continuous functions.
  This shows that the chosen definition of topology coincides with the common textbook definition
  of weak convergence of measures. A similar characterization by the convergence of integrals (in
  the `MeasureTheory.lintegral` sense) of all bounded continuous nonnegative functions is
  `MeasureTheory.FiniteMeasure.tendsto_iff_forall_lintegral_tendsto`.
* `MeasureTheory.FiniteMeasure.continuous_map`: For a continuous function `f : Ω → Ω'`, the
  push-forward of finite measures `f* : FiniteMeasure Ω → FiniteMeasure Ω'` is continuous.
* `MeasureTheory.FiniteMeasure.t2Space`: The topology of weak convergence of finite Borel measures
  is Hausdorff on spaces where indicators of closed sets have continuous decreasing approximating
  sequences (in particular on any pseudo-metrizable spaces).

## Implementation notes

The topology of weak convergence of finite Borel measures is defined using a mapping from
`MeasureTheory.FiniteMeasure Ω` to `WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0)`, inheriting the topology from the
latter.

The implementation of `MeasureTheory.FiniteMeasure Ω` and is directly as a subtype of
`MeasureTheory.Measure Ω`, and the coercion to a function is the composition `ENNReal.toNNReal`
and the coercion to function of `MeasureTheory.Measure Ω`. Another alternative would have been to
use a bijection with `MeasureTheory.VectorMeasure Ω ℝ≥0` as an intermediate step. Some
considerations:
* Potential advantages of using the `NNReal`-valued vector measure alternative:
  * The coercion to function would avoid need to compose with `ENNReal.toNNReal`, the
    `NNReal`-valued API could be more directly available.
* Potential drawbacks of the vector measure alternative:
  * The coercion to function would lose monotonicity, as non-measurable sets would be defined to
    have measure 0.
  * No integration theory directly. E.g., the topology definition requires
    `MeasureTheory.lintegral` w.r.t. a coercion to `MeasureTheory.Measure Ω` in any case.

## References

* [Billingsley, *Convergence of probability measures*][billingsley1999]

## Tags

weak convergence of measures, finite measure
-/

@[expose] public section

noncomputable section

open BoundedContinuousFunction Filter MeasureTheory Set Topology
open scoped ENNReal NNReal Function

namespace MeasureTheory

namespace FiniteMeasure

section FiniteMeasure

/-! ### Finite measures

In this section we define the `Type` of `MeasureTheory.FiniteMeasure Ω`, when `Ω` is a measurable
space. Finite measures on `Ω` are a module over `ℝ≥0`.

If `Ω` is moreover a topological space and the sigma algebra on `Ω` is finer than the Borel sigma
algebra (i.e. `[OpensMeasurableSpace Ω]`), then `MeasureTheory.FiniteMeasure Ω` is equipped with
the topology of weak convergence of measures. This is implemented by defining a pairing of finite
measures `μ` on `Ω` with continuous bounded nonnegative functions `f : Ω →ᵇ ℝ≥0` via integration,
and using the associated weak topology (essentially the weak-star topology on the dual of
`Ω →ᵇ ℝ≥0`).
-/

variable {Ω : Type*} [MeasurableSpace Ω] {s t : Set Ω}

/-- Finite measures are defined as the subtype of measures that have the property of being finite
measures (i.e., their total mass is finite). -/
def _root_.MeasureTheory.FiniteMeasure (Ω : Type*) [MeasurableSpace Ω] : Type _ :=
  { μ : Measure Ω // IsFiniteMeasure μ }

/-- Coercion from `MeasureTheory.FiniteMeasure Ω` to `MeasureTheory.Measure Ω`. -/
@[coe]
def toMeasure : FiniteMeasure Ω → Measure Ω := Subtype.val

/-- A finite measure can be interpreted as a measure. -/
instance instCoe : Coe (FiniteMeasure Ω) (MeasureTheory.Measure Ω) := { coe := toMeasure }

instance isFiniteMeasure (μ : FiniteMeasure Ω) : IsFiniteMeasure (μ : Measure Ω) := μ.prop

@[simp]
theorem val_eq_toMeasure (ν : FiniteMeasure Ω) : ν.val = (ν : Measure Ω) := rfl

theorem toMeasure_injective : Function.Injective ((↑) : FiniteMeasure Ω → Measure Ω) :=
  Subtype.coe_injective

@[macro_inline]
instance instFunLike : FunLike (FiniteMeasure Ω) (Set Ω) ℝ≥0 where
  coe μ s := ((μ : Measure Ω) s).toNNReal
  coe_injective μ ν h := toMeasure_injective <| Measure.ext fun s _ ↦ by
    simpa [ENNReal.toNNReal_eq_toNNReal_iff, measure_ne_top] using congr($h s)

lemma coeFn_def (μ : FiniteMeasure Ω) : μ = fun s ↦ ((μ : Measure Ω) s).toNNReal := rfl

lemma coeFn_mk (μ : Measure Ω) (hμ) :
    DFunLike.coe (F := FiniteMeasure Ω) ⟨μ, hμ⟩ = fun s ↦ (μ s).toNNReal := rfl

@[simp, norm_cast]
lemma mk_apply (μ : Measure Ω) (hμ) (s : Set Ω) :
    DFunLike.coe (F := FiniteMeasure Ω) ⟨μ, hμ⟩ s = (μ s).toNNReal := rfl

@[simp] lemma toMeasure_mk (μ : Measure Ω) (h : IsFiniteMeasure μ) :
    FiniteMeasure.toMeasure (⟨μ, h⟩ : FiniteMeasure Ω) = μ := rfl

@[simp] lemma measureReal_eq_coe_coeFn {μ : FiniteMeasure Ω} {s : Set Ω} :
    (μ : Measure Ω).real s = μ s := rfl

@[simp]
theorem ennreal_coeFn_eq_coeFn_toMeasure (ν : FiniteMeasure Ω) (s : Set Ω) :
    (ν s : ℝ≥0∞) = (ν : Measure Ω) s :=
  ENNReal.coe_toNNReal (measure_lt_top (↑ν) s).ne

@[simp]
theorem null_iff_toMeasure_null (ν : FiniteMeasure Ω) (s : Set Ω) :
    ν s = 0 ↔ (ν : Measure Ω) s = 0 :=
  ⟨fun h ↦ by rw [← ennreal_coeFn_eq_coeFn_toMeasure, h, ENNReal.coe_zero],
   fun h ↦ congrArg ENNReal.toNNReal h⟩

@[mono, gcongr]
theorem apply_mono (μ : FiniteMeasure Ω) {s₁ s₂ : Set Ω} (h : s₁ ⊆ s₂) : μ s₁ ≤ μ s₂ :=
  ENNReal.toNNReal_mono (measure_ne_top _ s₂) ((μ : Measure Ω).mono h)

theorem apply_union_le (μ : FiniteMeasure Ω) {s₁ s₂ : Set Ω} : μ (s₁ ∪ s₂) ≤ μ s₁ + μ s₂ := by
  have := measure_union_le (μ := (μ : Measure Ω)) s₁ s₂
  apply (ENNReal.toNNReal_mono (by finiteness) this).trans_eq
  rw [ENNReal.toNNReal_add (by finiteness) (by finiteness), coeFn_def]

theorem mono_null (μ : FiniteMeasure Ω) (h : s ⊆ t) (ht : μ t = 0) : μ s = 0 :=
  eq_bot_mono (apply_mono μ h) ht

lemma pos_mono (μ : FiniteMeasure Ω) (h : s ⊆ t) (hs : 0 < μ s) :
    0 < μ t := hs.trans_le <| μ.apply_mono h

/-- Continuity from below: the measure of the union of a sequence of (not necessarily measurable)
sets is the limit of the measures of the partial unions. -/
protected lemma tendsto_measure_iUnion_accumulate {ι : Type*} [Preorder ι]
    [IsCountablyGenerated (atTop : Filter ι)] {μ : FiniteMeasure Ω} {f : ι → Set Ω} :
    Tendsto (fun i ↦ μ (accumulate f i)) atTop (𝓝 (μ (⋃ i, f i))) := by
  simpa [← ennreal_coeFn_eq_coeFn_toMeasure]
    using tendsto_measure_iUnion_accumulate (μ := μ.toMeasure) (ι := ι)

/-- The (total) mass of a finite measure `μ` is `μ univ`, i.e., the cast to `NNReal` of
`(μ : measure Ω) univ`. -/
def mass (μ : FiniteMeasure Ω) : ℝ≥0 := μ univ

@[simp] theorem apply_le_mass (μ : FiniteMeasure Ω) (s : Set Ω) : μ s ≤ μ.mass := by
  simpa using! apply_mono μ (subset_univ s)

@[simp]
theorem ennreal_mass {μ : FiniteMeasure Ω} : (μ.mass : ℝ≥0∞) = (μ : Measure Ω) univ :=
  ennreal_coeFn_eq_coeFn_toMeasure μ Set.univ

instance instZero : Zero (FiniteMeasure Ω) where zero := ⟨0, MeasureTheory.isFiniteMeasureZero⟩

instance : IsZeroApply (FiniteMeasure Ω) where

@[deprecated (since := "2026-10-21")] alias coeFn_zero := FunLike.coe_zero

@[simp]
theorem zero_mass : (0 : FiniteMeasure Ω).mass = 0 := rfl

@[simp]
theorem mass_zero_iff (μ : FiniteMeasure Ω) : μ.mass = 0 ↔ μ = 0 := by
  refine ⟨fun μ_mass => ?_, fun hμ => by simp only [hμ, zero_mass]⟩
  apply toMeasure_injective
  apply Measure.measure_univ_eq_zero.mp
  rwa [← ennreal_mass, ENNReal.coe_eq_zero]

theorem mass_ne_zero_iff (μ : FiniteMeasure Ω) : μ.mass ≠ 0 ↔ μ ≠ 0 :=
  not_iff_not.mpr <| FiniteMeasure.mass_zero_iff μ

@[deprecated (since := "2026-10-13")] alias mass_nonzero_iff := mass_ne_zero_iff

@[ext]
theorem eq_of_forall_toMeasure_apply_eq (μ ν : FiniteMeasure Ω)
    (h : ∀ s : Set Ω, MeasurableSet s → (μ : Measure Ω) s = (ν : Measure Ω) s) : μ = ν := by
  apply Subtype.ext
  ext1 s s_mble
  exact h s s_mble

theorem eq_of_forall_apply_eq (μ ν : FiniteMeasure Ω)
    (h : ∀ s : Set Ω, MeasurableSet s → μ s = ν s) : μ = ν := by
  ext1 s s_mble
  simpa [ennreal_coeFn_eq_coeFn_toMeasure] using congr(($(h s s_mble) : ℝ≥0∞))

instance instInhabited : Inhabited (FiniteMeasure Ω) := ⟨0⟩

instance instAdd : Add (FiniteMeasure Ω) where add μ ν := ⟨μ + ν, MeasureTheory.isFiniteMeasureAdd⟩

variable {R : Type*} [SMul R ℝ≥0] [SMul R ℝ≥0∞] [IsScalarTower R ℝ≥0 ℝ≥0∞]
  [IsScalarTower R ℝ≥0∞ ℝ≥0∞]

instance instSMul : SMul R (FiniteMeasure Ω) where
  smul (c : R) μ := ⟨c • (μ : Measure Ω), MeasureTheory.isFiniteMeasureSMulOfNNRealTower⟩

@[simp, norm_cast]
theorem toMeasure_zero : ((↑) : FiniteMeasure Ω → Measure Ω) 0 = 0 := rfl

@[simp, norm_cast]
theorem toMeasure_add (μ ν : FiniteMeasure Ω) : ↑(μ + ν) = (↑μ + ↑ν : Measure Ω) := rfl

@[simp, norm_cast]
theorem toMeasure_smul (c : R) (μ : FiniteMeasure Ω) : ↑(c • μ) = c • (μ : Measure Ω) :=
  rfl

instance : IsAddApply (FiniteMeasure Ω) where
  add_apply μ ν s := by simp [← ENNReal.coe_inj]

@[deprecated (since := "2026-10-21")] alias coeFn_add := FunLike.coe_add

instance [IsScalarTower R ℝ≥0 ℝ≥0] : IsSMulApply R (FiniteMeasure Ω) where
  smul_apply μ ν s := by simp [← ENNReal.coe_inj, ENNReal.coe_smul]

@[deprecated (since := "2026-10-21")] alias coeFn_smul := FunLike.coe_smul

instance instAddCommMonoid : AddCommMonoid (FiniteMeasure Ω) := fast_instance% FunLike.addCommMonoid

/-- Coercion is an `AddMonoidHom`. -/
@[simps]
def toMeasureAddMonoidHom : FiniteMeasure Ω →+ Measure Ω where
  toFun := (↑)
  map_zero' := toMeasure_zero
  map_add' := toMeasure_add

@[simp, norm_cast]
theorem toMeasure_sum {ι : Type*} {s : Finset ι} {ν : ι → FiniteMeasure Ω} :
    ↑(∑ i ∈ s, ν i) = ∑ i ∈ s, (ν i : Measure Ω) :=
  map_sum toMeasureAddMonoidHom _ _

instance {Ω : Type*} [MeasurableSpace Ω] : Module ℝ≥0 (FiniteMeasure Ω) := FunLike.module

@[deprecated (since := "2026-10-21")] protected alias smul_apply := smul_apply

/-- Restrict a finite measure μ to a set A. -/
def restrict (μ : FiniteMeasure Ω) (A : Set Ω) : FiniteMeasure Ω where
  val := (μ : Measure Ω).restrict A
  property := MeasureTheory.isFiniteMeasureRestrict (μ : Measure Ω) A

@[simp]
theorem restrict_measure_eq (μ : FiniteMeasure Ω) (A : Set Ω) :
    (μ.restrict A : Measure Ω) = (μ : Measure Ω).restrict A := rfl

theorem restrict_apply_measure (μ : FiniteMeasure Ω) (A : Set Ω) {s : Set Ω}
    (s_mble : MeasurableSet s) : (μ.restrict A : Measure Ω) s = (μ : Measure Ω) (s ∩ A) :=
  Measure.restrict_apply s_mble

@[simp]
theorem restrict_apply (μ : FiniteMeasure Ω) (A : Set Ω) {s : Set Ω} (s_mble : MeasurableSet s) :
    (μ.restrict A) s = μ (s ∩ A) := by
  apply congr_arg ENNReal.toNNReal
  exact Measure.restrict_apply s_mble

@[simp]
theorem restrict_mass (μ : FiniteMeasure Ω) (A : Set Ω) : (μ.restrict A).mass = μ A := by
  simp only [mass, restrict_apply μ A MeasurableSet.univ, univ_inter]

@[simp] lemma restrict_univ {μ : FiniteMeasure Ω} : μ.restrict univ = μ := by
  ext; simp

lemma restrict_union {μ : FiniteMeasure Ω} {s t : Set Ω} (h : Disjoint s t) (ht : MeasurableSet t) :
    μ.restrict (s ∪ t) = μ.restrict s + μ.restrict t := by
  ext u hu
  simp [Measure.restrict_union h ht]

lemma restrict_biUnion_finset {ι : Type*} {μ : FiniteMeasure Ω} {T : Finset ι}
    {s : ι → Set Ω} (hd : (T : Set ι).Pairwise (Disjoint on s)) (hm : ∀ i, MeasurableSet (s i)) :
    μ.restrict (⋃ i ∈ T, s i) = ∑ i ∈ T, μ.restrict (s i) := by
  ext t ht
  simp only [restrict_measure_eq, toMeasure_sum, sum_apply]
  rw [Measure.restrict_biUnion_finset hd hm]
  simp only [Measure.sum_fintype, Finset.univ_eq_attach, sum_apply]
  conv_rhs => rw [← Finset.sum_attach]

@[simp]
theorem restrict_eq_zero_iff (μ : FiniteMeasure Ω) (A : Set Ω) : μ.restrict A = 0 ↔ μ A = 0 := by
  rw [← mass_zero_iff, restrict_mass]

theorem restrict_ne_zero_iff (μ : FiniteMeasure Ω) (A : Set Ω) : μ.restrict A ≠ 0 ↔ μ A ≠ 0 := by
  simp

@[deprecated (since := "2026-10-13")] alias restrict_nonzero_iff := restrict_ne_zero_iff

/-- The type of finite measures is a measurable space when equipped with the Giry monad. -/
instance : MeasurableSpace (FiniteMeasure Ω) :=
  inferInstanceAs <| MeasurableSpace (Subtype _)

/-- The set of all finite measures is a measurable set in the Giry monad. -/
lemma measurableSet_isFiniteMeasure : MeasurableSet { μ : Measure Ω | IsFiniteMeasure μ } := by
  suffices { μ : Measure Ω | IsFiniteMeasure μ } = (fun μ => μ univ) ⁻¹' (Set.Ico 0 ∞) by
    rw [this]
    exact Measure.measurable_coe MeasurableSet.univ measurableSet_Ico
  ext μ
  simp only [mem_ofPred_eq, mem_preimage, mem_Ico, zero_le, true_and]
  exact isFiniteMeasure_iff μ

/-- The monoidal product is a measurable function from the product of finite measures over
`α` and `β` into the type of finite measures over `α × β`. -/
theorem measurable_fun_prod {α β : Type*} [MeasurableSpace α] [MeasurableSpace β] :
    Measurable (fun (μ : FiniteMeasure α × FiniteMeasure β)
      ↦ μ.1.toMeasure.prod μ.2.toMeasure) := by
  have Heval {u v} (Hu : MeasurableSet u) (Hv : MeasurableSet v) :
      Measurable fun a : (FiniteMeasure α × FiniteMeasure β) ↦
      a.1.toMeasure u * a.2.toMeasure v :=
    Measurable.mul
      ((Measure.measurable_coe Hu).comp (measurable_subtypeVal.comp measurable_fst))
      ((Measure.measurable_coe Hv).comp (measurable_subtypeVal.comp measurable_snd))
  apply Measurable.measure_of_isPiSystem generateFrom_prod.symm isPiSystem_prod _
  · simp_rw [← Set.univ_prod_univ, Measure.prod_prod, Heval MeasurableSet.univ MeasurableSet.univ]
  simp only [mem_image2, mem_ofPred_eq, forall_exists_index, and_imp]
  intro _ _ Hu _ Hv Heq
  simp_rw [← Heq, Measure.prod_prod, Heval Hu Hv]

lemma apply_iUnion_le {μ : FiniteMeasure Ω} {f : ℕ → Set Ω}
    (hf : Summable fun n ↦ μ (f n)) :
    μ (⋃ n, f n) ≤ ∑' n, μ (f n) := by
  simpa [← ENNReal.coe_le_coe, ENNReal.coe_tsum hf] using MeasureTheory.measure_iUnion_le f

variable [TopologicalSpace Ω]

/-- Two finite Borel measures are equal if the integrals of all non-negative bounded continuous
functions with respect to both agree. -/
theorem ext_of_forall_lintegral_eq [HasOuterApproxClosed Ω] [BorelSpace Ω]
    {μ ν : FiniteMeasure Ω} (h : ∀ (f : Ω →ᵇ ℝ≥0), ∫⁻ x, f x ∂μ = ∫⁻ x, f x ∂ν) :
    μ = ν := by
  apply Subtype.ext
  change (μ : Measure Ω) = (ν : Measure Ω)
  exact ext_of_forall_lintegral_eq_of_IsFiniteMeasure h

/-- Two finite Borel measures are equal if the integrals of all bounded continuous functions with
respect to both agree. -/
theorem ext_of_forall_integral_eq [HasOuterApproxClosed Ω] [BorelSpace Ω]
    {μ ν : FiniteMeasure Ω} (h : ∀ (f : Ω →ᵇ ℝ), ∫ x, f x ∂μ = ∫ x, f x ∂ν) :
    μ = ν := by
  apply ext_of_forall_lintegral_eq
  intro f
  apply (ENNReal.toReal_eq_toReal_iff' (lintegral_lt_top_of_nnreal μ f).ne
      (lintegral_lt_top_of_nnreal ν f).ne).mp
  rw [toReal_lintegral_coe_eq_integral f μ, toReal_lintegral_coe_eq_integral f ν]
  exact h ⟨⟨fun x => (f x).toReal, Continuous.comp' NNReal.continuous_coe f.continuous⟩,
      f.map_bounded'⟩

/-- The pairing of a finite (Borel) measure `μ` with a nonnegative bounded continuous
function is obtained by (Lebesgue) integrating the (test) function against the measure.
This is `MeasureTheory.FiniteMeasure.testAgainstNN`. -/
def testAgainstNN (μ : FiniteMeasure Ω) (f : Ω →ᵇ ℝ≥0) : ℝ≥0 :=
  (∫⁻ ω, f ω ∂(μ : Measure Ω)).toNNReal

@[simp]
theorem testAgainstNN_coe_eq {μ : FiniteMeasure Ω} {f : Ω →ᵇ ℝ≥0} :
    (μ.testAgainstNN f : ℝ≥0∞) = ∫⁻ ω, f ω ∂(μ : Measure Ω) :=
  ENNReal.coe_toNNReal (f.lintegral_lt_top_of_nnreal _).ne

theorem testAgainstNN_const (μ : FiniteMeasure Ω) (c : ℝ≥0) :
    μ.testAgainstNN (BoundedContinuousFunction.const Ω c) = c * μ.mass := by
  simp [← ENNReal.coe_inj]

theorem testAgainstNN_mono (μ : FiniteMeasure Ω) {f g : Ω →ᵇ ℝ≥0} (f_le_g : (f : Ω → ℝ≥0) ≤ g) :
    μ.testAgainstNN f ≤ μ.testAgainstNN g := by
  simp only [← ENNReal.coe_le_coe, testAgainstNN_coe_eq]
  gcongr
  apply f_le_g

@[simp]
theorem testAgainstNN_zero (μ : FiniteMeasure Ω) : μ.testAgainstNN 0 = 0 := by
  simpa only [zero_mul] using! μ.testAgainstNN_const 0

@[simp]
theorem testAgainstNN_one (μ : FiniteMeasure Ω) : μ.testAgainstNN 1 = μ.mass := by
  simp only [testAgainstNN, FunLike.coe_one, Pi.one_apply, ENNReal.coe_one, lintegral_one]
  rfl

@[simp]
theorem zero_testAgainstNN_apply (f : Ω →ᵇ ℝ≥0) : (0 : FiniteMeasure Ω).testAgainstNN f = 0 := by
  simp only [testAgainstNN, toMeasure_zero, lintegral_zero_measure, ENNReal.toNNReal_zero]

theorem zero_testAgainstNN : (0 : FiniteMeasure Ω).testAgainstNN = 0 := by
  funext
  simp only [zero_testAgainstNN_apply, Pi.zero_apply]

@[simp]
theorem smul_testAgainstNN_apply (c : ℝ≥0) (μ : FiniteMeasure Ω) (f : Ω →ᵇ ℝ≥0) :
    (c • μ).testAgainstNN f = c • μ.testAgainstNN f := by
  simp only [testAgainstNN, toMeasure_smul, smul_eq_mul, ← ENNReal.smul_toNNReal, ENNReal.smul_def,
    lintegral_smul_measure]

section weak_convergence

variable [OpensMeasurableSpace Ω]

theorem testAgainstNN_add (μ : FiniteMeasure Ω) (f₁ f₂ : Ω →ᵇ ℝ≥0) :
    μ.testAgainstNN (f₁ + f₂) = μ.testAgainstNN f₁ + μ.testAgainstNN f₂ := by
  simp only [← ENNReal.coe_inj, FunLike.coe_add, ENNReal.coe_add, Pi.add_apply,
    testAgainstNN_coe_eq]
  exact lintegral_add_left (BoundedContinuousFunction.measurable_coe_ennreal_comp _) _

theorem testAgainstNN_smul [IsScalarTower R ℝ≥0 ℝ≥0] [PseudoMetricSpace R] [Zero R]
    [IsBoundedSMul R ℝ≥0] (μ : FiniteMeasure Ω) (c : R) (f : Ω →ᵇ ℝ≥0) :
    μ.testAgainstNN (c • f) = c • μ.testAgainstNN f := by
  simp only [← ENNReal.coe_inj, testAgainstNN_coe_eq, smul_apply, ENNReal.coe_smul]
  simp_rw [← smul_one_smul ℝ≥0∞ c (f _ : ℝ≥0∞), ← smul_one_smul ℝ≥0∞ c (lintegral _ _ : ℝ≥0∞),
    smul_eq_mul]
  exact lintegral_const_mul (c • (1 : ℝ≥0∞)) f.measurable_coe_ennreal_comp

theorem testAgainstNN_lipschitz_estimate (μ : FiniteMeasure Ω) (f g : Ω →ᵇ ℝ≥0) :
    μ.testAgainstNN f ≤ μ.testAgainstNN g + nnDist f g * μ.mass := by
  simp only [← μ.testAgainstNN_const (nnDist f g), ← testAgainstNN_add, ← ENNReal.coe_le_coe,
    FunLike.coe_add, const_apply, ENNReal.coe_add, Pi.add_apply,
    coe_nnreal_ennreal_nnDist, testAgainstNN_coe_eq]
  apply lintegral_mono
  have le_dist : ∀ ω, dist (f ω) (g ω) ≤ nnDist f g := BoundedContinuousFunction.dist_coe_le_dist
  intro ω
  have le' : f ω ≤ g ω + nnDist f g := by
    calc f ω
     _ ≤ g ω + nnDist (f ω) (g ω) := NNReal.le_add_nnDist (f ω) (g ω)
     _ ≤ g ω + nnDist f g := (add_le_add_iff_left (g ω)).mpr (le_dist ω)
  have le : (f ω : ℝ≥0∞) ≤ (g ω : ℝ≥0∞) + nnDist f g := by
    simpa only [← ENNReal.coe_add] using (mod_cast le')
  rwa [coe_nnreal_ennreal_nnDist] at le

theorem testAgainstNN_lipschitz (μ : FiniteMeasure Ω) :
    LipschitzWith μ.mass fun f : Ω →ᵇ ℝ≥0 ↦ μ.testAgainstNN f := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro f₁ f₂
  suffices abs (μ.testAgainstNN f₁ - μ.testAgainstNN f₂ : ℝ) ≤ μ.mass * dist f₁ f₂ by
    rwa [NNReal.dist_eq]
  apply abs_le.mpr
  constructor
  · have key := μ.testAgainstNN_lipschitz_estimate f₂ f₁
    rw [mul_comm] at key
    suffices ↑(μ.testAgainstNN f₂) ≤ ↑(μ.testAgainstNN f₁) + ↑μ.mass * dist f₁ f₂ by linarith
    simpa [nnDist_comm] using NNReal.coe_mono key
  · have key := μ.testAgainstNN_lipschitz_estimate f₁ f₂
    rw [mul_comm] at key
    suffices ↑(μ.testAgainstNN f₁) ≤ ↑(μ.testAgainstNN f₂) + ↑μ.mass * dist f₁ f₂ by linarith
    simpa using NNReal.coe_mono key

/-- Finite measures yield elements of the `WeakDual` of bounded continuous nonnegative
functions via `MeasureTheory.FiniteMeasure.testAgainstNN`, i.e., integration. -/
def toWeakDualBCNN (μ : FiniteMeasure Ω) : WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0) where
  toFun f := μ.testAgainstNN f
  map_add' := testAgainstNN_add μ
  map_smul' := testAgainstNN_smul μ
  cont := μ.testAgainstNN_lipschitz.continuous

@[simp]
theorem coe_toWeakDualBCNN (μ : FiniteMeasure Ω) : ⇑μ.toWeakDualBCNN = μ.testAgainstNN :=
  rfl

@[simp]
theorem toWeakDualBCNN_apply (μ : FiniteMeasure Ω) (f : Ω →ᵇ ℝ≥0) :
    μ.toWeakDualBCNN f = (∫⁻ x, f x ∂(μ : Measure Ω)).toNNReal := rfl

/-- The topology of weak convergence on `MeasureTheory.FiniteMeasure Ω` is inherited (induced)
from the weak-\* topology on `WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0)` via the function
`MeasureTheory.FiniteMeasure.toWeakDualBCNN`. -/
instance instTopologicalSpace : TopologicalSpace (FiniteMeasure Ω) :=
  TopologicalSpace.induced toWeakDualBCNN inferInstance

theorem toWeakDualBCNN_continuous : Continuous (@toWeakDualBCNN Ω _ _ _) :=
  continuous_induced_dom

/-- Integration of (nonnegative bounded continuous) test functions against finite Borel measures
depends continuously on the measure. -/
theorem continuous_testAgainstNN_eval (f : Ω →ᵇ ℝ≥0) :
    Continuous fun μ : FiniteMeasure Ω ↦ μ.testAgainstNN f := by
  change Continuous ((fun φ : WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0) ↦ φ f) ∘ toWeakDualBCNN)
  refine Continuous.comp ?_ (toWeakDualBCNN_continuous (Ω := Ω))
  exact WeakDual.continuous_eval continuous_id _

/-- The total mass of a finite measure depends continuously on the measure. -/
@[fun_prop] theorem continuous_mass : Continuous fun μ : FiniteMeasure Ω ↦ μ.mass := by
  simp_rw [← testAgainstNN_one]; exact continuous_testAgainstNN_eval 1

/-- Convergence of finite measures implies the convergence of their total masses. -/
theorem _root_.Filter.Tendsto.mass {γ : Type*} {F : Filter γ} {μs : γ → FiniteMeasure Ω}
    {μ : FiniteMeasure Ω} (h : Tendsto μs F (𝓝 μ)) : Tendsto (fun i ↦ (μs i).mass) F (𝓝 μ.mass) :=
  (continuous_mass.tendsto μ).comp h

theorem tendsto_iff_weakDual_tendsto {γ : Type*} {F : Filter γ} {μs : γ → FiniteMeasure Ω}
    {μ : FiniteMeasure Ω} :
    Tendsto μs F (𝓝 μ) ↔ Tendsto (fun i ↦ (μs i).toWeakDualBCNN) F (𝓝 μ.toWeakDualBCNN) :=
  IsInducing.tendsto_nhds_iff ⟨rfl⟩

theorem tendsto_iff_forall_toWeakDualBCNN_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → FiniteMeasure Ω} {μ : FiniteMeasure Ω} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : Ω →ᵇ ℝ≥0, Tendsto (fun i ↦ (μs i).toWeakDualBCNN f) F (𝓝 (μ.toWeakDualBCNN f)) := by
  rw [tendsto_iff_weakDual_tendsto, WeakDual.tendsto_iff_forall_eval_tendsto]

theorem tendsto_iff_forall_testAgainstNN_tendsto {γ : Type*} {F : Filter γ}
    {μs : γ → FiniteMeasure Ω} {μ : FiniteMeasure Ω} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : Ω →ᵇ ℝ≥0, Tendsto (fun i ↦ (μs i).testAgainstNN f) F (𝓝 (μ.testAgainstNN f)) := by
  rw [FiniteMeasure.tendsto_iff_forall_toWeakDualBCNN_tendsto]; rfl

/-- If the total masses of finite measures tend to zero, then the measures tend to
zero. This formulation concerns the associated functionals on bounded continuous
nonnegative test functions. See `MeasureTheory.FiniteMeasure.tendsto_zero_of_tendsto_zero_mass` for
a formulation stating the weak convergence of measures. -/
theorem tendsto_zero_testAgainstNN_of_tendsto_zero_mass {γ : Type*} {F : Filter γ}
    {μs : γ → FiniteMeasure Ω} (mass_lim : Tendsto (fun i ↦ (μs i).mass) F (𝓝 0)) (f : Ω →ᵇ ℝ≥0) :
    Tendsto (fun i ↦ (μs i).testAgainstNN f) F (𝓝 0) := by
  apply tendsto_iff_dist_tendsto_zero.mpr
  have obs := fun i ↦ (μs i).testAgainstNN_lipschitz_estimate f 0
  simp_rw [testAgainstNN_zero, zero_add] at obs
  simp_rw [show ∀ i, dist ((μs i).testAgainstNN f) 0 = (μs i).testAgainstNN f by
      simp only [dist_nnDist, NNReal.nnDist_zero_eq_val', imp_true_iff]]
  apply squeeze_zero (fun i ↦ NNReal.coe_nonneg _) obs
  have lim_pair : Tendsto (fun i ↦ (⟨nnDist f 0, (μs i).mass⟩ : ℝ × ℝ)) F (𝓝 ⟨nnDist f 0, 0⟩) :=
    (Prod.tendsto_iff _ _).mpr ⟨tendsto_const_nhds, (NNReal.continuous_coe.tendsto 0).comp mass_lim⟩
  simpa using! tendsto_mul.comp lim_pair

/-- If the total masses of finite measures tend to zero, then the measures tend to zero. -/
theorem tendsto_zero_of_tendsto_zero_mass {γ : Type*} {F : Filter γ} {μs : γ → FiniteMeasure Ω}
    (mass_lim : Tendsto (fun i ↦ (μs i).mass) F (𝓝 0)) : Tendsto μs F (𝓝 0) := by
  rw [tendsto_iff_forall_testAgainstNN_tendsto]
  intro f
  convert tendsto_zero_testAgainstNN_of_tendsto_zero_mass mass_lim f
  rw [zero_testAgainstNN_apply]

/-- A characterization of weak convergence in terms of integrals of bounded continuous
nonnegative functions. -/
theorem tendsto_iff_forall_lintegral_tendsto {γ : Type*} {F : Filter γ} {μs : γ → FiniteMeasure Ω}
    {μ : FiniteMeasure Ω} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : Ω →ᵇ ℝ≥0,
        Tendsto (fun i ↦ ∫⁻ x, f x ∂(μs i : Measure Ω)) F (𝓝 (∫⁻ x, f x ∂(μ : Measure Ω))) := by
  rw [tendsto_iff_forall_toWeakDualBCNN_tendsto]
  simp_rw [toWeakDualBCNN_apply _ _, ← testAgainstNN_coe_eq, ENNReal.tendsto_coe,
    ENNReal.toNNReal_coe]

instance : R1Space (FiniteMeasure Ω) := IsInducing.r1Space (f := toWeakDualBCNN) ⟨rfl⟩

end weak_convergence -- section

section Hausdorff

variable [HasOuterApproxClosed Ω] [BorelSpace Ω]

open Function

/-- The mapping `toWeakDualBCNN` from finite Borel measures to the weak dual of `Ω →ᵇ ℝ≥0` is
injective, if in the underlying space `Ω`, indicator functions of closed sets have decreasing
approximations by sequences of continuous functions (in particular if `Ω` is pseudometrizable). -/
lemma injective_toWeakDualBCNN :
    Injective (toWeakDualBCNN : FiniteMeasure Ω → WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0)) := by
  intro μ ν hμν
  apply ext_of_forall_lintegral_eq
  intro f
  have key := congr($hμν f)
  apply (ENNReal.toNNReal_eq_toNNReal_iff' ?_ ?_).mp key
  · exact (lintegral_lt_top_of_nnreal μ f).ne
  · exact (lintegral_lt_top_of_nnreal ν f).ne

variable (Ω)

lemma isEmbedding_toWeakDualBCNN :
    IsEmbedding (toWeakDualBCNN : FiniteMeasure Ω → WeakDual ℝ≥0 (Ω →ᵇ ℝ≥0)) where
  eq_induced := rfl
  injective := injective_toWeakDualBCNN

/-- On topological spaces where indicators of closed sets have decreasing approximating sequences of
continuous functions (`HasOuterApproxClosed`), the topology of weak convergence of finite Borel
measures is Hausdorff (`T2Space`). -/
instance t2Space : T2Space (FiniteMeasure Ω) := (isEmbedding_toWeakDualBCNN Ω).t2Space

end Hausdorff -- section

end FiniteMeasure

-- section
section FiniteMeasureBoundedConvergence

/-! ### Bounded convergence results for finite measures

This section is about bounded convergence theorems for finite measures.
-/

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

/-- A bounded convergence theorem for a finite measure:
If a sequence of bounded continuous non-negative functions are uniformly bounded by a constant
and tend pointwise to a limit, then their integrals (`MeasureTheory.lintegral`) against the finite
measure tend to the integral of the limit.

A related result with more general assumptions is
`MeasureTheory.tendsto_lintegral_nn_filter_of_le_const`.
-/
theorem tendsto_lintegral_nn_of_le_const (μ : FiniteMeasure Ω) {fs : ℕ → Ω →ᵇ ℝ≥0} {c : ℝ≥0}
    (fs_le_const : ∀ n ω, fs n ω ≤ c) {f : Ω → ℝ≥0}
    (fs_lim : ∀ ω, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (f ω))) :
    Tendsto (fun n ↦ ∫⁻ ω, fs n ω ∂(μ : Measure Ω)) atTop (𝓝 (∫⁻ ω, f ω ∂(μ : Measure Ω))) :=
  tendsto_lintegral_nn_filter_of_le_const μ
    (.of_forall fun n ↦ .of_forall (fs_le_const n))
    (.of_forall fs_lim)

/-- A bounded convergence theorem for a finite measure:
If bounded continuous non-negative functions are uniformly bounded by a constant and tend to a
limit, then their integrals against the finite measure tend to the integral of the limit.
This formulation assumes:
* the functions tend to a limit along a countably generated filter;
* the limit is in the almost everywhere sense;
* boundedness holds almost everywhere;
* integration is the pairing against non-negative continuous test functions
  (`MeasureTheory.FiniteMeasure.testAgainstNN`).

A related result using `MeasureTheory.lintegral` for integration is
`MeasureTheory.FiniteMeasure.tendsto_lintegral_nn_filter_of_le_const`.
-/
theorem tendsto_testAgainstNN_filter_of_le_const {ι : Type*} {L : Filter ι}
    [L.IsCountablyGenerated] {μ : FiniteMeasure Ω} {fs : ι → Ω →ᵇ ℝ≥0} {c : ℝ≥0}
    (fs_le_const : ∀ᶠ i in L, ∀ᵐ ω : Ω ∂(μ : Measure Ω), fs i ω ≤ c) {f : Ω →ᵇ ℝ≥0}
    (fs_lim : ∀ᵐ ω : Ω ∂(μ : Measure Ω), Tendsto (fun i ↦ fs i ω) L (𝓝 (f ω))) :
    Tendsto (fun i ↦ μ.testAgainstNN (fs i)) L (𝓝 (μ.testAgainstNN f)) := by
  apply (ENNReal.tendsto_toNNReal (f.lintegral_lt_top_of_nnreal (μ : Measure Ω)).ne).comp
  exact tendsto_lintegral_nn_filter_of_le_const (Ω := Ω) μ fs_le_const fs_lim

/-- A bounded convergence theorem for a finite measure:
If a sequence of bounded continuous non-negative functions are uniformly bounded by a constant and
tend pointwise to a limit, then their integrals (`MeasureTheory.FiniteMeasure.testAgainstNN`)
against the finite measure tend to the integral of the limit.

Related results:
* `MeasureTheory.FiniteMeasure.tendsto_testAgainstNN_filter_of_le_const`:
  more general assumptions
* `MeasureTheory.FiniteMeasure.tendsto_lintegral_nn_of_le_const`:
  using `MeasureTheory.lintegral` for integration.
-/
theorem tendsto_testAgainstNN_of_le_const {μ : FiniteMeasure Ω} {fs : ℕ → Ω →ᵇ ℝ≥0} {c : ℝ≥0}
    (fs_le_const : ∀ n ω, fs n ω ≤ c) {f : Ω →ᵇ ℝ≥0}
    (fs_lim : ∀ ω, Tendsto (fun n ↦ fs n ω) atTop (𝓝 (f ω))) :
    Tendsto (fun n ↦ μ.testAgainstNN (fs n)) atTop (𝓝 (μ.testAgainstNN f)) :=
  tendsto_testAgainstNN_filter_of_le_const
    (.of_forall fun n ↦ .of_forall (fs_le_const n))
    (.of_forall fs_lim)

end FiniteMeasureBoundedConvergence

-- section
section FiniteMeasureConvergenceByBoundedContinuousFunctions

/-! ### Weak convergence of finite measures with bounded continuous real-valued functions

In this section we characterize the weak convergence of finite measures by the usual (defining)
condition that the integrals of all bounded continuous real-valued functions converge.
-/

variable {Ω : Type*} [MeasurableSpace Ω] [TopologicalSpace Ω] [OpensMeasurableSpace Ω]

theorem tendsto_of_forall_integral_tendsto {γ : Type*} {F : Filter γ} {μs : γ → FiniteMeasure Ω}
    {μ : FiniteMeasure Ω}
    (h : ∀ f : Ω →ᵇ ℝ,
          Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure Ω)) F (𝓝 (∫ x, f x ∂(μ : Measure Ω)))) :
    Tendsto μs F (𝓝 μ) := by
  apply tendsto_iff_forall_lintegral_tendsto.mpr
  intro f
  apply (ENNReal.tendsto_toReal_iff (fi := F)
      (fun i ↦ (f.lintegral_lt_top_of_nnreal (μs i)).ne) (f.lintegral_lt_top_of_nnreal μ).ne).mp
  have lip : LipschitzWith 1 ((↑) : ℝ≥0 → ℝ) := NNReal.isometry_coe.lipschitzWith
  set f₀ := BoundedContinuousFunction.comp _ lip f with _def_f₀
  have f₀_eq : ⇑f₀ = ((↑) : ℝ≥0 → ℝ) ∘ ⇑f := rfl
  have f₀_nn : 0 ≤ ⇑f₀ := fun _ ↦ by
    simp only [f₀_eq, Pi.zero_apply, Function.comp_apply, NNReal.zero_le_coe]
  have f₀_ae_nn : 0 ≤ᵐ[(μ : Measure Ω)] ⇑f₀ := .of_forall f₀_nn
  have f₀_ae_nns : ∀ i, 0 ≤ᵐ[(μs i : Measure Ω)] ⇑f₀ := fun i ↦ .of_forall f₀_nn
  have aux :=
    integral_eq_lintegral_of_nonneg_ae f₀_ae_nn f₀.continuous.measurable.aestronglyMeasurable
  have auxs := fun i ↦
    integral_eq_lintegral_of_nonneg_ae (f₀_ae_nns i) f₀.continuous.measurable.aestronglyMeasurable
  simp_rw [f₀_eq, Function.comp_apply, ENNReal.ofReal_coe_nnreal] at aux auxs
  simpa only [← aux, ← auxs] using! h f₀

/-- A characterization of weak convergence in terms of integrals of bounded continuous
real-valued functions. -/
theorem tendsto_iff_forall_integral_tendsto {γ : Type*} {F : Filter γ} {μs : γ → FiniteMeasure Ω}
    {μ : FiniteMeasure Ω} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : Ω →ᵇ ℝ,
        Tendsto (fun i ↦ ∫ x, f x ∂(μs i : Measure Ω)) F (𝓝 (∫ x, f x ∂(μ : Measure Ω))) := by
  refine ⟨?_, tendsto_of_forall_integral_tendsto⟩
  rw [tendsto_iff_forall_lintegral_tendsto]
  intro h f
  simp_rw [BoundedContinuousFunction.integral_eq_integral_nnrealPart_sub]
  set f_pos := f.nnrealPart with _def_f_pos
  set f_neg := (-f).nnrealPart with _def_f_neg
  have tends_pos := (ENNReal.tendsto_toReal (f_pos.lintegral_lt_top_of_nnreal μ).ne).comp (h f_pos)
  have tends_neg := (ENNReal.tendsto_toReal (f_neg.lintegral_lt_top_of_nnreal μ).ne).comp (h f_neg)
  have aux :
    ∀ g : Ω →ᵇ ℝ≥0,
      (ENNReal.toReal ∘ fun i : γ ↦ ∫⁻ x : Ω, ↑(g x) ∂(μs i : Measure Ω)) =
        fun i : γ ↦ (∫⁻ x : Ω, ↑(g x) ∂(μs i : Measure Ω)).toReal :=
    fun _ ↦ rfl
  simp_rw [aux, BoundedContinuousFunction.toReal_lintegral_coe_eq_integral] at tends_pos tends_neg
  exact Tendsto.sub tends_pos tends_neg

set_option backward.isDefEq.respectTransparency.types false in
theorem tendsto_iff_forall_integral_rclike_tendsto {γ : Type*} (𝕜 : Type*) [RCLike 𝕜]
    {F : Filter γ} {μs : γ → FiniteMeasure Ω} {μ : FiniteMeasure Ω} :
    Tendsto μs F (𝓝 μ) ↔
      ∀ f : Ω →ᵇ 𝕜,
        Tendsto (fun i ↦ ∫ ω, f ω ∂(μs i : Measure Ω)) F (𝓝 (∫ ω, f ω ∂(μ : Measure Ω))) := by
  rw [tendsto_iff_forall_integral_tendsto]
  refine ⟨fun h f ↦ ?_, fun h f ↦ ?_⟩
  · rw [← integral_re_add_im (integrable μ f)]
    simp_rw [← integral_re_add_im (integrable (μs _) f)]
    refine Tendsto.add ?_ ?_
    · exact (RCLike.continuous_ofReal.tendsto _).comp
        (h (f.comp RCLike.re RCLike.lipschitzWith_one_re))
    · exact (Tendsto.comp (RCLike.continuous_ofReal.tendsto _)
        (h (f.comp RCLike.im RCLike.lipschitzWith_one_im))).mul_const _
  · specialize h ((RCLike.ofRealAm (K := 𝕜)).compLeftContinuousBounded ℝ
      RCLike.lipschitzWith_one_ofReal f)
    simp only [AlgHom.compLeftContinuousBounded_apply_apply, RCLike.ofRealAm_coe,
      integral_ofReal] at h
    exact tendsto_ofReal_iff'.mp h

instance : ContinuousAdd (FiniteMeasure Ω) := by
  refine ⟨continuous_iff_continuousAt.2 (fun p ↦ ?_)⟩
  apply tendsto_iff_forall_lintegral_tendsto.2 (fun g ↦ ?_)
  have A : Tendsto (fun (i : FiniteMeasure Ω × FiniteMeasure Ω) ↦ ∫⁻ x, g x ∂i.1) (𝓝 p)
      (𝓝 (∫⁻ x, g x ∂p.1)) := by
    rw [nhds_prod_eq]
    exact (tendsto_iff_forall_lintegral_tendsto.1 tendsto_id g).comp tendsto_fst
  have B : Tendsto (fun (i : FiniteMeasure Ω × FiniteMeasure Ω) ↦ ∫⁻ x, g x ∂i.2) (𝓝 p)
      (𝓝 (∫⁻ x, g x ∂p.2)) := by
    rw [nhds_prod_eq]
    exact (tendsto_iff_forall_lintegral_tendsto.1 tendsto_id g).comp tendsto_snd
  convert! A.add B with q <;> simp

instance : ContinuousSMul ℝ≥0 (FiniteMeasure Ω) := by
  refine ⟨continuous_iff_continuousAt.2 (fun p ↦ ?_)⟩
  apply tendsto_iff_forall_integral_tendsto.2 (fun g ↦ ?_)
  have A : Tendsto (fun (i : ℝ≥0 × FiniteMeasure Ω) ↦ i.1) (𝓝 p) (𝓝 (p.1)) := by
    rw [nhds_prod_eq]
    exact tendsto_fst
  have B : Tendsto (fun (i : ℝ≥0 × FiniteMeasure Ω) ↦ ∫ x, g x ∂i.2) (𝓝 p)
      (𝓝 (∫ x, g x ∂p.2)) := by
    rw [nhds_prod_eq]
    exact (tendsto_iff_forall_integral_tendsto.1 tendsto_id g).comp tendsto_snd
  convert! A.smul B with q <;> simp

variable {X : Type*} [TopologicalSpace X] {μs : X → FiniteMeasure Ω}

/-- The characterization of weak convergence of finite measures by the condition that the
integrals of every continuous bounded nonnegative function are continuous. -/
lemma continuous_iff_forall_continuous_lintegral :
    Continuous μs ↔ ∀ f : Ω →ᵇ ℝ≥0, Continuous fun x ↦ ∫⁻ ω, f ω ∂(μs x) := by
  simp [continuous_iff_continuousAt, ContinuousAt, tendsto_iff_forall_lintegral_tendsto,
    forall_comm (α := X)]

/-- The characterization of weak convergence of finite measures by the usual (defining)
condition that the integrals of every continuous bounded function are continuous. -/
lemma continuous_iff_forall_continuous_integral :
    Continuous μs ↔ ∀ f : Ω →ᵇ ℝ, Continuous fun x ↦ ∫ ω, f ω ∂(μs x) := by
  simp [continuous_iff_continuousAt, ContinuousAt, tendsto_iff_forall_integral_tendsto,
    forall_comm (α := X)]

@[fun_prop]
lemma continuous_lintegral_boundedContinuousFunction [MeasurableSpace X] [OpensMeasurableSpace X]
    (f : X →ᵇ ℝ≥0) : Continuous fun μ : FiniteMeasure X ↦ ∫⁻ x, f x ∂μ :=
  continuous_iff_forall_continuous_lintegral.1 continuous_id _

variable [CompactSpace Ω]

/-- The characterization of weak convergence of finite measures by the condition that the
integrals of every continuous bounded nonnegative function are continuous. -/
lemma continuous_iff_forall_continuousMap_continuous_lintegral :
    Continuous μs ↔ ∀ f : C(Ω, ℝ≥0), Continuous fun x ↦ ∫⁻ ω, f ω ∂(μs x) :=
  continuous_iff_forall_continuous_lintegral.trans
    (ContinuousMap.equivBoundedOfCompact ..).symm.forall_congr_left

/-- The characterization of weak convergence of finite measures by the usual (defining)
condition that the integrals of every continuous bounded function are continuous. -/
lemma continuous_iff_forall_continuousMap_continuous_integral :
    Continuous μs ↔ ∀ f : C(Ω, ℝ), Continuous fun x ↦ ∫ ω, f ω ∂(μs x) :=
  continuous_iff_forall_continuous_integral.trans
    (ContinuousMap.equivBoundedOfCompact ..).symm.forall_congr_left

variable [CompactSpace X] [MeasurableSpace X] [OpensMeasurableSpace X] {F : Type*}

lemma continuous_lintegral_continuousMap [FunLike F X ℝ≥0] [ContinuousMapClass F X ℝ≥0] (f : F) :
    Continuous fun μ : FiniteMeasure X ↦ ∫⁻ x, f x ∂μ :=
  continuous_iff_forall_continuousMap_continuous_lintegral.1 continuous_id ⟨f, map_continuous f⟩

end FiniteMeasureConvergenceByBoundedContinuousFunctions -- section

section IntegralConvergence

variable {X E : Type*} [TopologicalSpace X] [MeasurableSpace X] [OpensMeasurableSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E]
  {ι : Type*} {F : Filter ι} {μs : ι → FiniteMeasure X} {ν : FiniteMeasure X}
  {T : Type*} [FunLike T X E] [BoundedContinuousMapClass T X E]
  {T' : Type*} [FunLike T' X E] [ContinuousMapClass T' X E]

/-- This lemma is superseded by `tendsto_integral_of_continuous_of_norm_le`. -/
private lemma tendsto_integral_of_continuous_of_norm_le_of_real (C : ℝ) (f : X → ℝ)
    (hf : Continuous f) (h'f : ∀ x, ‖f x‖ ≤ C) (hμ : Tendsto μs F (𝓝 ν)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) F (𝓝 (∫ x, f x ∂ν)) :=
  FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ (.ofNormedAddCommGroup f hf C h'f)

omit [MeasurableSpace X] [OpensMeasurableSpace X] in
/-- Given a bounded continuous function to a normed space, one can approximate it by a finite sum
of continuous scalar functions multiplied by vectors, where the approximation is good for points
landing in a given compact set, and deteriorates as a continuous function away from the
compact set. -/
private lemma exists_norm_sub_sum_le_of_isCompact (g : T) {L : Set E}
    {ε : ℝ} (hε : 0 < ε) (hL : IsCompact L) :
    ∃ (t : Finset E) (ψ : t → X → ℝ),
      (∀ v, Continuous (ψ v)) ∧ (∀ v x, 0 ≤ ψ v x) ∧ (∀ x, ∑ v, ψ v x ≤ 1) ∧
      (∀ x, g x ∈ L → ∑ v, ψ v x = 1) ∧
      (∀ x, ‖g x - ∑ v, ψ v x • (v : E)‖ ≤
        ε + ‖BoundedContinuousFunction.ofClass g‖ * (1 - ∑ v, ψ v x)) := by
  /- This is proved by taking a finite partition of unity on the target compact set `L` and
  composing it with `g`. If the elements of the partition of unity are supported on balls of
  radius at most `ε`, the estimate follows readily. -/
  obtain ⟨t, ht⟩ : ∃ (t : Finset E), L ⊆ ⋃ v : t, Metric.ball (v : E) ε := by
    obtain ⟨t, -, ht_fin, ht_cover⟩ :=
      Metric.finite_approx_of_totallyBounded hL.totallyBounded ε hε
    exact ⟨ht_fin.toFinset, fun x hx ↦ by simpa using mem_iUnion₂.1 (ht_cover hx)⟩
  obtain ⟨ρ, hρ⟩ := PartitionOfUnity.exists_isSubordinate hL.isClosed
    (fun i : t ↦ Metric.ball (i : E) ε) (fun i ↦ Metric.isOpen_ball) ht
  set ψ : t → X → ℝ := fun v x ↦ ρ v (g x) with hψ
  have hsum_eq (x) : ∑ v, ψ v x = ∑ᶠ i : ↥t, ρ i (g x) := by
    simp [ψ, finsum_eq_sum_of_fintype]
  have hsum_le_one (x) : ∑ v, ψ v x ≤ 1 := by
    rw [hsum_eq x]; exact ρ.sum_le_one _
  refine ⟨t, ψ, fun v ↦ (ρ v).continuous.comp (by fun_prop),
    fun v x ↦ by simp [ψ, ρ.nonneg], hsum_le_one, fun x ↦ ?_, fun x ↦ ?_⟩
  · rw [hsum_eq x]; exact ρ.sum_eq_one
  calc
    ‖g x - ∑ v, ψ v x • (v : E)‖
    _ = ‖∑ v, ψ v x • (g x - v) + (1 - ∑ v, ψ v x) • g x‖ := by
      simp [sub_smul, smul_sub, Finset.sum_smul]
    _ ≤ ∑ v, ‖ψ v x • (g x - v)‖ + (1 - ∑ v, ψ v x) * ‖BoundedContinuousFunction.ofClass g‖ := by
      apply (norm_add_le _ _).trans
      gcongr
      · exact norm_sum_le Finset.univ _
      · rw [norm_smul]
        have : 0 ≤ 1 - ∑ v, ψ v x := by linarith [hsum_le_one x]
        gcongr
        · simp only [Real.norm_eq_abs, abs_of_nonneg this, le_of_eq]
        · exact (BoundedContinuousFunction.ofClass g).norm_coe_le_norm x
    _ ≤ ∑ v, ψ v x * ε + (1 - ∑ v, ψ v x) * ‖BoundedContinuousFunction.ofClass g‖ := by
      gcongr with v
      have hnn : 0 ≤ ψ v x := by simp [ψ, ρ.nonneg]
      rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hnn]
      rcases eq_or_ne (ψ v x) 0 with hvx | hvx
      · simp [hvx]
      · gcongr
        have : g x ∈ tsupport (ρ v) := subset_tsupport _ (by simpa using hvx)
        exact (mem_ball_iff_norm.mp (hρ v this)).le
    _ ≤ 1 * ε + (1 - ∑ v, ψ v x) * ‖BoundedContinuousFunction.ofClass g‖ := by
      rw [← Finset.sum_mul]
      gcongr
      exact hsum_le_one x
    _ = ε + ‖BoundedContinuousFunction.ofClass g‖ * (1 - ∑ v, ψ v x) := by ring

/-- The integral of a bounded continuous function with values in a normed space converges along a
converging family of finite measures.
This general version assumes that the function is ae strongly measurable for all the
finite measures we consider. See `tendsto_integral` and its neighbors for more specialized versions
where ae strong measurability is deduced from typeclass assumptions on the spaces. -/
theorem tendsto_integral_of_aestronglyMeasurable (g : T)
    (hμ : Tendsto μs F (𝓝 ν)) (hmeas : ∀ i, AEStronglyMeasurable g (μs i))
    (hmeasν : AEStronglyMeasurable g ν) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) F (𝓝 (∫ x, g x ∂ν)) := by
  by_cases hE : CompleteSpace E; swap
  · simpa [integral_of_not_completeSpace hE] using tendsto_const_nhds
  /- we approximate `g` by a sum of one-dimensional functions, of the form `∑ v, ψ v x • v`.
  For each function `ψ v`, the integrals converge as they are scalar functions. The issue is to
  make sure that the error term is uniformly small.
  With high probability for `ν`, the function `g` takes its values in a compact set `L`. Using
  a partition of unity on `L` gives an approximation as above which is uniformly small on `L`,
  see the lemma `exists_norm_sub_sum_le_of_isCompact`.
  The error is controlled by the function `1 - ∑ v, ψ v x`, which has a small integral for `ν`.
  By the convergence for scalar functions, it also has a small integral for `μs i` for large `i`,
  which gives the required control. -/
  refine Metric.tendsto_nhds.2 (fun η ηpos ↦ ?_)
  let m : ℝ := (ν : Measure X).real univ
  obtain ⟨ε, εpos, hε⟩ : ∃ ε > 0,
      (2 * m + 4 * ‖BoundedContinuousFunction.ofClass g‖ + 3) * ε < η := by
    refine ⟨η / 2 / (2 * m + 4 * ‖BoundedContinuousFunction.ofClass g‖ + 3), by positivity, ?_⟩
    apply lt_of_le_of_lt ?_ (half_lt_self ηpos)
    rw [mul_div, mul_div_cancel_left₀ _ (by positivity)]
  obtain ⟨L, hL, hLν⟩ : ∃ L, IsCompact L ∧ (ν : Measure X).real (g ⁻¹' L)ᶜ < ε :=
    AEStronglyMeasurable.exists_isCompact_measureReal_preimage_compl_le (ν : Measure X) hmeasν εpos
  obtain ⟨t, ψ, ψ_cont, ψ_nonneg, hsum_le_one, hsum_eq_one, happrox⟩ :=
    exists_norm_sub_sum_le_of_isCompact g εpos hL
  have ψ_le_one (v x) : ψ v x ≤ 1 :=
    (Finset.single_le_sum (fun i hi ↦ ψ_nonneg i x) (Finset.mem_univ _)).trans (hsum_le_one x)
  have abs_ψ_le_one (v x) : |ψ v x| ≤ 1 :=
    abs_le.2 ⟨by linarith [ψ_nonneg v x], by linarith [ψ_le_one v x]⟩
  let θ : X → ℝ := fun x ↦ ∑ v, ψ v x
  have θ_nonneg (x) : 0 ≤ θ x := Finset.sum_nonneg fun v hv ↦ ψ_nonneg v x
  have θ_le_one (x) : θ x ≤ 1 := hsum_le_one x
  -- asymptotically, the error for the contribution of the finite dimensional approximations
  -- is controlled
  have h_sum_control : ∀ᶠ i in F,
      dist (∑ v, (∫ x, ψ v x ∂(μs i)) • (v : E)) (∑ v, (∫ x, ψ v x ∂ν) • (v : E)) < ε := by
    apply Metric.tendsto_nhds.1 ?_ ε εpos
    apply tendsto_finsetSum _ (fun v hv ↦ ?_)
    apply Tendsto.smul_const
    apply tendsto_integral_of_continuous_of_norm_le_of_real 1 _ (ψ_cont v) ?_ hμ
    grind [Real.norm_eq_abs]
  -- asymptotically, the error coming from `θ` is controlled
  have hεν : ∫ x, 1 - θ x ∂ν ≤ ε := calc
    ∫ x, 1 - θ x ∂ν
    _ = ∫ x in (g ⁻¹' L)ᶜ, 1 - θ x ∂ν := by
      apply (setIntegral_eq_integral_of_forall_compl_eq_zero (fun x hx ↦ ?_)).symm
      rw [sub_eq_zero, eq_comm]
      exact hsum_eq_one _ (by grind)
    _ ≤ ∫ x in (g ⁻¹' L)ᶜ, 1 ∂ν := by
      apply integral_mono_of_nonneg
      · filter_upwards with x using by simp [θ_le_one x]
      · simp
      · filter_upwards with x using by simp [θ_nonneg x]
    _ ≤ ε := by simpa using hLν.le
  have h_θ_control : ∀ᶠ i in F, ∫ x, 1 - θ x ∂(μs i) ≤ 2 * ε := by
    have : Tendsto (fun i ↦ ∫ x, 1 - θ x ∂(μs i)) F (𝓝 (∫ x, 1 - θ x ∂ν)) := by
      apply tendsto_integral_of_continuous_of_norm_le_of_real 1 _ (by fun_prop) (fun x ↦ ?_) hμ
      grind [θ_nonneg x, θ_le_one x, Real.norm_eq_abs]
    filter_upwards [Metric.tendsto_nhds.1 this ε εpos] with i hi
    rw [Real.dist_eq] at hi
    have hi' := (abs_lt.1 hi).2
    linarith
  -- asymptotically, the total mass is controlled
  have h_mass_control : ∀ᶠ i in F, (μs i : Measure X).real univ ≤ m + 1 := by
    have hmass : Tendsto (fun i ↦ (μs i : Measure X).real univ) F
        (𝓝 ((ν : Measure X).real univ)) := by
      have h := (FiniteMeasure.tendsto_iff_forall_integral_tendsto.1 hμ) (1 : X →ᵇ ℝ)
      simpa only [FunLike.coe_one, Pi.one_apply, integral_const, smul_eq_mul,
        mul_one] using h
    filter_upwards [(Metric.tendsto_nhds.1 hmass) 1 one_pos] with i hi
    rw [Real.dist_eq] at hi
    linarith [(abs_lt.1 hi).2]
  filter_upwards [h_sum_control, h_θ_control, h_mass_control] with i hi_sum hi_θ hi_mass
  simp only [dist_eq_norm] at hi_sum ⊢
  -- rewriting the integral of `g` as the sum of scalar functions plus the error term
  have M {ρ : FiniteMeasure X} (hρ : AEStronglyMeasurable g ρ) : ∫ x, g x ∂ρ
      = ∑ v, (∫ (x : X), ψ v x ∂ρ) • (v : E) + ∫ x, (g x - ∑ v, ψ v x • (v : E)) ∂ρ := by
    have I (v) : Integrable (fun x ↦ ψ v x • (v : E)) ρ := by
      apply Integrable.of_bound (by fun_prop) ‖(v : E)‖
      filter_upwards with x
      simp only [norm_smul, Real.norm_eq_abs]
      exact mul_le_of_le_one_left (by positivity) (abs_ψ_le_one _ _)
    rw [integral_sub, integral_finsetSum]
    · simp_rw [integral_smul_const]
      abel
    · exact fun v hv ↦ I v
    · exact Integrable.of_bound hρ ‖BoundedContinuousFunction.ofClass g‖
        (by filter_upwards with x using norm_coe_le_norm (BoundedContinuousFunction.ofClass g) x)
    · exact integrable_finsetSum _ (fun v hv ↦ I v)
  -- control of the integral of the error term
  have M' {ρ : FiniteMeasure X} (h : ρ.mass ≤ m + 1) (h' : ∫ x, 1 - θ x ∂ρ ≤ 2 * ε) :
      ‖∫ x, (g x - ∑ v, ψ v x • (v : E)) ∂ρ‖ ≤
        (m + 1) * ε + ‖BoundedContinuousFunction.ofClass g‖ * (2 * ε) := by
    have I :  Integrable (fun x ↦ 1 - θ x) ρ := by
      apply Integrable.of_bound (by fun_prop) 1
      filter_upwards with x
      grind [θ_nonneg x, θ_le_one x, Real.norm_eq_abs]
    calc ‖∫ x, (g x - ∑ v, ψ v x • (v : E)) ∂ρ‖
    _ ≤ ∫ x, ε + ‖BoundedContinuousFunction.ofClass g‖ * (1 - θ x) ∂ρ := by
      apply norm_integral_le_of_norm_le (by fun_prop)
      filter_upwards with x using happrox x
    _ = ∫ x, ε ∂(ρ : Measure X) + ‖BoundedContinuousFunction.ofClass g‖ * ∫ x, (1 - θ x) ∂ρ := by
      rw [integral_add, integral_const_mul]
      · simp
      · apply I.const_mul
    _ ≤ (m + 1) * ε + ‖BoundedContinuousFunction.ofClass g‖ * (2 * ε) := by
      gcongr
      simp only [integral_const, measureReal_eq_coe_coeFn, smul_eq_mul]
      gcongr
      exact h
  -- piece everything together
  calc
    ‖∫ (x : X), g x ∂(μs i) - ∫ (x : X), g x ∂ν‖
    _ = ‖∫ (x : X), (g x - ∑ v, ψ v x • (v : E)) ∂(μs i)
          + -∫ (x : X), (g x - ∑ v, ψ v x • (v : E)) ∂ν
        + (∑ v, (∫ (x : X), ψ v x ∂(μs i)) • (v : E) - ∑ v, (∫ (x : X), ψ v x ∂ν) • (v : E))‖ := by
      simp_rw [M (hmeas i), M (hmeasν)]
      abel_nf
    _ ≤ ‖∫ (x : X), (g x - ∑ v, ψ v x • (v : E)) ∂(μs i)‖
        + ‖∫ (x : X), (g x - ∑ v, ψ v x • (v : E)) ∂ν‖
        + ‖∑ v, (∫ (x : X), ψ v x ∂(μs i)) • (v : E) - ∑ v, (∫ (x : X), ψ v x ∂ν) • (v : E)‖ :=
      norm_add₃_le.trans (by simp)
    _ ≤ ((m + 1) * ε + ‖BoundedContinuousFunction.ofClass g‖ * (2 * ε)) + ((m + 1) * ε
        + ‖BoundedContinuousFunction.ofClass g‖ * (2 * ε)) + ε := by
      gcongr
      · exact M' hi_mass hi_θ
      · apply M'
        · change m ≤ m + 1
          linarith
        · exact hεν.trans (by linarith)
    _ = (2 * m + 4 * ‖BoundedContinuousFunction.ofClass g‖ + 3) * ε := by ring
    _ < η := hε

theorem tendsto_integral [SecondCountableTopologyEither X E] (g : T) (hμ : Tendsto μs F (𝓝 ν)) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) F (𝓝 (∫ x, g x ∂ν)) :=
  tendsto_integral_of_aestronglyMeasurable g hμ
    (fun _ ↦ (BoundedContinuousFunction.ofClass g).continuous.aestronglyMeasurable)
    (BoundedContinuousFunction.ofClass g).continuous.aestronglyMeasurable

theorem tendsto_integral_of_compactSpace [CompactSpace X] (g : T') (hμ : Tendsto μs F (𝓝 ν)) :
    Tendsto (fun i ↦ ∫ x, g x ∂(μs i)) F (𝓝 (∫ x, g x ∂ν)) :=
  tendsto_integral_of_aestronglyMeasurable
    (ContinuousMap.equivBoundedOfCompact X E (ContinuousMap.ofClass g)) hμ
    (fun _ ↦ (ContinuousMap.ofClass g).continuous.aestronglyMeasurable_of_compactSpace)
    (ContinuousMap.ofClass g).continuous.aestronglyMeasurable_of_compactSpace

theorem tendsto_integral_of_continuous_of_norm_le [SecondCountableTopologyEither X E]
    (C : ℝ) {f : X → E} (hf : Continuous f) (h'f : ∀ x, ‖f x‖ ≤ C) (hμ : Tendsto μs F (𝓝 ν)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) F (𝓝 (∫ x, f x ∂ν)) :=
  tendsto_integral (BoundedContinuousFunction.ofNormedAddCommGroup f hf C h'f) hμ

theorem tendsto_integral_of_continuous_of_compactSpace [CompactSpace X]
    {f : X → E} (hf : Continuous f) (hμ : Tendsto μs F (𝓝 ν)) :
    Tendsto (fun i ↦ ∫ x, f x ∂(μs i)) F (𝓝 (∫ x, f x ∂ν)) :=
  tendsto_integral_of_compactSpace (⟨f, hf⟩ : C(X, E)) hμ

theorem continuous_integral [SecondCountableTopologyEither X E] (g : T) :
    Continuous (fun (μ : FiniteMeasure X) ↦ ∫ x, g x ∂μ) :=
  continuous_iff_continuousAt.2 (fun _ ↦ tendsto_integral _ tendsto_id)

@[deprecated (since := "2026-11-11")]
alias continuous_integral_boundedContinuousFunction := continuous_integral

@[fun_prop]
theorem continuous_integral_of_compactSpace [CompactSpace X] (g : T') :
    Continuous (fun (μ : FiniteMeasure X) ↦ ∫ x, g x ∂μ) :=
  continuous_iff_continuousAt.2 (fun _ ↦ tendsto_integral_of_compactSpace _ tendsto_id)

@[deprecated (since := "2026-11-11")]
alias continuous_integral_continuousMap := continuous_integral_of_compactSpace

theorem continuous_integral_of_continuous_of_norm_le [SecondCountableTopologyEither X E]
    (C : ℝ) {f : X → E} (hf : Continuous f) (h'f : ∀ x, ‖f x‖ ≤ C) :
    Continuous (fun (μ : FiniteMeasure X) ↦ ∫ x, f x ∂μ) :=
  continuous_iff_continuousAt.2
    (fun _ ↦ tendsto_integral_of_continuous_of_norm_le C hf h'f tendsto_id)

@[fun_prop]
theorem continuous_integral_of_continuous_of_compactSpace [CompactSpace X]
    {f : X → E} (hf : Continuous f) :
    Continuous (fun (μ : FiniteMeasure X) ↦ ∫ x, f x ∂μ) :=
  continuous_iff_continuousAt.2
    (fun _ ↦ tendsto_integral_of_continuous_of_compactSpace hf tendsto_id)

end IntegralConvergence

section comap

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The pullback of a finite measure under a map.
If `f` is injective and sends each measurable set to a null-measurable set, then for each
measurable set `s` we have `comap f μ s = μ (f '' s)`.
Otherwise, the pullback is defined to be zero. -/
noncomputable def comap
    (f : Ω → Ω') (μ : FiniteMeasure Ω') : FiniteMeasure Ω :=
  ⟨Measure.comap f μ, by infer_instance⟩

@[simp] lemma toMeasure_comap (f : Ω → Ω') (μ : FiniteMeasure Ω') :
    (μ.comap f).toMeasure = (μ : Measure Ω').comap f := rfl

lemma mass_comap_le (f : Ω → Ω') (μ : FiniteMeasure Ω') :
    (μ.comap f).mass ≤ μ.mass := by
  simp only [mass, comap, mk_apply, coeFn_def, ne_eq, measure_ne_top, not_false_eq_true,
    ENNReal.toNNReal_le_toNNReal]
  apply (Measure.comap_apply_le _ _ nullMeasurableSet_univ).trans (measure_mono (subset_univ _))

variable [TopologicalSpace Ω] [TopologicalSpace Ω'] [BorelSpace Ω] [BorelSpace Ω']

lemma _root_.Topology.IsClosedEmbedding.continuousOn_comap_finiteMeasure [NormalSpace Ω']
    {f : Ω → Ω'} (hf : IsClosedEmbedding f) :
    ContinuousOn (fun (μ : FiniteMeasure Ω') ↦ μ.comap f) {μ | μ (range f)ᶜ = 0} := by
  intro μ hμ
  simp only [ContinuousWithinAt]
  rw [tendsto_iff_forall_integral_tendsto]
  intro g
  obtain ⟨g', -, hg'⟩ : ∃ g' : Ω' →ᵇ ℝ, ‖g'‖ = ‖g‖ ∧ g' ∘ f = g :=
    exists_extension_norm_eq_of_isClosedEmbedding g hf
  have A x : g x = g' (f x) := by change (⇑g) x = (⇑g' ∘ f) x; simp only [hg']
  simp only [comap, toMeasure_mk, A, ← MeasurableEmbedding.integral_map hf.measurableEmbedding,
    MeasurableEmbedding.map_comap hf.measurableEmbedding]
  have B {ν : FiniteMeasure Ω'} (hν : ν (range f)ᶜ = 0) :
      ∫ y in range f, g' y ∂ν = ∫ y, g' y ∂ν := by
    congr
    simp only [null_iff_toMeasure_null] at hν
    exact Measure.restrict_eq_self_of_ae_mem hν
  rw [B hμ]
  have : Tendsto (fun (ν : FiniteMeasure Ω') ↦ ∫ y, g' y ∂ν) (𝓝[{μ | μ (range f)ᶜ = 0}] μ)
      (𝓝 (∫ (y : Ω'), g' y ∂μ)) := by
    rw [nhdsWithin]
    have A : Tendsto (fun (ν : FiniteMeasure Ω') ↦ ∫ y, g' y ∂ν) (𝓝 μ) (𝓝 (∫ (y : Ω'), g' y ∂μ)) :=
      tendsto_iff_forall_integral_tendsto.1 tendsto_id _
    exact Tendsto.mono_left A inf_le_left
  apply Tendsto.congr' _ this
  filter_upwards [self_mem_nhdsWithin] with ν hν using (B hν).symm

end comap

section map

variable {Ω Ω' : Type*} [MeasurableSpace Ω] [MeasurableSpace Ω']

/-- The push-forward of a finite measure by a function between measurable spaces. -/
noncomputable def map (ν : FiniteMeasure Ω) (f : Ω → Ω') : FiniteMeasure Ω' :=
  ⟨(ν : Measure Ω).map f, (ν : Measure Ω).isFiniteMeasure_map f⟩

@[simp] lemma toMeasure_map (ν : FiniteMeasure Ω) (f : Ω → Ω') :
    (ν.map f).toMeasure = ν.toMeasure.map f := rfl

/-- Note that this is an equality of elements of `ℝ≥0∞`. See also
`MeasureTheory.FiniteMeasure.map_apply` for the corresponding equality as elements of `ℝ≥0`. -/
lemma map_apply' (ν : FiniteMeasure Ω) {f : Ω → Ω'} (f_aemble : AEMeasurable f ν)
    {A : Set Ω'} (A_mble : MeasurableSet A) :
    (ν.map f : Measure Ω') A = (ν : Measure Ω) (f ⁻¹' A) :=
  Measure.map_apply_of_aemeasurable f_aemble A_mble

lemma map_apply_of_aemeasurable (ν : FiniteMeasure Ω) {f : Ω → Ω'} (f_aemble : AEMeasurable f ν)
    {A : Set Ω'} (A_mble : MeasurableSet A) :
    ν.map f A = ν (f ⁻¹' A) := by
  have key := ν.map_apply' f_aemble A_mble
  exact (ENNReal.toNNReal_eq_toNNReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mpr key

lemma map_apply (ν : FiniteMeasure Ω) {f : Ω → Ω'} (f_mble : Measurable f)
    {A : Set Ω'} (A_mble : MeasurableSet A) :
    ν.map f A = ν (f ⁻¹' A) :=
  map_apply_of_aemeasurable ν f_mble.aemeasurable A_mble

@[simp] lemma map_add {f : Ω → Ω'} (f_mble : Measurable f) (ν₁ ν₂ : FiniteMeasure Ω) :
    (ν₁ + ν₂).map f = ν₁.map f + ν₂.map f := by ext; simp [*]

@[simp] lemma map_smul {f : Ω → Ω'} (c : ℝ≥0) {ν : FiniteMeasure Ω} (hf : AEMeasurable f ν) :
    (c • ν).map f = c • (ν.map f) := by
  ext s _
  simp [toMeasure_smul, hf]

/-- The push-forward of a finite measure by a function between measurable spaces as a linear map. -/
noncomputable def mapHom {f : Ω → Ω'} (f_mble : Measurable f) :
    FiniteMeasure Ω →ₗ[ℝ≥0] FiniteMeasure Ω' where
  toFun := fun ν ↦ ν.map f
  map_add' := map_add f_mble
  map_smul' m _ := map_smul m f_mble.aemeasurable

lemma mass_map_le {f : Ω → Ω'} {μ : FiniteMeasure Ω} (hf : AEMeasurable f μ) :
    (μ.map f).mass ≤ μ.mass := by
  simp only [mass, coeFn_def, toMeasure_map, ne_eq, measure_ne_top, not_false_eq_true,
    ENNReal.toNNReal_le_toNNReal]
  rw [Measure.map_apply_of_aemeasurable hf MeasurableSet.univ]
  exact measure_mono (subset_univ _)

variable [TopologicalSpace Ω] [OpensMeasurableSpace Ω]
variable [TopologicalSpace Ω'] [BorelSpace Ω']

/-- If `f : X → Y` is continuous and `Y` is equipped with the Borel sigma algebra, then
(weak) convergence of `FiniteMeasure`s on `X` implies (weak) convergence of the push-forwards
of these measures by `f`. -/
lemma tendsto_map_of_tendsto_of_continuous {ι : Type*} {L : Filter ι}
    (νs : ι → FiniteMeasure Ω) (ν : FiniteMeasure Ω) (lim : Tendsto νs L (𝓝 ν))
    {f : Ω → Ω'} (f_cont : Continuous f) :
    Tendsto (fun i ↦ (νs i).map f) L (𝓝 (ν.map f)) := by
  rw [FiniteMeasure.tendsto_iff_forall_lintegral_tendsto] at lim ⊢
  intro g
  convert! lim (g.compContinuous ⟨f, f_cont⟩)
  all_goals
    simp only [map, compContinuous_apply, ContinuousMap.coe_mk]
    refine lintegral_map ?_ f_cont.measurable
    exact (ENNReal.continuous_coe.comp g.continuous).measurable

/-- If `f : X → Y` is continuous and `Y` is equipped with the Borel sigma algebra, then
the push-forward of finite measures `f* : FiniteMeasure X → FiniteMeasure Y` is continuous
(in the topologies of weak convergence of measures). -/
@[fun_prop]
lemma continuous_map {f : Ω → Ω'} (f_cont : Continuous f) :
    Continuous (fun ν ↦ FiniteMeasure.map ν f) := by
  rw [continuous_iff_continuousAt]
  exact fun _ ↦ tendsto_map_of_tendsto_of_continuous _ _ continuous_id.continuousAt f_cont

/-- The push-forward of a finite measure by a continuous function between Borel spaces as
a continuous linear map. -/
noncomputable def mapCLM {f : Ω → Ω'} (f_cont : Continuous f) :
    FiniteMeasure Ω →L[ℝ≥0] FiniteMeasure Ω' where
  toFun := fun ν ↦ ν.map f
  map_add' := map_add f_cont.measurable
  map_smul' m _ := map_smul m f_cont.aemeasurable

lemma Topology.IsClosedEmbedding.isEmbedding_map_finiteMeasure {Ω : Type*}
    [MeasurableSpace Ω] [TopologicalSpace Ω] [BorelSpace Ω] [NormalSpace Ω']
    (f : Ω → Ω') (hf : IsClosedEmbedding f) :
    IsEmbedding (fun (μ : FiniteMeasure Ω) ↦ μ.map f) := by
  let M : Set (FiniteMeasure Ω') := {μ | μ (range f)ᶜ = 0}
  have A : IsEmbedding (Subtype.val : M → FiniteMeasure Ω') := IsEmbedding.subtypeVal
  let B : FiniteMeasure Ω ≃ₜ M :=
  { toFun μ := by
      refine ⟨μ.map f, ?_⟩
      simp only [null_iff_toMeasure_null, mem_ofPred_eq, toMeasure_map, M]
      rw [Measure.map_apply hf.continuous.measurable hf.isClosed_range.isOpen_compl.measurableSet]
      simp
    invFun := M.domRestrict (fun μ ↦ μ.comap f)
    continuous_toFun := by fun_prop
    continuous_invFun := by
      rw [← continuousOn_iff_continuous_domRestrict]
      exact hf.continuousOn_comap_finiteMeasure
    left_inv μ := by
      ext s hs
      simp only [Set.domRestrict_apply, toMeasure_comap, toMeasure_map]
      rw [Measure.comap_apply, Measure.map_apply, preimage_image_eq]
      · exact hf.injective
      · exact hf.continuous.measurable
      · exact hf.measurableEmbedding.measurableSet_image' hs
      · exact hf.injective
      · exact fun t ht ↦ hf.measurableEmbedding.measurableSet_image' ht
      · exact hs
    right_inv μ := by
      ext s hs
      simp only [Set.domRestrict_apply, toMeasure_map]
      rw [Measure.map_apply hf.continuous.measurable hs]
      simp only [toMeasure_comap]
      rw [Measure.comap_apply _ hf.injective, image_preimage_eq_inter_range]
      · rw [← Measure.restrict_apply hs, Measure.restrict_eq_self_of_ae_mem]
        exact (null_iff_toMeasure_null (↑μ) (range f)ᶜ).mp (by exact μ.property)
      · exact fun t ht ↦ hf.measurableEmbedding.measurableSet_image' ht
      · exact hf.continuous.measurable hs }
  exact A.comp B.isEmbedding

end map -- section

end FiniteMeasure -- namespace

end MeasureTheory -- namespace
