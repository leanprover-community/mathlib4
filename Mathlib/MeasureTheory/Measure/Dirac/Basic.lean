/-
Copyright (c) 2018 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl
-/
module

public import Mathlib.MeasureTheory.MeasurableSpace.CountablyGenerated
public import Mathlib.MeasureTheory.Measure.MutuallySingular
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite
public import Mathlib.MeasureTheory.Measure.Typeclasses.ZeroOne
public import Mathlib.Order.Filter.EventuallyConst

/-!
# Basic properties of the Dirac measure

In this file we prove some basic facts about the Dirac measure `MeasureTheory.Measure.dirac a`
defined in the `Dirac.Def` file.
-/

@[expose] public section

open Function Set
open scoped ENNReal NNReal

noncomputable section

variable {α β δ : Type*} [MeasurableSpace α] [MeasurableSpace β] {s : Set α} {a : α}

namespace MeasureTheory

open Measure

theorem mem_ae_dirac_iff₀ {a : α} (hs : NullMeasurableSet s (dirac a)) :
    s ∈ ae (dirac a) ↔ a ∈ s := by
  simp [mem_ae_iff, dirac_apply₀ _ hs.compl, Set.indicator]

theorem mem_ae_dirac_iff {a : α} (hs : MeasurableSet s) : s ∈ ae (dirac a) ↔ a ∈ s :=
  mem_ae_dirac_iff₀ hs.nullMeasurableSet

theorem ae_dirac_iff₀ {a : α} {p : α → Prop}
    (hp : NullMeasurableSet { x | p x } (dirac a)) :
    (∀ᵐ x ∂dirac a, p x) ↔ p a :=
  mem_ae_dirac_iff₀ hp

@[simp] theorem ae_dirac_iff {a : α} {p : α → Prop} (hp : MeasurableSet { x | p x }) :
    (∀ᵐ x ∂dirac a, p x) ↔ p a :=
  mem_ae_dirac_iff hp

/-- A null measurable set is either a.e. empty or a.e. equal to the whole space
with respect to a Dirac measure. -/
theorem eventuallyEmptyOrUniv_ae_dirac {a : α} (hs : NullMeasurableSet s (dirac a)) :
    Filter.EventuallyEmptyOrUniv s (ae (dirac a)) :=
  Filter.eventuallyEmptyOrUniv_iff.2 <|
    (em (a ∈ s)).imp (mem_ae_dirac_iff₀ hs).2 (mem_ae_dirac_iff₀ hs.compl).2

theorem ae_dirac_eq' (ha : MeasurableSet {a}) : ae (dirac a) = pure a := by
  rw [Filter.NeBot.eq_pure_iff (by simp)]
  simp [mem_ae_dirac_iff ha]

@[simp]
theorem ae_dirac_eq [MeasurableSingletonClass α] (a : α) : ae (dirac a) = pure a :=
  ae_dirac_eq' (measurableSet_singleton a)

theorem ae_eq_dirac₀ {f : α → β} (hf : AEMeasurable f (dirac a)) (hfa : MeasurableSet {f a}) :
    f =ᵐ[dirac a] const α (f a) :=
  (mem_ae_dirac_iff₀ (hf.nullMeasurable hfa)).mpr rfl

theorem ae_eq_dirac' [MeasurableSingletonClass β] {a : α} {f : α → β} (hf : Measurable f) :
    f =ᵐ[dirac a] const α (f a) :=
  (ae_dirac_iff <| show MeasurableSet (f ⁻¹' {f a}) from hf <| measurableSet_singleton _).2 rfl

theorem ae_eq_dirac [MeasurableSingletonClass α] {a : α} (f : α → δ) :
    f =ᵐ[dirac a] const α (f a) := by simp [Filter.EventuallyEq]

lemma nullMeasurableSet_dirac' (ha : MeasurableSet {a}) :
    NullMeasurableSet s (dirac a) := by
  refine ⟨{x : α | a ∈ s}, .const _, ?_⟩
  simp [Filter.EventuallyEqSet, ae_dirac_eq' ha]

lemma nullMeasurableSet_dirac [MeasurableSingletonClass α] :
    NullMeasurableSet s (dirac a) :=
  nullMeasurableSet_dirac' (measurableSet_singleton a)

namespace Measure

@[simp]
theorem dirac_apply [MeasurableSingletonClass α] (a : α) (s : Set α) :
    dirac a s = s.indicator 1 a :=
  dirac_apply₀ a nullMeasurableSet_dirac

@[simp]
theorem dirac_real_apply [MeasurableSingletonClass α] (a : α) (s : Set α) :
    (dirac a).real s = s.indicator 1 a :=
  dirac_real_apply₀ a nullMeasurableSet_dirac

@[simp]
lemma map_const (μ : Measure α) (c : β) : μ.map (fun _ ↦ c) = (μ Set.univ) • dirac c := by
  ext s hs
  simp only [smul_apply, dirac_apply' _ hs, smul_eq_mul]
  classical
  rw [Measure.map_apply measurable_const hs, Set.preimage_const]
  by_cases hsc : c ∈ s
  · rw [(Set.indicator_eq_one_iff_mem _).mpr hsc, mul_one, ite_eq_left hsc]
  · rw [ite_eq_right hsc, (Set.indicator_eq_zero_iff_notMem _).mpr hsc, measure_empty, mul_zero]

@[simp]
theorem restrict_singleton (μ : Measure α) (a : α) : μ.restrict {a} = μ {a} • dirac a := by
  ext1 s hs
  by_cases ha : a ∈ s
  · have : s ∩ {a} = {a} := by simpa
    simp [*]
  · have : s ∩ {a} = ∅ := inter_singleton_eq_empty.2 ha
    simp [*]

/-- Two measures on a countable space are equal if they agree on singletons. -/
theorem ext_of_singleton [Countable α] {μ ν : Measure α} (h : ∀ a, μ {a} = ν {a}) : μ = ν :=
  ext_of_sUnion_eq_univ (countable_range singleton) (by aesop) (by simp_all)

/-- Two measures on a countable space are equal if and only if they agree on singletons. -/
theorem ext_iff_singleton [Countable α] {μ ν : Measure α} : μ = ν ↔ ∀ a, μ {a} = ν {a} :=
  ⟨fun h _ ↦ h ▸ rfl, ext_of_singleton⟩

theorem _root_.MeasureTheory.ext_iff_measureReal_singleton [Countable α]
    {μ1 μ2 : Measure α} [SigmaFinite μ1] [SigmaFinite μ2] :
    μ1 = μ2 ↔ ∀ x, μ1.real {x} = μ2.real {x} := by
  rw [Measure.ext_iff_singleton]
  congr! with x
  rw [measureReal_def, measureReal_def, ENNReal.toReal_eq_toReal_iff]
  simp [measure_singleton_lt_top, ne_of_lt]

alias ⟨_, ext_of_measureReal_singleton⟩ := MeasureTheory.ext_iff_measureReal_singleton

/-- If `f` is a map with countable codomain, then `μ.map f` is a sum of Dirac measures. -/
theorem map_eq_sum [Countable β] [MeasurableSingletonClass β] (μ : Measure α) (f : α → β)
    (hf : Measurable f) : μ.map f = sum fun b : β => μ (f ⁻¹' {b}) • dirac b := by
  ext s
  have : ∀ y ∈ s, MeasurableSet (f ⁻¹' {y}) := fun y _ => hf (measurableSet_singleton _)
  simp [← tsum_measure_preimage_singleton (to_countable s) this, *,
    tsum_subtype s fun b => μ (f ⁻¹' {b}), ← indicator_mul_right s fun b => μ (f ⁻¹' {b})]

/-- A measure on a countable type is a sum of Dirac measures. -/
@[simp]
theorem sum_smul_dirac [Countable α] [MeasurableSingletonClass α] (μ : Measure α) :
    (sum fun a => μ {a} • dirac a) = μ := by simpa using (map_eq_sum μ id measurable_id).symm

/-- The sum of scaled Dirac measures applied to a singleton is the coefficient of that singleton. -/
lemma sum_smul_dirac_singleton [MeasurableSingletonClass α] {f : α → ℝ≥0∞} {a : α} :
    sum (fun b : α ↦ f b • dirac b) {a} = f a := by
  simp +contextual [tsum_eq_single a]

/-- The real mass of a singleton in a sum of weighted Dirac measures is its weight. -/
lemma sum_smul_dirac_real_singleton [MeasurableSingletonClass α] {p : α → ℝ≥0} {a : α} :
    (sum fun b ↦ p b • dirac b).real {a} = p a := by
  simpa [measureReal_def, coe_nnreal_smul] using
    congrArg ENNReal.toReal (sum_smul_dirac_singleton (f := fun b ↦ (p b : ℝ≥0∞)) (a := a))

/-- The real total mass of a sum of weighted Dirac measures over a finite type is the sum of
its weights. -/
lemma sum_smul_dirac_real_univ [Fintype α] {p : α → ℝ≥0} :
    (sum fun a ↦ p a • dirac a).real univ = ∑ a, (p a : ℝ) := by
  simp [measureReal_def, ENNReal.toReal_sum]

/-- Absolute continuity of sums of weighted Dirac measures holds exactly when `p` vanishes
wherever `q` does. -/
lemma absolutelyContinuous_sum_smul_dirac_iff [MeasurableSingletonClass α] {p q : α → ℝ≥0∞} :
    (sum fun x ↦ p x • dirac x) ≪ (sum fun x ↦ q x • dirac x) ↔
      ∀ x, q x = 0 → p x = 0 := by
  constructor
  · intro h x
    have hx := h (s := {x})
    rwa [sum_smul_dirac_singleton, sum_smul_dirac_singleton] at hx
  · intro hpq
    refine absolutelyContinuous_sum_left fun x ↦ absolutelyContinuous_sum_right x ?_
    by_cases hq : q x = 0
    · simp [hpq x hq]
    · exact (AbsolutelyContinuous.rfl.smul_left (p x)).smul_right hq

/-- A measure on a countable type is a sum of Dirac measures.
If `α` has measurable singletons, `sum_smul_dirac` gives a simpler sum. -/
lemma exists_sum_smul_dirac [Countable α] (μ : Measure α) :
    ∃ s : Set α, μ = Measure.sum (fun x : s ↦ μ (measurableAtom x) • dirac (x : α)) := by
  let measurableAtoms := measurableAtom '' (Set.univ : Set α)
  have h_nonempty (s : measurableAtoms) : Set.Nonempty s.val := by
    obtain ⟨y, -, hy⟩ := s.property
    rw [← hy]
    exact ⟨y, mem_measurableAtom_self y⟩
  let points : measurableAtoms → α := fun s ↦ (h_nonempty s).some
  have h_points_mem (s : measurableAtoms) : points s ∈ s.val := (h_nonempty s).some_mem
  refine ⟨Set.range points, ext_of_measurableAtoms fun x ↦ ?_⟩
  rw [Measure.sum_apply _ (MeasurableSet.measurableAtom_of_countable x)]
  simp only [smul_apply, smul_eq_mul]
  simp_rw [dirac_apply' _ (MeasurableSet.measurableAtom_of_countable x)]
  rw [tsum_eq_single ⟨points ⟨measurableAtom x, by simp [measurableAtoms]⟩, by simp⟩]
  · rw [indicator_of_mem]
    · simp only [Pi.one_apply, mul_one]
      congr 1
      refine (measurableAtom_eq_of_mem ?_).symm
      convert! h_points_mem _
      simp
    · convert! h_points_mem _
      simp
  · simp only [ne_eq, mul_eq_zero, indicator_apply_eq_zero, Pi.one_apply, one_ne_zero, imp_false,
      Subtype.forall, Set.mem_range, Subtype.exists, Subtype.mk.injEq, forall_exists_index]
    refine fun y s hs hsy hyx ↦ .inr fun hyx' ↦ hyx ?_
    rw [← hsy]
    congr
    have h1 : measurableAtom y = measurableAtom x := measurableAtom_eq_of_mem hyx'
    have h2 : measurableAtom y = s := by
      specialize h_points_mem ⟨s, hs⟩
      obtain ⟨z, _, hz⟩ := hs
      simp only at h_points_mem
      rw [← hz, ← hsy]
      refine measurableAtom_eq_of_mem ?_
      convert! h_points_mem
    rw [← h2, h1]

/-- Given that `α` is a countable, measurable space with all singleton sets measurable,
write the measure of a set `s` as the sum of the measure of `{x}` for all `x ∈ s`. -/
theorem tsum_indicator_apply_singleton [Countable α] [MeasurableSingletonClass α] (μ : Measure α)
    (s : Set α) (hs : MeasurableSet s) : (∑' x : α, s.indicator (fun x => μ {x}) x) = μ s := by
  classical
  calc
    (∑' x : α, s.indicator (fun x => μ {x}) x) =
      Measure.sum (fun a => μ {a} • Measure.dirac a) s := by
      simp only [Measure.sum_apply _ hs, smul_apply, smul_eq_mul, Measure.dirac_apply,
        Set.indicator_apply, mul_ite, Pi.one_apply, mul_one, mul_zero]
    _ = μ s := by rw [μ.sum_smul_dirac]

end Measure

@[fun_prop]
lemma aemeasurable_dirac' {a : α} (ha : MeasurableSet {a}) {f : α → β} :
    AEMeasurable f (dirac a) :=
  ⟨fun _ ↦ f a, measurable_const, by simp [Filter.EventuallyEq, ae_dirac_eq' ha]⟩

@[fun_prop]
lemma aemeasurable_dirac [MeasurableSingletonClass α] {a : α} {f : α → β} :
    AEMeasurable f (dirac a) :=
  aemeasurable_dirac' (measurableSet_singleton a)

@[simp]
theorem Measure.map_dirac₀ {f : α → β} (hf : AEMeasurable f (dirac a)) :
    (dirac a).map f = dirac (f a) := by
  classical
  ext s hs
  simp [map_apply_of_aemeasurable hf hs, dirac_apply₀ _ (hf.nullMeasurable hs), hs, Set.indicator]

@[simp]
theorem Measure.map_dirac' {f : α → β} (hf : Measurable f) (a : α) :
    (dirac a).map f = dirac (f a) :=
  map_dirac₀ hf.aemeasurable

@[simp]
theorem Measure.map_dirac [MeasurableSingletonClass α]
    {f : α → β} (a : α) : (dirac a).map f = dirac (f a) :=
  map_dirac₀ aemeasurable_dirac

instance Measure.dirac.isProbabilityMeasure {x : α} : IsProbabilityMeasure (dirac x) :=
  ⟨dirac_apply_of_mem <| mem_univ x⟩

instance Measure.dirac.isZeroOneMeasure {x : α} : IsZeroOneMeasure (dirac x) where
  zero_one₀ _ _ := dirac_apply_eq_zero_or_one

lemma _root_.HasSum.isProbabilityMeasure_sum_dirac_ennreal {ι : Type*} {mδ : MeasurableSpace δ}
    {c : ι → ℝ≥0∞} {d : ι → δ} (h : HasSum c 1) :
    IsProbabilityMeasure (Measure.sum fun i ↦ c i • .dirac (d i)) where
  measure_univ := by simp [h.tsum_eq]

lemma _root_.HasSum.isProbabilityMeasure_sum_dirac_nnreal {ι : Type*} {mδ : MeasurableSpace δ}
    {c : ι → ℝ≥0} {d : ι → δ} (h : HasSum c 1) :
    IsProbabilityMeasure (Measure.sum fun i ↦ c i • .dirac (d i)) :=
  (ENNReal.hasSum_coe.2 h).isProbabilityMeasure_sum_dirac_ennreal

lemma _root_.HasSum.isProbabilityMeasure_sum_dirac {ι : Type*} {mδ : MeasurableSpace δ}
    {c : ι → ℝ} {d : ι → δ} (h1 : ∀ i, 0 ≤ c i) (h2 : HasSum c 1) :
    IsProbabilityMeasure (Measure.sum fun i ↦ ENNReal.ofReal (c i) • .dirac (d i)) :=
  HasSum.isProbabilityMeasure_sum_dirac_nnreal (by simpa using h2.toNNReal h1)

instance [hα : Nonempty α] : Nonempty {μ : Measure α // IsProbabilityMeasure μ} :=
  ⟨Measure.dirac hα.some, inferInstance⟩

/-! Extra instances to short-circuit type class resolution -/

instance Measure.dirac.instIsFiniteMeasure {a : α} : IsFiniteMeasure (dirac a) := inferInstance
instance Measure.dirac.instSigmaFinite {a : α} : SigmaFinite (dirac a) := inferInstance

theorem dirac_eq_one_iff_mem₀ (hs : NullMeasurableSet s (dirac a)) :
    dirac a s = 1 ↔ a ∈ s := by
  simp [dirac_apply₀ _ hs, Set.indicator]

theorem dirac_eq_zero_iff_notMem₀ (hs : NullMeasurableSet s (dirac a)) :
    dirac a s = 0 ↔ a ∉ s := by
  simp [dirac_apply₀ _ hs, Set.indicator]

theorem dirac_eq_one_iff_mem (hs : MeasurableSet s) : dirac a s = 1 ↔ a ∈ s :=
  dirac_eq_one_iff_mem₀ hs.nullMeasurableSet

theorem dirac_eq_zero_iff_notMem (hs : MeasurableSet s) : dirac a s = 0 ↔ a ∉ s :=
  dirac_eq_zero_iff_notMem₀ hs.nullMeasurableSet

@[deprecated (since := "2026-09-28")] alias dirac_eq_zero_iff_not_mem := dirac_eq_zero_iff_notMem

theorem restrict_dirac_eq_smul (a : α) (s : Set α) :
    (dirac a).restrict s = dirac a s • dirac a :=
  IsZeroOneMeasure.restrict_eq_smul s

theorem restrict_dirac₀ (hs : NullMeasurableSet s (dirac a)) [Decidable (a ∈ s)] :
    (Measure.dirac a).restrict s = if a ∈ s then Measure.dirac a else 0 := by
  simp [restrict_dirac_eq_smul, dirac_apply₀ _ hs, Set.indicator]

theorem restrict_dirac' (hs : MeasurableSet s) [Decidable (a ∈ s)] :
    (Measure.dirac a).restrict s = if a ∈ s then Measure.dirac a else 0 :=
  restrict_dirac₀ hs.nullMeasurableSet

theorem restrict_dirac [MeasurableSingletonClass α] [Decidable (a ∈ s)] :
    (Measure.dirac a).restrict s = if a ∈ s then Measure.dirac a else 0 :=
  restrict_dirac₀ nullMeasurableSet_dirac

lemma mutuallySingular_dirac_of_measure_eq_zero {x : α} {μ : Measure α} (hx : μ {x} = 0) :
    dirac x ⟂ₘ μ := by
  obtain ⟨s, hxs, hs, hμs⟩ := exists_measurable_superset_of_null hx
  refine ⟨sᶜ, hs.compl, ?_, by simp [hμs]⟩
  simp [dirac_apply' _ hs.compl, hxs (mem_singleton_self x)]

@[simp]
lemma mutuallySingular_dirac_iff {x : α} {μ : Measure α} : dirac x ⟂ₘ μ ↔ μ {x} = 0 := by
  refine ⟨?_, mutuallySingular_dirac_of_measure_eq_zero⟩
  rintro ⟨s, hs, hx, hμs⟩
  apply measure_mono_null _ hμs
  simp_all

lemma mutuallySingular_dirac (x : α) (μ : Measure α) [NullSingletonClass μ] :
    Measure.dirac x ⟂ₘ μ :=
  mutuallySingular_dirac_of_measure_eq_zero (measure_singleton x)

section dirac_injective

/-- Dirac delta measures at two points are equal if every measurable set contains either both or
neither of the points. -/
lemma dirac_eq_dirac_iff_forall_mem_iff_mem {x y : α} :
    Measure.dirac x = Measure.dirac y ↔ ∀ A, MeasurableSet A → (x ∈ A ↔ y ∈ A) := by
  constructor
  · intro h A A_mble
    have obs := congr($h A)
    simp only [Measure.dirac_apply' _ A_mble] at obs
    by_cases x_in_A : x ∈ A
    · simpa only [x_in_A, indicator_of_mem, Pi.one_apply, true_iff, Eq.comm (a := (1 : ℝ≥0∞)),
                  indicator_eq_one_iff_mem] using obs
    · simpa only [x_in_A, indicator_of_notMem, Eq.comm (a := (0 : ℝ≥0∞)), indicator_apply_eq_zero,
                  false_iff, not_false_eq_true, Pi.one_apply, one_ne_zero, imp_false] using obs
  · intro h
    ext A A_mble
    by_cases x_in_A : x ∈ A
    · simp only [Measure.dirac_apply' _ A_mble, x_in_A, indicator_of_mem, Pi.one_apply,
                 (h A A_mble).mp x_in_A]
    · have y_notin_A : y ∉ A := by simp_all only [not_false_eq_true]
      simp only [Measure.dirac_apply' _ A_mble, x_in_A, y_notin_A,
                 not_false_eq_true, indicator_of_notMem]

/-- Dirac delta measures at two points are different if and only if there is a measurable set
containing one of the points but not the other. -/
lemma dirac_ne_dirac_iff_exists_measurableSet {x y : α} :
    Measure.dirac x ≠ Measure.dirac y ↔ ∃ A, MeasurableSet A ∧ x ∈ A ∧ y ∉ A := by
  apply not_iff_not.mp
  simp only [ne_eq, not_not, not_exists, not_and, dirac_eq_dirac_iff_forall_mem_iff_mem]
  refine ⟨fun h A A_mble ↦ by simp [h A A_mble], fun h A A_mble ↦ ?_⟩
  by_cases x_in_A : x ∈ A
  · simp [x_in_A, h A A_mble x_in_A]
  · simpa only [x_in_A, false_iff] using! h Aᶜ (MeasurableSet.compl_iff.mpr A_mble) x_in_A

open MeasurableSpace
/-- Dirac delta measures at two different points are different, assuming the measurable space
separates points. -/
lemma dirac_ne_dirac [SeparatesPoints α] {x y : α} (x_ne_y : x ≠ y) :
    Measure.dirac x ≠ Measure.dirac y := by
  obtain ⟨A, A_mble, x_in_A, y_notin_A⟩ := exists_measurableSet_of_ne x_ne_y
  exact dirac_ne_dirac_iff_exists_measurableSet.mpr ⟨A, A_mble, x_in_A, y_notin_A⟩

/-- Dirac delta measures at two points are different if and only if the two points are different,
assuming the measurable space separates points. -/
lemma dirac_ne_dirac_iff [SeparatesPoints α] {x y : α} :
    Measure.dirac x ≠ Measure.dirac y ↔ x ≠ y :=
  ⟨fun h x_eq_y ↦ h <| congrArg dirac x_eq_y, fun h ↦ dirac_ne_dirac h⟩

/-- Dirac delta measures at two points are equal if and only if the two points are equal,
assuming the measurable space separates points. -/
lemma dirac_eq_dirac_iff [SeparatesPoints α] {x y : α} :
    Measure.dirac x = Measure.dirac y ↔ x = y := not_iff_not.mp dirac_ne_dirac_iff

/-- The assignment `x ↦ dirac x` is injective, assuming the measurable space separates points. -/
lemma injective_dirac [SeparatesPoints α] :
    Function.Injective (fun (x : α) ↦ dirac x) := fun x y x_ne_y ↦ by rwa [← dirac_eq_dirac_iff]

end dirac_injective

end MeasureTheory

namespace MeasureTheory.Measure
variable {α β : Type*} {mα : MeasurableSpace α} {mβ : MeasurableSpace β}
  [MeasurableSingletonClass α] {f : β → α} {μ : Measure α} {s : Finset α} {a₁ a₂ : α}

lemma ae_mem_finset_iff : (∀ᵐ a ∂μ, a ∈ s) ↔ μ = ∑ a ∈ s, μ {a} • .dirac a where
  mp hμ := by
    ext t ht
    rw [← measure_sdiff_null (s := t) hμ]
    dsimp
    rw [Set.sdiff_compl, ← (s : Set α).biUnion_of_singleton]
    simp_rw [Finset.mem_coe, Set.inter_iUnion]
    rw [measure_biUnion_finset (fun i hi j hj hij ↦ .inter_left' _ <| .inter_right' _ ?_)
      (by measurability)]
    · simp only [sum_apply, smul_apply, dirac_apply, smul_eq_mul]
      congr with a
      by_cases ha : a ∈ t <;> simp [*]
    simpa
  mpr hμ := by rw [hμ, ae_finsetSum_measure_iff]; exact fun i hi ↦ ae_smul_measure (by simpa) _

lemma ae_eq_or_eq_iff_eq_dirac_add_dirac (ha : a₁ ≠ a₂) :
    (∀ᵐ a ∂μ, a = a₁ ∨ a = a₂) ↔ μ = μ {a₁} • .dirac a₁ + μ {a₂} • .dirac a₂ := by
  -- FIXME: Why does `simpa using ...` not work?
  convert! ae_mem_finset_iff (s := .cons a₁ { a₂ } <| by simpa) <;> simp

lemma ae_mem_finset_iff_map_eq_sum_dirac {μ : Measure β} (hf : AEMeasurable f μ) :
    (∀ᵐ b ∂μ, f b ∈ s) ↔ μ.map f = ∑ a ∈ s, μ (f ⁻¹' {a}) • .dirac a := by
  rw [← ae_map_iff hf (by measurability), ae_mem_finset_iff]
  simp [map_apply₀ hf]

lemma ae_eq_or_eq_iff_map_eq_dirac_add_dirac {μ : Measure β} (hf : AEMeasurable f μ)
    (ha : a₁ ≠ a₂) :
    (∀ᵐ b ∂μ, f b = a₁ ∨ f b = a₂) ↔
      μ.map f = μ (f ⁻¹' {a₁}) • .dirac a₁ + μ (f ⁻¹' {a₂}) • .dirac a₂ := by
  -- FIXME: Why does `simpa using ...` not work?
  convert! ae_mem_finset_iff_map_eq_sum_dirac (s := .cons a₁ { a₂ } <| by simpa) hf <;> simp

end MeasureTheory.Measure
