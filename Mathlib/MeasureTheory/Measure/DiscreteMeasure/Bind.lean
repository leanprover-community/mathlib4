/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.DiscreteMeasure
public import Mathlib.MeasureTheory.Measure.WithDensity

/-!
# `map` and `bind` of discrete measures

We compute `map` and `bind` of `discreteMeasure p x` along a.e.-measurable maps, and show that for
a discrete measure with countably many atoms all measurability side conditions disappear.

For a measure `μ`, the following are equivalent (`isDiscreteMeasure_sFinite_nullMeasurable_iff`):
* `[IsDiscreteMeasure μ] [SFinite μ] [MeasurableSingletonClass (NullMeasurableSpace α μ)]`;
* there is a countable set `C` of measurable points with `μ Cᶜ = 0`.

Under these three assumptions, every set is null-measurable (`IsDiscreteMeasure.nullMeasurableSet`)
and every function is a.e.-measurable (`IsDiscreteMeasure.aemeasurable`). The three assumptions are
inherited by `bind` and `map`, and the monad laws hold without measurability side conditions.

## Main statements

* `map_discreteMeasure`, `discreteMeasure_bind`: `map` and `bind` along a.e.-measurable maps.
* `isDiscreteMeasure_map`: the pushforward of a discrete measure along any map is discrete.
* `isDiscreteMeasure_sFinite_nullMeasurable_iff`: the characterization above.
* `IsDiscreteMeasure.nullMeasurableSet`, `IsDiscreteMeasure.aemeasurable`.
* `IsDiscreteMeasure.bind_bind`, `IsDiscreteMeasure.bind_dirac_eq_map`,
  `IsDiscreteMeasure.dirac_bind`: monad laws without measurability assumptions.

## Implementation notes

The condition `MeasurableSingletonClass (NullMeasurableSpace α μ)` holds if
`MeasurableSingletonClass α` does (`NullMeasurableSet.instMeasurableSingletonClass`). It means that
every point of positive mass is a measurable set (`measurableSet_singleton_of_nullMeasurableSet`).
-/

@[expose] public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

variable {α β γ ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

namespace Measure

/-! ### `map` and `bind` along a.e.-measurable maps -/

variable {p : ι → ℝ≥0∞} {x : ι → α}

lemma aemeasurable_dirac_of_discreteMeasure {f : α → β}
    (hf : AEMeasurable f (discreteMeasure p x)) {i : ι} (hi : p i ≠ 0) :
    AEMeasurable f (dirac (x i)) :=
  (hf.mono_measure (le_sum (fun j ↦ p j • dirac (x j)) i)).mono_ac (absolutelyContinuous_smul hi)

/-- The pushforward of a discrete measure along an a.e.-measurable map. -/
lemma map_discreteMeasure {g : α → β} (hg : AEMeasurable g (discreteMeasure p x)) :
    (discreteMeasure p x).map g = discreteMeasure p (g ∘ x) := by
  rw [discreteMeasure, map_sum hg, discreteMeasure]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases hi : p i = 0
  · simp [hi]
  have hgi := aemeasurable_dirac_of_discreteMeasure hg hi
  rw [Measure.map_smul _ hgi, map_dirac₀ hgi, Function.comp_apply]

/-- `discreteMeasure p x` is the pushforward of `discreteMeasure p id` along `x`. -/
lemma discreteMeasure_eq_map [MeasurableSpace ι] (hx : Measurable x) :
    discreteMeasure p x = (discreteMeasure p id).map x :=
  (map_discreteMeasure hx.aemeasurable).symm

lemma discreteMeasure_bind {f : α → Measure β} (hf : AEMeasurable f (discreteMeasure p x)) :
    (discreteMeasure p x).bind f = sum fun i ↦ p i • f (x i) := by
  rw [discreteMeasure, bind_sum _ _ hf]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases hi : p i = 0
  · simp [hi]
  have hfi := aemeasurable_dirac_of_discreteMeasure hf hi
  rw [bind_smul _ _ hfi, dirac_bind₀ hfi]

end Measure

open Measure

/-- The pushforward of a discrete measure along any map is discrete. (If `g` is not
a.e.-measurable, `μ.map g` is a junk value, which is a multiple of a Dirac measure.) -/
instance isDiscreteMeasure_map (μ : Measure α) [IsDiscreteMeasure μ] (g : α → β) :
    IsDiscreteMeasure (μ.map g) := by
  by_cases hg : AEMeasurable g μ
  · obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
    rw [map_discreteMeasure hg]
    infer_instance
  by_cases hμ : μ = 0
  · simp only [hμ, Measure.map_zero]
    infer_instance
  rw [map_of_not_aemeasurable_of_ne_zero hg hμ]
  infer_instance

/-- `bind` of a discrete measure along an a.e.-measurable kernel of discrete measures. -/
lemma isDiscreteMeasure_bind (μ : Measure α) [IsDiscreteMeasure μ] {f : α → Measure β}
    (hf : AEMeasurable f μ) [∀ a, IsDiscreteMeasure (f a)] : IsDiscreteMeasure (μ.bind f) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  rw [discreteMeasure_bind hf]
  infer_instance

/-! ### Measures living on countably many measurable points -/

section Countable

variable {μ : Measure α} {C : Set α}

lemma measurableSet_of_countable_of_singleton (hC : C.Countable)
    (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) : MeasurableSet C := by
  rw [← biUnion_of_singleton C]
  exact .biUnion hC hCm

/-- A null-measurable singleton of positive mass is measurable. -/
lemma measurableSet_singleton_of_nullMeasurableSet {a : α}
    (h : NullMeasurableSet ({a} : Set α) μ) (ha : μ {a} ≠ 0) : MeasurableSet ({a} : Set α) := by
  obtain ⟨t, hts, ht, hae⟩ := h.exists_measurable_subset_ae_eq
  rcases subset_singleton_iff_eq.1 hts with rfl | rfl
  · exact absurd ((measure_congr hae).symm.trans measure_empty) ha
  · exact ht

variable (hC : C.Countable) (hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α)) (hμ : μ Cᶜ = 0)
include hC hCm hμ

lemma aemeasurable_of_countable (f : α → β) : AEMeasurable f μ := by
  have : Countable C := hC.to_subtype
  have : MeasurableSingletonClass C := ⟨fun c ↦ by
    have := (hCm c c.property).preimage (measurable_subtypeVal (p := (· ∈ C)))
    convert this using 1
    ext x
    simp [Subtype.ext_iff]⟩
  rw [← restrict_eq_self_of_ae_mem (mem_ae_iff.2 hμ)]
  exact aemeasurable_restrict_of_measurable_subtype
    (measurableSet_of_countable_of_singleton hC hCm) .of_discrete

lemma nullMeasurableSet_of_countable (s : Set α) : NullMeasurableSet s μ := by
  have h1 : NullMeasurableSet (s ∩ C) μ :=
    (measurableSet_of_countable_of_singleton (hC.mono inter_subset_right)
      fun c hc ↦ hCm c hc.2).nullMeasurableSet
  have h2 : NullMeasurableSet (s \ C) μ :=
    .of_null (measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ)
  simpa [inter_union_sdiff] using h1.union h2

lemma eq_discreteMeasure_of_countable :
    μ = discreteMeasure (fun c : C ↦ μ {(c : α)}) Subtype.val := by
  ext s hs
  have hdiff : μ (s \ C) = 0 := measure_mono_null (fun a (ha : a ∈ s \ C) ↦ ha.2) hμ
  rw [discreteMeasure_apply hs]
  calc μ s = μ (s ∩ C) := by
        rw [← measure_inter_add_sdiff s (measurableSet_of_countable_of_singleton hC hCm), hdiff,
          add_zero]
    _ = ∑' x : ↑(s ∩ C), μ {(x : α)} :=
        (tsum_measure_preimage_singleton (f := id) (hC.mono inter_subset_right)
          (fun y hy ↦ hCm y hy.2)).symm
    _ = ∑' a, (s ∩ C).indicator (fun a ↦ μ {a}) a := tsum_subtype (s ∩ C) (fun a ↦ μ {a})
    _ = ∑' c : C, s.indicator (fun a ↦ μ {a}) c := by
        rw [tsum_subtype C, indicator_indicator, inter_comm]
    _ = _ := tsum_congr fun c ↦ by by_cases h : (c : α) ∈ s <;> simp [h, dirac_apply' _ hs]

lemma isDiscreteMeasure_of_measure_compl_eq_zero : IsDiscreteMeasure μ := by
  rw [eq_discreteMeasure_of_countable hC hCm hμ]
  infer_instance

lemma sFinite_of_countable : SFinite μ := by
  have : Countable C := hC.to_subtype
  rw [eq_discreteMeasure_of_countable hC hCm hμ, discreteMeasure]
  infer_instance

lemma measurableSingletonClass_nullMeasurableSpace_of_countable :
    MeasurableSingletonClass (NullMeasurableSpace α μ) :=
  ⟨fun a ↦ nullMeasurableSet_of_countable hC hCm hμ {a}⟩

end Countable

/-! ### Consequences of the three instances -/

section Three

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

/-- A discrete, s-finite measure whose points of positive mass are measurable lives on countably
many measurable points. -/
lemma IsDiscreteMeasure.exists_countable :
    ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  obtain ⟨p, hp⟩ := IsDiscreteMeasure.exists_eq μ
  have hnm (a : α) : NullMeasurableSet ({a} : Set α) μ :=
    measurableSet_singleton (α := NullMeasurableSpace α μ) a
  set C := {a | 0 < μ {a}}
  have hC : C.Countable :=
    countable_meas_pos_of_disjoint_iUnion₀ (As := fun a : α ↦ ({a} : Set α)) hnm
      (fun a b hab ↦ (disjoint_singleton.2 hab).aedisjoint)
  have hCm : ∀ c ∈ C, MeasurableSet ({c} : Set α) := fun c hc ↦
    measurableSet_singleton_of_nullMeasurableSet (hnm c) (ne_of_gt hc)
  have hCmeas := measurableSet_of_countable_of_singleton hC hCm
  refine ⟨C, hC, hCm, ?_⟩
  have hle (a : α) : p a ≤ μ {a} := by
    calc p a = (p a • dirac a) {a} := by simp [dirac_apply_of_mem (mem_singleton a)]
      _ ≤ (sum fun b ↦ p b • dirac b) {a} := le_iff'.1 (le_sum (fun b ↦ p b • dirac b) a) _
      _ = μ {a} := by rw [hp]; rfl
  rw [hp, discreteMeasure_apply hCmeas.compl, tsum_eq_zero_iff]
  intro a
  by_cases ha : a ∈ C
  · rw [dirac_apply' _ hCmeas.compl, indicator_of_notMem (show id a ∉ Cᶜ from fun h ↦ h ha),
      mul_zero]
  · have h0 : μ {a} = 0 := by simpa [C, pos_iff_ne_zero] using ha
    have : p a = 0 := le_antisymm ((hle a).trans h0.le) zero_le
    simp [this]

lemma IsDiscreteMeasure.nullMeasurableSet (s : Set α) : NullMeasurableSet s μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  nullMeasurableSet_of_countable hC hCm hμ s

lemma IsDiscreteMeasure.aemeasurable (f : α → β) : AEMeasurable f μ :=
  have ⟨_, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  aemeasurable_of_countable hC hCm hμ f

end Three

lemma isDiscreteMeasure_sFinite_nullMeasurable_iff (μ : Measure α) :
    (IsDiscreteMeasure μ ∧ SFinite μ ∧ MeasurableSingletonClass (NullMeasurableSpace α μ)) ↔
      ∃ C : Set α, C.Countable ∧ (∀ c ∈ C, MeasurableSet ({c} : Set α)) ∧ μ Cᶜ = 0 := by
  refine ⟨fun ⟨_, _, _⟩ ↦ IsDiscreteMeasure.exists_countable μ, fun ⟨C, hC, hCm, hμ⟩ ↦
    ⟨isDiscreteMeasure_of_measure_compl_eq_zero hC hCm hμ, sFinite_of_countable hC hCm hμ,
      measurableSingletonClass_nullMeasurableSpace_of_countable hC hCm hμ⟩⟩

/-! ### Inheritance under `bind` and `map` -/

section Inherit

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

lemma IsDiscreteMeasure.exists_countable_bind (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)]
    [∀ a, SFinite (f a)] [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))] :
    ∃ D : Set β, D.Countable ∧ (∀ d ∈ D, MeasurableSet ({d} : Set β)) ∧ μ.bind f Dᶜ = 0 := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable μ
  choose D hD hDm hf using fun a ↦ IsDiscreteMeasure.exists_countable (f a)
  have hpts : ∀ x ∈ ⋃ a ∈ C, D a, MeasurableSet ({x} : Set β) := by
    intro x hx
    simp only [mem_iUnion] at hx
    obtain ⟨a, -, hx⟩ := hx
    exact hDm a x hx
  have hE := measurableSet_of_countable_of_singleton (hC.biUnion fun a _ ↦ hD a) hpts
  refine ⟨_, hC.biUnion fun a _ ↦ hD a, hpts, ?_⟩
  rw [bind_apply hE.compl (aemeasurable_of_countable hC hCm hμ f)]
  have h0 : (fun a ↦ f a (⋃ a ∈ C, D a)ᶜ) =ᵐ[μ] 0 :=
    (show ∀ᵐ a ∂μ, a ∈ C from mem_ae_iff.2 hμ).mono fun a ha ↦
      measure_mono_null (compl_subset_compl.2 (subset_biUnion_of_mem ha)) (hf a)
  rw [lintegral_congr_ae h0]
  simp

variable (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)] [∀ a, SFinite (f a)]
  [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))]

instance IsDiscreteMeasure.bind : IsDiscreteMeasure (μ.bind f) :=
  isDiscreteMeasure_bind μ (IsDiscreteMeasure.aemeasurable μ f)

instance IsDiscreteMeasure.sFinite_bind : SFinite (μ.bind f) :=
  have ⟨_, hD, hDm, h⟩ := IsDiscreteMeasure.exists_countable_bind μ f
  sFinite_of_countable hD hDm h

instance IsDiscreteMeasure.measurableSingletonClass_bind :
    MeasurableSingletonClass (NullMeasurableSpace β (μ.bind f)) :=
  have ⟨_, hD, hDm, h⟩ := IsDiscreteMeasure.exists_countable_bind μ f
  measurableSingletonClass_nullMeasurableSpace_of_countable hD hDm h

instance IsDiscreteMeasure.sFinite_map (g : α → β) : SFinite (μ.map g) := by
  obtain ⟨p, rfl⟩ := IsDiscreteMeasure.exists_eq μ
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscreteMeasure.exists_countable (discreteMeasure p id)
  have : Countable C := hC.to_subtype
  rw [eq_discreteMeasure_of_countable hC hCm hμ,
    map_discreteMeasure (aemeasurable_of_countable hC hCm (by
      rwa [← eq_discreteMeasure_of_countable hC hCm hμ]) g), discreteMeasure]
  infer_instance

end Inherit

/-! ### Monad laws without measurability assumptions -/

section Laws

lemma IsDiscreteMeasure.dirac_bind (a : α)
    [MeasurableSingletonClass (NullMeasurableSpace α (dirac a))] (f : α → Measure β) :
    (dirac a).bind f = f a :=
  dirac_bind₀ (IsDiscreteMeasure.aemeasurable _ f)

variable (μ : Measure α) [IsDiscreteMeasure μ] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

lemma IsDiscreteMeasure.bind_bind (f : α → Measure β) [∀ a, IsDiscreteMeasure (f a)]
    [∀ a, SFinite (f a)] [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))]
    (g : β → Measure γ) :
    (μ.bind f).bind g = μ.bind fun a ↦ (f a).bind g :=
  Measure.bind_bind (IsDiscreteMeasure.aemeasurable μ f) (IsDiscreteMeasure.aemeasurable _ g)

lemma IsDiscreteMeasure.bind_dirac_eq_map (g : α → β) :
    μ.bind (fun a ↦ dirac (g a)) = μ.map g := by
  have hg := IsDiscreteMeasure.aemeasurable μ g
  rw [bind_congr_right (g := fun a ↦ dirac (hg.mk g a)) (hg.ae_eq_mk.mono fun a ha ↦ by rw [ha]),
    Measure.bind_dirac_eq_map _ hg.measurable_mk]
  exact (map_congr hg.ae_eq_mk).symm

instance IsDiscreteMeasure.isProbabilityMeasure_bind [IsProbabilityMeasure μ]
    (f : α → Measure β) [∀ a, IsProbabilityMeasure (f a)] : IsProbabilityMeasure (μ.bind f) :=
  ⟨by simp [bind_apply .univ (IsDiscreteMeasure.aemeasurable μ f)]⟩

end Laws

end MeasureTheory
