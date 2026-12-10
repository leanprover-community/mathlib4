/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Measure.DiscreteMeasure.Countable

/-!
# `map`, `bind` and `join` of discrete measures

We compute `map` and `bind` of `discreteMeasure p x` along maps that are a.e.-measurable with
respect to `discreteMeasure p x` (`map_discreteMeasure`, `discreteMeasure_bind`).

The monad laws hold for arbitrary functions and kernels.

## Main statements

* `map_discreteMeasure`, `discreteMeasure_bind`: `map` and `bind` along a.e.-measurable maps.
* `join_discreteMeasure`, `isDiscreteMeasure_join`: `join` of a discrete mixture of measures.
* `isDiscreteMeasure_map`: the pushforward of a discrete measure along any map is discrete.
* `IsDiscreteMeasure.bind`, `IsDiscreteMeasure.sFinite_bind`,
  `IsDiscreteMeasure.measurableSingletonClass_bind`, `IsDiscreteMeasure.sFinite_map`,
  `IsDiscreteMeasure.isProbabilityMeasure_bind`: inheritance under `bind` and `map`.
* `IsDiscreteMeasure.bind_bind`, `IsDiscreteMeasure.bind_dirac_eq_map`,
  `IsDiscreteMeasure.dirac_bind`: the monad laws for arbitrary (not necessarily measurable) `f` and
  `g`, provided the measures involved are discrete, s-finite and have null measurable points.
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
  hf.mono_ac (dirac_absolutelyContinuous_discreteMeasure x hi)

/-- The pushforward of a discrete measure along an a.e.-measurable map. -/
lemma map_discreteMeasure {g : α → β} (hg : AEMeasurable g (discreteMeasure p x)) :
    (discreteMeasure p x).map g = discreteMeasure p (g ∘ x) := by
  rw [discreteMeasure_def, map_sum hg, discreteMeasure_def]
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
  rw [discreteMeasure_def, bind_sum _ _ hf]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases hi : p i = 0
  · simp [hi]
  have hfi := aemeasurable_dirac_of_discreteMeasure hf hi
  rw [bind_smul _ _ hfi, dirac_bind₀ hfi]

/-- `join` of a discrete mixture of measures; no assumption is needed. -/
lemma join_discreteMeasure (p : ι → ℝ≥0∞) (ν : ι → Measure α) :
    join (discreteMeasure p ν) = sum fun i ↦ p i • ν i := by
  simp [discreteMeasure_def, join_sum, join_smul, join_dirac]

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

/-- `join` of a discrete mixture of discrete measures is discrete. -/
instance isDiscreteMeasure_join (p : ι → ℝ≥0∞) (ν : ι → Measure α)
    [∀ i, IsDiscreteMeasure (ν i)] : IsDiscreteMeasure (join (discreteMeasure p ν)) := by
  rw [join_discreteMeasure]
  infer_instance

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

/-! ### Monad laws for arbitrary functions and kernels -/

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
