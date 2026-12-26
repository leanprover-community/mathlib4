/-
Copyright (c) 2026 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.DiscreteMeasure.Countable

/-!
# `map`, `bind`, `join` and products of discrete measures

We compute `map` and `bind` of `discrete p x` along maps that are a.e.-measurable with
respect to `discrete p x` (`map_discrete₀`, `discrete_bind₀`), and along arbitrary maps if
`discrete p x` is s-finite and has null measurable points (`map_discrete`, `discrete_bind`).

The monad laws hold for arbitrary functions and kernels.

## Main statements

* `map_discrete₀`, `discrete_bind₀`: `map` and `bind` along a.e.-measurable maps.
* `map_discrete`, `discrete_bind`: `map` and `bind` along arbitrary maps, assuming
  `[SFinite (discrete p x)] [MeasurableSingletonClass (NullMeasurableSpace α (discrete p x))]`.
* `join_discrete`, `Measure.isDiscrete_join`: `join` of a discrete mixture of measures.
* `Measure.isDiscrete_map`: the pushforward of a discrete measure along any map is discrete.
* `Measure.IsDiscrete.bind`, `Measure.IsDiscrete.sFinite_bind`,
  `Measure.IsDiscrete.measurableSingletonClass_bind`, `Measure.IsDiscrete.sFinite_map`,
  `Measure.IsDiscrete.isProbabilityMeasure_bind`: inheritance under `bind` and `map`.
* `Measure.IsDiscrete.bind_bind`, `Measure.IsDiscrete.bind_dirac_eq_map`,
  `Measure.IsDiscrete.dirac_bind`: the monad laws for arbitrary (not necessarily measurable) `f` and
  `g`, provided the measures involved are discrete, s-finite and have null measurable points.
* `Measure.isDiscrete_prod`, `Measure.isDiscrete_pi`, `Measure.isDiscrete_mconv`: products and
  convolutions of discrete measures are discrete.
-/

@[expose] public section

open Function Set
open scoped ENNReal

namespace MeasureTheory

variable {α β γ ι : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

namespace Measure

/-! ### `map` and `bind` along a.e.-measurable maps -/

variable {p : ι → ℝ≥0∞} {x : ι → α}

lemma aemeasurable_dirac_of_discrete {f : α → β}
    (hf : AEMeasurable f (discrete p x)) {i : ι} (hi : p i ≠ 0) :
    AEMeasurable f (dirac (x i)) :=
  hf.mono_ac (dirac_absolutelyContinuous_discrete x hi)

/-- The pushforward of a discrete measure along an a.e.-measurable map. -/
lemma map_discrete₀ {g : α → β} (hg : AEMeasurable g (discrete p x)) :
    (discrete p x).map g = discrete p (g ∘ x) := by
  rw [discrete_def, map_sum hg, discrete_def]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases hi : p i = 0
  · simp [hi]
  have hgi := aemeasurable_dirac_of_discrete hg hi
  rw [Measure.map_smul _ hgi, map_dirac₀ hgi, Function.comp_apply]

/-- `discrete p x` is the pushforward of `discrete p id` along `x`. -/
lemma discrete_eq_map [MeasurableSpace ι] (hx : AEMeasurable x (discrete p id)) :
    discrete p x = (discrete p id).map x :=
  (map_discrete₀ hx).symm

lemma discrete_bind₀ {f : α → Measure β} (hf : AEMeasurable f (discrete p x)) :
    (discrete p x).bind f = sum fun i ↦ p i • f (x i) := by
  rw [discrete_def, bind_sum _ _ hf]
  refine congrArg _ (funext fun i ↦ ?_)
  by_cases hi : p i = 0
  · simp [hi]
  have hfi := aemeasurable_dirac_of_discrete hf hi
  rw [bind_smul _ _ hfi, dirac_bind₀ hfi]

section NullMeasurable

variable [SFinite (discrete p x)] [MeasurableSingletonClass (NullMeasurableSpace α (discrete p x))]

/-- The pushforward of an s-finite discrete measure with null measurable points along any map. -/
lemma map_discrete (g : α → β) : (discrete p x).map g = discrete p (g ∘ x) :=
  map_discrete₀ (IsDiscrete.aemeasurable _ g)

/-- `bind` of an s-finite discrete measure with null measurable points along any kernel. -/
lemma discrete_bind (f : α → Measure β) : (discrete p x).bind f = sum fun i ↦ p i • f (x i) :=
  discrete_bind₀ (IsDiscrete.aemeasurable _ f)

end NullMeasurable

/-- `join` of a discrete mixture of measures; no assumption is needed. -/
lemma join_discrete (p : ι → ℝ≥0∞) (ν : ι → Measure α) :
    join (discrete p ν) = sum fun i ↦ p i • ν i := by
  simp [discrete_def, join_sum, join_smul, join_dirac]

end Measure

open Measure

/-- The pushforward of a discrete measure along any map is discrete. (If `g` is not
a.e.-measurable, `μ.map g` is a junk value, which is a multiple of a Dirac measure.) -/
instance Measure.isDiscrete_map (μ : Measure α) [μ.IsDiscrete] (g : α → β) :
    (μ.map g).IsDiscrete := by
  by_cases hg : AEMeasurable g μ
  · obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
    rw [map_discrete₀ hg]
    infer_instance
  by_cases hμ : μ = 0
  · simp only [hμ, Measure.map_zero]
    infer_instance
  rw [map_of_not_aemeasurable_of_ne_zero hg hμ]
  infer_instance

/-- `bind` of a discrete measure along an a.e.-measurable kernel of discrete measures. -/
lemma Measure.isDiscrete_bind (μ : Measure α) [μ.IsDiscrete] {f : α → Measure β}
    (hf : AEMeasurable f μ) [∀ a, (f a).IsDiscrete] : (μ.bind f).IsDiscrete := by
  obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
  rw [discrete_bind₀ hf]
  infer_instance

/-- `join` of a discrete mixture of discrete measures is discrete. -/
instance Measure.isDiscrete_join (p : ι → ℝ≥0∞) (ν : ι → Measure α)
    [∀ i, (ν i).IsDiscrete] : (join (discrete p ν)).IsDiscrete := by
  rw [join_discrete]
  infer_instance

/-! ### Inheritance under `bind` and `map` -/

section Inherit

variable (μ : Measure α) [μ.IsDiscrete] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

lemma Measure.IsDiscrete.exists_countable_bind (f : α → Measure β) [∀ a, (f a).IsDiscrete]
    [∀ a, SFinite (f a)] [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))] :
    ∃ D : Set β, D.Countable ∧ (∀ d ∈ D, MeasurableSet ({d} : Set β)) ∧ μ.bind f Dᶜ = 0 := by
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscrete.exists_countable μ
  choose D hD hDm hf using fun a ↦ IsDiscrete.exists_countable (f a)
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

variable (f : α → Measure β) [∀ a, (f a).IsDiscrete] [∀ a, SFinite (f a)]
  [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))]

instance Measure.IsDiscrete.bind : (μ.bind f).IsDiscrete :=
  isDiscrete_bind μ (IsDiscrete.aemeasurable μ f)

instance Measure.IsDiscrete.sFinite_bind : SFinite (μ.bind f) :=
  have ⟨_, hD, hDm, h⟩ := IsDiscrete.exists_countable_bind μ f
  sFinite_of_countable hD hDm h

instance Measure.IsDiscrete.measurableSingletonClass_bind :
    MeasurableSingletonClass (NullMeasurableSpace β (μ.bind f)) :=
  have ⟨_, hD, hDm, h⟩ := IsDiscrete.exists_countable_bind μ f
  measurableSingletonClass_nullMeasurableSpace_of_countable hD hDm h

instance Measure.IsDiscrete.sFinite_map (g : α → β) : SFinite (μ.map g) := by
  obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
  obtain ⟨C, hC, hCm, hμ⟩ := IsDiscrete.exists_countable (discrete p id)
  have : Countable C := hC.to_subtype
  rw [eq_discrete_of_countable hC hCm hμ,
    map_discrete₀ (aemeasurable_of_countable hC hCm (by
      rwa [← eq_discrete_of_countable hC hCm hμ]) g)]
  infer_instance

end Inherit

/-! ### Monad laws for arbitrary functions and kernels -/

section Laws

lemma Measure.IsDiscrete.dirac_bind (a : α)
    [MeasurableSingletonClass (NullMeasurableSpace α (dirac a))] (f : α → Measure β) :
    (dirac a).bind f = f a :=
  dirac_bind₀ (IsDiscrete.aemeasurable _ f)

variable (μ : Measure α) [μ.IsDiscrete] [SFinite μ]
  [MeasurableSingletonClass (NullMeasurableSpace α μ)]

lemma Measure.IsDiscrete.bind_bind (f : α → Measure β) [∀ a, (f a).IsDiscrete]
    [∀ a, SFinite (f a)] [∀ a, MeasurableSingletonClass (NullMeasurableSpace β (f a))]
    (g : β → Measure γ) :
    (μ.bind f).bind g = μ.bind fun a ↦ (f a).bind g :=
  Measure.bind_bind (IsDiscrete.aemeasurable μ f) (IsDiscrete.aemeasurable _ g)

lemma Measure.IsDiscrete.bind_dirac_eq_map (g : α → β) :
    μ.bind (fun a ↦ dirac (g a)) = μ.map g := by
  have hg := IsDiscrete.aemeasurable μ g
  rw [bind_congr_right (g := fun a ↦ dirac (hg.mk g a)) (hg.ae_eq_mk.mono fun a ha ↦ by rw [ha]),
    Measure.bind_dirac_eq_map _ hg.measurable_mk]
  exact (map_congr hg.ae_eq_mk).symm

instance Measure.IsDiscrete.isProbabilityMeasure_bind [IsProbabilityMeasure μ]
    (f : α → Measure β) [∀ a, IsProbabilityMeasure (f a)] : IsProbabilityMeasure (μ.bind f) :=
  ⟨by simp [bind_apply .univ (IsDiscrete.aemeasurable μ f)]⟩

end Laws

/-! ### Products and convolutions -/

namespace Measure

instance isDiscrete_prod (μ : Measure α) (ν : Measure β) [μ.IsDiscrete] [ν.IsDiscrete]
    [SFinite ν] : (μ.prod ν).IsDiscrete := by
  obtain ⟨p, rfl⟩ := μ.exists_eq_discrete
  obtain ⟨q, rfl⟩ := ν.exists_eq_discrete
  rw [discrete_def, prod_sum_left]
  simp_rw [prod_smul_left, dirac_prod, map_discrete₀ measurable_prodMk_left.aemeasurable]
  infer_instance

private lemma isDiscrete_pi_fin : ∀ (n : ℕ) {X : Fin n → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsDiscrete],
    (Measure.pi μ).IsDiscrete
  | 0, _, _, μ, _, _ => by rw [pi_of_empty μ]; infer_instance
  | n + 1, _, _, μ, _, _ => by
    have := isDiscrete_pi_fin n fun j ↦ μ (Fin.succAbove 0 j)
    rw [← (measurePreserving_piFinSuccAbove μ 0).symm.map_eq]
    infer_instance

instance isDiscrete_pi {ι : Type*} [Fintype ι] {X : ι → Type*} [∀ i, MeasurableSpace (X i)]
    (μ : ∀ i, Measure (X i)) [∀ i, SigmaFinite (μ i)] [∀ i, (μ i).IsDiscrete] :
    (Measure.pi μ).IsDiscrete := by
  have := isDiscrete_pi_fin _ fun i ↦ μ ((Fintype.equivFin ι).symm i)
  rw [← (measurePreserving_piCongrLeft μ (Fintype.equivFin ι).symm).map_eq]
  infer_instance

@[to_additive]
instance isDiscrete_mconv {M : Type*} [Monoid M] [MeasurableSpace M] (μ ν : Measure M)
    [μ.IsDiscrete] [ν.IsDiscrete] [SFinite ν] : (μ ∗ₘ ν).IsDiscrete := by
  rw [mconv]
  infer_instance

end Measure

end MeasureTheory
