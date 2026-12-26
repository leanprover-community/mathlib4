/-
Copyright (c) 2026 Sven Hardy Benson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sven Hardy Benson
-/
module

public import Mathlib.MeasureTheory.Measure.Prod

/-!
# Conditional products over countable separators

Two finite measures with matching pushforwards to a countable space have a coupling
concentrated on matching fibers. The coupling is the sum of scaled products of fiber
restrictions. Source spaces need not be discrete; the purely atomic case is included.
In particular the result does not require a normalized measure or positive mass for every
separator fiber.
-/

public section

open Set Function Filter
open scoped ENNReal

namespace MeasureTheory.Measure

noncomputable section

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]
  [MeasurableSingletonClass γ]

/-- The sum of the normalized fiber products for two maps to a common separator. -/
def conditionalProduct (μ : Measure α) (ν : Measure β) (f : α → γ) (g : β → γ) :
    Measure (α × β) :=
  Measure.sum fun c : γ ↦ (μ (f ⁻¹' {c}))⁻¹ •
    (μ.restrict (f ⁻¹' {c})).prod (ν.restrict (g ⁻¹' {c}))

private theorem fiber_mass_eq (μ : Measure α) (ν : Measure β) {f : α → γ} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) (h : μ.map f = ν.map g) (c : γ) :
    μ (f ⁻¹' {c}) = ν (g ⁻¹' {c}) := by
  rw [← map_apply hf (measurableSet_singleton c), ← map_apply hg (measurableSet_singleton c), h]

private theorem inv_mass_smul_restrict (μ : Measure α) [IsFiniteMeasure μ] (s : Set α) :
    (μ s)⁻¹ • μ s • μ.restrict s = μ.restrict s := by
  by_cases h : μ s = 0
  · rw [restrict_eq_zero.2 h, smul_zero, smul_zero]
  · rw [smul_smul, ENNReal.inv_mul_cancel h (measure_ne_top μ s), one_smul]

/-- Summing restrictions to all fibers of a countable measurable function preserves the
original measure exactly. -/
theorem sum_restrict_preimage_singleton [Countable γ] (μ : Measure α) {f : α → γ}
    (hf : Measurable f) : (Measure.sum fun c : γ => μ.restrict (f ⁻¹' {c})) = μ := by
  ext s hs
  rw [Measure.sum_apply _ hs]
  simp_rw [restrict_apply hs]
  have hd : Pairwise (Disjoint on fun c : γ => s ∩ f ⁻¹' {c}) := by
    intro a b hab
    exact disjoint_left.2 fun x hx hy => hab (hx.2.symm.trans hy.2)
  have hm c : MeasurableSet (s ∩ f ⁻¹' {c}) := hs.inter (hf (measurableSet_singleton c))
  rw [← measure_iUnion hd hm]
  congr 1
  ext x
  constructor
  · intro hx
    obtain ⟨c, hc⟩ := mem_iUnion.1 hx
    exact hc.1
  · intro hx
    exact mem_iUnion.2 ⟨f x, hx, rfl⟩

variable [Countable γ]

/-- The first marginal of the conditional product is the original left measure. -/
theorem map_fst_conditionalProduct (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → γ} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) (h : μ.map f = ν.map g) :
    (conditionalProduct μ ν f g).map Prod.fst = μ := by
  rw [conditionalProduct, map_sum measurable_fst.aemeasurable]
  calc
    _ = Measure.sum (fun c : γ ↦ μ.restrict (f ⁻¹' {c})) := by
      congr 1
      funext c
      rw [Measure.map_smul _ measurable_fst.aemeasurable, map_fst_prod, restrict_apply_univ,
        ← fiber_mass_eq μ ν hf hg h c]
      exact inv_mass_smul_restrict μ _
    _ = μ := sum_restrict_preimage_singleton μ hf

/-- The second marginal of the conditional product is the original right measure. -/
theorem map_snd_conditionalProduct (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → γ} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) (h : μ.map f = ν.map g) :
    (conditionalProduct μ ν f g).map Prod.snd = ν := by
  rw [conditionalProduct, map_sum measurable_snd.aemeasurable]
  calc
    _ = Measure.sum (fun c : γ ↦ ν.restrict (g ⁻¹' {c})) := by
      congr 1
      funext c
      rw [Measure.map_smul _ measurable_snd.aemeasurable, map_snd_prod, restrict_apply_univ,
        fiber_mass_eq μ ν hf hg h c]
      exact inv_mass_smul_restrict ν _
    _ = ν := sum_restrict_preimage_singleton ν hg

/-- The conditional product is concentrated on pairs with matching separator images. -/
theorem ae_eq_conditionalProduct (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → γ} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (fun z : α × β => f z.1) =ᵐ[conditionalProduct μ ν f g] (fun z => g z.2) := by
  have hm : MeasurableSet {z : α × β | f z.1 = g z.2} := by
    have he : {z : α × β | f z.1 = g z.2} =
        ⋃ c : γ, (f ⁻¹' {c}) ×ˢ (g ⁻¹' {c}) := by
      ext z
      simp only [mem_ofPred_eq, mem_iUnion, mem_prod, mem_preimage, mem_singleton_iff]
      constructor
      · intro h
        exact ⟨f z.1, rfl, h.symm⟩
      · rintro ⟨c, h₁, h₂⟩
        exact h₁.trans h₂.symm
    rw [he]
    exact MeasurableSet.iUnion fun c =>
      (hf (measurableSet_singleton c)).prod (hg (measurableSet_singleton c))
  change ∀ᵐ z ∂conditionalProduct μ ν f g, f z.1 = g z.2
  rw [conditionalProduct, ae_sum_iff]
  intro c
  apply ae_smul_measure
  rw [ae_prod_iff_ae_ae hm]
  filter_upwards [ae_restrict_mem (μ := μ) (hf (measurableSet_singleton c))] with x hx
  filter_upwards [ae_restrict_mem (μ := ν) (hg (measurableSet_singleton c))] with y hy
  exact hx.trans hy.symm

/-- Two finite measures have a coupling concentrated on pairs agreeing on a countable
separator if and only if their separator pushforwards are equal. -/
theorem exists_coupling_iff_map_eq_of_countable (μ : Measure α) (ν : Measure β)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {f : α → γ} {g : β → γ}
    (hf : Measurable f) (hg : Measurable g) :
    (∃ ρ : Measure (α × β), ρ.map Prod.fst = μ ∧ ρ.map Prod.snd = ν ∧
      (fun z : α × β => f z.1) =ᵐ[ρ] (fun z => g z.2)) ↔ μ.map f = ν.map g := by
  constructor
  · rintro ⟨ρ, hμ, hν, hρ⟩
    rw [← hμ, ← hν, map_map hf measurable_fst, map_map hg measurable_snd]
    exact map_congr hρ
  · intro h
    exact ⟨conditionalProduct μ ν f g, map_fst_conditionalProduct μ ν hf hg h,
      map_snd_conditionalProduct μ ν hf hg h, ae_eq_conditionalProduct μ ν hf hg⟩

end

end MeasureTheory.Measure
