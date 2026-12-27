/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.MeasureTheory.Measure.Coupling
public import Mathlib.Probability.Kernel.Disintegration.StandardBorel

import Mathlib.Probability.Kernel.Composition.Lemmas

/-!
# The Gluing Lemma for couplings

This file constructs the glued three-marginal measure of two compatible couplings `π₁₂` on `α × β`
and `π₂₃` on `β × γ` with matching `β`-marginal (`π₁₂.snd = π₂₃.fst`), and proves the Gluing Lemma
(Villani Chapter 1; Ambrosio–Gigli–Savaré Lemma 5.3.2 up to coordinate relabelling).

## Construction

Given `π₁₂ : Measure (α × β)` and a finite measure `π₂₃ : Measure (β × γ)` where `γ` is a nonempty
standard Borel space, Mathlib's disintegration theorem (`MeasureTheory.Measure.condKernel`) gives a
Markov kernel `π₂₃.condKernel : Kernel β γ` satisfying `π₂₃.fst ⊗ₘ π₂₃.condKernel = π₂₃`.
Pulling `π₂₃.condKernel` back to `α × β` via `Kernel.prodMkLeft α`, forming the composition-product
`π₁₂ ⊗ₘ Kernel.prodMkLeft α π₂₃.condKernel` on `(α × β) × γ`, and reassociating along
`MeasurableEquiv.prodAssoc` yields the explicit glued measure on `α × β × γ`.

This one-sided disintegration construction only requires `StandardBorelSpace γ` (strictly weaker
than requiring all three spaces to be standard Borel, while automatically applying whenever all
three are standard Borel).

## Main definitions

* `MeasureTheory.Measure.gluingMeasure π₁₂ π₂₃`: The glued measure on `α × β × γ`.

## Main results

* `MeasureTheory.Measure.gluingMeasure.instIsFiniteMeasure`: The glued measure is finite whenever
  `π₁₂` and `π₂₃` are finite.
* `MeasureTheory.Measure.gluingMeasure.instIsProbabilityMeasure`: The glued measure is a
  probability measure whenever `π₁₂` is a probability measure and `π₂₃` is finite.
* `MeasureTheory.Measure.gluingMeasure_map_fst_snd`: The `(1, 2)`-marginal equals `π₁₂`.
* `MeasureTheory.Measure.gluingMeasure_snd`: The `(2, 3)`-marginal equals `π₂₃` when
  `π₁₂.snd = π₂₃.fst`.
* `MeasureTheory.Measure.gluingMeasure_map_fst_thd_isCoupling`: The `(1, 3)`-marginal is a coupling
  of `μ` and `ξ`.
* `MeasureTheory.Measure.exists_gluing_of_isFiniteMeasure`: The Gluing Lemma for finite measures.
* `MeasureTheory.Measure.exists_gluing`: The Gluing Lemma for probability measures.
* `MeasureTheory.ProbabilityMeasure.exists_gluing`: The `ProbabilityMeasure`-typed Gluing Lemma.

## References

* {cite "villani2009"}[C. Villani, _Optimal Transport: Old and New_], Chapter 1 (Gluing Lemma)
* {cite "ags2008"}[L. Ambrosio, N. Gigli, G. Savaré, _Gradient Flows_], Lemma 5.3.2
  (stated along the first coordinate; equivalent up to coordinate relabelling)
* {cite "kallenberg2021"}[O. Kallenberg, _Foundations of Modern Probability_], Chapters 3 and 8
  (disintegration and conditional independence)
-/

@[expose] public section

open ProbabilityTheory

namespace MeasureTheory

section MeasureGluing

namespace Measure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

section Construction

variable [StandardBorelSpace γ] [Nonempty γ]

/-- The glued measure on `α × β × γ` built from `π₁₂ : Measure (α × β)` and `π₂₃ : Measure (β × γ)`
by disintegrating `π₂₃` along its first marginal and composing with `π₁₂`. -/
noncomputable def gluingMeasure
    (π₁₂ : Measure (α × β)) (π₂₃ : Measure (β × γ)) [IsFiniteMeasure π₂₃] :
    Measure (α × β × γ) :=
  (π₁₂ ⊗ₘ Kernel.prodMkLeft α π₂₃.condKernel).map MeasurableEquiv.prodAssoc

/-- The glued measure of two finite measures `π₁₂` and `π₂₃` is a finite measure. -/
instance gluingMeasure.instIsFiniteMeasure
    (π₁₂ : Measure (α × β)) (π₂₃ : Measure (β × γ))
    [IsFiniteMeasure π₁₂] [IsFiniteMeasure π₂₃] :
    IsFiniteMeasure (gluingMeasure π₁₂ π₂₃) := by
  unfold gluingMeasure
  infer_instance

/-- The glued measure of a probability measure `π₁₂` and a finite measure `π₂₃` is a probability
measure. -/
instance gluingMeasure.instIsProbabilityMeasure
    (π₁₂ : Measure (α × β)) (π₂₃ : Measure (β × γ))
    [IsProbabilityMeasure π₁₂] [IsFiniteMeasure π₂₃] :
    IsProbabilityMeasure (gluingMeasure π₁₂ π₂₃) := by
  unfold gluingMeasure
  infer_instance

/-- The `(1, 2)`-marginal of `gluingMeasure π₁₂ π₂₃` equals `π₁₂`. -/
@[simp]
lemma gluingMeasure_map_fst_snd
    (π₁₂ : Measure (α × β)) (π₂₃ : Measure (β × γ))
    [SFinite π₁₂] [IsFiniteMeasure π₂₃] :
    (gluingMeasure π₁₂ π₂₃).map (fun x : α × β × γ ↦ (x.1, x.2.1)) = π₁₂ := by
  rw [gluingMeasure, Measure.map_map (by fun_prop) (by fun_prop)]
  exact Measure.fst_compProd π₁₂ (Kernel.prodMkLeft α π₂₃.condKernel)

/-- If `π₁₂.snd = π₂₃.fst`, then the `(2, 3)`-marginal of `gluingMeasure π₁₂ π₂₃` equals `π₂₃`. -/
lemma gluingMeasure_snd
    (π₁₂ : Measure (α × β)) (π₂₃ : Measure (β × γ))
    [SFinite π₁₂] [IsFiniteMeasure π₂₃] (h : π₁₂.snd = π₂₃.fst) :
    (gluingMeasure π₁₂ π₂₃).snd = π₂₃ := by
  calc (gluingMeasure π₁₂ π₂₃).snd
      = (π₁₂ ⊗ₘ Kernel.prodMkLeft α π₂₃.condKernel).map (Prod.map Prod.snd id) := by
        rw [Measure.snd, gluingMeasure,
          Measure.map_map measurable_snd MeasurableEquiv.prodAssoc.measurable]
        rfl
    _ = π₁₂.snd ⊗ₘ π₂₃.condKernel :=
        map_prodMap_id_compProd_comap measurable_snd
    _ = π₂₃.fst ⊗ₘ π₂₃.condKernel := congrArg (· ⊗ₘ π₂₃.condKernel) h
    _ = π₂₃ := π₂₃.disintegrate π₂₃.condKernel

/-- If `π₁₂` is a coupling of `μ` and `ν` and `π₂₃` is a coupling of `ν` and `ξ`, then the
`(1, 3)`-marginal of `gluingMeasure π₁₂ π₂₃` is a coupling of `μ` and `ξ`. -/
lemma gluingMeasure_map_fst_thd_isCoupling
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ}
    {π₁₂ : Measure (α × β)} {π₂₃ : Measure (β × γ)}
    [SFinite π₁₂] [IsFiniteMeasure π₂₃]
    (h₁₂ : π₁₂.IsCoupling μ ν) (h₂₃ : π₂₃.IsCoupling ν ξ) :
    ((gluingMeasure π₁₂ π₂₃).map (fun x : α × β × γ ↦ (x.1, x.2.2))).IsCoupling μ ξ where
  fst_eq := by
    calc ((gluingMeasure π₁₂ π₂₃).map (fun x : α × β × γ ↦ (x.1, x.2.2))).fst
        = (gluingMeasure π₁₂ π₂₃).map (fun x : α × β × γ ↦ x.1) :=
          Measure.fst_map_prodMk (by fun_prop) (by fun_prop)
      _ = ((gluingMeasure π₁₂ π₂₃).map (fun x : α × β × γ ↦ (x.1, x.2.1))).fst :=
          (Measure.fst_map_prodMk (by fun_prop) (by fun_prop)).symm
      _ = π₁₂.fst := by rw [gluingMeasure_map_fst_snd]
      _ = μ := h₁₂.fst_eq
  snd_eq := by
    calc ((gluingMeasure π₁₂ π₂₃).map (fun x : α × β × γ ↦ (x.1, x.2.2))).snd
        = (gluingMeasure π₁₂ π₂₃).map (fun x : α × β × γ ↦ x.2.2) :=
          Measure.snd_map_prodMk (by fun_prop) (by fun_prop)
      _ = (gluingMeasure π₁₂ π₂₃).snd.snd := by
          rw [Measure.snd, Measure.snd, Measure.map_map measurable_snd measurable_snd]
          rfl
      _ = π₂₃.snd := by
          rw [gluingMeasure_snd π₁₂ π₂₃ (h₁₂.snd_eq.trans h₂₃.fst_eq.symm)]
      _ = ξ := h₂₃.snd_eq

end Construction

/-- *Gluing Lemma for finite measures*: given couplings `π₁₂` of `μ` and `ν` and `π₂₃` of `ν`
and `ξ` where `ν` is finite and `γ` is standard Borel, there exists a finite measure `ρ` on
`α × β × γ` with `(1, 2)`-marginal `π₁₂`, `(2, 3)`-marginal `π₂₃`, and `(1, 3)`-marginal coupling
`μ` and `ξ`. -/
theorem exists_gluing_of_isFiniteMeasure
    [StandardBorelSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ} [IsFiniteMeasure ν]
    {π₁₂ : Measure (α × β)} {π₂₃ : Measure (β × γ)}
    (h₁₂ : π₁₂.IsCoupling μ ν) (h₂₃ : π₂₃.IsCoupling ν ξ) :
    ∃ ρ : Measure (α × β × γ),
      IsFiniteMeasure ρ ∧
      ρ.map (fun x : α × β × γ ↦ (x.1, x.2.1)) = π₁₂ ∧
      ρ.snd = π₂₃ ∧
      (ρ.map (fun x : α × β × γ ↦ (x.1, x.2.2))).IsCoupling μ ξ := by
  have : IsFiniteMeasure π₁₂ := h₁₂.isFiniteMeasure_of_snd
  have : IsFiniteMeasure π₂₃ := h₂₃.isFiniteMeasure
  by_cases hγ : Nonempty γ
  · exact ⟨gluingMeasure π₁₂ π₂₃,
      gluingMeasure.instIsFiniteMeasure π₁₂ π₂₃,
      gluingMeasure_map_fst_snd π₁₂ π₂₃,
      gluingMeasure_snd π₁₂ π₂₃ (h₁₂.snd_eq.trans h₂₃.fst_eq.symm),
      gluingMeasure_map_fst_thd_isCoupling h₁₂ h₂₃⟩
  · rw [not_nonempty_iff] at hγ
    have hπ₂₃ : π₂₃ = 0 := Measure.eq_zero_of_isEmpty _
    have hν : ν = 0 := by rw [← h₂₃.fst_eq, hπ₂₃, Measure.fst_zero]
    have hπ₁₂ : π₁₂ = 0 := by
      rw [← Measure.measure_univ_eq_zero, ← Measure.snd_univ, h₁₂.snd_eq, hν, FunLike.coe_zero,
        Pi.zero_apply]
    have hμ : μ = 0 := by rw [← h₁₂.fst_eq, hπ₁₂, Measure.fst_zero]
    have hξ : ξ = 0 := Measure.eq_zero_of_isEmpty _
    exact ⟨0, inferInstance, by simp [hπ₁₂], by simp [hπ₂₃],
      ⟨by simp [hμ], by simp [hξ]⟩⟩

/-- *Gluing Lemma* (Villani Chapter 1; Ambrosio–Gigli–Savaré Lemma 5.3.2 up to coordinate
relabelling): given couplings `π₁₂` of `μ` and `ν` and `π₂₃` of `ν` and `ξ` where `ν` is a
probability measure and `γ` is standard Borel, there exists a probability measure `ρ` on
`α × β × γ` whose `(1, 2)`-marginal is `π₁₂`, whose `(2, 3)`-marginal is `π₂₃`, and whose
`(1, 3)`-marginal is a coupling of `μ` and `ξ`. -/
theorem exists_gluing
    [StandardBorelSpace γ]
    {μ : Measure α} {ν : Measure β} {ξ : Measure γ} [IsProbabilityMeasure ν]
    {π₁₂ : Measure (α × β)} {π₂₃ : Measure (β × γ)}
    (h₁₂ : π₁₂.IsCoupling μ ν) (h₂₃ : π₂₃.IsCoupling ν ξ) :
    ∃ ρ : Measure (α × β × γ),
      IsProbabilityMeasure ρ ∧
      ρ.map (fun x : α × β × γ ↦ (x.1, x.2.1)) = π₁₂ ∧
      ρ.snd = π₂₃ ∧
      (ρ.map (fun x : α × β × γ ↦ (x.1, x.2.2))).IsCoupling μ ξ := by
  have : IsProbabilityMeasure π₁₂ := h₁₂.isProbabilityMeasure_of_snd
  have : IsProbabilityMeasure π₂₃ := h₂₃.isProbabilityMeasure
  have : Nonempty γ := nonempty_of_isProbabilityMeasure π₂₃.snd
  exact ⟨gluingMeasure π₁₂ π₂₃,
    gluingMeasure.instIsProbabilityMeasure π₁₂ π₂₃,
    gluingMeasure_map_fst_snd π₁₂ π₂₃,
    gluingMeasure_snd π₁₂ π₂₃ (h₁₂.snd_eq.trans h₂₃.fst_eq.symm),
    gluingMeasure_map_fst_thd_isCoupling h₁₂ h₂₃⟩

end Measure

end MeasureGluing

section ProbabilityMeasureGluing

namespace ProbabilityMeasure

variable {α β γ : Type*} [MeasurableSpace α] [MeasurableSpace β] [MeasurableSpace γ]

/-- *Gluing Lemma* for `ProbabilityMeasure` couplings: given `π₁₂ ∈ couplings μ ν` and
`π₂₃ ∈ couplings ν ξ` where `γ` is standard Borel, there exists `ρ : ProbabilityMeasure (α × β × γ)`
with `(1, 2)`-marginal `π₁₂`, `(2, 3)`-marginal `π₂₃`, and `(1, 3)`-marginal in `couplings μ ξ`. -/
lemma exists_gluing
    [StandardBorelSpace γ]
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} {ξ : ProbabilityMeasure γ}
    {π₁₂ : ProbabilityMeasure (α × β)} {π₂₃ : ProbabilityMeasure (β × γ)}
    (h₁₂ : π₁₂ ∈ ProbabilityMeasure.couplings μ ν)
    (h₂₃ : π₂₃ ∈ ProbabilityMeasure.couplings ν ξ) :
    ∃ ρ : ProbabilityMeasure (α × β × γ),
      ρ.map (fun x : α × β × γ ↦ (x.1, x.2.1)) = π₁₂ ∧
      ρ.map Prod.snd = π₂₃ ∧
      ρ.map (fun x : α × β × γ ↦ (x.1, x.2.2)) ∈ ProbabilityMeasure.couplings μ ξ := by
  obtain ⟨ρ, hρ, h1, h2, h3⟩ := Measure.exists_gluing h₁₂ h₂₃
  exact ⟨⟨ρ, hρ⟩, toMeasure_injective h1, toMeasure_injective h2, h3⟩

end ProbabilityMeasure

end ProbabilityMeasureGluing

end MeasureTheory
