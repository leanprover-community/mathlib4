/-
Copyright (c) 2026 Shiran Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Shiran Yu
-/
module

public import Mathlib.MeasureTheory.Measure.FiniteMeasureProd
public import Mathlib.MeasureTheory.Measure.Prokhorov

/-!
# Couplings of measures and compactness of transport plans

This file defines couplings (transport plans) between two measures and establishes their basic
structural properties, tightness, weak closedness, and Prokhorov compactness.

## Main definitions

* `MeasureTheory.Measure.IsCoupling π μ ν`: Structure stating that `π : Measure (α × β)` has
  first marginal `μ` and second marginal `ν`, i.e. `π.fst = μ` and `π.snd = ν`.
* `MeasureTheory.Measure.couplings μ ν`: The set of all couplings of `μ` and `ν` as a subset of
  `Measure (α × β)`.
* `MeasureTheory.ProbabilityMeasure.couplings μ ν`: The set of all probability couplings of
  `μ : ProbabilityMeasure α` and `ν : ProbabilityMeasure β` as a subset of
  `ProbabilityMeasure (α × β)`.

## Main results

* `MeasureTheory.Measure.isTightMeasureSet_couplings_of_mem`: If `P` and `Q` are tight sets of
  measures, then the set of measures whose marginals lie in `P` and `Q` is tight (Villani,
  Lemma 4.4).
* `MeasureTheory.Measure.isTightMeasureSet_couplings`: On completely pseudometrizable
  second-countable Borel spaces, the set of couplings of two finite measures is tight.
* `MeasureTheory.ProbabilityMeasure.isClosed_couplings`: The set of probability couplings is
  weakly closed whenever the marginal spaces have outer approximations of closed sets.
* `MeasureTheory.ProbabilityMeasure.isCompact_couplings`: On Polish Borel spaces, the set of
  probability couplings `Π(μ, ν)` is compact in the weak topology.

## References

* {cite "kantorovich1942"}[L. V. Kantorovich, _On the translocation of masses_]
* {cite "prokhorov1956"}[Yu. V. Prokhorov, _Convergence of random processes and limit theorems in
  probability theory_]
* {cite "villani2009"}[C. Villani, _Optimal Transport: Old and New_], Lemma 4.4 and Theorem 4.1
* {cite "ags2008"}[L. Ambrosio, N. Gigli, G. Savaré, _Gradient Flows_], Lemma 5.2.2
-/

@[expose] public section

open TopologicalSpace

namespace MeasureTheory

section MeasureCouplings

namespace Measure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- A measure `π` on `α × β` is a coupling of `μ` and `ν` if its marginals are `μ` and `ν`. -/
structure IsCoupling (π : Measure (α × β)) (μ : Measure α) (ν : Measure β) : Prop where
  /-- The first marginal of `π` equals `μ`. -/
  fst_eq : π.fst = μ
  /-- The second marginal of `π` equals `ν`. -/
  snd_eq : π.snd = ν

/-- The set of all couplings of `μ` and `ν`. -/
def couplings (μ : Measure α) (ν : Measure β) : Set (Measure (α × β)) :=
  {π | π.IsCoupling μ ν}

@[simp]
lemma mem_couplings_iff {π : Measure (α × β)} {μ : Measure α} {ν : Measure β} :
    π ∈ Measure.couplings μ ν ↔ π.IsCoupling μ ν :=
  Iff.rfl

/-- The product measure `μ.prod ν` of two probability measures is a coupling of `μ` and `ν`. -/
lemma isCoupling_prod (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (μ.prod ν).IsCoupling μ ν :=
  ⟨Measure.fst_prod, Measure.snd_prod⟩

/-- Pushing forward a coupling of `μ` and `ν` by `Prod.swap` gives a coupling of `ν` and `μ`. -/
lemma IsCoupling.swap {π : Measure (α × β)} {μ : Measure α} {ν : Measure β}
    (h : π.IsCoupling μ ν) :
    (π.map Prod.swap).IsCoupling ν μ :=
  ⟨by rw [Measure.fst_map_swap, h.snd_eq], by rw [Measure.snd_map_swap, h.fst_eq]⟩

/-- A coupling whose first marginal is a probability measure is a probability measure. -/
lemma IsCoupling.isProbabilityMeasure {π : Measure (α × β)} {μ : Measure α} {ν : Measure β}
    [IsProbabilityMeasure μ] (h : π.IsCoupling μ ν) :
    IsProbabilityMeasure π :=
  ⟨by rw [← Measure.fst_univ, h.fst_eq, measure_univ]⟩

/-- A coupling whose second marginal is a probability measure is a probability measure. -/
lemma IsCoupling.isProbabilityMeasure_of_snd {π : Measure (α × β)} {μ : Measure α}
    {ν : Measure β} [IsProbabilityMeasure ν] (h : π.IsCoupling μ ν) :
    IsProbabilityMeasure π :=
  ⟨by rw [← Measure.snd_univ, h.snd_eq, measure_univ]⟩

/-- A coupling whose first marginal is a finite measure is a finite measure. -/
lemma IsCoupling.isFiniteMeasure {π : Measure (α × β)} {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure μ] (h : π.IsCoupling μ ν) :
    IsFiniteMeasure π :=
  ⟨by rw [← Measure.fst_univ, h.fst_eq]; exact measure_lt_top μ Set.univ⟩

/-- A coupling whose second marginal is a finite measure is a finite measure. -/
lemma IsCoupling.isFiniteMeasure_of_snd {π : Measure (α × β)} {μ : Measure α} {ν : Measure β}
    [IsFiniteMeasure ν] (h : π.IsCoupling μ ν) :
    IsFiniteMeasure π :=
  ⟨by rw [← Measure.snd_univ, h.snd_eq]; exact measure_lt_top ν Set.univ⟩

/-- The set of couplings of two probability measures is nonempty. -/
lemma couplings_nonempty (μ : Measure α) (ν : Measure β)
    [IsProbabilityMeasure μ] [IsProbabilityMeasure ν] :
    (Measure.couplings μ ν).Nonempty :=
  ⟨μ.prod ν, isCoupling_prod μ ν⟩

/-- *Villani Lemma 4.4*: If `P` and `Q` are tight sets of measures on `α` and `β`, then the set
of measures on `α × β` whose marginals lie in `P` and `Q` is tight. -/
lemma isTightMeasureSet_couplings_of_mem [TopologicalSpace α] [TopologicalSpace β]
    {P : Set (Measure α)} {Q : Set (Measure β)}
    (hP : IsTightMeasureSet P) (hQ : IsTightMeasureSet Q) :
    IsTightMeasureSet {π : Measure (α × β) | π.fst ∈ P ∧ π.snd ∈ Q} := by
  refine IsTightMeasureSet.prodMk ?_ ?_
  · exact hP.subset (by rintro _ ⟨π, hπ, rfl⟩; exact hπ.1)
  · exact hQ.subset (by rintro _ ⟨π, hπ, rfl⟩; exact hπ.2)

/-- If `{μ}` and `{ν}` are tight, then `Measure.couplings μ ν` is tight. -/
lemma isTightMeasureSet_couplings_of_tight [TopologicalSpace α] [TopologicalSpace β]
    {μ : Measure α} {ν : Measure β}
    (hμ : IsTightMeasureSet {μ}) (hν : IsTightMeasureSet {ν}) :
    IsTightMeasureSet (Measure.couplings μ ν) :=
  (isTightMeasureSet_couplings_of_mem hμ hν).subset fun _ hπ ↦ ⟨hπ.fst_eq, hπ.snd_eq⟩

/-- On completely pseudometrizable second-countable Borel spaces, the set of couplings of two
finite measures is tight. Note that if `μ Set.univ ≠ ν Set.univ`, the coupling set is empty and
tightness holds vacuously. -/
lemma isTightMeasureSet_couplings
    [TopologicalSpace α] [TopologicalSpace β]
    [IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α] [BorelSpace α]
    [IsCompletelyPseudoMetrizableSpace β] [SecondCountableTopology β] [BorelSpace β]
    (μ : Measure α) (ν : Measure β) [IsFiniteMeasure μ] [IsFiniteMeasure ν] :
    IsTightMeasureSet (Measure.couplings μ ν) :=
  isTightMeasureSet_couplings_of_tight isTightMeasureSet_singleton isTightMeasureSet_singleton

end Measure

end MeasureCouplings

section ProbabilityMeasureCouplings

namespace ProbabilityMeasure

variable {α β : Type*} [MeasurableSpace α] [MeasurableSpace β]

/-- The set of probability couplings of `μ : ProbabilityMeasure α` and
`ν : ProbabilityMeasure β`. -/
def couplings (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    Set (ProbabilityMeasure (α × β)) :=
  {π | (π : Measure (α × β)).IsCoupling μ ν}

@[simp]
lemma mem_couplings_iff {π : ProbabilityMeasure (α × β)}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} :
    π ∈ ProbabilityMeasure.couplings μ ν ↔ (π : Measure (α × β)).IsCoupling μ ν :=
  Iff.rfl

/-- A probability measure `π` on `α × β` is a coupling of `μ` and `ν` iff its pushforwards along
`Prod.fst` and `Prod.snd` equal `μ` and `ν`. -/
lemma mem_couplings_iff_map {π : ProbabilityMeasure (α × β)}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β} :
    π ∈ ProbabilityMeasure.couplings μ ν ↔ π.map Prod.fst = μ ∧ π.map Prod.snd = ν := by
  constructor
  · rintro ⟨h₁, h₂⟩
    exact ⟨toMeasure_injective h₁, toMeasure_injective h₂⟩
  · rintro ⟨h₁, h₂⟩
    exact ⟨congrArg toMeasure h₁, congrArg toMeasure h₂⟩

/-- The product probability measure `μ.prod ν` is a coupling of `μ` and `ν`. -/
lemma prod_mem_couplings (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    μ.prod ν ∈ ProbabilityMeasure.couplings μ ν := by
  rw [mem_couplings_iff_map]
  exact ⟨map_fst_prod μ ν, map_snd_prod μ ν⟩

/-- The set of probability couplings of `μ` and `ν` is nonempty. -/
lemma couplings_nonempty (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    (ProbabilityMeasure.couplings μ ν).Nonempty :=
  ⟨μ.prod ν, prod_mem_couplings μ ν⟩

/-- Swapping coordinates maps a probability coupling of `μ` and `ν` to one of `ν` and `μ`. -/
lemma swap_mem_couplings {π : ProbabilityMeasure (α × β)}
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
    (h : π ∈ ProbabilityMeasure.couplings μ ν) :
    π.map Prod.swap ∈ ProbabilityMeasure.couplings ν μ :=
  h.swap

/-- If `{μ}` and `{ν}` are tight, then the set of underlying measures of
`ProbabilityMeasure.couplings μ ν` is tight. -/
lemma isTightMeasureSet_couplings_of_tight [TopologicalSpace α] [TopologicalSpace β]
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
    (hμ : IsTightMeasureSet {(μ : Measure α)}) (hν : IsTightMeasureSet {(ν : Measure β)}) :
    IsTightMeasureSet
      {((π : ProbabilityMeasure (α × β)) : Measure (α × β)) |
        π ∈ ProbabilityMeasure.couplings μ ν} :=
  (Measure.isTightMeasureSet_couplings_of_tight hμ hν).subset
    (by rintro _ ⟨π, hπ, rfl⟩; exact hπ)

/-- On completely pseudometrizable second-countable Borel spaces, the set of probability
couplings of `μ` and `ν` is tight. -/
lemma isTightMeasureSet_couplings
    [TopologicalSpace α] [TopologicalSpace β]
    [IsCompletelyPseudoMetrizableSpace α] [SecondCountableTopology α] [BorelSpace α]
    [IsCompletelyPseudoMetrizableSpace β] [SecondCountableTopology β] [BorelSpace β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    IsTightMeasureSet
      {((π : ProbabilityMeasure (α × β)) : Measure (α × β)) |
        π ∈ ProbabilityMeasure.couplings μ ν} :=
  isTightMeasureSet_couplings_of_tight isTightMeasureSet_singleton isTightMeasureSet_singleton

/-- The set of probability couplings `ProbabilityMeasure.couplings μ ν` is closed in the weak
topology. -/
lemma isClosed_couplings
    [TopologicalSpace α] [TopologicalSpace β]
    [BorelSpace α] [BorelSpace β] [OpensMeasurableSpace (α × β)]
    [HasOuterApproxClosed α] [HasOuterApproxClosed β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    IsClosed (ProbabilityMeasure.couplings μ ν) := by
  have h_eq : ProbabilityMeasure.couplings μ ν =
      {π : ProbabilityMeasure (α × β) | π.map Prod.fst = μ} ∩
      {π : ProbabilityMeasure (α × β) | π.map Prod.snd = ν} := by
    ext π
    exact mem_couplings_iff_map
  rw [h_eq]
  exact (isClosed_eq (ProbabilityMeasure.continuous_map continuous_fst) continuous_const).inter
    (isClosed_eq (ProbabilityMeasure.continuous_map continuous_snd) continuous_const)

/-- By Prokhorov's theorem, if `{μ}` and `{ν}` are tight, then the weak closure of
`ProbabilityMeasure.couplings μ ν` is compact. -/
lemma isCompact_closure_couplings
    [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [BorelSpace (α × β)]
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
    (hμ : IsTightMeasureSet {(μ : Measure α)}) (hν : IsTightMeasureSet {(ν : Measure β)}) :
    IsCompact (closure (ProbabilityMeasure.couplings μ ν)) :=
  isCompact_closure_of_isTightMeasureSet (isTightMeasureSet_couplings_of_tight hμ hν)

/-- If `{μ}` and `{ν}` are tight, then `ProbabilityMeasure.couplings μ ν` is compact in the weak
topology. -/
lemma isCompact_couplings_of_tight
    [TopologicalSpace α] [TopologicalSpace β]
    [T2Space α] [T2Space β] [BorelSpace α] [BorelSpace β] [BorelSpace (α × β)]
    [HasOuterApproxClosed α] [HasOuterApproxClosed β]
    {μ : ProbabilityMeasure α} {ν : ProbabilityMeasure β}
    (hμ : IsTightMeasureSet {(μ : Measure α)}) (hν : IsTightMeasureSet {(ν : Measure β)}) :
    IsCompact (ProbabilityMeasure.couplings μ ν) := by
  rw [← (isClosed_couplings μ ν).closure_eq]
  exact isCompact_closure_couplings hμ hν

/-- On Polish Borel spaces, the set of probability couplings `ProbabilityMeasure.couplings μ ν` is
compact in the weak topology. This is the compactness step in Villani's Theorem 4.1 (via Lemma 4.4
and Prokhorov's theorem; see also Ambrosio–Gigli–Savaré Lemma 5.2.2). -/
theorem isCompact_couplings
    [TopologicalSpace α] [TopologicalSpace β]
    [PolishSpace α] [PolishSpace β] [BorelSpace α] [BorelSpace β]
    (μ : ProbabilityMeasure α) (ν : ProbabilityMeasure β) :
    IsCompact (ProbabilityMeasure.couplings μ ν) :=
  isCompact_couplings_of_tight isTightMeasureSet_singleton isTightMeasureSet_singleton

end ProbabilityMeasure

end ProbabilityMeasureCouplings

end MeasureTheory
