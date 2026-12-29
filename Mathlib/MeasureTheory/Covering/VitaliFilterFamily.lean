/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Covering.AECoveringOn
public import Mathlib.MeasureTheory.Measure.Typeclasses.SFinite

/-!
# Vitali filter families

Let `X` be a topological space with a measure `μ`.
A *Vitali filter family* `v : VitaliFilterFamily μ`
is a family of filters `v.filterAt x` on `Set X`,
one for each `x : X`, such that

- the sets `t` are measurable and shrink to `x` along `v.filterAt x`;
- if `P x t` holds frequently along `v.filterAt x` for every `x ∈ s`,
  then one can cover almost all points of `s` by a countable family of pairwise disjoint sets `t i`
  such that each `t i` satisfies `P x (t i)` for some `x ∈ s`.

Covering theorems, e.g., the Vitali covering theorem and the Besicovitch covering theorem,
provide examples of Vitali filter families.
These families make it possible to formulate general theorems about differentiation of measures.

## Main definitions

* `VitaliFilterFamily μ`: the structure described above.
* `VitaliFilterFamily.IsFineSubfamilyOn`: the assumption of the covering property,
  relaxed to almost every `x ∈ s`, see `VitaliFilterFamily.exists_aeCoveringOn`.
* `VitaliFilterFamily.AENeBot`: a typeclass saying that `v.filterAt x ≠ ⊥` for a.e. `x`.
* `VitaliFilterFamily.ofAbsolutelyContinuous`: a Vitali filter family for `μ`
  is a Vitali filter family for any measure `ν ≪ μ`.
* `VitaliFilterFamily.ofLE`: we can replace the filters `v.filterAt x` with smaller filters.
* `VitaliFilterFamily.iSupOfCountableOfIsClosed`, `VitaliFilterFamily.iSupOfMonotoneOfIsClosed`,
  `VitaliFilterFamily.iSupOfAntitoneOfIsClosed`:
  the supremum of a countable, monotone, or antitone collection of Vitali filter families
  that consist of closed sets.

## Implementation notes

### Trivial filters

We do not require that the filters `v.filterAt x` are nontrivial.
Without this requirement, we can define a family
even if we do not know whether it is nontrivial at a given point.
E.g., the family given by the Vitali covering theorem can be defined for any locally finite measure,
but its filter at `x` is nontrivial only if the measure is doubling at arbitrarily small scales
near `x`.
Also, `VitaliFilterFamily.ofLE` needs no extra assumptions.

Most theorems about differentiation of measures are true without this assumption,
though they say nothing about the points where the filter is trivial.
The theorems that need nontrivial filters assume `[v.AENeBot]` instead.

### Relation to `VitaliFamily`

The structure `VitaliFamily` is an older formalization of the same notion for metric spaces.
Instead of filters, it uses sets of sets `v.setsAt x`,
and it says that a family of sets is fine at `x`
if it includes subsets of arbitrarily small balls centered at `x`.
It requires that all the sets in the family have nonempty interiors
and that `v.setsAt x` contains arbitrarily small sets.

If the space is second countable, then each `VitaliFamily` defines a `VitaliFilterFamily`,
see `VitaliFamily.toVitaliFilterFamily`.
Filters are more flexible: e.g., the supremum of filters in `iSupOfMonotoneOfIsClosed`
does not have to be of the form `(𝓝 x).smallSets ⊓ 𝓟 (setsAt x)`.

## References

* {cite "HayesPauc1955"}[C. A. Hayes and C. Y. Pauc,
  Full individual and class differentiation theorems
  in their relations to halo and Vitali properties]
  studies differentiation of measures along nets of sets in an abstract setting without a topology.
  In our definition, the covering sets are pairwise disjoint,
  and we use the topology on `X` to say that the sets shrink to a point.
-/

@[expose] public noncomputable section

open MeasureTheory Set Filter
open scoped ENNReal Function Topology

universe u
variable {X : Type u}

variable [TopologicalSpace X]

/-- A family of filters `v.filterAt x` on `Set X` that satisfies the conclusion
of the Vitali covering theorem.

We require that the sets `t` are measurable and shrink to `x` along `v.filterAt x`,
and that the following covering property holds.
Let `s` be a (possibly non-measurable) set.
Suppose that for each `x ∈ s`, a predicate `P x` holds frequently along `v.filterAt x`.
Then we can cover almost all points of `s`
by a countable family of pairwise disjoint measurable sets `t i`
such that each `t i` satisfies `P x (t i)` for some `x ∈ s`.

The filters are allowed to be trivial, see `VitaliFilterFamily.AENeBot`.

This is a generalization of `VitaliFamily`, see `VitaliFamily.toVitaliFilterFamily`. -/
structure VitaliFilterFamily {m : MeasurableSpace X} (μ : Measure X) where
  /-- The filter of sets of the family that shrink to a given point. -/
  filterAt : X → Filter (Set X)
  /-- The sets of the family are measurable. -/
  eventually_filterAt_measurableSet (x : X) : ∀ᶠ s in filterAt x, MeasurableSet s
  /-- The sets of the family shrink to `x` along `filterAt x`. -/
  le_smallSets (x : X) : filterAt x ≤ (𝓝 x).smallSets
  /-- The covering property. Use `VitaliFilterFamily.exists_aeCoveringOn` instead. -/
  exists_aeCoveringOn' (P : X → Set X → Prop) (s : Set X)
    (frequently_filterAt : ∀ x ∈ s, ∃ᶠ t in filterAt x, P x t) :
    ∃ (ι : Type u) (f : μ.AECoveringOn ι s), ∀ i, ∃ x ∈ s, P x (f.covering i)

namespace VitaliFilterFamily

variable {m : MeasurableSpace X} {μ : Measure X}

/-- A typeclass saying that the filters `v.filterAt x` are nontrivial for a.e. `x`.

Most facts about differentiation of measures along a Vitali filter family are true without this
assumption, but they say nothing about the points `x` such that `v.filterAt x = ⊥`. -/
protected class AENeBot (v : VitaliFilterFamily μ) : Prop where
  ae_neBot_filterAt (v) : ∀ᵐ x ∂μ, (v.filterAt x).NeBot

export AENeBot (ae_neBot_filterAt)

instance (priority := low) (v : VitaliFilterFamily μ) [∀ x, (v.filterAt x).NeBot] : v.AENeBot where
  ae_neBot_filterAt := .of_forall inferInstance

/-- We say that sets satisfying `P x t` form a *fine subfamily* of a Vitali filter family `v`
on a set `s`, if for almost every `x ∈ s`, `P x t` holds frequently along `v.filterAt x`.

Then `VitaliFilterFamily.exists_aeCoveringOn` allows us to cover almost all points of `s`
by countably many pairwise disjoint sets of this subfamily. -/
def IsFineSubfamilyOn (v : VitaliFilterFamily μ) (P : X → Set X → Prop) (s : Set X) : Prop :=
  ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ t in v.filterAt x, P x t

theorem IsFineSubfamilyOn.of_forall {v : VitaliFilterFamily μ} {s : Set X} {P : X → Set X → Prop}
    (h : ∀ x ∈ s, ∃ᶠ t in v.filterAt x, P x t) : v.IsFineSubfamilyOn P s :=
  Filter.Eventually.of_forall h

/-- The main property of a Vitali filter family: if `P x t` holds frequently along `v.filterAt x`
for almost every `x ∈ s`, then one can cover almost all points of `s`
by countably many pairwise disjoint measurable sets such that each set `t` satisfies `P x t`
for some `x ∈ s`. -/
theorem exists_aeCoveringOn {v : VitaliFilterFamily μ} {s : Set X} {P : X → Set X → Prop}
    (hP : v.IsFineSubfamilyOn P s) :
    ∃ (ι : Type u) (f : μ.AECoveringOn ι s) (basePt : ι → X), (∀ i, basePt i ∈ s) ∧
      ∀ i, P (basePt i) (f.covering i) := by
  set s' := s ∩ {x | ∃ᶠ t in v.filterAt x, P x t}
  rcases v.exists_aeCoveringOn' (fun x t ↦ P x t) s' (fun x hx ↦ hx.2) with ⟨ι, f, hf⟩
  choose basePt hmem hP' using hf
  refine ⟨ι, f.toAESubset s ?_, basePt, fun i ↦ (hmem i).left, hP'⟩
  filter_upwards [hP]
  simp +contextual [s']

theorem eventually_filterAt_subset_of_nhds (v : VitaliFilterFamily μ) {x : X} {s : Set X}
    (hx : s ∈ 𝓝 x) :
    ∀ᶠ t in v.filterAt x, t ⊆ s :=
  (eventually_smallSets_subset.2 hx).filter_mono <| v.le_smallSets x

/-- Let `v` be a Vitali filter family for a measure `μ`.
Given a neighborhood `U x` of each point `x`, countably many of these neighborhoods
cover almost every point `y` such that the filter `v.filterAt y` is nontrivial.

See also `exists_countable_ae_mem_biUnion_nhds` for a version assuming `[v.AENeBot]`. -/
theorem exists_countable_ae_neBot_imp_mem_biUnion_nhds (v : VitaliFilterFamily μ) {U : X → Set X}
    (hU : ∀ x, U x ∈ 𝓝 x) :
    ∃ t : Set X, t.Countable ∧ ∀ᵐ y ∂μ, (v.filterAt y).NeBot → y ∈ ⋃ x ∈ t, U x := by
  have : v.IsFineSubfamilyOn (fun x t ↦ t ⊆ U x) {x | (v.filterAt x).NeBot} :=
    .of_forall fun x (_ : (v.filterAt x).NeBot) ↦
      (v.eventually_filterAt_subset_of_nhds (hU x)).frequently
  rcases v.exists_aeCoveringOn this with ⟨ι, f, basePt, -, hf⟩
  have := f.countable_index
  refine ⟨range basePt, countable_range basePt, ?_⟩
  filter_upwards [f.ae_subset_iUnion] with y hy hne
  rw [biUnion_range]
  exact iUnion_mono hf (hy hne)

/-- If `μ` admits a Vitali filter family with a.e. nontrivial filters,
then `X` is "almost Lindelöf" with respect to `μ`:
given a neighborhood `U x` of each point `x`, countably many of these neighborhoods
cover almost every point of the space.

See also `countable_cover_nhds` for a version
that covers the whole space, assuming that it is a Lindelöf space. -/
theorem exists_countable_ae_mem_biUnion_nhds (v : VitaliFilterFamily μ) [v.AENeBot] {U : X → Set X}
    (hU : ∀ x, U x ∈ 𝓝 x) : ∃ t : Set X, t.Countable ∧ ∀ᵐ y ∂μ, y ∈ ⋃ x ∈ t, U x := by
  rcases v.exists_countable_ae_neBot_imp_mem_biUnion_nhds hU with ⟨t, htc, ht⟩
  refine ⟨t, htc, ?_⟩
  filter_upwards [ht, v.ae_neBot_filterAt] with y hy hne using hy hne

/-- A Vitali filter family for a measure `μ` is also a Vitali filter family
for any measure `ν` absolutely continuous with respect to `μ`. -/
@[simps]
def ofAbsolutelyContinuous (v : VitaliFilterFamily μ) (ν : Measure X) (hν : ν ≪ μ) :
    VitaliFilterFamily ν where
  __ := v
  exists_aeCoveringOn' P s hP := by
    rcases v.exists_aeCoveringOn (.of_forall hP) with ⟨ι, f, basePt, hfs, hf⟩
    exact ⟨ι, f.ofAbsolutelyContinuous ν hν, fun x ↦ ⟨basePt x, hfs x, hf x⟩⟩

instance (v : VitaliFilterFamily μ) [v.AENeBot] (ν : Measure X) (hν : ν ≪ μ) :
    (v.ofAbsolutelyContinuous ν hν).AENeBot where
  ae_neBot_filterAt := hν.ae_le v.ae_neBot_filterAt

/-- If `v` is a Vitali filter family and `l x ≤ v.filterAt x` for all `x`,
then the filters `l x` form a Vitali filter family too. -/
@[simps]
def ofLE (v : VitaliFilterFamily μ) (l : X → Filter (Set X)) (h : ∀ x, l x ≤ v.filterAt x) :
    VitaliFilterFamily μ where
  filterAt := l
  eventually_filterAt_measurableSet x := (v.eventually_filterAt_measurableSet x).filter_mono (h x)
  le_smallSets x := (h x).trans (v.le_smallSets x)
  exists_aeCoveringOn' P s hP :=
    v.exists_aeCoveringOn' P s fun x hx ↦ (hP x hx).filter_mono (h x)

/-- A finite disjoint family `𝓕` of closed sets can be extended to a finite disjoint family
that covers a given set `s` up to a set of arbitrarily small measure.

More precisely, let `μ` be a finite measure,
let `v` be a Vitali filter family that consists of closed sets,
and let `P` be a predicate that holds frequently along `v.filterAt x` for all `x ∈ s`.
Then we can add finitely many closed measurable sets to `𝓕`
so that each new set `t` satisfies `P x t` for some `x ∈ s`, the new family is pairwise disjoint,
and it covers `s` up to a set of measure less than `ε`. -/
theorem exists_finite_superset_measure_sdiff_sUnion_lt [IsFiniteMeasure μ]
    (v : VitaliFilterFamily μ) (hv : ∀ x, ∀ᶠ t in v.filterAt x, IsClosed t)
    {P : X → Set X → Prop} {s : Set X} (hP : ∀ x ∈ s, ∃ᶠ t in v.filterAt x, P x t)
    {𝓕 : Set (Set X)} (hfin : 𝓕.Finite) (hd : 𝓕.PairwiseDisjoint id)
    (hc : ∀ t ∈ 𝓕, IsClosed t) {ε : ℝ≥0∞} (hε : ε ≠ 0) :
    ∃ 𝓖 ⊇ 𝓕, 𝓖.Finite ∧ 𝓖.PairwiseDisjoint id ∧
      (∀ t ∈ 𝓖 \ 𝓕, IsClosed t ∧ MeasurableSet t ∧ ∃ x ∈ s, P x t) ∧ μ (s \ ⋃₀ 𝓖) < ε := by
  have hclosed : IsClosed (⋃₀ 𝓕) := hfin.isClosed_sUnion hc
  obtain ⟨κ, f, hf⟩ := v.exists_aeCoveringOn'
    (fun x t ↦ P x t ∧ IsClosed t ∧ t ⊆ (⋃₀ 𝓕)ᶜ) (s \ ⋃₀ 𝓕) fun x hx ↦
      (hP x hx.1).and_eventually <| (hv x).and <|
        v.eventually_filterAt_subset_of_nhds <| hclosed.isOpen_compl.mem_nhds hx.2
  obtain ⟨t, ht⟩ := f.exists_finset_measure_sdiff_biUnion_lt (measure_ne_top _ _) hε
  refine ⟨𝓕 ∪ f.covering '' t, subset_union_left, hfin.union (t.finite_toSet.image _), ?_, ?_, ?_⟩
  · refine pairwiseDisjoint_union.2 ⟨hd, ?_, ?_⟩
    · rintro _ ⟨i, -, rfl⟩ _ ⟨j, -, rfl⟩ hij
      exact f.pairwise_disjoint (ne_of_apply_ne _ hij)
    · rintro a ha _ ⟨i, -, rfl⟩ -
      obtain ⟨x, -, -, -, hi⟩ := hf i
      exact (disjoint_compl_right.mono_right hi).mono_left (subset_sUnion_of_mem ha)
  · rintro _ ⟨ha | ⟨i, -, rfl⟩, ha'⟩
    · exact absurd ha ha'
    · obtain ⟨x, hx, hPx, hcl, -⟩ := hf i
      exact ⟨hcl, f.measurableSet_covering i, x, hx.1, hPx⟩
  · rwa [sUnion_union, sUnion_image, ← sdiff_sdiff]

/-- The covering property required by `VitaliFilterFamily.iSupOfCountableOfIsClosed`,
in the case of a finite measure. -/
private theorem exists_aeCoveringOn_iSup_of_isFiniteMeasure [IsFiniteMeasure μ]
    {ι : Type*} [Countable ι] (v : ι → VitaliFilterFamily μ)
    (hv : ∀ i x, ∀ᶠ t in (v i).filterAt x, IsClosed t) (P : X → Set X → Prop) (s : Set X)
    (hP : ∀ x ∈ s, ∃ᶠ t in ⨆ i, (v i).filterAt x, P x t) :
    ∃ (κ : Type u) (f : μ.AECoveringOn κ s), ∀ i, ∃ x ∈ s, P x (f.covering i) := by
  -- If `ι` is empty, then all the filters are trivial, hence `s = ∅`.
  rcases isEmpty_or_nonempty ι with hι | hι
  · obtain rfl : s = ∅ := eq_empty_of_forall_notMem fun x hx ↦ by simpa using hP x hx
    exact ⟨_, .ofSets ∅ countable_empty (by simp) (by simp) (by rw [sUnion_empty]),
      fun i ↦ i.property.elim⟩
  -- Let `S i` be the set of points `x ∈ s` such that `P x` holds frequently along the `i`th family.
  set S : ι → Set X := fun i ↦ {x ∈ s | ∃ᶠ t in (v i).filterAt x, P x t}
  have hS : s ⊆ ⋃ i, S i := fun x hx ↦ by
    simpa [S, hx, frequently_iSup] using hP x hx
  -- Enumerate all pairs `(i, m)`. We build an increasing sequence of finite disjoint families
  -- so that the `(n + 1)`st family covers `S i` up to a set of measure at most `1 / (m + 1)`,
  -- where `(i, m)` is the `n`th pair.
  obtain ⟨e, he⟩ := exists_surjective_nat (ι × ℕ)
  let Good : Set (Set X) → Prop := fun 𝓕 ↦ 𝓕.Finite ∧ 𝓕.PairwiseDisjoint id ∧
    ∀ t ∈ 𝓕, IsClosed t ∧ MeasurableSet t ∧ ∃ x ∈ s, P x t
  have step (n : ℕ) (𝓕 : {𝓕 // Good 𝓕}) : ∃ 𝓖 : {𝓖 // Good 𝓖}, 𝓕.val ⊆ 𝓖.val ∧
      μ (S (e n).1 \ ⋃₀ 𝓖.val) < ((e n).2 + 1 : ℝ≥0∞)⁻¹ := by
    obtain ⟨𝓕, hfin, hd, h𝓕⟩ := 𝓕
    obtain ⟨𝓖, hsub, hfin', hd', h𝓖, hlt⟩ :=
      (v (e n).1).exists_finite_superset_measure_sdiff_sUnion_lt (hv _) (s := S (e n).1)
        (fun x hx ↦ hx.2) hfin hd (fun t ht ↦ (h𝓕 t ht).1)
        (ε := ((e n).2 + 1 : ℝ≥0∞)⁻¹) (by simp)
    refine ⟨⟨𝓖, hfin', hd', fun t ht ↦ ?_⟩, hsub, hlt⟩
    by_cases ht' : t ∈ 𝓕
    · exact h𝓕 t ht'
    · obtain ⟨hcl, hm, x, hx, hPx⟩ := h𝓖 t ⟨ht, ht'⟩
      exact ⟨hcl, hm, x, hx.1, hPx⟩
  choose next hsub hlt using step
  let 𝓕 : ℕ → {𝓕 // Good 𝓕} := Nat.rec ⟨∅, by simp [Good]⟩ next
  have hmono : Monotone fun n ↦ (𝓕 n).val := monotone_nat_of_le_succ fun n ↦ hsub n (𝓕 n)
  have hmem : ∀ t ∈ ⋃ n, (𝓕 n).val, MeasurableSet t ∧ ∃ x ∈ s, P x t := fun t ht ↦
    let ⟨n, hn⟩ := mem_iUnion.1 ht
    ((𝓕 n).property.2.2 t hn).2
  suffices hcover : s ≤ᵐ[μ] ⋃₀ ⋃ n, (𝓕 n).val from
    ⟨_, .ofSets (⋃ n, (𝓕 n).val) (countable_iUnion fun n ↦ (𝓕 n).property.1.countable)
      ((pairwiseDisjoint_iUnion hmono.directed_le).2 fun n ↦ (𝓕 n).property.2.1)
      (fun t ht ↦ (hmem t ht).1) hcover, fun ⟨t, ht⟩ ↦ (hmem t ht).2⟩
  rw [ae_subset]
  refine measure_mono_null (sdiff_subset_sdiff_left hS) ?_
  rw [iUnion_sdiff, measure_iUnion_null_iff]
  intro i
  refine le_antisymm (ge_of_tendsto' ENNReal.tendsto_inv_nat_nhds_zero fun m ↦ ?_) zero_le
  obtain ⟨n, hn⟩ := he (i, m)
  have := hlt n (𝓕 n)
  rw [hn] at this
  calc
    μ (S i \ ⋃₀ ⋃ n, (𝓕 n).val) ≤ μ (S i \ ⋃₀ (𝓕 (n + 1)).val) := by
      gcongr
      exact subset_iUnion (fun n ↦ (𝓕 n).val) (n + 1)
    _ ≤ (m + 1 : ℝ≥0∞)⁻¹ := this.le
    _ ≤ (m : ℝ≥0∞)⁻¹ := by gcongr; exact le_self_add

/-- The pointwise supremum of a countable collection of Vitali filter families
that consist of closed sets is a Vitali filter family.

The measure is required to be s-finite (e.g., σ-finite), so that we can replace it
with an equivalent finite measure in the proof.
For a finite measure, we go over the families, visiting each of them infinitely many times.
Each time, we add finitely many closed sets that are disjoint from the sets chosen earlier
and cover the relevant part of the set up to a small error. -/
@[simps]
def iSupOfCountableOfIsClosed [SFinite μ] {ι : Type*} [Countable ι]
    (v : ι → VitaliFilterFamily μ)
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s) :
    VitaliFilterFamily μ where
  filterAt x := ⨆ i, (v i).filterAt x
  eventually_filterAt_measurableSet x := by simp [eventually_filterAt_measurableSet]
  le_smallSets := by simp [le_smallSets]
  exists_aeCoveringOn' P s hP := by
    obtain ⟨ν, _, hμν, hνμ⟩ := exists_isFiniteMeasure_absolutelyContinuous μ
    obtain ⟨κ, f, hf⟩ := exists_aeCoveringOn_iSup_of_isFiniteMeasure
      (fun i ↦ (v i).ofAbsolutelyContinuous ν hνμ) hv P s hP
    exact ⟨κ, f.ofAbsolutelyContinuous μ hμν, hf⟩

theorem AENeBot.iSupOfCountableOfIsClosed [SFinite μ] {ι : Type*} [Countable ι]
    {v : ι → VitaliFilterFamily μ} (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s)
    (i : ι) [(v i).AENeBot] : (VitaliFilterFamily.iSupOfCountableOfIsClosed v hv).AENeBot where
  ae_neBot_filterAt := (v i).ae_neBot_filterAt.mono fun x hx ↦
    hx.mono <| le_iSup (fun i ↦ (v i).filterAt x) i

instance [SFinite μ] {ι : Type*} [Countable ι] [Nonempty ι]
    (v : ι → VitaliFilterFamily μ) [∀ i, (v i).AENeBot]
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s) :
    (iSupOfCountableOfIsClosed v hv).AENeBot :=
  .iSupOfCountableOfIsClosed hv (Classical.arbitrary ι)

/-- The pointwise supremum of a monotone family of Vitali filter families
that consist of closed sets is a Vitali filter family.

The index type can be uncountable, but we require `atTop` to be countably generated,
so that the supremum can be taken along a sequence.
This assumption is satisfied, e.g., for a separable linear order with order topology
and for its subtypes such as `Set.Ioi a`.

See also `iSupOfAntitoneOfIsClosed` for a version about antitone families
and `iSupOfCountableOfIsClosed` for a version about countable families. -/
@[simps]
def iSupOfMonotoneOfIsClosed [SFinite μ] {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] (v : ι → VitaliFilterFamily μ)
    (hmono : ∀ x, Monotone fun i ↦ (v i).filterAt x)
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s) :
    VitaliFilterFamily μ where
  filterAt x := ⨆ i, (v i).filterAt x
  eventually_filterAt_measurableSet x := by simp [eventually_filterAt_measurableSet]
  le_smallSets := by simp [le_smallSets]
  exists_aeCoveringOn' P s hP := by
    rcases isEmpty_or_nonempty ι with hι | hι
    · exact (iSupOfCountableOfIsClosed v hv).exists_aeCoveringOn' P s hP
    obtain ⟨u, hu⟩ := exists_seq_tendsto (atTop : Filter ι)
    refine (iSupOfCountableOfIsClosed (v ∘ u) fun n ↦ hv (u n)).exists_aeCoveringOn' P s
      fun x hx ↦ ?_
    simpa only [iSupOfCountableOfIsClosed_filterAt, Function.comp_apply,
      (hmono x).iSup_comp_tendsto_atTop hu] using hP x hx

theorem AENeBot.iSupOfMonotoneOfIsClosed [SFinite μ] {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated]
    {v : ι → VitaliFilterFamily μ} (hmono : ∀ x, Monotone fun i ↦ (v i).filterAt x)
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s)
    (i : ι) [(v i).AENeBot] : (VitaliFilterFamily.iSupOfMonotoneOfIsClosed v hmono hv).AENeBot where
  ae_neBot_filterAt := (v i).ae_neBot_filterAt.mono fun x hx ↦
    hx.mono <| le_iSup (fun i ↦ (v i).filterAt x) i

instance [SFinite μ] {ι : Type*} [Preorder ι] [IsDirectedOrder ι]
    [(atTop : Filter ι).IsCountablyGenerated] [Nonempty ι]
    (v : ι → VitaliFilterFamily μ) [∀ i, (v i).AENeBot]
    (hmono : ∀ x, Monotone fun i ↦ (v i).filterAt x)
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s) :
    (iSupOfMonotoneOfIsClosed v hmono hv).AENeBot :=
  .iSupOfMonotoneOfIsClosed hmono hv (Classical.arbitrary ι)

/-- The pointwise supremum of an antitone family of Vitali filter families
that consist of closed sets is a Vitali filter family.

The index type can be uncountable, but we require `atBot` to be countably generated,
so that the supremum can be taken along a sequence.
This assumption is satisfied, e.g., for a separable linear order with order topology
and for its subtypes such as `Set.Ioi a`.

See also `iSupOfMonotoneOfIsClosed` for a version about monotone families
and `iSupOfCountableOfIsClosed` for a version about countable families. -/
@[simps]
def iSupOfAntitoneOfIsClosed [SFinite μ] {ι : Type*} [Preorder ι] [IsCodirectedOrder ι]
    [(atBot : Filter ι).IsCountablyGenerated] (v : ι → VitaliFilterFamily μ)
    (hanti : ∀ x, Antitone fun i ↦ (v i).filterAt x)
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s) :
    VitaliFilterFamily μ where
  __ := iSupOfMonotoneOfIsClosed (ι := ιᵒᵈ) (fun i ↦ v (OrderDual.ofDual i))
    (fun x ↦ (hanti x).dual_left) fun i ↦ hv (OrderDual.ofDual i)
  filterAt x := ⨆ i, (v i).filterAt x

theorem AENeBot.iSupOfAntitoneOfIsClosed [SFinite μ] {ι : Type*} [Preorder ι] [IsCodirectedOrder ι]
    [(atBot : Filter ι).IsCountablyGenerated]
    {v : ι → VitaliFilterFamily μ} (hanti : ∀ x, Antitone fun i ↦ (v i).filterAt x)
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s)
    (i : ι) [(v i).AENeBot] : (VitaliFilterFamily.iSupOfAntitoneOfIsClosed v hanti hv).AENeBot where
  ae_neBot_filterAt := (v i).ae_neBot_filterAt.mono fun x hx ↦
    hx.mono <| le_iSup (fun i ↦ (v i).filterAt x) i

instance [SFinite μ] {ι : Type*} [Preorder ι] [IsCodirectedOrder ι]
    [(atBot : Filter ι).IsCountablyGenerated] [Nonempty ι]
    (v : ι → VitaliFilterFamily μ) [∀ i, (v i).AENeBot]
    (hanti : ∀ x, Antitone fun i ↦ (v i).filterAt x)
    (hv : ∀ i, ∀ x, ∀ᶠ s in (v i).filterAt x, IsClosed s) :
    (iSupOfAntitoneOfIsClosed v hanti hv).AENeBot :=
  .iSupOfAntitoneOfIsClosed hanti hv (Classical.arbitrary ι)

end VitaliFilterFamily
