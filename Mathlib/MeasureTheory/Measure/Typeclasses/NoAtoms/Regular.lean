/-
Copyright (c) 2026 Leo Diedering. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Leo Diedering
-/
module

public import Mathlib.MeasureTheory.Measure.Support
public import Mathlib.MeasureTheory.Measure.Typeclasses.NoAtoms
public import Mathlib.MeasureTheory.Measure.Typeclasses.NullSingletonClass

/-!
# Measures without atoms on Hausdorff spaces

We study atoms of a measure `μ` on a topological space through the support of the restriction of
`μ` to the atom.

If `s` is an atom of finite measure, then any two points in the support of `μ.restrict s` cannot be
separated by disjoint neighborhoods, so in a Hausdorff space this support contains at most one
point. If moreover every measurable set of finite positive measure contains a Lindelöf set of
positive measure, then `s` is almost contained in this support. This holds for measures which are
inner regular with respect to compact sets, and for all measures on hereditarily Lindelöf spaces.

As a consequence, such a σ-finite measure on a Hausdorff space which vanishes on singletons has no
atoms.

## Main statements

* `MeasureTheory.NoAtoms.of_forall_exists_isLindelof`: a σ-finite measure on a Hausdorff space
  which vanishes on singletons has no atoms if every measurable set of finite positive measure
  contains a Lindelöf set of positive measure.
* `MeasureTheory.NoAtoms.of_innerRegularWRT_isLindelof`: a σ-finite measure on a Hausdorff space
  which is inner regular with respect to Lindelöf sets for measurable sets of finite measure and
  vanishes on singletons has no atoms.
* `MeasureTheory.NoAtoms.of_innerRegularCompactLTTop`: a σ-finite measure on a Hausdorff space
  which is inner regular with respect to compact sets and vanishes on singletons has no atoms.
* `MeasureTheory.NoAtoms.of_hereditarilyLindelofSpace`: a σ-finite measure on a hereditarily
  Lindelöf Hausdorff space which vanishes on singletons has no atoms.

## Implementation notes

`NoAtoms.of_innerRegularCompactLTTop` and `NoAtoms.of_hereditarilyLindelofSpace` are instances
of low priority. Together with instances deriving `NullSingletonClass μ` from `NoAtoms μ`, they
create cycles, which tabled instance resolution handles. The other results concluding `NoAtoms μ`
take hypotheses that instance search cannot provide.
-/

public section

namespace MeasureTheory

open Set Measure ENNReal Topology

variable {α : Type*} [TopologicalSpace α] [MeasurableSpace α] {μ : Measure α} {s : Set α}

namespace Measure.IsAtom

variable [OpensMeasurableSpace α]

/-- Two points in the support of the restriction of a measure to an atom of finite measure cannot
be separated by disjoint neighborhoods. -/
theorem not_disjoint_nhds_of_mem_support_restrict (h : μ.IsAtom s) (hs : μ s ≠ ∞) {x y : α}
    (hx : x ∈ (μ.restrict s).support) (hy : y ∈ (μ.restrict s).support) :
    ¬Disjoint (𝓝 x) (𝓝 y) := by
  rw [(nhds_basis_opens x).disjoint_iff (nhds_basis_opens y)]
  rintro ⟨U, ⟨hxU, hU⟩, V, ⟨hyV, hV⟩, hUV⟩
  -- open neighborhoods of points in the support meet `s` in positive measure
  have hpos {z : α} {W : Set α} (hz : z ∈ (μ.restrict s).support) (hW : IsOpen W) (hzW : z ∈ W) :
      μ (s ∩ W) ≠ 0 := by
    simpa [restrict_apply hW.measurableSet, inter_comm] using
      ((mem_support_iff_forall z).1 hz W (hW.mem_nhds hzW)).ne'
  exact (h.measure_inter_eq_zero_or_measure_inter_eq_zero_of_disjoint hs hU.measurableSet
    hUV).elim (hpos hx hU hxU) (hpos hy hV hyV)

/-- In a Hausdorff space, the support of the restriction of a measure to an atom of finite measure
contains at most one point. -/
theorem subsingleton_support_restrict [T2Space α] (h : μ.IsAtom s) (hs : μ s ≠ ∞) :
    (μ.restrict s).support.Subsingleton := fun _ hx _ hy ↦ by_contra fun hxy ↦
  h.not_disjoint_nhds_of_mem_support_restrict hs hx hy (disjoint_nhds_nhds.2 hxy)

end Measure.IsAtom

namespace NoAtoms

variable [NullSingletonClass μ] [SigmaFinite μ]

/-- A σ-finite measure on a Hausdorff space which vanishes on singletons has no atoms if every
measurable set of finite positive measure contains a Lindelöf set of positive measure. -/
theorem of_forall_exists_isLindelof [T2Space α] [OpensMeasurableSpace α]
    (hμ : ∀ s, MeasurableSet s → μ s ≠ ∞ → 0 < μ s → ∃ K ⊆ s, IsLindelof K ∧ 0 < μ K) :
    NoAtoms μ := by
  refine ⟨fun s hs ↦ ?_⟩
  -- `s` is almost contained in the support of `μ.restrict s`, which is a subsingleton, hence null
  have h0 := measure_sdiff_support_restrict_eq_zero hμ hs.measurableSet hs.measure_ne_top
  have h1 := (hs.subsingleton_support_restrict hs.measure_ne_top).measure_zero μ
  exact hs.measure_ne_zero ((measure_sdiff_null h1).symm.trans h0)

/-- A σ-finite measure on a Hausdorff space which is inner regular with respect to Lindelöf sets
for measurable sets of finite measure and vanishes on singletons has no atoms. -/
theorem of_innerRegularWRT_isLindelof [T2Space α] [OpensMeasurableSpace α]
    (h : μ.InnerRegularWRT IsLindelof fun s ↦ MeasurableSet s ∧ μ s ≠ ∞) : NoAtoms μ :=
  of_forall_exists_isLindelof fun _ hs h's ↦ h ⟨hs, h's⟩ 0

/-- A σ-finite measure on a Hausdorff space which is inner regular with respect to compact sets
and vanishes on singletons has no atoms. -/
instance (priority := 100) of_innerRegularCompactLTTop [T2Space α] [OpensMeasurableSpace α]
    [μ.InnerRegularCompactLTTop] : NoAtoms μ :=
  of_innerRegularWRT_isLindelof <|
    InnerRegularCompactLTTop.innerRegular.mono (fun _ ↦ id) fun _ ↦ IsCompact.isLindelof

/-- A σ-finite measure on a hereditarily Lindelöf Hausdorff space which vanishes on singletons has
no atoms. -/
instance (priority := 100) of_hereditarilyLindelofSpace [T2Space α] [HereditarilyLindelofSpace α]
    [OpensMeasurableSpace α] : NoAtoms μ :=
  of_forall_exists_isLindelof fun s _ _ hμs ↦
    ⟨s, subset_rfl, HereditarilyLindelofSpace.isLindelof s, hμs⟩

end NoAtoms

end MeasureTheory
