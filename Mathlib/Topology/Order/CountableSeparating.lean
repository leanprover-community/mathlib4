/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Filter.CountableSeparatingOn
public import Mathlib.Topology.Order.Basic

/-!
# Countably many infinite intervals separate points

In this file we prove that in a linear order with second countable order topology,
the points can be separated by countably many infinite intervals.
We prove 4 versions of this statement (one for each of the infinite intervals),
as well as provide convenience corollaries about `Filter.EventuallyEq`.
-/

public section

open Set

variable {X : Type*} [TopologicalSpace X] [LinearOrder X]
  [OrderTopology X] [SecondCountableTopology X]

namespace HasCountableSeparatingOn

variable {s : Set X}

@[to_dual]
instance range_Iio : HasCountableSeparatingOn X (· ∈ range Iio) s := by
  constructor
  rcases TopologicalSpace.exists_countable_dense X with ⟨s, hsc, hsd⟩
  set t := s ∪ {x | ∃ y, y ⋖ x}
  refine ⟨Iio '' t, .image ?_ _, ?_, ?_⟩
  · exact hsc.union countable_setOfPred_covBy_left
  · exact image_subset_range _ _
  · rintro x - y - h
    by_contra! hne
    wlog hlt : x < y generalizing x y
    · refine this y x ?_ hne.symm (hne.lt_or_gt.resolve_left hlt)
      simpa only [iff_comm] using h
    cases (Ioo x y).eq_empty_or_nonempty with
    | inl he =>
      specialize h (Iio y) (mem_image_of_mem _ (.inr ⟨x, covBy_iff_Ioo_eq.mpr ⟨hlt, he⟩⟩))
      simp [hlt.not_ge] at h
    | inr hne =>
      rcases hsd.inter_open_nonempty _ isOpen_Ioo hne with ⟨z, hz, hzs⟩
      simpa [hz.1, hz.2.not_gt] using h (Iio z) (mem_image_of_mem _ (.inl hzs))

@[to_dual]
instance range_Iic : HasCountableSeparatingOn X (· ∈ range Iic) s :=
  let ⟨t, htc, ht_sub, ht⟩ := (range_Ioi (X := X) (s := s)).exists_countable_separating
  ⟨compl '' t, htc.image _, by simpa [← compl_inj_iff (x := Ioi _)] using ht_sub,
    by simpa [not_iff_not]⟩

end HasCountableSeparatingOn

namespace Filter.EventuallyEq

variable {α : Type*} {l : Filter α} [CountableInterFilter l] {f g : α → X}

@[to_dual of_forall_eventually_gt_iff]
lemma of_forall_eventually_lt_iff (h : ∀ x, ∀ᶠ a in l, f a < x ↔ g a < x) : f =ᶠ[l] g :=
  of_forall_separating_preimage (· ∈ range Iio) <| forall_mem_range.2 <| fun x ↦ .set_eq (h x)

@[to_dual of_forall_eventually_ge_iff]
lemma of_forall_eventually_le_iff (h : ∀ x, ∀ᶠ a in l, f a ≤ x ↔ g a ≤ x) : f =ᶠ[l] g :=
  of_forall_separating_preimage (· ∈ range Iic) <| forall_mem_range.2 <| fun x ↦ .set_eq (h x)

end Filter.EventuallyEq

namespace Filter

variable {α : Type*} {l : Filter α} [CountableInterFilter l] {f g : α → X}

/-- Let `f` and `g` be functions to a densely ordered separable linear order with order topology.
Then `f ≤ g` eventually along a filter with countable intersections
if and only if for each `q`, either `f ≤ q` or `q ≤ g` eventually along this filter. -/
theorem eventuallyLE_iff_forall_eventually_le_or_ge [DenselyOrdered X] :
    f ≤ᶠ[l] g ↔ ∀ q, ∀ᶠ a in l, f a ≤ q ∨ q ≤ g a := by
  refine ⟨fun h q ↦ h.mono fun a ha ↦ (le_total (f a) q).imp_right ha.trans', fun h ↦ ?_⟩
  obtain ⟨w, hwc, hwd⟩ := TopologicalSpace.exists_countable_dense X
  filter_upwards [(eventually_countable_ball hwc).2 fun q _ ↦ h q] with a ha
  by_contra! hlt
  obtain ⟨q, hqw, hq⟩ := hwd.exists_between hlt
  exact (ha q hqw).elim hq.2.not_ge hq.1.not_ge

end Filter
