/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Topology.Connected.HausdorffMeasure
public import Mathlib.Topology.EMetricSpace.BoundedVariation

/-!
# Variation and one-dimensional Hausdorff measure

This file relates the variation `eVariationOn f s` of a map `f : α → E` on a set `s` to the
one-dimensional Hausdorff measure of the image `f '' s`.

## Main results

* `MeasureTheory.Measure.hausdorffMeasure_image_le_eVariationOn`: for any map `f` and any set `s`,
  `μH[1] (f '' s)` is at most the variation of `f` on `s`.
* `MeasureTheory.Measure.hausdorffMeasure_image_eq_eVariationOn`: if `f` is continuous and (almost
  everywhere) injective on an interval `s`, then `μH[1] (f '' s)` equals the variation of `f`
  on `s`. By "almost everywhere", we mean that the curve is allowed to cross itself at a
  null-measure set, and is `f` allowed to stay at a point within an interval. We also provide the
  strictly injective version `MeasureTheory.Measure.hausdorffMeasure_image_eq_eVariationOn_of_injOn`
  and the monotone version
  `MeasureTheory.Measure.hausdorffMeasure_image_eq_eVariationOn_of_monotoneOn` for convenience.
-/

public section

open ENNReal Set Filter Topology Metric

namespace MeasureTheory.Measure
variable {α E : Type*} [LinearOrder α] [EMetricSpace E] [MeasurableSpace E] [BorelSpace E]
  (f : α → E) (s : Set α) {ε : ℝ}

/-- For any map `f` and any set `s`, `μH[1] (f '' s)` is at most the variation of `f` on `s`. -/
theorem hausdorffMeasure_image_le_eVariationOn : μH[1] (f '' s) ≤ eVariationOn f s := by
  by_cases htop : eVariationOn f s = ∞
  · simp [htop]
  cases isEmpty_or_nonempty α
  · simp [s.eq_empty_of_isEmpty]
  set v : α → ℝ := fun x ↦ (eVariationOn f (s ∩ Iic x)).toReal
  have hfv (x : α) (hx : x ∈ s) (y : α) (hy : y ∈ s) : edist (f x) (f y) ≤ edist (v x) (v y) := by
    rw [← eVariationOn.inter_uIcc_eq htop hx hy]
    apply eVariationOn.edist_le <;> simp_all
  have hfvv (x : α) (hx : x ∈ s) : f (v.invFunOn s (v x)) = f x := by
    grw [← edist_le_zero, hfv _ (v.invFunOn_apply_mem hx) x hx, v.invFunOn_apply_eq hx, edist_self]
  have hlip : LipschitzOnWith 1 (f ∘ v.invFunOn s) (v '' s) := by simp_all [LipschitzOnWith]
  calc
    μH[1] (f '' s) = μH[1] ((f ∘ v.invFunOn s) '' (v '' s)) := by
      rw [image_image, ← EqOn.image_eq]
      exact hfvv
    _ ≤ μH[1] (v '' s) := by simpa using hlip.hausdorffMeasure_image_le zero_le_one
    _ ≤ μH[1] (Icc 0 (eVariationOn f s).toReal) := by
      gcongr
      rintro _ ⟨x, hx, rfl⟩
      exact ⟨by simp [v], ENNReal.toReal_mono htop <| eVariationOn.mono _ <| by order⟩
    _ ≤ eVariationOn f s := by
      simp [htop]

variable {α : Type*} [ConditionallyCompleteLinearOrder α] [DenselyOrdered α] [TopologicalSpace α]
  [OrderTopology α] {f : α → E} {s : Set α}

/-- For a continuous map `f` and an interval `s`, `μH[1] (f '' s)` is equal to the variation of `f`
on `s` as long as the curve does not "trace itself". This means the curve is allowed to cross itself
at a null-measurable set, and `f` is allowed to stay at a point within an interval. -/
theorem hausdorffMeasure_image_eq_eVariationOn (hs : s.OrdConnected) (hcont : ContinuousOn f s)
    (hf : ∀ᵐ y ∂μH[1], (s ∩ f ⁻¹' {y}).OrdConnected) :
    μH[1] (f '' s) = eVariationOn f s := by
  refine le_antisymm (hausdorffMeasure_image_le_eVariationOn f s) <| iSup_le fun ⟨n, u, hu, us⟩ ↦ ?_
  have hIcc (i : ℕ) : Icc (u i) (u (i + 1)) ⊆ s := hs.out (us i) (us (i + 1))
  calc ∑ i ∈ Finset.range n, edist (f (u (i + 1))) (f (u i))
    _ ≤ ∑ i ∈ Finset.range n, μH[1] (f '' Icc (u i) (u (i + 1))) := by
      gcongr with i
      exact (isPreconnected_Icc.image _ (hcont.mono (hIcc i))).edist_le_hausdorffMeasure
        (mem_image_of_mem f (right_mem_Icc.mpr (hu i.le_succ)))
        (mem_image_of_mem f (left_mem_Icc.mpr (hu i.le_succ)))
    _ = μH[1] (⋃ i ∈ Finset.range n, f '' Icc (u i) (u (i + 1))) := by
      have := nullSingletonClass_hausdorff E one_pos
      refine (measure_biUnion_finset₀ (fun i hi j hj hij ↦ ?_) fun i _ ↦ ?_).symm
      · wlog h : i < j generalizing i j
        · exact (this j hj i hi hij.symm (hij.lt_or_gt.resolve_left h)).symm
        rw [Function.onFun, AEDisjoint]
        refine measure_mono_null (t := {y | ¬(s ∩ f ⁻¹' {y}).OrdConnected} ∪ {f (u (i + 1))})
          ?_ (measure_union_null (ae_iff.mp hf) (measure_singleton _))
        rintro y ⟨⟨a, ha, rfl⟩, ⟨b, hb, hab⟩⟩
        refine or_iff_not_imp_left.mpr fun hy ↦ mem_singleton_of_eq ?_
        rw [mem_ofPred_eq, not_not] at hy
        simpa using hy.out ⟨hIcc i ha, rfl⟩ ⟨hIcc j hb, hab⟩
          ⟨ha.2, (hu (Nat.add_one_le_of_lt h)).trans hb.1⟩ |>.2.symm
      · exact (isCompact_Icc.image_of_continuousOn (hcont.mono (hIcc i)))
          |>.isClosed.measurableSet.nullMeasurableSet
    _ ≤ μH[1] (f '' s) := measure_mono (iUnion₂_subset fun i _ ↦ image_mono (hIcc i))

/-- For a continuous and injective map `f` and an interval `s`, `μH[1] (f '' s)` is equal to the
variation of `f`. -/
theorem hausdorffMeasure_image_eq_eVariationOn_of_injOn (hs : s.OrdConnected)
    (hcont : ContinuousOn f s) (hf : Set.InjOn f s) :
    μH[1] (f '' s) = eVariationOn f s := by
  refine hausdorffMeasure_image_eq_eVariationOn hs hcont <| .of_forall fun y ↦ ?_
  refine (subsingleton_of_image (hf.mono inter_subset_left) ?_).ordConnected
  rw [image_inter_preimage]
  exact subsingleton_singleton.anti inter_subset_right

/-- For a continuous and monotone map `f` and an interval `s`, `μH[1] (f '' s)` is equal to the
variation of `f`. -/
theorem hausdorffMeasure_image_eq_eVariationOn_of_monotoneOn [PartialOrder E] (hs : s.OrdConnected)
    (hcont : ContinuousOn f s) (hf : MonotoneOn f s) :
    μH[1] (f '' s) = eVariationOn f s := by
  refine hausdorffMeasure_image_eq_eVariationOn hs hcont <| .of_forall fun y ↦ ?_
  obtain ⟨u, hu, h : s ∩ f ⁻¹' {y} = s ∩ u⟩ := ordConnected_singleton.preimage_monotoneOn hf
  simpa [h] using hs.inter hu

end MeasureTheory.Measure
