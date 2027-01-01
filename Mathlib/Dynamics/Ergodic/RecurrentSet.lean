/-
Copyright (c) 2026 Damien Thomine. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Damien Thomine
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic

import Mathlib.Combinatorics.Pigeonhole

/-!
# Measure-theoretic recurrence
In this file, we implement notions of measure-theoretic recurrence of sets.

## Main definitions
* `IsRecurrent`: given a map `f : α → α` and a measure `μ`, a set `s` is said to be _recurrent_ if
  `μ`-almost every point in `s` returns to `s` after some number of iterations of `f`.

## Main results
There are several properties that look like they are stronger than recurrence but actually
follow from it for non-singular maps:
* `IsRecurrent.frequently_measure_inter_ne_zero`: if a subset `t ⊆ s` has positive measure, then
  for infinitely many `n`, the measure of `t ∩ f^[n] ⁻¹' s` is positive.
* `IsRecurrent.ae_mem_imp_frequently_image_mem`: `μ`-almost every point of `s` visits `s`
  infinitely many times.
* `isRecurrent_iff_ae_sub_limsup_preimage`: `μ`-almost everywhere, if a point ever visits `s`,
  then it visits `s` infinitely many times.

## Tags
recurrent set
-/

public section

open Filter MeasureTheory

variable {α : Type*} [MeasurableSpace α] {f : α → α} {μ : Measure α} {s : Set α}

/-! ### Recurrent sets -/

namespace Set

/-- A set `s` is recurrent for a transformation `f` and a measure `μ` if almost every point in `s`
returns to `s` under some iteration of `f`. -/
def IsRecurrent (f : α → α) (μ : Measure α) (s : Set α) :=
    s ≤ᵐ[μ] ⋃ n ≠ 0, f^[n] ⁻¹' s

theorem isRecurrent_def : s.IsRecurrent f μ ↔ s ≤ᵐ[μ] ⋃ n ≠ 0, f^[n] ⁻¹' s := .rfl

theorem isRecurrent_iff_ae_iterate_mem_of_mem :
    s.IsRecurrent f μ ↔ ∀ᵐ x ∂μ, x ∈ s → ∃ n ≠ 0, f^[n] x ∈ s := by
  simp [IsRecurrent, EventuallySubset]

theorem isRecurrent_iff_ae_iUnion_eq_univ :
    s.IsRecurrent f μ ↔ sᶜ ∪ ⋃ n ≠ 0, f^[n] ⁻¹' s =ᵐ[μ] univ := by
  rw [union_eventuallyEqSet_univ_iff, compl_compl, IsRecurrent]

theorem isRecurrent_iff_measure_iInter_eq_zero :
    s.IsRecurrent f μ ↔ μ (s ∩ ⋂ n ≠ 0, f^[n] ⁻¹' sᶜ) = 0 := by
  simp [isRecurrent_iff_ae_iUnion_eq_univ]

theorem isRecurrent_iff_restrict (f : α → α) (hs : NullMeasurableSet s μ) :
    s.IsRecurrent f μ ↔ ∀ᵐ x ∂μ.restrict s, ∃ n ≠ 0, f^[n] x ∈ s := by
  rw [isRecurrent_iff_ae_iterate_mem_of_mem, ae_restrict_iff'₀ hs]

@[gcongr]
theorem IsRecurrent.of_absolutelyContinuous {ν : Measure α} (hs : s.IsRecurrent f μ) (hν : ν ≪ μ) :
    s.IsRecurrent f ν :=
  hs.filter_mono hν.ae_le

theorem IsRecurrent.of_eq_ae {ν : Measure α} (hs : s.IsRecurrent f μ) (h : ae μ = ae ν) :
    s.IsRecurrent f ν :=
  hs.of_absolutelyContinuous h.ge.absolutelyContinuous_of_ae

theorem IsRecurrent.congr_ae {ν : Measure α} (h : ae μ = ae ν) :
    s.IsRecurrent f μ ↔ s.IsRecurrent f ν :=
  ⟨fun hs ↦ hs.of_eq_ae h, fun hs ↦ hs.of_eq_ae h.symm⟩

theorem IsRecurrent.of_null (hs : μ s = 0) : s.IsRecurrent f μ :=
  (measure_eq_zero_iff_ae_notMem.1 hs).mono fun x _ _ ↦ by contradiction

@[simp]
protected theorem IsRecurrent.empty : IsRecurrent f μ ∅ := .of_null measure_empty

theorem MapsTo.isRecurrent (hs : MapsTo f s s) : s.IsRecurrent f μ := by
  refine isRecurrent_iff_ae_iterate_mem_of_mem.2 (Eventually.of_forall fun x hx ↦ ?_)
  exact ⟨1, one_ne_zero, hs hx⟩

@[simp]
protected theorem IsRecurrent.univ : IsRecurrent f μ univ := (mapsTo_univ f univ).isRecurrent

protected theorem IsRecurrent.union {t : Set α} (hs : s.IsRecurrent f μ) (ht : t.IsRecurrent f μ) :
    (s ∪ t).IsRecurrent f μ := by
  simp only [isRecurrent_iff_ae_iterate_mem_of_mem] at hs ht ⊢
  filter_upwards [hs, ht] with x hsn htn hst
  grind

protected theorem IsRecurrent.iUnion {ι : Sort*} [Countable ι] {s : ι → Set α}
    (h : ∀ i, (s i).IsRecurrent f μ) : (⋃ i, s i).IsRecurrent f μ := by
  simp only [isRecurrent_iff_ae_iterate_mem_of_mem] at h ⊢
  apply (eventually_countable_forall.2 h).mono
  grind [mem_iUnion]

protected theorem IsRecurrent.biUnion {ι : Type*} {s : ι → Set α} {t : Set ι} (hS : t.Countable)
    (h : ∀ i ∈ t, (s i).IsRecurrent f μ) : (⋃ i ∈ t, s i).IsRecurrent f μ := by
  simp only [← countable_coe_iff, biUnion_eq_iUnion] at hS ⊢
  exact IsRecurrent.iUnion fun i ↦ h i.val i.mem

protected theorem IsRecurrent.sUnion {S : Set (Set α)} (hS : S.Countable)
    (h : ∀ s ∈ S, s.IsRecurrent f μ) : (⋃₀ S).IsRecurrent f μ := by
  simp only [← countable_coe_iff, sUnion_eq_iUnion] at hS ⊢
  exact IsRecurrent.iUnion fun s ↦ h s.val s.mem

theorem IsRecurrent.exists_mem_iterate_mem (hs : s.IsRecurrent f μ) (h : μ s ≠ 0) :
    ∃ x ∈ s, ∃ m ≠ 0, f^[m] x ∈ s := by
  rw [← frequently_ae_mem_iff] at h
  obtain ⟨x, hxs, hx⟩ := (h.and_eventually (isRecurrent_iff_ae_iterate_mem_of_mem.1 hs)).exists
  exact ⟨x, hxs, hx hxs⟩

theorem isRecurrent_iff_exists_mem_iterate_mem (hf : QuasiMeasurePreserving f μ μ)
    (hs : NullMeasurableSet s μ) :
    s.IsRecurrent f μ ↔
      ∀ ⦃t⦄, MeasurableSet t → t ⊆ s → μ t ≠ 0 → ∃ x ∈ t, ∃ n ≠ 0, f^[n] x ∈ s := by
  refine ⟨fun h t ht hst hμt ↦ ?_, fun h ↦ ?_⟩
  · have := (frequently_ae_mem_iff.2 hμt).and_eventually (isRecurrent_iff_ae_iterate_mem_of_mem.1 h)
    obtain ⟨x, hxt, hx⟩ := this.exists
    exact ⟨x, hxt, hx (hst hxt)⟩
  · rw [isRecurrent_iff_measure_iInter_eq_zero]
    by_contra! hμs
    have hsm : NullMeasurableSet (s ∩ ⋂ n ≠ 0, f^[n] ⁻¹' sᶜ) μ :=
      hs.inter (.iInter fun n ↦ .iInter fun _ ↦ hs.compl.preimage (hf.iterate n))
    obtain ⟨t, hst, ht, hμt⟩ := hsm.exists_measurable_subset_ae_eq
    rw [← measure_congr hμt] at hμs
    obtain ⟨x, hxt, n, hn, hxn⟩ := h ht (subset_inter_iff.1 hst).1 hμs
    replace hxt := (hst hxt).2
    simp only [preimage_compl, mem_iInter, mem_compl_iff, mem_preimage] at hxt
    exact hxt n hn hxn

theorem isRecurrent_congr_set {t : Set α} (hf : QuasiMeasurePreserving f μ μ) (h : s =ᵐ[μ] t) :
    s.IsRecurrent f μ ↔ t.IsRecurrent f μ := by
  suffices h' : ⋃ n ≠ 0, f^[n] ⁻¹' s =ᵐ[μ] ⋃ n ≠ 0, f^[n] ⁻¹' t by
    exact ⟨fun hyp ↦ hyp.congr h h', fun hyp ↦ hyp.congr h.symm h'.symm⟩
  exact .countable_iUnion fun n ↦ .countable_iUnion fun _ ↦ (hf.iterate n).preimage_ae_eq h

theorem IsRecurrent.of_mem_ae (hf : QuasiMeasurePreserving f μ μ) (hs : s ∈ ae μ) :
    s.IsRecurrent f μ := by
  rw [mem_ae_iff, ← ae_eq_univ] at hs
  simp [isRecurrent_congr_set hf hs]

protected theorem IsRecurrent.preimage (n : ℕ) (hf : QuasiMeasurePreserving f μ μ)
    (hs : s.IsRecurrent f μ) : (f^[n] ⁻¹' s).IsRecurrent f μ := by
  refine ((hf.iterate n).preimage_mono_ae hs).congr .rfl (Eq.eventuallyEqSet ?_)
  rw [preimage_iUnion₂]
  refine iUnion₂_congr fun m _ ↦ ?_
  rw [← preimage_comp, ← f.iterate_add, add_comm, f.iterate_add, preimage_comp]

theorem isReccurent_iUnion_preimage_iff (hf : QuasiMeasurePreserving f μ μ) :
    (⋃ n, f^[n] ⁻¹' s).IsRecurrent f μ ↔ s.IsRecurrent f μ := by
  refine ⟨fun hs ↦ ?_, fun hs ↦ .iUnion fun n ↦ hs.preimage n hf⟩
  rw [isRecurrent_iff_ae_iterate_mem_of_mem] at hs ⊢
  filter_upwards [hs] with x hx hxs; clear hf hs
  simp only [mem_iUnion, mem_preimage, forall_exists_index] at hx
  specialize hx 0
  simp only [f.iterate_zero, id_eq, hxs, forall_const, ← f.iterate_add_apply] at hx
  grind

theorem IsRecurrent.of_ae_iUnion_preimage (hf : QuasiMeasurePreserving f μ μ)
    (hs : ⋃ n, f^[n] ⁻¹' s ∈ ae μ) : s.IsRecurrent f μ :=
  (isReccurent_iUnion_preimage_iff hf).1 (.of_mem_ae hf hs)

theorem IsRecurrent.frequently_measure_inter_ne_zero {t : Set α} (hf : QuasiMeasurePreserving f μ μ)
    (hs : s.IsRecurrent f μ) (ht : t ⊆ s) (h₀ : μ t ≠ 0) :
    ∃ᶠ n in atTop, μ (t ∩ f^[n] ⁻¹' s) ≠ 0 := by
  rw [Nat.frequently_atTop_iff_infinite]
  have ht_nemp : { n | μ (t ∩ f^[n] ⁻¹' s) ≠ 0 }.Nonempty := ⟨0, by simp [inter_eq_left.2 ht, h₀]⟩
  refine Infinite.of_forall_mem_exists_gt ht_nemp fun n hn ↦ ?_
  let r := t ∩ f^[n] ⁻¹' s ∩ f^[n] ⁻¹' (sᶜ ∪ ⋃ m ≠ 0, f^[m] ⁻¹' s)
  have hrμ : μ r ≠ 0 := by
    suffices h : r =ᵐ[μ] t ∩ f^[n] ⁻¹' s by rwa [measure_congr h]
    apply inter_ae_eq_left_of_ae_eq_univ
    rw [← preimage_univ (f := f^[n])]
    exact (hf.iterate n).preimage_ae_eq (isRecurrent_iff_ae_iUnion_eq_univ.1 hs)
  have hrs : r ⊆ ⋃ m ≠ 0, t ∩ f^[n+m] ⁻¹' s := by
    intro x
    simp only [mem_inter_iff, mem_preimage, mem_union, mem_iUnion, ← f.iterate_add_apply, r]
    grind
  obtain ⟨m, hm⟩ := exists_measure_pos_of_not_measure_iUnion_null
    (pos_mono hrs (pos_of_ne_zero hrμ)).ne'
  obtain ⟨m₀, hm⟩ := exists_measure_pos_of_not_measure_iUnion_null hm.ne'
  exact ⟨n + m, hm.ne', lt_add_of_pos_right n (pos_of_ne_zero m₀)⟩

theorem IsRecurrent.ae_mem_imp_frequently_image_mem (hf : QuasiMeasurePreserving f μ μ)
    (hs : s.IsRecurrent f μ) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ᶠ n in atTop, f^[n] x ∈ s := by
  simp only [ae_iff, Classical.not_imp, not_frequently, eventually_atTop]
  let t := ⋃ n, s ∩ ⋂ m ≥ n, f^[m] ⁻¹' sᶜ
  suffices h : μ t = 0 by rw [← h]; congr 1; ext x; simp [t]
  refine measure_iUnion_null_iff.2 fun n ↦ ?_
  apply not_imp_not.1 (hs.frequently_measure_inter_ne_zero hf inter_subset_left)
  simp only [preimage_compl, not_ne_iff, eventually_atTop]
  refine ⟨n, fun m hnm ↦ ae_eq_empty.1 (Eq.eventuallyEqSet ?_)⟩
  suffices h : (⋂ k ≥ n, (f^[k] ⁻¹' s)ᶜ) ∩ f^[m] ⁻¹' s = ∅ by simp [inter_assoc, h]
  rw [iInter_inter]
  apply iInter_eq_empty_of_eq_empty (i := m)
  simp [hnm]

theorem isRecurrent_iff_ae_iUnion_eq_limsup (s : Set α) (hf : QuasiMeasurePreserving f μ μ) :
    s.IsRecurrent f μ ↔ ⋃ n, f^[n] ⁻¹' s =ᵐ[μ] limsup (fun n ↦ f^[n] ⁻¹' s) atTop := by
  have hl : limsup (fun n ↦ f^[n] ⁻¹' s) atTop ≤ᵐ[μ] ⋃ n ≠ 0, f^[n] ⁻¹' s := by
    refine .of_subset fun x hx ↦ ?_
    simp only [limsup_eq_iInf_iSup_of_nat, iSup_eq_iUnion, iInf_eq_iInter, mem_iInter, mem_iUnion]
      at hx ⊢
    grind [hx 1]
  constructor <;> intro h
  · refine EventuallySubset.antisymm ?_ (hl.trans (.of_subset (iUnion₂_subset_iUnion ..)))
    refine .countable_iUnion_iff.2 fun n ↦ ?_
    rw [← preimage_limsup_preimage (n := n)]
    apply (hf.iterate n).preimage_mono_ae
    filter_upwards [h.ae_mem_imp_frequently_image_mem hf] with x hx hxs
    simp only [limsup_eq_iInf_iSup_of_nat, iSup_eq_iUnion, iInf_eq_iInter, mem_iInter,
      mem_iUnion, exists_prop]
    exact frequently_atTop.1 (hx hxs)
  · rw [IsRecurrent]
    refine (EventuallySubset.congr ?_ .rfl h).trans hl
    exact .of_subset (subset_iUnion_of_subset 0 (by simp))

theorem _root_.MeasureTheory.MeasurePreserving.isRecurrent [IsFiniteMeasure μ]
    (hf : MeasurePreserving f μ μ) (hs : NullMeasurableSet s μ) : s.IsRecurrent f μ := by
  apply (isRecurrent_iff_exists_mem_iterate_mem hf.quasiMeasurePreserving hs).2
  intro t ht hst hμt
  obtain ⟨x, hxt, n, hn, hxn⟩ := hf.exists_mem_iterate_mem ht.nullMeasurableSet hμt
  exact ⟨x, hxt, n, hn, hst hxn⟩

@[simp]
protected theorem IsRecurrent.id : s.IsRecurrent id μ := s.mapsTo_id.isRecurrent

end Set
