/-
Copyright (c) 2018 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Conditionally complete lattice structure on `WithTop` and `WithBot`

If `α` is a `ConditionallyCompleteLattice`, then we show that `WithTop α` and `WithBot α`
also inherit the structure of conditionally complete lattices. We show that they are in fact if
furthermore `α` has a bottom and top element respectively. In particular, `WithBot (WithTop α)` and
`WithTop (WithBot α)` are (isomorphic) complete lattices for any conditionally complete `α`.

Note that for `α` a conditionally complete lattice, `sSup` and `sInf` both return junk values
for sets which are empty or unbounded. The extension of `sSup` to `WithTop α` fixes
the unboundedness problem and the extension to `WithBot α` fixes the problem with the empty set.

This result can be used to show that the extended reals `[-∞, ∞]` are a complete linear order.
-/

public noncomputable section

-- Guard against import creep
assert_not_exists Multiset

open Function OrderDual Set

variable {α β γ : Type*} {ι : Sort*}

namespace WithTop

-- TODO: find a better home for these lemmas.

@[to_dual]
theorem isCompl_range_coe : IsCompl (range ((↑) : α → WithTop α)) {⊤} :=
  eq_compl_iff_isCompl.1 <| Set.ext fun _ ↦ ne_top_iff_exists.symm

@[to_dual]
theorem nonempty_preimage_some_iff {s : Set (WithTop α)} :
    (((↑) ⁻¹' s : Set α)).Nonempty ↔ ¬ s ⊆ {⊤} := by
  rw [nonempty_preimage_iff, isCompl_range_coe.eq_compl, inter_compl_nonempty_iff]

@[to_dual]
theorem preimage_some_eq_empty_iff {s : Set (WithTop α)} :
    ((↑) ⁻¹' s : Set α) = ∅ ↔ s ⊆ {⊤} := by
  simpa [not_nonempty_iff_eq_empty] using (nonempty_preimage_some_iff (s := s)).not

@[to_dual]
theorem subset_range_some_iff {s : Set (WithTop α)} : s ⊆ .range some ↔ ⊤ ∉ s := by
  rw [isCompl_range_coe.eq_compl, subset_compl_singleton_iff]

section LE

/-!
Extension of `sSup` and `sInf` from a preorder `α` to `WithTop α` and `WithBot α`
-/

variable [LE α]

section SupSet
variable [SupSet α] {s : Set (WithTop α)} {a : α}

open scoped Classical in
/-- This instance ensures `OrderSupSet (WithTop α)` whenever `OrderSupSet α`. -/
@[no_expose, to_dual
/-- This instance ensures `OrderInfSet (WithBot α)` whenever `OrderInfSet α`. -/]
instance instSupSet : SupSet (WithTop α) where
  sSup S := if ⊤ ∈ S ∨ ¬BddAbove (some ⁻¹' S) then ⊤ else ↑(sSup (some ⁻¹' S))

open scoped Classical in
@[to_dual]
lemma sSup_def (s : Set (WithTop α)) :
    sSup s = if ⊤ ∈ s ∨ ¬BddAbove (some ⁻¹' s) then ⊤ else ↑(sSup (some ⁻¹' s)) :=
  (rfl)

@[to_dual]
lemma sSup_eq_top_iff : sSup s = ⊤ ↔ ⊤ ∈ s ∨ ¬BddAbove (some ⁻¹' s) := by
  classical exact Ne.ite_eq_left_iff <| by simp

@[to_dual]
lemma sSup_eq_coe_iff : sSup s = a ↔ ⊤ ∉ s ∧ BddAbove (some ⁻¹' s) ∧ sSup ((↑) ⁻¹' s) = a := by
  rw [sSup_def]
  split_ifs with h
  · obtain h | h := h <;> simp [h]
  · push Not at h
    simp [h]

@[to_dual]
lemma sSup_eq (hs : ⊤ ∉ s) (hs' : BddAbove (some ⁻¹' s)) : sSup s = ↑(sSup ((↑) ⁻¹' s) : α) :=
  sSup_eq_coe_iff.2 ⟨hs, hs', rfl⟩

@[to_dual (attr := simp)]
lemma sSup_of_top_mem (h : ⊤ ∈ s) : sSup s = ⊤ := sSup_eq_top_iff.2 <| .inl h

@[to_dual]
lemma sSup_of_not_bddAbove (h : ¬BddAbove (some ⁻¹' s)) : sSup s = ⊤ :=
  sSup_eq_top_iff.2 <| .inr h

@[to_dual]
lemma sSup_singleton_top : sSup ({⊤} : Set (WithTop α)) = ⊤ := by simp

@[to_dual (attr := norm_cast)]
lemma coe_sSup' {s : Set α} (hs : BddAbove s) :
    ↑(sSup s) = (sSup ((fun (a : α) ↦ ↑a) '' s) : WithTop α) := by
  rw [sSup_eq (by simp)] <;> simp [hs, preimage_image_eq _ coe_injective]

end SupSet

section InfSet
variable [InfSet α] {s : Set (WithTop α)} {a : α}

open scoped Classical in
/-- This instance ensures `OrderInfSet (WithTop α)` whenever `OrderInfSet α`. -/
@[no_expose, to_dual
/-- This instance ensures `OrderSupSet (WithBot α)` whenever `OrderSupSet α`. -/]
instance instInfSet : InfSet (WithTop α) where
  sInf S := if S ⊆ {⊤} ∨ ¬BddBelow S then ⊤ else ↑(sInf ((fun (a : α) ↦ ↑a) ⁻¹' S : Set α))

@[to_dual]
lemma sInf_eq_top_iff : sInf s = ⊤ ↔ s ⊆ {⊤} ∨ ¬BddBelow s := by
  classical exact coe_ne_top.symm.ite_eq_left_iff

@[to_dual]
lemma sInf_eq_coe_iff : sInf s = a ↔ ¬s ⊆ {⊤} ∧ BddBelow s ∧ sInf ((↑) ⁻¹' s) = a := by
  classical exact ite_eq_iff.trans <| by simp [and_assoc]

@[to_dual]
lemma sInf_eq (hs : ¬s ⊆ {⊤}) (h's : BddBelow s) : sInf s = ↑(sInf ((↑) ⁻¹' s) : α) :=
  sInf_eq_coe_iff.2 ⟨hs, h's, rfl⟩

@[to_dual (attr := simp)]
lemma sInf_empty : sInf (∅ : Set (WithTop α)) = ⊤ := sInf_eq_top_iff.2 <| .inl <| empty_subset _

@[to_dual (attr := simp)]
lemma sInf_singleton_top : sInf ({⊤} : Set (WithTop α)) = ⊤ := sInf_eq_top_iff.2 <| .inl subset_rfl

@[to_dual (attr := simp)]
lemma sInf_of_not_bddBelow (h : ¬BddBelow s) : sInf s = ⊤ := sInf_eq_top_iff.2 <| .inr h

@[to_dual (attr := deprecated (since := "2026-10-27"))] protected alias sSup_empty := sSup_empty

end InfSet
end LE

section Preorder

variable [Preorder α]

@[to_dual]
theorem lowerBounds_preimage_coe {s : Set (WithTop α)} :
    lowerBounds (((↑) : α → WithTop α) ⁻¹' s) = (↑) ⁻¹' lowerBounds s := by
  ext a; simp [mem_lowerBounds, WithTop.forall]

@[to_dual]
theorem bddBelow_preimage_coe [Nonempty α] {s : Set (WithTop α)} :
    BddBelow (((↑) : α → WithTop α) ⁻¹' s) ↔ BddBelow s := by
  simpa only [BddBelow, lowerBounds_preimage_coe, Set.Nonempty, mem_preimage, WithTop.exists,
    iff_or_self] using fun h ↦ ⟨Classical.arbitrary α, lowerBounds_mono_mem le_top h⟩

@[to_dual]
theorem isGLB_coe_iff {s : Set (WithTop α)} {a : α} :
    IsGLB s (a : WithTop α) ↔ ¬s ⊆ {⊤} ∧ IsGLB ((↑) ⁻¹' s) a := by
  simp [isGLB_iff_le_iff, WithTop.forall, mem_lowerBounds, subset_def]

@[to_dual]
theorem isLUB_coe_iff {s : Set (WithTop α)} {a : α} :
    IsLUB s (a : WithTop α) ↔ ⊤ ∉ s ∧ IsLUB ((↑) ⁻¹' s) a := by
  by_cases hs : ⊤ ∈ s
  · simpa [hs] using fun h ↦ not_top_le_coe a (h.1 hs)
  · simp [hs, isLUB_iff_le_iff, WithTop.forall, mem_upperBounds]

@[to_dual]
theorem isGLB_top_iff {s : Set (WithTop α)} :
    IsGLB s ⊤ ↔ s ⊆ {⊤} where
  mp h _ hx := WithTop.top_le_iff.mp (h.1 hx)
  mpr h := ⟨fun _ hx ↦ le_of_eq (h hx).symm, fun _ _ ↦ le_top⟩

@[to_dual]
theorem isLUB_top_iff {s : Set (WithTop α)} :
    IsLUB s ⊤ ↔ ⊤ ∈ s ∨ ¬BddAbove (some ⁻¹' s) := by
  simp [isLUB_iff_le_iff, WithTop.forall, mem_upperBounds, BddAbove, Set.Nonempty,
    ← or_iff_not_imp_left, forall_or_left]

@[to_dual]
theorem isGLB_sInf_of_preimage [InfSet α] {s : Set (WithTop α)}
    (hs : ¬ s ⊆ {⊤} → IsGLB ((↑) ⁻¹' s : Set α) (sInf ((↑) ⁻¹' s))) (hs' : BddBelow s) :
    IsGLB s (sInf s) := by
  by_cases h : s ⊆ {⊤}
  · rw [sInf_eq_top_iff.2 (.inl h)]
    exact isGLB_top_iff.2 h
  rw [sInf_eq h hs', isGLB_coe_iff]
  exact ⟨h, hs h⟩

@[to_dual]
theorem isLUB_sSup_of_preimage [SupSet α] {s : Set (WithTop α)}
    (hs : ⊤ ∉ s → BddAbove ((↑) ⁻¹' s : Set α) → IsLUB ((↑) ⁻¹' s : Set α) (sSup ((↑) ⁻¹' s))) :
    IsLUB s (sSup s) := by
  by_cases h : ⊤ ∈ s ∨ ¬BddAbove ((↑) ⁻¹' s : Set α)
  · rw [sSup_eq_top_iff.2 h]
    exact isLUB_top_iff.2 h
  push Not at h
  rw [sSup_eq h.1 h.2, isLUB_coe_iff]
  exact ⟨h.1, hs h.1 h.2⟩

@[to_dual]
instance instOrderSupSet [OrderSupSet α] : OrderSupSet (WithTop α) where
  isLUB_sSup_of_isLUB
  | s, ⊤, h => by rwa [sSup_eq_top_iff.2 (isLUB_top_iff.1 h)]
  | s, (a : α), h => by
    rw [isLUB_coe_iff] at h
    rw [sSup_eq h.1 h.2.bddAbove, isLUB_coe_iff]
    exact ⟨h.1, h.2.isLUB_sSup⟩

@[to_dual]
instance instOrderInfSet [OrderInfSet α] : OrderInfSet (WithTop α) where
  isGLB_sInf_of_isGLB
  | s, ⊤, h => by rwa [sInf_eq_top_iff.2 (.inl (isGLB_top_iff.1 h))]
  | s, (a : α), h => by
    obtain ⟨hs, h'⟩ := isGLB_coe_iff.mp h
    rw [sInf_eq hs ⟨_, h.1⟩, isGLB_coe_iff]
    exact ⟨hs, h'.isGLB_sInf⟩

@[to_dual (attr := norm_cast)]
theorem coe_sInf' [InfSet α] {s : Set α} (hs : s.Nonempty)
    (h's : BddBelow s) : ↑(sInf s) = (sInf ((fun (a : α) ↦ ↑a) '' s) : WithTop α) := by
  classical
  obtain ⟨x, hx⟩ := hs
  change _ = ite _ _ _
  split_ifs with h
  · rcases h with h1 | h2
    · cases h1 (mem_image_of_mem _ hx)
    · exact (h2 (Monotone.map_bddBelow coe_mono h's)).elim
  · rw [preimage_image_eq]
    exact Option.some_injective _

@[to_dual]
theorem iInf_empty [IsEmpty ι] [InfSet α] (f : ι → WithTop α) :
    ⨅ i, f i = ⊤ := by
  simp

@[to_dual (attr := norm_cast)]
theorem coe_iInf [Nonempty ι] [InfSet α] {f : ι → α} (hf : BddBelow (range f)) :
    ↑(⨅ i, f i) = (⨅ i, f i : WithTop α) := by
  rw [iInf, iInf, WithTop.coe_sInf' (range_nonempty f) hf, ← range_comp, Function.comp_def]

@[to_dual (attr := norm_cast)]
theorem coe_iSup [SupSet α] (f : ι → α) (h : BddAbove (Set.range f)) :
    ↑(⨆ i, f i) = (⨆ i, f i : WithTop α) := by
  rw [iSup, iSup, WithTop.coe_sSup' h, ← range_comp, Function.comp_def]

end Preorder

section ConditionallyCompleteLattice
variable [ConditionallyCompleteLattice α]

/-- Adding a top element to a conditionally complete lattice
gives a conditionally complete lattice -/
@[to_dual
/-- Adding a bottom element to a conditionally complete lattice
gives a conditionally complete lattice -/]
instance : ConditionallyCompleteLattice (WithTop α) where
  exists_isLUB_of_nonempty_bddAbove s hs _ := by
    refine ⟨sSup s, ?_⟩
    by_cases! h : ⊤ ∈ s ∨ ¬BddAbove (some ⁻¹' s)
    · rw [sSup_eq_top_iff.2 h]
      exact isLUB_top_iff.2 h
    rw [sSup_eq h.1 h.2, isLUB_coe_iff]
    exact ⟨h.1, isLUB_csSup (hs.preimage' <| by simp [isCompl_range_coe.eq_compl, h.1]) h.2⟩
  exists_isGLB_of_nonempty_bddBelow s _ hs := by
    refine ⟨sInf s, ?_⟩
    by_cases h : s ⊆ {⊤}
    · rw [sInf_eq_top_iff.2 (.inl h)]
      exact isGLB_top_iff.2 h
    rw [sInf_eq h hs, isGLB_coe_iff]
    rw [← inter_compl_nonempty_iff, ← isCompl_range_coe.eq_compl, ← nonempty_preimage_iff] at h ⊢
    have := h.nonempty
    exact ⟨h, isGLB_csInf h (bddBelow_preimage_coe.mpr hs)⟩

/-- Adding a top element to a conditionally complete lattice with a bottom element gives a complete
lattice. -/
@[to_dual
/-- Adding a bottom element to a conditionally complete lattice with a top element gives a complete
lattice. -/]
instance instCompleteLattice [OrderBot α] : CompleteLattice (WithTop α) where
  __ := instConditionallyCompleteLattice
  __ : BoundedOrder (WithTop α) := inferInstance
  isLUB_sSup S := by
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simp
    · exact isLUB_csSup hS (OrderTop.bddAbove S)
  isGLB_sInf S := by
    obtain rfl | hS := S.eq_empty_or_nonempty
    · simp
    · exact isGLB_csInf hS (OrderBot.bddBelow S)

@[to_dual]
lemma coe_biSup {ι : Type*} [OrderTop α] (s : Set ι) (f : ι → α) :
    ⨆ i ∈ s, f i = ⨆ i ∈ s, (f i : WithTop α) := by simp [coe_iSup]

end ConditionallyCompleteLattice

@[to_dual]
lemma coe_biInf {ι : Type*} [CompleteLattice α] {s : Set ι} (hs : s.Nonempty) (f : ι → α) :
    ⨅ i ∈ s, f i = ⨅ i ∈ s, (f i : WithTop α) := by
  have := hs.to_subtype; rw [iInf_subtype', iInf_subtype', coe_iInf (OrderBot.bddBelow _)]

section ConditionallyCompleteLinearOrder
variable [ConditionallyCompleteLinearOrder α]

@[to_dual]
instance : ConditionallyCompleteLinearOrder (WithTop α) where
  le_total
  toDecidableLE := WithTop.decidableLE
  toDecidableEq := WithTop.decidableEq
  toDecidableLT := WithTop.decidableLT
  csSup_of_not_bddAbove s := absurd <| OrderTop.bddAbove s
  csInf_of_not_bddBelow s h := by simp [h]

variable [OrderBot α] {f : ι → α}

-- False positive because the check doesn't unfold `DecidableLE`
set_option linter.translate.warnInvalid false in
@[to_dual]
instance instCompleteLinearOrder : CompleteLinearOrder (WithTop α) where
  toCompleteLattice := instCompleteLattice
  __ := linearOrder.toBiheytingAlgebra
  le_total
  toDecidableLE := WithTop.decidableLE
  toDecidableEq := WithTop.decidableEq
  toDecidableLT := WithTop.decidableLT

@[to_dual]
lemma iSup_coe_eq_top : ⨆ x, (f x : WithTop α) = ⊤ ↔ ¬BddAbove (range f) := by
  rw [iSup_eq_top, not_bddAbove_iff]
  refine ⟨fun hf r ↦ ?_, fun hf a ha ↦ ?_⟩
  · obtain ⟨i, hi⟩ := hf r (WithTop.coe_lt_top r)
    exact ⟨f i, ⟨i, rfl⟩, WithTop.coe_lt_coe.mp hi⟩
  · obtain ⟨-, ⟨i, rfl⟩, hi⟩ := hf (a.untop ha.ne)
    exact ⟨i, by simpa only [WithTop.coe_untop _ ha.ne] using WithTop.coe_lt_coe.mpr hi⟩

@[to_dual]
lemma iSup_coe_lt_top : ⨆ x, (f x : WithTop α) < ⊤ ↔ BddAbove (range f) :=
  lt_top_iff_ne_top.trans iSup_coe_eq_top.not_left

@[to_dual]
lemma iInf_coe_eq_top : ⨅ x, (f x : WithTop α) = ⊤ ↔ IsEmpty ι := by simp [isEmpty_iff]

@[to_dual]
lemma iInf_coe_lt_top : ⨅ i, (f i : WithTop α) < ⊤ ↔ Nonempty ι := by
  rw [lt_top_iff_ne_top, Ne, iInf_coe_eq_top, not_isEmpty_iff]

end ConditionallyCompleteLinearOrder

variable [ConditionallyCompleteLinearOrderBot α]

@[to_dual (attr := deprecated isLUB_csSup +typeChanged (since := "2026-12-02"))]
theorem isLUB_sSup' {β : Type*} [ConditionallyCompleteLattice β] {s : Set (WithTop β)}
    (hs : s.Nonempty) : IsLUB s (sSup s) := by
  refine isLUB_sSup_of_preimage fun hs₁ hs₂ ↦ isLUB_csSup (hs.preimage' ?_) hs₂
  rwa [subset_range_some_iff]

@[deprecated isLUB_sSup +typeChanged (since := "2026-12-02")]
protected theorem isLUB_sSup (s : Set (WithTop α)) : IsLUB s (sSup s) := by
  rcases s.eq_empty_or_nonempty with rfl | hs <;> simp [isLUB_sSup', *]

@[to_dual (attr := deprecated isGLB_csInf +typeChanged (since := "2026-12-02"))]
theorem isGLB_sInf' {β : Type*} [ConditionallyCompleteLattice β] {s : Set (WithTop β)}
    (hs : BddBelow s) : IsGLB s (sInf s) := by
  refine isGLB_sInf_of_preimage (fun hs' ↦ isGLB_csInf ?_ (bddBelow_preimage_coe.mpr hs)) hs
  rwa [nonempty_preimage_some_iff]

@[deprecated isGLB_sInf +typeChanged (since := "2026-12-02")]
protected theorem isGLB_sInf (s : Set (WithTop α)) : IsGLB s (sInf s) :=
  isGLB_sInf' (OrderBot.bddBelow _)

/-- A version of `WithTop.coe_sSup'` with a more convenient but less general statement. -/
@[norm_cast]
theorem coe_sSup {s : Set α} (hb : BddAbove s) : ↑(sSup s) = (⨆ a ∈ s, ↑a : WithTop α) := by
  rw [coe_sSup' hb, sSup_image]

/-- A version of `WithTop.coe_sInf'` with a more convenient but less general statement. -/
@[norm_cast]
theorem coe_sInf {s : Set α} (hs : s.Nonempty) :
    ↑(sInf s) = (⨅ a ∈ s, ↑a : WithTop α) := by
  rw [coe_sInf' hs (OrderBot.bddBelow s), sInf_image]

end WithTop

instance [ConditionallyCompleteLinearOrder α] :
    ConditionallyCompleteLinearOrderBot (WithBot α) where
