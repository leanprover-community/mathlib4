/-
Copyright (c) 2023 Christopher Hoskin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christopher Hoskin, Violeta Hernández Palacios
-/
module

public import Mathlib.Basic.Finite.Defs
public import Mathlib.Order.CompleteLattice.Defs
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Data.Set.Finite.Range
import Mathlib.Data.Set.Lattice.Bounded

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Sets closed under directed suprema

We say that a set `s` is closed under directed suprema whenever it contains all least upper bounds
for nonempty, directed subsets. Conversely, a set `s` is inaccessible by directed suprema whenever
its complement is closed under directed suprema. Equivalently, if the least upper bound of a
nonempty directed set `t` is contained in `s`, then `t` and `s` must have nonempty intersection.

## Main definitions

* `DirSupClosed`: sets closed under directed suprema.
* `DirSupInacc`: sets inaccessible by directed suprema.
-/

@[expose] public section

variable {α : Type*} {s t : Set α} {D D₁ D₂ : Set (Set α)}

open Set

section Preorder
variable [Preorder α]

/-- A predicate for a set which is closed under directed suprema of nonempty sets.
This is the complement of a `DirSupInaccOn` set. -/
def DirSupClosedOn (D : Set (Set α)) (s : Set α) : Prop :=
  ∀ ⦃d⦄, d ∈ D → d ⊆ s → d.Nonempty → DirectedOn (· ≤ ·) d → ∀ ⦃a⦄, IsLUB d a → a ∈ s

/-- A predicate for a set which is inaccessible by directed suprema of nonempty sets in `D`.
This is the complement of a `DirSupClosedOn` set. -/
def DirSupInaccOn (D : Set (Set α)) (s : Set α) : Prop :=
  ∀ ⦃d⦄, d ∈ D → d.Nonempty → DirectedOn (· ≤ ·) d → ∀ ⦃a⦄, IsLUB d a → a ∈ s → (d ∩ s).Nonempty

/-- A predicate for a set which is closed under directed suprema of nonempty sets.
This is the complement of a `DirSupInacc` set. -/
def DirSupClosed (s : Set α) : Prop :=
  ∀ ⦃d⦄, d ⊆ s → d.Nonempty → DirectedOn (· ≤ ·) d → ∀ ⦃a⦄, IsLUB d a → a ∈ s

/-- A predicate for a set which is inaccessible by directed suprema of nonempty sets.
This is the complement of a `DirSupClosed` set. -/
def DirSupInacc (s : Set α) : Prop :=
  ∀ ⦃d⦄, d.Nonempty → DirectedOn (· ≤ ·) d → ∀ ⦃a⦄, IsLUB d a → a ∈ s → (d ∩ s).Nonempty

@[simp] lemma dirSupClosedOn_univ : DirSupClosedOn univ s ↔ DirSupClosed s := by
  simp [DirSupClosedOn, DirSupClosed]

@[simp] lemma dirSupInaccOn_univ : DirSupInaccOn univ s ↔ DirSupInacc s := by
  simp [DirSupInaccOn, DirSupInacc]

@[simp] lemma DirSupClosed.dirSupClosedOn : DirSupClosed s → DirSupClosedOn D s := @fun h _ _ ↦ @h _
@[simp] lemma DirSupInacc.dirSupInaccOn : DirSupInacc s → DirSupInaccOn D s := @fun h _ _ ↦ @h _

@[simp] theorem DirSupClosed.of_isEmpty [IsEmpty α] {s : Set α} : DirSupClosed s :=
  fun _ _ ⟨a, _⟩ ↦ isEmptyElim a

@[simp] theorem DirSupInacc.of_isEmpty [IsEmpty α] {s : Set α} : DirSupInacc s :=
  fun _ ⟨a, _⟩ ↦ isEmptyElim a

theorem DirSupClosedOn.of_isEmpty [IsEmpty α] {s : Set α} : DirSupClosedOn D s := by simp
theorem DirSupInaccOn.of_isEmpty [IsEmpty α] {s : Set α} : DirSupInaccOn D s := by simp

@[gcongr]
lemma DirSupClosedOn.mono (hD : D₁ ⊆ D₂) (hf : DirSupClosedOn D₂ s) : DirSupClosedOn D₁ s :=
  fun _ a ↦ hf (hD a)

@[gcongr]
lemma DirSupInaccOn.mono (hD : D₁ ⊆ D₂) (hf : DirSupInaccOn D₂ s) : DirSupInaccOn D₁ s :=
  fun _ a ↦ hf (hD a)

@[simp]
lemma dirSupClosedOn_compl : DirSupClosedOn D sᶜ ↔ DirSupInaccOn D s := by
  simp_rw [DirSupClosedOn, DirSupInaccOn, ← not_disjoint_iff_nonempty_inter]
  grind

@[simp]
lemma dirSupClosed_compl : DirSupClosed sᶜ ↔ DirSupInacc s := by
  rw [← dirSupClosedOn_univ, dirSupClosedOn_compl, dirSupInaccOn_univ]

@[simp]
lemma dirSupInaccOn_compl : DirSupInaccOn D sᶜ ↔ DirSupClosedOn D s := by
  rw [← dirSupClosedOn_compl, compl_compl]

@[simp]
lemma dirSupInacc_compl : DirSupInacc sᶜ ↔ DirSupClosed s := by
  rw [← dirSupClosed_compl, compl_compl]

alias ⟨DirSupInaccOn.of_compl, DirSupInaccOn.compl⟩ := dirSupClosedOn_compl
alias ⟨DirSupClosedOn.of_compl, DirSupClosedOn.compl⟩ := dirSupInaccOn_compl
alias ⟨DirSupInacc.of_compl, DirSupInacc.compl⟩ := dirSupClosed_compl
alias ⟨DirSupClosed.of_compl, DirSupClosed.compl⟩ := dirSupInacc_compl

@[simp] theorem DirSupClosed.empty : DirSupClosed (∅ : Set α) := by simp [DirSupClosed]
@[simp] theorem DirSupInacc.empty : DirSupInacc (∅ : Set α) := by simp [DirSupInacc]
theorem DirSupClosedOn.empty : DirSupClosedOn D ∅ := by simp
theorem DirSupInaccOn.empty : DirSupInaccOn D ∅ := by simp

@[simp] theorem DirSupClosed.univ : DirSupClosed (univ : Set α) := by simp [DirSupClosed]
@[simp] theorem DirSupInacc.univ : DirSupInacc (univ : Set α) := by simp [← compl_empty]
theorem DirSupClosedOn.univ : DirSupClosedOn D univ := by simp
theorem DirSupInaccOn.univ : DirSupInaccOn D univ := by simp

theorem DirSupClosedOn.sInter {s : Set (Set α)} (hs : ∀ x ∈ s, DirSupClosedOn D x) :
    DirSupClosedOn D (⋂₀ s) :=
  fun _d hD hds hd hd' _a ha t ht ↦ hs t ht hD (hds.trans fun _x hx ↦ hx _ ht) hd hd' ha

theorem DirSupClosed.sInter {s : Set (Set α)} (hs : ∀ x ∈ s, DirSupClosed x) :
    DirSupClosed (⋂₀ s) := by
  simpa using DirSupClosedOn.sInter fun x hx ↦ (hs x hx).dirSupClosedOn (D := .univ)

theorem DirSupInaccOn.sUnion {s : Set (Set α)} (hs : ∀ x ∈ s, DirSupInaccOn D x) :
    DirSupInaccOn D (⋃₀ s) := by
  rw [← dirSupClosedOn_compl, Set.compl_sUnion]
  apply DirSupClosedOn.sInter
  rintro x ⟨x, hx, rfl⟩
  exact (hs x hx).compl

theorem DirSupInacc.sUnion {s : Set (Set α)} (hs : ∀ x ∈ s, DirSupInacc x) :
    DirSupInacc (⋃₀ s) := by
  simpa using DirSupInaccOn.sUnion fun x hx ↦ (hs x hx).dirSupInaccOn (D := .univ)

theorem DirSupClosedOn.iInter {ι} {f : ι → Set α} (hs : ∀ i, DirSupClosedOn D (f i)) :
    DirSupClosedOn D (⋂ i, f i) := by
  rw [← sInter_range f]
  exact DirSupClosedOn.sInter (by simpa)

theorem DirSupClosed.iInter {ι} {f : ι → Set α} (hs : ∀ i, DirSupClosed (f i)) :
    DirSupClosed (⋂ i, f i) := by
  rw [← sInter_range f]
  exact DirSupClosed.sInter (by simpa)

theorem DirSupInaccOn.iUnion {ι} {f : ι → Set α} (hs : ∀ i, DirSupInaccOn D (f i)) :
    DirSupInaccOn D (⋃ i, f i) := by
  rw [← sUnion_range f]
  exact DirSupInaccOn.sUnion (by simpa)

theorem DirSupInacc.iUnion {ι} {f : ι → Set α} (hs : ∀ i, DirSupInacc (f i)) :
    DirSupInacc (⋃ i, f i) := by
  rw [← sUnion_range f]
  exact DirSupInacc.sUnion (by simpa)

lemma DirSupClosedOn.inter (hs : DirSupClosedOn D s) (ht : DirSupClosedOn D t) :
    DirSupClosedOn D (s ∩ t) := by
  rw [← sInter_pair]
  refine .sInter ?_
  simpa [hs]

lemma DirSupClosed.inter (hs : DirSupClosed s) (ht : DirSupClosed t) : DirSupClosed (s ∩ t) := by
  simpa using hs.dirSupClosedOn.inter ht.dirSupClosedOn (D := .univ)

lemma DirSupInaccOn.union (hs : DirSupInaccOn D s) (ht : DirSupInaccOn D t) :
    DirSupInaccOn D (s ∪ t) := by
  rw [← dirSupClosedOn_compl, compl_union]; exact hs.compl.inter ht.compl

lemma DirSupInacc.union (hs : DirSupInacc s) (ht : DirSupInacc t) : DirSupInacc (s ∪ t) := by
  simpa using hs.dirSupInaccOn.union ht.dirSupInaccOn (D := .univ)

theorem DirSupClosedOn.union (hDL : IsLowerSet D)
    (hs : DirSupClosedOn D s) (ht : DirSupClosedOn D t) : DirSupClosedOn D (s ∪ t) := by
  intro d hD hdu hd₀ hd₁ a ha
  have hdst : d ∩ s ∪ d ∩ t = d := by grind
  wlog h : DirectedOn (· ≤ ·) (d ∩ s) ∧ IsCofinalFor (d ∩ t) (d ∩ s)
  · rw [union_comm] at hdu hdst ⊢
    exact this hDL ht hs hD hdu hd₀ hd₁ ha hdst <|
      (directedOn_union_iff.mp (by rwa [hdst])).resolve_right h
  obtain ⟨hds, hcof⟩ := h
  have hcof' : IsCofinalFor d (d ∩ s) := hcof.union_right.mono_left hdst.ge
  exact .inl <| hs (hDL inter_subset_left hD) inter_subset_right
    (hcof'.nonempty hd₀) hds (ha.of_isCofinalFor inter_subset_left hcof')

theorem DirSupInaccOn.inter (hDL : IsLowerSet D)
    (hs : DirSupInaccOn D s) (ht : DirSupInaccOn D t) : DirSupInaccOn D (s ∩ t) := by
  rw [← dirSupClosedOn_compl, compl_inter]; exact hs.compl.union hDL ht.compl

theorem DirSupClosed.union (hs : DirSupClosed s) (ht : DirSupClosed t) : DirSupClosed (s ∪ t) := by
  simpa using hs.dirSupClosedOn.union isLowerSet_univ ht.dirSupClosedOn

theorem DirSupInacc.inter (hs : DirSupInacc s) (ht : DirSupInacc t) : DirSupInacc (s ∩ t) := by
  simpa using hs.dirSupInaccOn.inter isLowerSet_univ ht.dirSupInaccOn

protected theorem DirSupClosedOn.sUnion {s : Set (Set α)} (hD : IsLowerSet D) (hs : s.Finite)
    (h : ∀ t ∈ s, DirSupClosedOn D t) : DirSupClosedOn D (⋃₀ s) :=
  hs.induction_on_subset s (by simp) fun {a} _ hmem _ _ ↦ by simpa using h a hmem |>.union hD

protected theorem DirSupInaccOn.sInter {s : Set (Set α)} (hD : IsLowerSet D) (hs : s.Finite)
    (h : ∀ t ∈ s, DirSupInaccOn D t) : DirSupInaccOn D (⋂₀ s) :=
  hs.induction_on_subset s (by simp) fun {a} _ hmem _ _ ↦ by simpa using h a hmem |>.inter hD

protected theorem DirSupClosedOn.iUnion {ι : Sort*} [Finite ι] {s : ι → Set α} (hD : IsLowerSet D)
    (h : ∀ i, DirSupClosedOn D (s i)) : DirSupClosedOn D (⋃ i, s i) :=
  .sUnion hD (Set.finite_range s) (by simpa)

protected theorem DirSupInaccOn.iInter {ι : Sort*} [Finite ι] {s : ι → Set α} (hD : IsLowerSet D)
    (h : ∀ i, DirSupInaccOn D (s i)) : DirSupInaccOn D (⋂ i, s i) :=
  .sInter hD (Set.finite_range s) (by simpa)

protected theorem DirSupClosedOn.iUnion₂ {ι : Sort*} {κ : ι → Sort*} [Finite ι] [∀ i, Finite (κ i)]
    {s : ∀ i, κ i → Set α} (hD : IsLowerSet D) (h : ∀ i j, DirSupClosedOn D (s i j)) :
    DirSupClosedOn D (⋃ (i) (j), s i j) :=
  .iUnion hD (.iUnion hD <| h ·)

protected theorem DirSupInaccOn.iInter₂ {ι : Sort*} {κ : ι → Sort*} [Finite ι] [∀ i, Finite (κ i)]
    {s : ∀ i, κ i → Set α} (hD : IsLowerSet D) (h : ∀ i j, DirSupInaccOn D (s i j)) :
    DirSupInaccOn D (⋂ (i) (j), s i j) :=
  .iInter hD (.iInter hD <| h ·)

protected theorem DirSupClosed.sUnion {s : Set (Set α)} (hs : s.Finite)
    (h : ∀ t ∈ s, DirSupClosed t) : DirSupClosed (⋃₀ s) :=
  dirSupClosedOn_univ.mp <| .sUnion isLowerSet_univ hs (h · · |>.dirSupClosedOn)

protected theorem DirSupInacc.sInter {s : Set (Set α)} (hs : s.Finite)
    (h : ∀ t ∈ s, DirSupInacc t) : DirSupInacc (⋂₀ s) :=
  dirSupInaccOn_univ.mp <| .sInter isLowerSet_univ hs (h · · |>.dirSupInaccOn)

protected theorem DirSupClosed.iUnion {ι : Sort*} [Finite ι] {s : ι → Set α}
    (h : ∀ i, DirSupClosed (s i)) : DirSupClosed (⋃ i, s i) :=
  .sUnion (Set.finite_range s) (by simpa)

protected theorem DirSupInacc.iInter {ι : Sort*} [Finite ι] {s : ι → Set α}
    (h : ∀ i, DirSupInacc (s i)) : DirSupInacc (⋂ i, s i) :=
  .sInter (Set.finite_range s) (by simpa)

protected theorem DirSupClosed.iUnion₂ {ι : Sort*} {κ : ι → Sort*} [Finite ι] [∀ i, Finite (κ i)]
    {s : ∀ i, κ i → Set α} (h : ∀ i j, DirSupClosed (s i j)) : DirSupClosed (⋃ (i) (j), s i j) :=
  .iUnion (.iUnion <| h ·)

protected theorem DirSupInacc.iInter₂ {ι : Sort*} {κ : ι → Sort*} [Finite ι] [∀ i, Finite (κ i)]
    {s : ∀ i, κ i → Set α} (h : ∀ i j, DirSupInacc (s i j)) : DirSupInacc (⋂ (i) (j), s i j) :=
  .iInter (.iInter <| h ·)

theorem DirSupInaccOn.of_inter_subset
    (h : ∀ ⦃d : Set α⦄, d ∈ D → d.Nonempty → DirectedOn (· ≤ ·) d →
      ∀ ⦃a : α⦄, IsLUB d a → a ∈ s → ∃ b ∈ d, Ici b ∩ d ⊆ s) : DirSupInaccOn D s := by
  intro d hd₀ hd₁ hd₂ a hda hd₃
  obtain ⟨b, hbd, hb⟩ := h hd₀ hd₁ hd₂ hda hd₃
  exact ⟨b, hbd, hb ⟨le_rfl, hbd⟩⟩

theorem DirSupInacc.of_inter_subset
    (h : ∀ ⦃d : Set α⦄, d.Nonempty → DirectedOn (· ≤ ·) d →
      ∀ ⦃a : α⦄, IsLUB d a → a ∈ s → ∃ b ∈ d, Ici b ∩ d ⊆ s) : DirSupInacc s :=
  dirSupInaccOn_univ.1 (.of_inter_subset (by simpa))

/-- The condition `(d ∩ s).Nonempty` in `DirSupInaccOn` can be replaced with the stronger
`∃ b ∈ d, Ici b ∩ d ⊆ s` (under mild assumptions on `D`). -/
theorem dirSupInaccOn_iff_inter_subset (hDL : IsLowerSet D) :
    DirSupInaccOn D s ↔ ∀ ⦃d : Set α⦄, d ∈ D → d.Nonempty → DirectedOn (· ≤ ·) d →
      ∀ ⦃a : α⦄, IsLUB d a → a ∈ s → ∃ b ∈ d, Ici b ∩ d ⊆ s where
  mpr := .of_inter_subset
  mp h t hD ht₀ ht₁ a ha has := by
    by_contra! H
    have hcof : IsCofinalFor t (t \ s) := by grind [IsCofinalFor, not_subset]
    obtain ⟨x, hx, hxs⟩ := h (hDL sdiff_subset hD) (hcof.nonempty ht₀)
      (ht₁.of_isCofinalFor sdiff_subset hcof)
      (ha.of_isCofinalFor sdiff_subset hcof) has
    exact hx.2 hxs

/-- The condition `(d ∩ s).Nonempty` in `DirSupInacc` can be replaced with the stronger
`∃ b ∈ d, Ici b ∩ d ⊆ s`. -/
theorem dirSupInacc_iff_inter_subset :
    DirSupInacc s ↔ ∀ ⦃d : Set α⦄, d.Nonempty → DirectedOn (· ≤ ·) d →
      ∀ ⦃a : α⦄, IsLUB d a → a ∈ s → ∃ b ∈ d, Ici b ∩ d ⊆ s := by
  simpa using dirSupInaccOn_iff_inter_subset isLowerSet_univ

lemma IsUpperSet.dirSupClosed (hs : IsUpperSet s) : DirSupClosed s :=
  fun _d hds ⟨_b, hb⟩ _ _a ha ↦ hs (ha.1 hb) <| hds hb

lemma IsUpperSet.dirSupClosedOn (hs : IsUpperSet s) : DirSupClosedOn D s :=
  hs.dirSupClosed.dirSupClosedOn

lemma IsLowerSet.dirSupInacc (hs : IsLowerSet s) : DirSupInacc s :=
  .of_compl hs.compl.dirSupClosed

lemma IsLowerSet.dirSupInaccOn (hs : IsLowerSet s) : DirSupInaccOn D s :=
  .of_compl hs.compl.dirSupClosedOn

theorem DirSupClosed.mem_imp_of_antisymmRel (hs : DirSupClosed s) {a b : α}
    (h : AntisymmRel (· ≤ ·) a b) (ha : a ∈ s) : b ∈ s := by
  apply hs (singleton_subset_iff.2 ha) ⟨a, rfl⟩ (directedOn_singleton a)
  rw [← isLUB_congr_of_antisymmRel h]
  exact isLUB_singleton

theorem DirSupClosed.mem_iff_of_antisymmRel (hs : DirSupClosed s) {a b : α}
    (h : AntisymmRel (· ≤ ·) a b) : a ∈ s ↔ b ∈ s :=
  ⟨hs.mem_imp_of_antisymmRel h, hs.mem_imp_of_antisymmRel h.symm⟩

theorem DirSupInacc.mem_iff_of_antisymmRel (hs : DirSupInacc s) {a b : α}
    (h : AntisymmRel (· ≤ ·) a b) : a ∈ s ↔ b ∈ s := by
  simpa [not_iff_not] using hs.compl.mem_iff_of_antisymmRel h

protected theorem DirSupClosed.Iic (a : α) : DirSupClosed (Iic a) :=
  fun _d h _ _ _a ha ↦ (isLUB_le_iff ha).2 h

@[deprecated (since := "2026-10-16")] alias dirSupClosed_Iic := DirSupClosed.Iic

protected theorem DirSupClosedOn.Iic (a : α) : DirSupClosedOn D (Iic a) :=
  (DirSupClosed.Iic a).dirSupClosedOn

@[deprecated (since := "2026-10-16")] alias dirSupClosedOn_Iic := DirSupClosedOn.Iic

protected theorem DirSupInacc.Iic (a : α) : DirSupInacc (Iic a) :=
  (IsLowerSet.Iic a).dirSupInacc

@[deprecated (since := "2026-10-16")] alias dirSupInacc_Iic := DirSupInacc.Iic

protected theorem DirSupInaccOn.Iic (a : α) : DirSupInaccOn D (Iic a) :=
  (IsLowerSet.Iic a).dirSupInaccOn

@[deprecated (since := "2026-10-16")] alias dirSupInaccOn_Iic := DirSupInaccOn.Iic

protected lemma DirSupClosed.Ioi (a : α) : DirSupClosed (Ioi a) :=
  IsUpperSet.Ioi a |>.dirSupClosed

protected lemma DirSupClosedOn.Ioi (a : α) : DirSupClosedOn D (Ioi a) :=
  DirSupClosed.Ioi a |>.dirSupClosedOn

protected lemma DirSupClosed.Ici (a : α) : DirSupClosed (Ici a) :=
  IsUpperSet.Ici a |>.dirSupClosed

protected lemma DirSupClosedOn.Ici (a : α) : DirSupClosedOn D (Ici a) :=
  (DirSupClosed.Ici a).dirSupClosedOn

end Preorder

section PartialOrder
variable [PartialOrder α]

theorem dirSupClosed_singleton (a : α) : DirSupClosed {a} := by
  intro d hda hdn _ b hb
  rw [hdn.subset_singleton_iff] at hda
  subst hda
  exact mem_singleton_of_eq (hb.unique isLUB_singleton)

theorem dirSupClosedOn_singleton (a : α) : DirSupClosedOn D {a} :=
  (dirSupClosed_singleton a).dirSupClosedOn

theorem Set.Finite.dirSupClosed {s : Set α} (h : s.Finite) : DirSupClosed s := by
  rw [← s.iUnion_of_singleton_coe]
  have := h.to_subtype
  exact .iUnion (dirSupClosed_singleton ·.val)

theorem Set.Finite.dirSupClosedOn (hD : IsLowerSet D) {s : Set α} (h : s.Finite) :
    DirSupClosedOn D s := by
  rw [← s.iUnion_of_singleton_coe]
  have := h.to_subtype
  exact .iUnion hD (dirSupClosedOn_singleton ·.val)

end PartialOrder

section LinearOrder
variable [LinearOrder α]

theorem dirSupClosedOn_iff_of_linearOrder :
    DirSupClosedOn D s ↔ ∀ ⦃d⦄, d ∈ D → d ⊆ s → d.Nonempty → ∀ ⦃a⦄, IsLUB d a → a ∈ s := by
  simp [DirSupClosedOn]

theorem dirSupClosed_iff_of_linearOrder :
    DirSupClosed s ↔ ∀ ⦃d⦄, d ⊆ s → d.Nonempty → ∀ ⦃a⦄, IsLUB d a → a ∈ s := by
  simp [DirSupClosed]

theorem dirSupInaccOn_iff_of_linearOrder :
    DirSupInaccOn D s ↔
      ∀ ⦃d⦄, d ∈ D → d.Nonempty → ∀ ⦃a⦄, IsLUB d a → a ∈ s → (d ∩ s).Nonempty := by
  simp [DirSupInaccOn]

theorem dirSupInacc_iff_of_linearOrder :
    DirSupInacc s ↔ ∀ ⦃d⦄, d.Nonempty → ∀ ⦃a⦄, IsLUB d a → a ∈ s → (d ∩ s).Nonempty := by
  simp [DirSupInacc]

protected lemma DirSupInacc.Ioi (a : α) : DirSupInacc (Ioi a) := by
  simpa using (DirSupClosed.Iic a).compl

protected lemma DirSupInaccOn.Ioi (a : α) : DirSupInaccOn D (Ioi a) :=
  DirSupInacc.Ioi a |>.dirSupInaccOn

end LinearOrder

section CompleteLattice
variable [CompleteLattice α]

lemma dirSupClosedOn_iff_forall_sSup : DirSupClosedOn D s ↔
    ∀ ⦃d⦄, d ∈ D → d ⊆ s → d.Nonempty → DirectedOn (· ≤ ·) d → sSup d ∈ s := by
  simp [DirSupClosedOn, isLUB_iff_sSup_eq]

lemma dirSupInaccOn_iff_forall_sSup : DirSupInaccOn D s ↔
    ∀ ⦃d⦄, d ∈ D → d.Nonempty → DirectedOn (· ≤ ·) d → sSup d ∈ s → (d ∩ s).Nonempty := by
  simp [DirSupInaccOn, isLUB_iff_sSup_eq]

lemma dirSupClosed_iff_forall_sSup : DirSupClosed s ↔
    ∀ ⦃d⦄, d ⊆ s → d.Nonempty → DirectedOn (· ≤ ·) d → sSup d ∈ s := by
  simp [DirSupClosed, isLUB_iff_sSup_eq]

lemma dirSupInacc_iff_forall_sSup : DirSupInacc s ↔
    ∀ ⦃d⦄, d.Nonempty → DirectedOn (· ≤ ·) d → sSup d ∈ s → (d ∩ s).Nonempty := by
  simp [DirSupInacc, isLUB_iff_sSup_eq]

end CompleteLattice
