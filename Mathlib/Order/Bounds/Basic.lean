/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yury Kudryashov
-/
module

public import Mathlib.Order.Antisymmetrization
public import Mathlib.Order.BoundedOrder.Monotone
public import Mathlib.Order.Directed
public import Mathlib.Order.Interval.Set.Basic
public import Mathlib.Order.SetNotation
public import Mathlib.Order.WellFounded

/-!
# Upper / lower bounds

In this file we prove various lemmas about upper/lower bounds of a set:
monotonicity, behaviour under `∪`, `∩`, `insert`,
and provide formulas for `∅`, `univ`, and intervals.
-/

@[expose] public section

open Function Set

open OrderDual (toDual ofDual)

variable {α β γ : Type*} {ι : Sort*}

section

variable [Preorder α] {s t u : Set α} {a b : α}

@[to_dual]
theorem mem_upperBounds : a ∈ upperBounds s ↔ ∀ x ∈ s, x ≤ a :=
  Iff.rfl

@[to_dual]
lemma mem_upperBounds_iff_subset_Iic : a ∈ upperBounds s ↔ s ⊆ Iic a := Iff.rfl

@[to_dual]
theorem bddAbove_def : BddAbove s ↔ ∃ x, ∀ y ∈ s, y ≤ x :=
  Iff.rfl

@[to_dual (attr := simp) bounded_ge]
theorem Set.bounded_le : Set.Bounded LE.le s ↔ BddAbove s :=
  .rfl

@[to_dual]
theorem top_mem_upperBounds [OrderTop α] (s : Set α) : ⊤ ∈ upperBounds s := fun _ _ => le_top

@[to_dual (attr := simp)]
theorem isLeast_bot_iff [OrderBot α] : IsLeast s ⊥ ↔ ⊥ ∈ s :=
  and_iff_left <| bot_mem_lowerBounds _

/-- A set `s` is not bounded above if and only if for each `x` there exists `y ∈ s` such that `x`
is not greater than or equal to `y`. This version only assumes `Preorder` structure and uses
`¬(y ≤ x)`. A version for linear orders is called `not_bddAbove_iff`. -/
@[to_dual
/-- A set `s` is not bounded below if and only if for each `x` there exists `y ∈ s` such that `x`
is not less than or equal to `y`. This version only assumes `Preorder` structure and uses
`¬(x ≤ y)`. A version for linear orders is called `not_bddBelow_iff`. -/]
theorem not_bddAbove_iff' : ¬BddAbove s ↔ ∀ x, ∃ y ∈ s, ¬y ≤ x := by
  simp [BddAbove, upperBounds, Set.Nonempty]

/-- A set `s` is not bounded above if and only if for each `x` there exists `y ∈ s` that is greater
than `x`. A version for preorders is called `not_bddAbove_iff'`. -/
@[to_dual
/-- A set `s` is not bounded below if and only if for each `x` there exists `y ∈ s` that is less
than `x`. A version for preorders is called `not_bddBelow_iff'`. -/]
theorem not_bddAbove_iff {α : Type*} [LinearOrder α] {s : Set α} :
    ¬BddAbove s ↔ ∀ x, ∃ y ∈ s, x < y := by
  simp only [not_bddAbove_iff', not_le]

@[to_dual (attr := simp)]
lemma bddAbove_preimage_ofDual {s : Set α} : BddAbove (ofDual ⁻¹' s) ↔ BddBelow s := Iff.rfl

@[to_dual (attr := simp)]
lemma bddAbove_preimage_toDual {s : Set αᵒᵈ} : BddAbove (toDual ⁻¹' s) ↔ BddBelow s := Iff.rfl

@[to_dual]
theorem BddAbove.dual (h : BddAbove s) : BddBelow (ofDual ⁻¹' s) :=
  h

@[to_dual]
theorem IsLeast.dual (h : IsLeast s a) : IsGreatest (ofDual ⁻¹' s) (toDual a) :=
  h

@[to_dual]
theorem IsLUB.dual (h : IsLUB s a) : IsGLB (ofDual ⁻¹' s) (toDual a) :=
  h

@[to_dual]
theorem isLUB_ulift {s : Set (ULift α)} {a : ULift α} :
    IsLUB s a ↔ IsLUB (ULift.up ⁻¹' s) a.down :=
  ⟨fun h ↦ ⟨fun _ hx ↦ h.1 hx, fun _ hb ↦ h.2 fun _ hx ↦ hb hx⟩,
    fun h ↦ ⟨fun _ hx ↦ h.1 hx, fun _ hb ↦ h.2 fun _ hx ↦ hb hx⟩⟩

/-- If `a` is the least element of a set `s`, then subtype `s` is an order with bottom element. -/
@[to_dual
/-- If `a` is the greatest element of a set `s`, then subtype `s` is an order with top element. -/]
abbrev IsLeast.orderBot (h : IsLeast s a) :
    OrderBot s where
  bot := ⟨a, h.1⟩
  bot_le := Subtype.forall.2 h.2

@[to_dual]
theorem isLUB_congr (h : upperBounds s = upperBounds t) : IsLUB s a ↔ IsLUB t a := by
  rw [IsLUB, IsLUB, h]

/-! ## Cofinality -/

@[to_dual]
theorem IsCofinal.isCofinalFor (h : IsCofinal s) (t : Set α) : IsCofinalFor t s :=
  fun a _ ↦ h a

@[to_dual]
theorem IsCofinalFor.isCofinal_right (hst : IsCofinalFor s t) (ht : IsCofinal s) : IsCofinal t := by
  intro a
  obtain ⟨b, hb, hab⟩ := ht a
  obtain ⟨c, hc, hbc⟩ := hst hb
  exact ⟨c, hc, hab.trans hbc⟩

@[to_dual (attr := simp)]
lemma IsCofinalFor.of_subset (hst : s ⊆ t) : IsCofinalFor s t :=
  fun a ha ↦ ⟨a, hst ha, le_rfl⟩

@[to_dual]
alias LE.le.isCofinalFor := IsCofinalFor.of_subset

@[to_dual (attr := refl)]
protected lemma IsCofinalFor.rfl : IsCofinalFor s s := .of_subset .rfl

@[to_dual]
protected lemma IsCofinalFor.trans (hst : IsCofinalFor s t) (htu : IsCofinalFor t u) :
    IsCofinalFor s u :=
  fun _a ha ↦ let ⟨_b, hb, hab⟩ := hst ha; let ⟨c, hc, hbc⟩ := htu hb; ⟨c, hc, hab.trans hbc⟩

@[to_dual]
protected lemma IsCofinalFor.mono_left (hst : s ⊆ t) (htu : IsCofinalFor t u) :
    IsCofinalFor s u := hst.isCofinalFor.trans htu

@[to_dual]
protected lemma IsCofinalFor.mono_right (htu : t ⊆ u) (hst : IsCofinalFor s t) :
    IsCofinalFor s u := hst.trans htu.isCofinalFor

@[to_dual]
lemma DirectedOn.isCofinalFor_fst_image_prod_snd_image {β : Type*} [Preorder β] {s : Set (α × β)}
    (hs : DirectedOn (· ≤ ·) s) : IsCofinalFor ((Prod.fst '' s) ×ˢ (Prod.snd '' s)) s := by
  rintro ⟨_, _⟩ ⟨⟨x, hx, rfl⟩, y, hy, rfl⟩
  obtain ⟨z, hz, hxz, hyz⟩ := hs _ hx _ hy
  exact ⟨z, hz, hxz.1, hyz.2⟩

@[to_dual]
lemma IsCofinalFor.nonempty (h : IsCofinalFor s t) (hs : s.Nonempty) : t.Nonempty :=
  let ⟨_, ha⟩ := hs; let ⟨b, hb, _⟩ := h ha; ⟨b, hb⟩

@[to_dual]
theorem IsCofinalFor.union_left (hc : IsCofinalFor s t) : IsCofinalFor (s ∪ t) t := by
  rintro a (has | hat)
  · exact hc has
  · exact ⟨a, hat, le_rfl⟩

@[to_dual]
theorem IsCofinalFor.union_right (hc : IsCofinalFor s t) : IsCofinalFor (t ∪ s) t := by
  rw [union_comm]
  exact hc.union_left

theorem DirectedOn.of_isCofinalFor (hd : DirectedOn (· ≤ ·) t)
    (hst : s ⊆ t) (hc : IsCofinalFor t s) : DirectedOn (· ≤ ·) s := by
  intro x hx y hy
  obtain ⟨z, hz, hxz, hyz⟩ := hd x (hst hx) y (hst hy)
  obtain ⟨w, hw, hzw⟩ := hc hz
  exact ⟨w, hw, hxz.trans hzw, hyz.trans hzw⟩

theorem isCofinalFor_or_isCofinalFor_of_directedOn_union (h : DirectedOn (· ≤ ·) (s ∪ t)) :
    IsCofinalFor t s ∨ IsCofinalFor s t := by
  rw [or_iff_not_imp_left]
  intro hts x hx
  simp only [IsCofinalFor, not_forall, not_exists, not_and] at hts
  obtain ⟨y, hy, hys⟩ := hts
  obtain ⟨z, (hzs | hzt), hxz, hyz⟩ := h x (.inl hx) y (.inr hy)
  · cases hys z hzs hyz
  · exact ⟨z, hzt, hxz⟩

theorem directedOn_union_iff :
    DirectedOn (· ≤ ·) (s ∪ t) ↔
      DirectedOn (· ≤ ·) s ∧ IsCofinalFor t s ∨ DirectedOn (· ≤ ·) t ∧ IsCofinalFor s t := by
  refine ⟨fun h ↦ ?_, ?_⟩
  · rcases isCofinalFor_or_isCofinalFor_of_directedOn_union h with hts | hst
    · exact .inl ⟨DirectedOn.of_isCofinalFor h subset_union_left hts.union_right, hts⟩
    · exact .inr ⟨DirectedOn.of_isCofinalFor h subset_union_right hst.union_left, hst⟩
  · rintro (⟨hs, hts⟩ | ⟨ht, hst⟩) x hx y hy
    · obtain ⟨x', hx', hxx'⟩ := hts.union_right hx
      obtain ⟨y', hy', hyy'⟩ := hts.union_right hy
      obtain ⟨z, hz, hx'z, hy'z⟩ := hs x' hx' y' hy'
      exact ⟨z, .inl hz, hxx'.trans hx'z, hyy'.trans hy'z⟩
    · obtain ⟨x', hx', hxx'⟩ := hst.union_left hx
      obtain ⟨y', hy', hyy'⟩ := hst.union_left hy
      obtain ⟨z, hz, hx'z, hy'z⟩ := ht x' hx' y' hy'
      exact ⟨z, .inr hz, hxx'.trans hx'z, hyy'.trans hy'z⟩

theorem directedOn_or_directedOn_of_union (h : DirectedOn (· ≤ ·) (s ∪ t)) :
    DirectedOn (· ≤ ·) s ∨ DirectedOn (· ≤ ·) t := by
  rw [directedOn_union_iff] at h
  tauto

theorem directedOn_or_directedOn_of_union'
    (hn : (s ∪ t).Nonempty) (h : DirectedOn (· ≤ ·) (s ∪ t)) :
    DirectedOn (· ≤ ·) s ∧ s.Nonempty ∨ DirectedOn (· ≤ ·) t ∧ t.Nonempty := by
  obtain h | h := directedOn_or_directedOn_of_union h
  · obtain rfl | hs := s.eq_empty_or_nonempty
    · aesop
    · exact .inl ⟨h, hs⟩
  · obtain rfl | ht := t.eq_empty_or_nonempty
    · aesop
    · exact .inr ⟨h, ht⟩

@[to_dual (attr := simp)]
theorem IsCofinal.univ : IsCofinal (@univ α) :=
  fun a ↦ ⟨a, ⟨⟩, le_rfl⟩

@[to_dual]
instance : Inhabited {s : Set α // IsCofinal s} :=
  ⟨_, .univ⟩

@[to_dual]
theorem IsCofinal.of_isEmpty [IsEmpty α] {s : Set α} : IsCofinal s :=
  fun a ↦ isEmptyElim a

@[to_dual]
theorem isCofinal_empty_iff : IsCofinal (∅ : Set α) ↔ IsEmpty α := by
  refine ⟨fun h ↦ ⟨fun a ↦ ?_⟩, fun h ↦ .of_isEmpty⟩
  simpa using h a

@[to_dual]
theorem IsCofinal.nonempty [Nonempty α] {s : Set α} (hs : IsCofinal s) : s.Nonempty := by
  inhabit α
  exact (hs default).imp fun _ ↦ And.left

@[to_dual (attr := simp)]
theorem isCofinal_singleton_iff {x : α} : IsCofinal {x} ↔ IsTop x := by
  simp [IsCofinal, IsTop]

@[to_dual]
theorem IsCofinal.singleton_top [OrderTop α] : IsCofinal {(⊤ : α)} := by
  simp

@[to_dual (attr := simp)]
theorem not_isCofinal_Iio (x : α) : ¬ IsCofinal (Iio x) := by
  intro hx
  have := hx x
  grind

section PartialOrder
variable {α : Type*} [PartialOrder α]

@[to_dual]
theorem IsCofinal.mem_of_isMax {s : Set α} {a : α} (ha : IsMax a) (hs : IsCofinal s) : a ∈ s := by
  obtain ⟨b, hb, hb'⟩ := hs a
  rwa [ha.eq_of_ge hb'] at hb

@[to_dual]
theorem IsCofinal.top_mem [OrderTop α] {s : Set α} (hs : IsCofinal s) : ⊤ ∈ s :=
  hs.mem_of_isMax isMax_top

@[to_dual (attr := simp)]
theorem isCofinal_iff_top_mem [OrderTop α] {s : Set α} : IsCofinal s ↔ ⊤ ∈ s :=
  ⟨IsCofinal.top_mem, fun hs _ ↦ ⟨⊤, hs, le_top⟩⟩

variable [IsDirectedOrder α]

@[to_dual]
theorem IsCofinal.inter_of_isUpperSet_left {s t : Set α} (hs : IsCofinal s) (ht : IsUpperSet t)
    (ht₀ : t.Nonempty) : IsCofinal (t ∩ s) := by
  intro y
  obtain ⟨x, hx⟩ := ht₀
  obtain ⟨m, hxm, hym⟩ := exists_ge_ge x y
  obtain ⟨z, hz, hyz⟩ := hs m
  exact ⟨z, ⟨ht (hxm.trans hyz) hx, hz⟩, hym.trans hyz⟩

@[to_dual]
theorem IsCofinal.inter_of_isUpperSet_right {s t : Set α} (hs : IsCofinal s) (ht : IsUpperSet t)
    (ht₀ : t.Nonempty) : IsCofinal (s ∩ t) := by
  rw [inter_comm]
  exact hs.inter_of_isUpperSet_left ht ht₀

@[to_dual]
theorem IsUpperSet.isCofinal {s : Set α} (hs : IsUpperSet s) (hs₀ : s.Nonempty) : IsCofinal s := by
  simpa using IsCofinal.univ.inter_of_isUpperSet_left hs hs₀

@[to_dual (attr := simp)]
protected theorem IsCofinal.Ici (x : α) : IsCofinal (Ici x) := by
  simpa using (IsUpperSet.Ici x).isCofinal

@[to_dual (attr := simp)]
protected theorem IsCofinal.Ioi [NoMaxOrder α] (x : α) : IsCofinal (Ioi x) := by
  simpa using (IsUpperSet.Ioi x).isCofinal

end PartialOrder

section LinearOrder
variable {α : Type*} [LinearOrder α]

@[to_dual]
theorem not_isCofinal_iff {s : Set α} : ¬ IsCofinal s ↔ ∃ x, ∀ y ∈ s, y < x := by
  simp [IsCofinal]

@[to_dual]
theorem BddAbove.of_not_isCofinal {s : Set α} (h : ¬ IsCofinal s) : BddAbove s := by
  rw [not_isCofinal_iff] at h
  obtain ⟨x, h⟩ := h
  exact ⟨x, fun y hy ↦ (h y hy).le⟩

theorem IsCofinal.of_not_bddAbove {s : Set α} (h : ¬ BddAbove s) : IsCofinal s := by
  contrapose h
  exact .of_not_isCofinal h

/-- In a linear order with no maximum, cofinal sets are the same as sets that are
unbounded above. -/
@[to_dual
/-- In a linear order with no minimum, coinitial sets are the same as sets that are
unbounded below. -/]
theorem not_isCofinal_iff_bddAbove [NoMaxOrder α] {s : Set α} : ¬ IsCofinal s ↔ BddAbove s := by
  use .of_not_isCofinal
  rw [not_isCofinal_iff]
  rintro ⟨x, h⟩
  obtain ⟨z, hz⟩ := exists_gt x
  exact ⟨z, fun y hy ↦ (h hy).trans_lt hz⟩

@[to_dual] alias ⟨_, BddAbove.not_isCofinal⟩ := not_isCofinal_iff_bddAbove

/-- In a linear order with no maximum, cofinal sets are the same as unbounded sets. -/
@[to_dual
/-- In a linear order with no minimum, coinitial sets are the same as unbounded sets. -/]
theorem not_bddAbove_iff_isCofinal [NoMaxOrder α] {s : Set α} : ¬ BddAbove s ↔ IsCofinal s :=
  not_iff_comm.1 not_isCofinal_iff_bddAbove

@[to_dual] alias ⟨_, IsCofinal.not_bddAbove⟩ := not_bddAbove_iff_isCofinal

@[to_dual]
theorem IsCofinal.noMaxOrder [NoMaxOrder α] {s : Set α} (hs : IsCofinal s) : NoMaxOrder s where
  exists_gt x := by
    obtain ⟨y, hxy⟩ := exists_gt x.val
    obtain ⟨z, hz, hyz⟩ := hs y
    exact ⟨⟨z, hz⟩, hxy.trans_le hyz⟩

end LinearOrder

/-!
## Monotonicity
-/

@[to_dual]
theorem upperBounds_mono_set ⦃s t : Set α⦄ (hst : s ⊆ t) : upperBounds t ⊆ upperBounds s :=
  fun _ hb _ h => hb <| hst h

@[to_dual (attr := gcongr)]
lemma upperBounds_mono_of_isCofinalFor (hst : IsCofinalFor s t) : upperBounds t ⊆ upperBounds s :=
  fun _a ha _b hb ↦ let ⟨_c, hc, hbc⟩ := hst hb; hbc.trans (ha hc)

@[to_dual]
theorem upperBounds_mono_mem ⦃a b⦄ (hab : a ≤ b) : a ∈ upperBounds s → b ∈ upperBounds s :=
  fun ha _ h => le_trans (ha h) hab

@[to_dual]
theorem upperBounds_mono ⦃s t : Set α⦄ (hst : s ⊆ t) ⦃a b⦄ (hab : a ≤ b) :
    a ∈ upperBounds t → b ∈ upperBounds s := fun ha =>
  upperBounds_mono_set hst <| upperBounds_mono_mem hab ha

/-- If `s ⊆ t` and `t` is bounded above, then so is `s`. -/
@[to_dual (attr := gcongr) /-- If `s ⊆ t` and `t` is bounded below, then so is `s`. -/]
theorem BddAbove.mono ⦃s t : Set α⦄ (h : s ⊆ t) : BddAbove t → BddAbove s :=
  Nonempty.mono <| upperBounds_mono_set h

/-- If the range of a function `g` is bounded above, then `g ∘ f` is bounded above for all functions
`f`. -/
@[to_dual /-- If the range of a function `g` is bounded below, then `g ∘ f` is bounded below for all
functions `f`. -/]
theorem BddAbove.range_comp_right (f : γ → β) {g : β → α}
    (hg : BddAbove (Set.range g)) : BddAbove (Set.range (g ∘ f)) :=
  hg.mono (range_comp_subset_range f g)

/-- If `a` is a least upper bound for sets `s` and `p`, then it is a least upper bound for any
set `t`, `s ⊆ t ⊆ p`. -/
@[to_dual /-- If `a` is a greatest lower bound for sets `s` and `p`, then it is a greater lower
bound for any set `t`, `s ⊆ t ⊆ p`. -/]
theorem IsLUB.of_subset_of_superset {s t p : Set α} (hs : IsLUB s a) (hp : IsLUB p a) (hst : s ⊆ t)
    (htp : t ⊆ p) : IsLUB t a :=
  ⟨upperBounds_mono_set htp hp.1, lowerBounds_mono_set (upperBounds_mono_set hst) hs.2⟩

/-- The least upper bound of a set is also the least upper bound of any cofinal subset. -/
@[to_dual /-- The greatest lower bound of a set is also the greatest lower bound of any
coinitial subset. -/]
theorem IsLUB.of_isCofinalFor {s t : Set α} (hs : IsLUB s a) (hts : t ⊆ s)
    (hst : IsCofinalFor s t) : IsLUB t a :=
  ⟨upperBounds_mono_set hts hs.1, fun _b hb ↦ hs.2 (upperBounds_mono_of_isCofinalFor hst hb)⟩

@[to_dual]
theorem IsLeast.mono (ha : IsLeast s a) (hb : IsLeast t b) (hst : s ⊆ t) : b ≤ a :=
  hb.2 (hst ha.1)

@[to_dual]
theorem IsLUB.mono (ha : IsLUB s a) (hb : IsLUB t b) (hst : s ⊆ t) : a ≤ b :=
  IsLeast.mono hb ha <| upperBounds_mono_set hst

@[to_dual]
theorem IsCofinal.mono {s t : Set α} (h : s ⊆ t) (hs : IsCofinal s) : IsCofinal t := by
  intro a
  obtain ⟨b, hb, hb'⟩ := hs a
  exact ⟨b, h hb, hb'⟩

@[to_dual]
theorem subset_lowerBounds_upperBounds (s : Set α) : s ⊆ lowerBounds (upperBounds s) :=
  fun _ hx _ hy => hy hx

@[to_dual]
theorem Set.Nonempty.bddAbove_lowerBounds (hs : s.Nonempty) : BddAbove (lowerBounds s) :=
  hs.mono (subset_upperBounds_lowerBounds s)

/-!
## Conversions
-/

@[to_dual]
theorem IsLeast.isGLB (h : IsLeast s a) : IsGLB s a :=
  ⟨h.2, fun _ hb => hb h.1⟩

@[to_dual]
theorem IsGLB.isLeast (h : IsGLB s a) (hmem : a ∈ s) : IsLeast s a :=
  ⟨hmem, h.left⟩

@[to_dual]
theorem isLeast_iff_isGLB_and_mem : IsLeast s a ↔ IsGLB s a ∧ a ∈ s :=
  ⟨fun h ↦ ⟨h.isGLB, h.left⟩, fun ⟨h, hmem⟩ ↦ h.isLeast hmem⟩

@[to_dual]
theorem IsLUB.upperBounds_eq (h : IsLUB s a) : upperBounds s = Ici a :=
  Set.ext fun _ => ⟨fun hb => h.2 hb, fun hb => upperBounds_mono_mem hb h.1⟩

@[to_dual]
theorem IsLeast.lowerBounds_eq (h : IsLeast s a) : lowerBounds s = Iic a :=
  h.isGLB.lowerBounds_eq

@[to_dual]
theorem IsGreatest.lt_iff (h : IsGreatest s a) : a < b ↔ ∀ x ∈ s, x < b :=
  ⟨fun hlt _x hx => (h.2 hx).trans_lt hlt, fun h' => h' _ h.1⟩

@[to_dual]
theorem IsGreatest.le_iff (h : IsGreatest s a) : b ≤ a ↔ ∃ x ∈ s, b ≤ x :=
  ⟨fun hle ↦ ⟨a, h.1, hle⟩, fun ⟨_, hxs, hxb⟩ ↦ hxb.trans (h.2 hxs)⟩

@[to_dual le_isGLB_iff]
theorem isLUB_le_iff (h : IsLUB s a) : a ≤ b ↔ b ∈ upperBounds s := by
  rw [h.upperBounds_eq]
  rfl

@[to_dual]
theorem isLUB_iff_le_iff : IsLUB s a ↔ ∀ b, a ≤ b ↔ b ∈ upperBounds s :=
  ⟨fun h _ => isLUB_le_iff h, fun H => ⟨(H _).1 le_rfl, fun b hb => (H b).2 hb⟩⟩

/-- If `s` has a least upper bound, then it is bounded above. -/
@[to_dual /-- If `s` has a greatest lower bound, then it is bounded below. -/]
theorem IsLUB.bddAbove (h : IsLUB s a) : BddAbove s :=
  ⟨a, h.1⟩

/-- If `s` has a greatest element, then it is bounded above. -/
@[to_dual /-- If `s` has a least element, then it is bounded below. -/]
theorem IsGreatest.bddAbove (h : IsGreatest s a) : BddAbove s :=
  ⟨a, h.2⟩

@[to_dual]
theorem IsLeast.nonempty (h : IsLeast s a) : s.Nonempty :=
  ⟨a, h.1⟩

/-!
## Union and intersection
-/

@[to_dual (attr := simp)]
theorem upperBounds_union : upperBounds (s ∪ t) = upperBounds s ∩ upperBounds t :=
  Subset.antisymm (fun _ hb => ⟨fun _ hx => hb (Or.inl hx), fun _ hx => hb (Or.inr hx)⟩)
    fun _ hb _ hx => hx.elim (fun hs => hb.1 hs) fun ht => hb.2 ht

@[to_dual]
theorem union_upperBounds_subset_upperBounds_inter :
    upperBounds s ∪ upperBounds t ⊆ upperBounds (s ∩ t) :=
  union_subset (upperBounds_mono_set inter_subset_left)
    (upperBounds_mono_set inter_subset_right)

@[to_dual]
theorem isLeast_union_iff {a : α} {s t : Set α} :
    IsLeast (s ∪ t) a ↔ IsLeast s a ∧ a ∈ lowerBounds t ∨ a ∈ lowerBounds s ∧ IsLeast t a := by
  simp [IsLeast, lowerBounds_union, or_and_right, and_comm (a := a ∈ t), and_assoc]

/-- If `s` is bounded, then so is `s ∩ t` -/
@[to_dual /-- If `s` is bounded, then so is `s ∩ t` -/]
theorem BddAbove.inter_of_left (h : BddAbove s) : BddAbove (s ∩ t) :=
  h.mono inter_subset_left

/-- If `t` is bounded, then so is `s ∩ t` -/
@[to_dual /-- If `t` is bounded, then so is `s ∩ t` -/]
theorem BddAbove.inter_of_right (h : BddAbove t) : BddAbove (s ∩ t) :=
  h.mono inter_subset_right

/-- In a directed order, the union of bounded above sets is bounded above. -/
@[to_dual /-- In a codirected order, the union of bounded below sets is bounded below. -/]
theorem BddAbove.union [IsDirectedOrder α] {s t : Set α} :
    BddAbove s → BddAbove t → BddAbove (s ∪ t) := by
  rintro ⟨a, ha⟩ ⟨b, hb⟩
  obtain ⟨c, hca, hcb⟩ := exists_ge_ge a b
  rw [BddAbove, upperBounds_union]
  exact ⟨c, upperBounds_mono_mem hca ha, upperBounds_mono_mem hcb hb⟩

/-- In a directed order, the union of two sets is bounded above if and only if both sets are. -/
@[to_dual
/-- In a codirected order, the union of two sets is bounded below if and only if both sets are. -/]
theorem bddAbove_union [IsDirectedOrder α] {s t : Set α} :
    BddAbove (s ∪ t) ↔ BddAbove s ∧ BddAbove t :=
  ⟨fun h => ⟨h.mono subset_union_left, h.mono subset_union_right⟩, fun h =>
    h.1.union h.2⟩

@[to_dual]
theorem bbdAbove_range_sup {ι : Sort*} {α : Type*} [SemilatticeSup α] {f g : ι → α}
    (hf : BddAbove <| range f) (hg : BddAbove <| range g) :
    BddAbove <| range fun x ↦ f x ⊔ g x := by
  have ⟨af, haf⟩ := hf
  have ⟨ag, hag⟩ := hg
  exact ⟨af ⊔ ag, fun a ⟨i, ha⟩ ↦ ha ▸ sup_le_sup (haf ⟨i, rfl⟩) (hag ⟨i, rfl⟩)⟩

@[to_dual]
theorem bbdAbove_range_left_of_sup {ι : Sort*} {α : Type*} [SemilatticeSup α] {f g : ι → α}
    (h : BddAbove <| range fun x ↦ f x ⊔ g x) : BddAbove <| range f := by
  have ⟨b, hb⟩ := h
  exact ⟨b, fun a ⟨i, ha⟩ ↦ ha ▸ le_sup_left.trans (hb ⟨i, rfl⟩)⟩

@[to_dual]
theorem bbdAbove_range_right_of_sup {ι : Sort*} {α : Type*} [SemilatticeSup α] {f g : ι → α}
    (h : BddAbove <| range fun x ↦ f x ⊔ g x) : BddAbove <| range g := by
  have ⟨b, hb⟩ := h
  exact ⟨b, fun a ⟨i, ha⟩ ↦ ha ▸ le_sup_right.trans (hb ⟨i, rfl⟩)⟩

@[to_dual]
theorem bbdAbove_range_sup_iff {ι : Sort*} {α : Type*} [SemilatticeSup α] {f g : ι → α} :
    BddAbove (range fun x ↦ f x ⊔ g x) ↔ BddAbove (range f) ∧ BddAbove (range g) where
  mp h := ⟨bbdAbove_range_left_of_sup h, bbdAbove_range_right_of_sup h⟩
  mpr := fun ⟨hf, hg⟩ ↦ bbdAbove_range_sup hf hg

/-- If `a` is the least upper bound of `s` and `b` is the least upper bound of `t`,
then `a ⊔ b` is the least upper bound of `s ∪ t`. -/
@[to_dual /-- If `a` is the greatest lower bound of `s` and `b` is the greatest lower bound of `t`,
then `a ⊓ b` is the greatest lower bound of `s ∪ t`. -/]
theorem IsLUB.union [SemilatticeSup γ] {a b : γ} {s t : Set γ} (hs : IsLUB s a) (ht : IsLUB t b) :
    IsLUB (s ∪ t) (a ⊔ b) :=
  ⟨fun _ h =>
    h.casesOn (fun h => le_sup_of_le_left <| hs.left h) fun h => le_sup_of_le_right <| ht.left h,
    fun _ hc =>
    sup_le (hs.right fun _ hd => hc <| Or.inl hd) (ht.right fun _ hd => hc <| Or.inr hd)⟩

/-- If `a` is the least element of `s` and `b` is the least element of `t`,
then `min a b` is the least element of `s ∪ t`. -/
@[to_dual /-- If `a` is the greatest element of `s` and `b` is the greatest element of `t`,
then `max a b` is the greatest element of `s ∪ t`. -/]
theorem IsLeast.union [LinearOrder γ] {a b : γ} {s t : Set γ} (ha : IsLeast s a)
    (hb : IsLeast t b) : IsLeast (s ∪ t) (min a b) :=
  ⟨by rcases le_total a b with h | h <;> simp [h, ha.1, hb.1], (ha.isGLB.union hb.isGLB).1⟩

@[to_dual]
theorem IsLUB.inter_Ici_of_mem [LinearOrder γ] {s : Set γ} {a b : γ} (ha : IsLUB s a) (hb : b ∈ s) :
    IsLUB (s ∩ Ici b) a :=
  ⟨fun _ hx => ha.1 hx.1, fun c hc =>
    have hbc : b ≤ c := hc ⟨hb, le_rfl⟩
    ha.2 fun x hx => ((le_total x b).elim fun hxb => hxb.trans hbc) fun hbx => hc ⟨hx, hbx⟩⟩

theorem bddAbove_iff_exists_ge [SemilatticeSup γ] {s : Set γ} (x₀ : γ) :
    BddAbove s ↔ ∃ x, x₀ ≤ x ∧ ∀ y ∈ s, y ≤ x := by
  rw [bddAbove_def, exists_ge_and_iff_exists]
  exact Monotone.ball fun x _ => monotone_le

@[to_dual existing bddAbove_iff_exists_ge]
theorem bddBelow_iff_exists_le [SemilatticeInf γ] {s : Set γ} (x₀ : γ) :
    BddBelow s ↔ ∃ x, x ≤ x₀ ∧ ∀ y ∈ s, x ≤ y :=
  bddAbove_iff_exists_ge (toDual x₀)

@[to_dual exists_le]
theorem BddAbove.exists_ge [SemilatticeSup γ] {s : Set γ} (hs : BddAbove s) (x₀ : γ) :
    ∃ x, x₀ ≤ x ∧ ∀ y ∈ s, y ≤ x :=
  (bddAbove_iff_exists_ge x₀).mp hs

/-!
## Specific sets

### Unbounded intervals
-/

@[to_dual]
theorem isLeast_Ici : IsLeast (Ici a) a :=
  ⟨self_mem_Ici, fun _ => id⟩

@[to_dual]
theorem isLUB_Iic : IsLUB (Iic a) a :=
  isGreatest_Iic.isLUB

@[to_dual]
theorem upperBounds_Iic : upperBounds (Iic a) = Ici a :=
  isLUB_Iic.upperBounds_eq

@[to_dual]
theorem bddAbove_Iic : BddAbove (Iic a) :=
  isLUB_Iic.bddAbove

@[to_dual]
theorem bddAbove_Iio : BddAbove (Iio a) :=
  ⟨a, fun _ hx => le_of_lt hx⟩

@[to_dual]
theorem le_of_isLUB_Iio (a : α) (hb : IsLUB (Iio a) b) : b ≤ a :=
  (isLUB_le_iff hb).mpr fun _ hk => le_of_lt hk

@[to_dual]
theorem lub_Iio_eq_self_or_Iio_eq_Iic [PartialOrder γ] {j : γ} (i : γ) (hj : IsLUB (Iio i) j) :
    j = i ∨ Iio i = Iic j := by
  rcases eq_or_lt_of_le (le_of_isLUB_Iio i hj) with hj_eq_i | hj_lt_i
  · exact Or.inl hj_eq_i
  · right
    exact Set.ext fun k => ⟨fun hk_lt => hj.1 hk_lt, fun hk_le_j => lt_of_le_of_lt hk_le_j hj_lt_i⟩
section

variable [LinearOrder γ]

@[to_dual]
theorem exists_lub_Iio (i : γ) : ∃ j, IsLUB (Iio i) j := by
  by_cases! h_exists_lt : ∃ j, j ∈ upperBounds (Iio i) ∧ j < i
  · obtain ⟨j, hj_ub, hj_lt_i⟩ := h_exists_lt
    exact ⟨j, hj_ub, fun k hk_ub => hk_ub hj_lt_i⟩
  · refine ⟨i, fun j hj => le_of_lt hj, ?_⟩
    rw [mem_lowerBounds]
    exact h_exists_lt

variable [DenselyOrdered γ]

@[to_dual]
theorem isLUB_Iio {a : γ} : IsLUB (Iio a) a :=
  ⟨fun _ hx => le_of_lt hx, fun _ hy => le_of_forall_lt_imp_le_of_dense hy⟩

@[to_dual]
theorem upperBounds_Iio {a : γ} : upperBounds (Iio a) = Ici a :=
  isLUB_Iio.upperBounds_eq

end

/-!
### Singleton
-/

@[to_dual (attr := simp)]
theorem isGreatest_singleton : IsGreatest {a} a :=
  ⟨mem_singleton_self a, fun _ hx => le_of_eq <| eq_of_mem_singleton hx⟩

@[to_dual (attr := simp)]
theorem isLUB_singleton : IsLUB {a} a :=
  isGreatest_singleton.isLUB

@[to_dual (attr := simp)]
lemma bddAbove_singleton : BddAbove ({a} : Set α) := isLUB_singleton.bddAbove

@[to_dual (attr := simp)]
theorem upperBounds_singleton : upperBounds {a} = Ici a :=
  isLUB_singleton.upperBounds_eq

/-!
### Bounded intervals
-/

@[to_dual (attr := simp)]
lemma bddAbove_Icc : BddAbove (Icc a b) := ⟨b, fun _ => And.right⟩
@[to_dual (attr := simp)]
lemma bddAbove_Ico : BddAbove (Ico a b) := bddAbove_Icc.mono Ico_subset_Icc_self
@[to_dual (attr := simp)]
lemma bddBelow_Ico : BddBelow (Ico a b) := bddBelow_Icc.mono Ico_subset_Icc_self
@[to_dual (attr := simp)]
lemma bddAbove_Ioo : BddAbove (Ioo a b) := bddAbove_Icc.mono Ioo_subset_Icc_self

@[to_dual]
theorem isGreatest_Icc (h : a ≤ b) : IsGreatest (Icc a b) b :=
  ⟨right_mem_Icc.2 h, fun _ => And.right⟩

@[to_dual]
theorem isLUB_Icc (h : a ≤ b) : IsLUB (Icc a b) b :=
  (isGreatest_Icc h).isLUB

@[to_dual]
theorem upperBounds_Icc (h : a ≤ b) : upperBounds (Icc a b) = Ici b :=
  (isLUB_Icc h).upperBounds_eq

@[to_dual]
theorem isGreatest_Ioc (h : a < b) : IsGreatest (Ioc a b) b :=
  ⟨right_mem_Ioc.2 h, fun _ => And.right⟩

@[to_dual]
theorem isLUB_Ioc (h : a < b) : IsLUB (Ioc a b) b :=
  (isGreatest_Ioc h).isLUB

@[to_dual]
theorem upperBounds_Ioc (h : a < b) : upperBounds (Ioc a b) = Ici b :=
  (isLUB_Ioc h).upperBounds_eq

section

variable [SemilatticeSup γ] [DenselyOrdered γ]

@[to_dual]
theorem isGLB_Ioo {a b : γ} (h : a < b) : IsGLB (Ioo a b) a :=
  ⟨fun _ hx => hx.1.le, fun x hx => by
    rcases eq_or_lt_of_le (le_sup_right : a ≤ x ⊔ a) with h₁ | h₂
    · exact h₁.symm ▸ le_sup_left
    obtain ⟨y, lty, ylt⟩ := exists_between h₂
    apply (not_lt_of_ge (sup_le (hx ⟨lty, ylt.trans_le (sup_le _ h.le)⟩) lty.le) ylt).elim
    obtain ⟨u, au, ub⟩ := exists_between h
    apply (hx ⟨au, ub⟩).trans ub.le⟩

@[to_dual]
theorem lowerBounds_Ioo {a b : γ} (hab : a < b) : lowerBounds (Ioo a b) = Iic a :=
  (isGLB_Ioo hab).lowerBounds_eq

@[to_dual]
theorem isGLB_Ioc {a b : γ} (hab : a < b) : IsGLB (Ioc a b) a :=
  (isGLB_Ioo hab).of_subset_of_superset (isGLB_Icc hab.le) Ioo_subset_Ioc_self Ioc_subset_Icc_self

@[to_dual]
theorem lowerBounds_Ioc {a b : γ} (hab : a < b) : lowerBounds (Ioc a b) = Iic a :=
  (isGLB_Ioc hab).lowerBounds_eq

end

@[to_dual]
theorem bddBelow_iff_subset_Ici : BddBelow s ↔ ∃ a, s ⊆ Ici a :=
  Iff.rfl

@[to_dual none]
theorem bddBelow_bddAbove_iff_subset_Icc : BddBelow s ∧ BddAbove s ↔ ∃ a b, s ⊆ Icc a b := by
  simp [Ici_inter_Iic.symm, bddBelow_iff_subset_Ici, bddAbove_iff_subset_Iic, exists_and_left,
    exists_and_right]

/-!
### Univ
-/

@[to_dual (attr := simp)]
theorem mem_upperBounds_univ : a ∈ upperBounds univ ↔ IsTop a := by
  simp [mem_upperBounds, IsTop]

@[to_dual (attr := simp)] theorem isGreatest_univ_iff : IsGreatest univ a ↔ IsTop a := by
  simp [IsGreatest, mem_upperBounds, IsTop]

@[to_dual (attr := simp)]
theorem isLUB_univ_iff : IsLUB univ a ↔ IsTop a :=
  ⟨(mem_upperBounds_univ.mp ·.left), (isGreatest_univ_iff.mpr · |>.isLUB)⟩

@[to_dual]
theorem isGreatest_univ [OrderTop α] : IsGreatest (univ : Set α) ⊤ :=
  isGreatest_univ_iff.2 isTop_top

@[to_dual (attr := simp)]
theorem OrderTop.upperBounds_univ [PartialOrder γ] [OrderTop γ] :
    upperBounds (univ : Set γ) = {⊤} := by rw [isGreatest_univ.upperBounds_eq, Ici_top]

@[to_dual]
theorem isLUB_univ [OrderTop α] : IsLUB (univ : Set α) ⊤ :=
  isGreatest_univ.isLUB

@[to_dual (attr := simp)]
theorem NoTopOrder.upperBounds_univ [NoTopOrder α] : upperBounds (univ : Set α) = ∅ :=
  eq_empty_of_subset_empty fun b hb =>
    not_isTop b fun x => hb (mem_univ x)

@[to_dual (attr := simp)]
theorem not_bddAbove_univ [NoTopOrder α] : ¬BddAbove (univ : Set α) := by simp [BddAbove]

/-!
### Empty set
-/

@[to_dual (attr := simp)]
theorem upperBounds_empty : upperBounds (∅ : Set α) = univ := by
  simp only [upperBounds, eq_univ_iff_forall, mem_ofPred_eq, forall_mem_empty, forall_true_iff]

@[to_dual (attr := simp)]
theorem bddAbove_empty [Nonempty α] : BddAbove (∅ : Set α) := by
  simp only [BddAbove, upperBounds_empty, univ_nonempty]

@[to_dual (attr := simp)] theorem isGLB_empty_iff : IsGLB ∅ a ↔ IsTop a := by
  simp [IsGLB]

@[to_dual]
theorem isGLB_empty [OrderTop α] : IsGLB ∅ (⊤ : α) :=
  isGLB_empty_iff.2 isTop_top

@[to_dual]
theorem IsLUB.nonempty [NoBotOrder α] (hs : IsLUB s a) : s.Nonempty :=
  ne_empty_iff_nonempty.1 fun h =>
    not_isBot a fun _ => hs.right <| by rw [h, upperBounds_empty]; exact mem_univ _

@[to_dual]
theorem nonempty_of_not_bddAbove [ha : Nonempty α] (h : ¬BddAbove s) : s.Nonempty :=
  (Nonempty.elim ha) fun x => (not_bddAbove_iff'.1 h x).imp fun _ ha => ha.1

/-!
### insert
-/

/-- Adding a point to a set preserves its boundedness above. -/
@[to_dual (attr := simp) /-- Adding a point to a set preserves its boundedness below. -/]
theorem bddAbove_insert [IsDirectedOrder α] {s : Set α} {a : α} :
    BddAbove (insert a s) ↔ BddAbove s := by
  simp only [insert_eq, bddAbove_union, bddAbove_singleton, true_and]

@[to_dual]
protected theorem BddAbove.insert [IsDirectedOrder α] {s : Set α} (a : α) :
    BddAbove s → BddAbove (insert a s) :=
  bddAbove_insert.2

@[to_dual]
protected theorem IsLUB.insert [SemilatticeSup γ] (a) {b} {s : Set γ} (hs : IsLUB s b) :
    IsLUB (insert a s) (a ⊔ b) := by
  rw [insert_eq]
  exact isLUB_singleton.union hs

@[to_dual]
protected theorem IsGreatest.insert [LinearOrder γ] (a) {b} {s : Set γ} (hs : IsGreatest s b) :
    IsGreatest (insert a s) (max a b) := by
  rw [insert_eq]
  exact isGreatest_singleton.union hs

@[to_dual (attr := simp)]
theorem upperBounds_insert (a : α) (s : Set α) :
    upperBounds (insert a s) = Ici a ∩ upperBounds s := by
  rw [insert_eq, upperBounds_union, upperBounds_singleton]

/-- When there is a global maximum, every set is bounded above. -/
@[to_dual (attr := simp) /-- When there is a global minimum, every set is bounded below. -/]
protected theorem OrderTop.bddAbove [OrderTop α] (s : Set α) : BddAbove s :=
  ⟨⊤, fun a _ => OrderTop.le_top a⟩

/-- Sets are automatically bounded or cobounded in complete lattices. To use the same statements
in complete and conditionally complete lattices but let automation fill automatically the
boundedness proofs in complete lattices, we use the tactic `bddDefault` in the statements,
in the form `(hA : BddAbove A := by bddDefault)`. -/
macro "bddDefault" : tactic =>
  `(tactic| first
    | apply OrderTop.bddAbove
    | apply OrderBot.bddBelow)

/-!
### Pair
-/

@[to_dual]
theorem isLUB_pair [SemilatticeSup γ] {a b : γ} : IsLUB {a, b} (a ⊔ b) :=
  isLUB_singleton.insert _

@[to_dual]
theorem isGreatest_pair [LinearOrder γ] {a b : γ} : IsGreatest {a, b} (max a b) :=
  isGreatest_singleton.insert _

/-!
### Lower/upper bounds
-/

@[to_dual (attr := simp)]
theorem isLUB_lowerBounds : IsLUB (lowerBounds s) a ↔ IsGLB s a :=
  ⟨fun H => ⟨fun _ hx => H.2 <| subset_upperBounds_lowerBounds s hx, H.1⟩, IsGreatest.isLUB⟩

end

section OrderSupSet

variable [Preorder α]

@[to_dual]
protected theorem IsLUB.isLUB_sSup [OrderSupSet α] {s : Set α} {a : α} :
    IsLUB s a → IsLUB s (sSup s) :=
  OrderSupSet.isLUB_sSup_of_isLUB _ _

@[to_dual]
theorem exists_isLUB_iff_isLUB_sSup [OrderSupSet α] {s : Set α} :
    (∃ a, IsLUB s a) ↔ IsLUB s (sSup s) :=
  ⟨fun ⟨_, h⟩ ↦ h.isLUB_sSup, fun h ↦ ⟨_, h⟩⟩

@[to_dual]
theorem exists_isBot_iff_isBot_sSup_empty [OrderSupSet α] :
    (∃ a : α, IsBot a) ↔ IsBot (sSup (∅ : Set α)) := by
  simpa only [isLUB_empty_iff] using exists_isLUB_iff_isLUB_sSup (s := ∅)

/-- Constructs an `OrderInfSet` from an `OrderSupSet` by defining the infimum of a set as the
supremum of its lower bounds. -/
@[to_dual
/-- Constructs an `OrderSupSet` from an `OrderInfSet` by defining the supremum of a set as the
infimum of its upper bounds. -/]
abbrev OrderInfSet.ofOrderSupSet [OrderSupSet α] :
    OrderInfSet α where
  sInf s := sSup (lowerBounds s)
  isGLB_sInf_of_isGLB _ _ h := isLUB_lowerBounds.mp h.isLUB.isLUB_sSup

open Classical in
/-- Noncomputably constructs a "supremum" for an arbitrary set using the axiom of choice
such that it is the actual supremum of the set if one exists, and the default value `d`
otherwise. -/
@[to_dual (attr := instance_reducible, simps -isSimp)
/-- Noncomputably constructs an "infimum" for an arbitrary set using the axiom of choice
such that it is the actual infimum of the set if one exists, and the default value `d`
otherwise. -/]
noncomputable def OrderSupSet.choose (d : α) :
    OrderSupSet α where
  sSup s := if h : ∃ x, IsLUB s x then h.choose else d
  isLUB_sSup_of_isLUB _ _ h := dite_eq_left (Exists.intro _ h) ▸ choose_spec _

/-- Noncomputably constructs a "supremum" for an arbitrary set using the axiom of choice
such that it is the actual supremum of the set if one exists, the bottom element if the supremum
doesn't exist but a bottom element does, and the default value `d` if neither exists.

The junk value satisfies `sSup s = sSup ∅` for any set `s` without a supremum, which is the same
as the convention of `ConditionallyCompleteLinearOrder`. -/
@[to_dual (attr := instance_reducible)
/-- Noncomputably constructs an "infimum" for an arbitrary set using the axiom of choice
such that it is the actual infimum of the set if one exists, the top element if the infimum
doesn't exist but a top element does, and the default value `d` if neither exists.

The junk value satisfies `sInf s = sInf ∅` for any set `s` without an infimum, which is the same
as the convention of `ConditionallyCompleteLinearOrder`. -/]
noncomputable def OrderSupSet.chooseBot (d : α) : OrderSupSet α :=
  .choose ((OrderSupSet.choose d).sSup ∅)

@[to_dual]
theorem OrderSupSet.chooseBot_sSup_of_not_exists {d : α} {s : Set α} (h : ¬∃ x, IsLUB s x) :
    (chooseBot d).sSup s = (chooseBot d).sSup ∅ := by
  simp only [choose_sSup]; split_ifs <;> rfl

@[to_dual]
theorem OrderSupSet.chooseBot_sSup_empty_of_noBotOrder [NoBotOrder α] {d : α} :
    (chooseBot d).sSup ∅ = d := by
  simp [choose_sSup]

end OrderSupSet

section Minimal

variable [Preorder α] {s : Set α} {a b : α}

@[to_dual]
theorem DirectedOn.le_of_minimal (h : DirectedOn (fun x y ↦ y ≤ x) s) (hMin : Minimal (· ∈ s) a)
    (hb : b ∈ s) : a ≤ b := by
  obtain ⟨z, hz, hza, hzb⟩ := h a hMin.1 b hb
  exact (hMin.2 hz hza).trans hzb

@[to_dual]
theorem DirectedOn.minimal_iff_isLeast (h : DirectedOn (fun x y ↦ y ≤ x) s) :
    Minimal (· ∈ s) a ↔ IsLeast s a :=
  ⟨fun hMin ↦ ⟨hMin.1, fun _ hy ↦ h.le_of_minimal hMin hy⟩, fun h ↦ ⟨h.1, fun _ hy _ ↦ h.2 hy⟩⟩

end Minimal

@[to_dual]
theorem minimal_iff_isLeast [LinearOrder α] {s : Set α} {a : α} :
    Minimal (· ∈ s) a ↔ IsLeast s a :=
  (Std.Total.directedOn s).minimal_iff_isLeast

/-!
## (In)equalities with the least upper bound and the greatest lower bound
-/

section Preorder

variable [Preorder α] [Preorder β] {s s' : Set α} {t : Set β} {a b : α}

@[to_dual self (reorder := a b, ha hb)]
theorem lowerBounds_le_upperBounds (ha : a ∈ lowerBounds s) (hb : b ∈ upperBounds s) :
    s.Nonempty → a ≤ b
  | ⟨_, hc⟩ => le_trans (ha hc) (hb hc)

@[to_dual none]
theorem lowerBounds_le_upperBounds_of_nonempty_inter (h : (s ∩ s').Nonempty)
    (ha : a ∈ lowerBounds s) (hb : b ∈ upperBounds s') : a ≤ b := by
  have ⟨x, hx, hx'⟩ := h
  exact le_trans (ha hx) (hb hx')

@[to_dual self (reorder := a b, ha hb)]
theorem isGLB_le_isLUB (ha : IsGLB s a) (hb : IsLUB s b) (hs : s.Nonempty) : a ≤ b :=
  lowerBounds_le_upperBounds ha.1 hb.1 hs

@[to_dual none]
theorem isGLB_le_isLUB_of_nonempty_inter (h : (s ∩ s').Nonempty) (ha : IsGLB s a)
    (hb : IsLUB s' b) : a ≤ b :=
  lowerBounds_le_upperBounds_of_nonempty_inter h ha.left hb.left

@[to_dual lt_isGLB_iff]
theorem isLUB_lt_iff (ha : IsLUB s a) : a < b ↔ ∃ c ∈ upperBounds s, c < b :=
  ⟨fun hb => ⟨a, ha.1, hb⟩, fun ⟨_, hcs, hcb⟩ => lt_of_le_of_lt (ha.2 hcs) hcb⟩

@[to_dual self (reorder := a b, x y, ha hb, hx hy)]
theorem le_of_isLUB_le_isGLB {x y} (ha : IsGLB s a) (hb : IsLUB s b) (hab : b ≤ a) (hx : x ∈ s)
    (hy : y ∈ s) : x ≤ y :=
  calc
    x ≤ b := hb.1 hx
    _ ≤ a := hab
    _ ≤ y := ha.1 hy

@[to_dual (attr := simp)]
lemma upperBounds_prod (hs : s.Nonempty) (ht : t.Nonempty) :
    upperBounds (s ×ˢ t) = upperBounds s ×ˢ upperBounds t := by
  ext; rw [← nonempty_coe_sort] at hs ht; aesop (add simp [upperBounds, Prod.le_def, forall_and])

@[to_dual]
lemma IsLUB.prod {b : β} (hs : s.Nonempty) (ht : t.Nonempty) (ha : IsLUB s a) (hb : IsLUB t b) :
    IsLUB (s ×ˢ t) (a, b) := by simp_all +contextual [IsLUB, IsLeast, lowerBounds]

theorem isLUB_congr_of_antisymmRel {a b : α} (h : AntisymmRel (· ≤ ·) a b) :
    IsLUB s a ↔ IsLUB s b := by
  simp [isLUB_iff_le_iff, h.le_congr_left]

-- TODO: `to_dual` doesn't work with `AntisymmRel`.
theorem isGLB_congr_of_antisymmRel {a b : α} (h : AntisymmRel (· ≤ ·) a b) :
    IsGLB s a ↔ IsGLB s b := by
  simp [isGLB_iff_le_iff, h.le_congr_right]

end Preorder

section PartialOrder

variable [PartialOrder α] {s : Set α} {a b : α}

@[to_dual]
theorem IsLeast.unique (Ha : IsLeast s a) (Hb : IsLeast s b) : a = b :=
  le_antisymm (Ha.right Hb.left) (Hb.right Ha.left)

@[to_dual]
theorem IsLeast.isLeast_iff_eq (Ha : IsLeast s a) : IsLeast s b ↔ a = b :=
  Iff.intro Ha.unique fun h => h ▸ Ha

@[to_dual]
theorem IsLUB.unique (Ha : IsLUB s a) (Hb : IsLUB s b) : a = b :=
  IsLeast.unique Ha Hb

section OrderSupSet

variable [OrderSupSet α]

@[to_dual]
theorem IsLUB.sSup_eq {s : Set α} {a : α} (h : IsLUB s a) :
    sSup s = a :=
  h.isLUB_sSup.unique h

@[to_dual]
theorem IsLUB.iSup_eq {f : ι → α} {a : α} (h : IsLUB (.range f) a) :
    iSup f = a :=
  h.sSup_eq

@[to_dual]
theorem IsLUB.iSup_set_eq {s : Set β} {f : β → α} (H : IsLUB (f '' s) a) :
    ⨆ i : s, f i = a :=
  (image_eq_range f s ▸ H).sSup_eq

@[to_dual (attr := simp)]
theorem sSup_singleton {a : α} : sSup {a} = a :=
  isLUB_singleton.sSup_eq

@[to_dual (attr := simp)]
theorem sSup_empty [OrderBot α] : sSup ∅ = (⊥ : α) :=
  isLUB_empty.sSup_eq

@[to_dual (attr := simp)]
theorem sSup_univ [OrderTop α] : sSup univ = (⊤ : α) :=
  isLUB_univ.sSup_eq

@[to_dual]
theorem sSup_pair {α} [SemilatticeSup α] [OrderSupSet α] {a b : α} : sSup {a, b} = a ⊔ b :=
  isLUB_pair.sSup_eq

/-- This `simp` lemma goes well with `sSup_empty` in a complete lattice. -/
@[to_dual (attr := simp) iInf_of_isEmpty
/-- This `simp` lemma goes well with `sInf_empty` in a complete lattice. -/]
theorem iSup_of_empty' {α ι} [SupSet α] [IsEmpty ι] (f : ι → α) : iSup f = sSup (∅ : Set α) :=
  congr_arg sSup (range_eq_empty f)

@[to_dual]
theorem iSup_of_empty [OrderBot α] [IsEmpty ι] (f : ι → α) : iSup f = ⊥ :=
  (iSup_of_empty' f).trans sSup_empty

@[to_dual]
theorem iSup_const [Nonempty ι] : ⨆ _ : ι, a = a := by
  rw [iSup, range_const, sSup_singleton]

@[to_dual le_iInf_const]
theorem iSup_const_le [OrderBot α] : ⨆ _ : ι, a ≤ a := by
  obtain h | h := isEmpty_or_nonempty ι
  · simp
  · simp [iSup_const]

@[to_dual]
lemma iSup_unique [Unique ι] (f : ι → α) : ⨆ i, f i = f default := by
  simp only [congr_arg f (Unique.eq_default _), iSup_const]

@[to_dual (attr := simp)]
theorem iSup_bot [OrderBot α] : (⨆ _ : ι, ⊥ : α) = ⊥ :=
  bot_unique iSup_const_le

end OrderSupSet

@[to_dual self (reorder := a b, Ha Hb)]
theorem Set.subsingleton_of_isLUB_le_isGLB (Ha : IsGLB s a) (Hb : IsLUB s b) (hab : b ≤ a) :
    s.Subsingleton := fun _ hx _ hy =>
  le_antisymm (le_of_isLUB_le_isGLB Ha Hb hab hx hy) (le_of_isLUB_le_isGLB Ha Hb hab hy hx)

@[to_dual self (reorder := a b, Ha Hb)]
theorem isGLB_lt_isLUB_of_ne (Ha : IsGLB s a) (Hb : IsLUB s b) {x y} (Hx : x ∈ s) (Hy : y ∈ s)
    (Hxy : x ≠ y) : a < b :=
  lt_iff_le_not_ge.2
    ⟨lowerBounds_le_upperBounds Ha.1 Hb.1 ⟨x, Hx⟩, fun hab =>
      Hxy <| Set.subsingleton_of_isLUB_le_isGLB Ha Hb hab Hx Hy⟩

end PartialOrder

section LinearOrder

variable [LinearOrder α] {s : Set α} {a b : α}

@[to_dual isGLB_lt_iff]
theorem lt_isLUB_iff (h : IsLUB s a) : b < a ↔ ∃ c ∈ s, b < c := by
  simp_rw [← not_le, isLUB_le_iff h, mem_upperBounds, not_forall, not_le, exists_prop]

@[to_dual none]
theorem IsLUB.exists_between (h : IsLUB s a) (hb : b < a) : ∃ c ∈ s, b < c ∧ c ≤ a :=
  let ⟨c, hcs, hbc⟩ := (lt_isLUB_iff h).1 hb
  ⟨c, hcs, hbc, h.1 hcs⟩

@[to_dual none]
theorem IsLUB.exists_between' (h : IsLUB s a) (h' : a ∉ s) (hb : b < a) : ∃ c ∈ s, b < c ∧ c < a :=
  let ⟨c, hcs, hbc, hca⟩ := h.exists_between hb
  ⟨c, hcs, hbc, hca.lt_of_ne fun hac => h' <| hac ▸ hcs⟩

@[to_dual none]
theorem IsGLB.exists_between (h : IsGLB s a) (hb : a < b) : ∃ c ∈ s, a ≤ c ∧ c < b :=
  let ⟨c, hcs, hbc⟩ := (isGLB_lt_iff h).1 hb
  ⟨c, hcs, h.1 hcs, hbc⟩

@[to_dual none]
theorem IsGLB.exists_between' (h : IsGLB s a) (h' : a ∉ s) (hb : a < b) : ∃ c ∈ s, a < c ∧ c < b :=
  let ⟨c, hcs, hac, hcb⟩ := h.exists_between hb
  ⟨c, hcs, hac.lt_of_ne fun hac => h' <| hac.symm ▸ hcs, hcb⟩

@[to_dual]
theorem WellFoundedLT.isLeast_min [WellFoundedLT α] (hs₀ : s.Nonempty) :
    IsLeast s (WellFoundedLT.min s hs₀) :=
  ⟨wellFounded_lt.min_mem s hs₀, fun _ ↦ WellFoundedLT.min_le⟩

@[to_dual]
theorem IsGLB.min_eq [WellFoundedLT α] (hs : IsGLB s a) (hs₀ : s.Nonempty) :
    WellFoundedLT.min s hs₀ = a :=
  (IsLeast.isGLB (WellFoundedLT.isLeast_min hs₀)).unique hs

@[to_dual]
theorem IsGLB.isLeast_of_wellFoundedLT [WellFoundedLT α] (hs : IsGLB s a) (hs₀ : s.Nonempty) :
    IsLeast s a := by
  rw [← hs.min_eq hs₀]
  exact WellFoundedLT.isLeast_min hs₀

@[to_dual]
theorem IsGLB.mem_of_wellFoundedLT [WellFoundedLT α] (hs : IsGLB s a) (hs₀ : s.Nonempty) : a ∈ s :=
  (hs.isLeast_of_wellFoundedLT hs₀).1

end LinearOrder

theorem isGreatest_himp [GeneralizedHeytingAlgebra α] (a b : α) :
    IsGreatest {w | w ⊓ a ≤ b} (a ⇨ b) := by
  simp [IsGreatest, mem_upperBounds]

theorem isLeast_sdiff [GeneralizedCoheytingAlgebra α] (a b : α) :
    IsLeast {w | a ≤ b ⊔ w} (a \ b) := by
  simp [IsLeast, mem_lowerBounds]

theorem isGreatest_compl [HeytingAlgebra α] (a : α) :
    IsGreatest {w | Disjoint w a} (aᶜ) := by
  simpa only [himp_bot, disjoint_iff_inf_le] using isGreatest_himp a ⊥

theorem isLeast_hnot [CoheytingAlgebra α] (a : α) :
    IsLeast {w | Codisjoint a w} (￢a) := by
  simpa only [CoheytingAlgebra.top_sdiff, codisjoint_iff_le_sup] using isLeast_sdiff ⊤ a

instance Nat.instDecidableIsLeast (p : ℕ → Prop) (n : ℕ) [DecidablePred p] :
    Decidable (IsLeast { n : ℕ | p n } n) :=
  decidable_of_iff (p n ∧ ∀ k < n, ¬p k) <| .and .rfl <| by
    simp [mem_lowerBounds, @imp_not_comm _ (p _)]

/-- An alternative constructor for `SemilatticeSup` using `IsLUB`. -/
@[to_dual (attr := instance_reducible)
/-- An alternative constructor for `SemilatticeInf` using `IsGLB`. -/]
def SemilatticeSup.ofIsLUB [PartialOrder α] (sup : α → α → α)
    (isLUB_pair : ∀ a b, IsLUB {a, b} (sup a b)) :
    SemilatticeSup α where
  sup := sup
  le_sup_left a b := (isLUB_pair a b).1 (mem_insert_self _ _)
  le_sup_right a b := (isLUB_pair a b).1 (mem_insert_of_mem _ (mem_singleton_self _))
  sup_le a b _ hac hbc := (isLUB_pair a b).2 (forall_insert_of_forall (forall_eq.mpr hbc) hac)

/-- An alternative constructor for `Lattice` using `IsLUB` and `IsGLB`. -/
@[instance_reducible, to_dual self (reorder := 3 4, 5 6)]
def Lattice.ofIsLUBofIsGLB [PartialOrder α] (sup inf : α → α → α)
    (isLUB_pair : ∀ a b, IsLUB {a, b} (sup a b)) (isGLB_pair : ∀ a b, IsGLB {a, b} (inf a b)) :
    Lattice α where
  __ := SemilatticeSup.ofIsLUB sup isLUB_pair
  __ := SemilatticeInf.ofIsGLB inf isGLB_pair
