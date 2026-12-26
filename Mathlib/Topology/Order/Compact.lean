/-
Copyright (c) 2021 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Yury Kudryashov
-/
module

public import Mathlib.Topology.Algebra.Support
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Topology.Order.LocalExtr

/-!
# Compactness of a closed interval

In this file we prove that a closed interval in a conditionally complete linear ordered type with
order topology (or a product of such types) is compact.

We prove the extreme value theorem (`IsCompact.exists_isMinOn`, `IsCompact.exists_isMaxOn`):
a continuous function on a compact set takes its minimum and maximum values. We provide many
variations of this theorem.

We also prove that the image of a closed interval under a continuous map is a closed interval, see
`ContinuousOn.image_Icc`.

## Tags

compact, extreme value theorem
-/

public section

open Filter OrderDual TopologicalSpace Function Set

open scoped Filter Topology

/-!
### Compactness of a closed interval

In this section we define a typeclass `CompactIccSpace X` saying that all closed intervals in `X`
are compact. Then we provide an instance for a `ConditionallyCompleteLinearOrder` and prove that
the product (both `X × β` and an indexed product) of spaces with this property inherits the
property.

We also prove some simple lemmas about spaces with this property.
-/

/-- This typeclass says that all closed intervals in `X` are compact. This is true for all
conditionally complete linear orders with order topology and products (finite or infinite)
of such spaces. -/
class CompactIccSpace (X : Type*) [TopologicalSpace X] [Preorder X] : Prop where
  /-- A closed interval `Set.Icc a b` is a compact set for all `a` and `b`. -/
  isCompact_Icc : ∀ {a b : X}, IsCompact (Icc a b)

export CompactIccSpace (isCompact_Icc)
attribute [compactness .] isCompact_Icc

variable {X : Type*}

-- TODO: make it the definition
lemma CompactIccSpace.mk' [TopologicalSpace X] [Preorder X]
    (h : ∀ {a b : X}, a ≤ b → IsCompact (Icc a b)) : CompactIccSpace X where
  isCompact_Icc {a b} := by_cases h fun hab => by rw [Icc_eq_empty hab]; exact isCompact_empty

-- TODO: drop one `'`
lemma CompactIccSpace.mk'' [TopologicalSpace X] [PartialOrder X]
    (h : ∀ {a b : X}, a < b → IsCompact (Icc a b)) : CompactIccSpace X :=
  .mk' fun hab => hab.eq_or_lt.elim (by rintro rfl; simp) h

instance [TopologicalSpace X] [Preorder X] [CompactIccSpace X] : CompactIccSpace (Xᵒᵈ) where
  isCompact_Icc := by
    intro a b
    convert! isCompact_Icc (X := X) (a := b) (b := a) using 1
    exact Icc_toDual (α := X)

/-- A closed interval in a conditionally complete linear order is compact. -/
instance (priority := 100) ConditionallyCompleteLinearOrder.toCompactIccSpace (X : Type*)
    [ConditionallyCompleteLinearOrder X] [TopologicalSpace X] [OrderTopology X] :
    CompactIccSpace X := ⟨fun {_ _} ↦ ConditionallyCompleteLinearOrder.isCompact_Icc _ _⟩

instance {ι : Type*} {X : ι → Type*} [∀ i, Preorder (X i)] [∀ i, TopologicalSpace (X i)]
    [∀ i, CompactIccSpace (X i)] : CompactIccSpace (∀ i, X i) :=
  ⟨fun {a b} => (pi_univ_Icc a b ▸ isCompact_univ_pi) fun _ => isCompact_Icc⟩

instance Pi.compact_Icc_space' {α X : Type*} [Preorder X] [TopologicalSpace X]
    [CompactIccSpace X] : CompactIccSpace (α → X) :=
  inferInstance

instance {X Y : Type*} [Preorder X] [TopologicalSpace X] [CompactIccSpace X] [Preorder Y]
    [TopologicalSpace Y] [CompactIccSpace Y] : CompactIccSpace (X × Y) :=
  ⟨fun {a b} => (Icc_prod_eq a b).symm ▸ isCompact_Icc.prod isCompact_Icc⟩

/-- An unordered closed interval is compact. -/
@[compactness .]
theorem isCompact_uIcc {X : Type*} [LinearOrder X] [TopologicalSpace X] [CompactIccSpace X]
    {a b : X} : IsCompact (uIcc a b) :=
  isCompact_Icc

section OrderClosed

variable [TopologicalSpace X] [Preorder X] [OrderClosedTopology X] [CompactIccSpace X]

@[compactness .]
lemma isCompact_closure_Ioc {a b : X} : IsCompact (closure (Ioc a b)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure <|
    closure_minimal Ioc_subset_Icc_self isClosed_Icc

@[compactness .]
lemma isCompact_closure_Ico {a b : X} : IsCompact (closure (Ico a b)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure <|
    closure_minimal Ico_subset_Icc_self isClosed_Icc

@[compactness .]
lemma isCompact_closure_Ioo {a b : X} : IsCompact (closure (Ioo a b)) :=
  isCompact_Icc.of_isClosed_subset isClosed_closure <|
    closure_minimal Ioo_subset_Icc_self isClosed_Icc

end OrderClosed

@[compactness .]
lemma isCompact_closure_uIoc [TopologicalSpace X] [LinearOrder X] [OrderClosedTopology X]
    [CompactIccSpace X] {a b : X} : IsCompact (closure (uIoc a b)) :=
  isCompact_uIcc.of_isClosed_subset isClosed_closure <|
    closure_minimal uIoc_subset_uIcc isClosed_Icc

-- See note [lower instance priority]
/--
A complete linear order is a compact space.

We do not register an instance for a `[CompactIccSpace X]` because this would only add instances
for products (indexed or not) of complete linear orders, and we have instances with higher priority
that cover these cases.
-/
instance (priority := 100) compactSpace_of_completeLinearOrder {X : Type*} [CompleteLinearOrder X]
    [TopologicalSpace X] [OrderTopology X] : CompactSpace X :=
  ⟨by simp only [← Icc_bot_top, isCompact_Icc]⟩

section

variable {X : Type*} [Preorder X] [TopologicalSpace X] [CompactIccSpace X]

instance compactSpace_Icc (a b : X) : CompactSpace (Icc a b) :=
  isCompact_iff_compactSpace.mp isCompact_Icc

end

section openIntervals
variable {X : Type*} [LinearOrder X] [TopologicalSpace X] [OrderTopology X] [DenselyOrdered X]

/-- `Set.Ico a b` is only compact if it is empty. -/
@[simp]
theorem isCompact_Ico_iff {a b : X} : IsCompact (Set.Ico a b) ↔ b ≤ a :=
  ⟨fun h => isClosed_Ico_iff.mp h.isClosed, by simp_all⟩

/-- `Set.Ioc a b` is only compact if it is empty. -/
@[simp]
theorem isCompact_Ioc_iff {a b : X} : IsCompact (Set.Ioc a b) ↔ b ≤ a :=
  ⟨fun h => isClosed_Ioc_iff.mp h.isClosed, by simp_all⟩

/-- `Set.Ioo a b` is only compact if it is empty. -/
@[simp]
theorem isCompact_Ioo_iff {a b : X} : IsCompact (Set.Ioo a b) ↔ b ≤ a :=
  ⟨fun h => isClosed_Ioo_iff.mp h.isClosed, by simp_all⟩

end openIntervals

/-!
### Extreme value theorem
-/

section LinearOrder

variable {α X : Type*} [LinearOrder α] [TopologicalSpace α] [TopologicalSpace X]

theorem IsCompact.exists_isLeast [ClosedIicTopology α] {s : Set α} (hs : IsCompact s)
    (ne_s : s.Nonempty) : ∃ x, IsLeast s x := by
  have : Nonempty s := ne_s.to_subtype
  suffices (s ∩ ⋂ x ∈ s, Iic x).Nonempty from
    ⟨this.choose, this.choose_spec.1, mem_iInter₂.mp this.choose_spec.2⟩
  rw [biInter_eq_iInter]
  by_contra H
  rw [not_nonempty_iff_eq_empty, ← disjoint_iff_inter_eq_empty] at H
  rcases hs.elim_directed_family_closed (fun x : s => Iic ↑x) (fun x => isClosed_Iic) H
      (Monotone.directed_ge fun _ _ h => Iic_subset_Iic.mpr h) with ⟨x, hx⟩
  exact disjoint_left.mp hx x.property le_rfl

theorem IsCompact.exists_isGreatest [ClosedIciTopology α] {s : Set α} (hs : IsCompact s)
    (ne_s : s.Nonempty) : ∃ x, IsGreatest s x :=
  IsCompact.exists_isLeast (α := αᵒᵈ) hs ne_s

theorem IsCompact.exists_isGLB [ClosedIicTopology α] {s : Set α} (hs : IsCompact s)
    (ne_s : s.Nonempty) : ∃ x ∈ s, IsGLB s x :=
  (hs.exists_isLeast ne_s).imp (fun x (hx : IsLeast s x) => ⟨hx.1, hx.isGLB⟩)

theorem IsCompact.exists_isLUB [ClosedIciTopology α] {s : Set α} (hs : IsCompact s)
    (ne_s : s.Nonempty) : ∃ x ∈ s, IsLUB s x :=
  IsCompact.exists_isGLB (α := αᵒᵈ) hs ne_s

theorem cocompact_le_atBot_atTop [CompactIccSpace α] :
    cocompact α ≤ atBot ⊔ atTop := by
  refine fun s hs ↦ mem_cocompact.mpr <| (isEmpty_or_nonempty α).casesOn ?_ ?_ <;> intro
  · exact ⟨∅, isCompact_empty, fun x _ ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨t, ht⟩ := mem_atBot_sets.mp hs.1
    obtain ⟨u, hu⟩ := mem_atTop_sets.mp hs.2
    refine ⟨Icc t u, isCompact_Icc, fun x hx ↦ ?_⟩
    exact (not_and_or.mp hx).casesOn (fun h ↦ ht x (le_of_not_ge h)) fun h ↦ hu x (le_of_not_ge h)

theorem cocompact_le_atBot [OrderTop α] [CompactIccSpace α] :
    cocompact α ≤ atBot := by
  refine fun _ hs ↦ mem_cocompact.mpr <| (isEmpty_or_nonempty α).casesOn ?_ ?_ <;> intro
  · exact ⟨∅, isCompact_empty, fun x _ ↦ (IsEmpty.false x).elim⟩
  · obtain ⟨t, ht⟩ := mem_atBot_sets.mp hs
    refine ⟨Icc t ⊤, isCompact_Icc, fun _ hx ↦ ?_⟩
    exact (not_and_or.mp hx).casesOn (fun h ↦ ht _ (le_of_not_ge h)) (fun h ↦ (h le_top).elim)

theorem cocompact_le_atTop [OrderBot α] [CompactIccSpace α] :
    cocompact α ≤ atTop :=
  cocompact_le_atBot (α := αᵒᵈ)

theorem atBot_le_cocompact [NoMinOrder α] [ClosedIicTopology α] :
    atBot ≤ cocompact α := by
  refine fun s hs ↦ ?_
  obtain ⟨t, ht, hts⟩ := mem_cocompact.mp hs
  refine (Set.eq_empty_or_nonempty t).casesOn (fun h_empty ↦ ?_) (fun h_nonempty ↦ ?_)
  · rewrite [compl_univ_iff.mpr h_empty, univ_subset_iff] at hts
    convert univ_mem
  · have := h_nonempty.nonempty
    obtain ⟨a, ha⟩ := ht.exists_isLeast h_nonempty
    obtain ⟨b, hb⟩ := exists_lt a
    exact Filter.mem_atBot_sets.mpr ⟨b, fun b' hb' ↦ hts <| Classical.byContradiction
      fun hc ↦ LT.lt.false <| hb'.trans_lt <| hb.trans_le <| ha.2 (not_notMem.mp hc)⟩

theorem atTop_le_cocompact [NoMaxOrder α] [ClosedIciTopology α] :
    atTop ≤ cocompact α :=
  atBot_le_cocompact (α := αᵒᵈ)

theorem atBot_atTop_le_cocompact [NoMinOrder α] [NoMaxOrder α]
    [OrderClosedTopology α] : atBot ⊔ atTop ≤ cocompact α :=
  sup_le atBot_le_cocompact atTop_le_cocompact

@[simp 900]
theorem cocompact_eq_atBot_atTop [NoMaxOrder α] [NoMinOrder α]
    [OrderClosedTopology α] [CompactIccSpace α] : cocompact α = atBot ⊔ atTop :=
  cocompact_le_atBot_atTop.antisymm atBot_atTop_le_cocompact

@[simp]
theorem cocompact_eq_atBot [NoMinOrder α] [OrderTop α]
    [ClosedIicTopology α] [CompactIccSpace α] : cocompact α = atBot :=
  cocompact_le_atBot.antisymm atBot_le_cocompact

@[simp]
theorem cocompact_eq_atTop [NoMaxOrder α] [OrderBot α]
    [ClosedIciTopology α] [CompactIccSpace α] : cocompact α = atTop :=
  cocompact_le_atTop.antisymm atTop_le_cocompact

/-- The **extreme value theorem**: a continuous function realizes its minimum on a compact set. -/
theorem IsCompact.exists_isMinOn [ClosedIicTopology α] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) {f : X → α} (hf : ContinuousOn f s) : ∃ x ∈ s, IsMinOn f s x := by
  rcases (hs.image_of_continuousOn hf).exists_isLeast (ne_s.image f) with ⟨_, ⟨x, hxs, rfl⟩, hx⟩
  refine ⟨x, hxs, forall_mem_image.1 (fun _ hb => hx <| mem_image_of_mem f ?_)⟩
  rwa [(image_id' s).symm]

/-- A continuous function attains its minimum on a nonempty compact set,
so `Function.argminOn f s` is a minimum point of `f` on `s`. -/
theorem IsCompact.hasArgminOn [ClosedIicTopology α] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) {f : X → α} (hf : ContinuousOn f s) : HasArgminOn f s :=
  hasArgminOn_iff_exists_isMinOn.2 <| hs.exists_isMinOn ne_s hf

/-- If a continuous function lies strictly above `a` on a compact set,
  it has a lower bound strictly above `a`. -/
theorem IsCompact.exists_forall_le [ClosedIicTopology α] [NoMaxOrder α] {f : X → α}
    {s : Set X} (hs : IsCompact s) (hf : ContinuousOn f s) {a : α} (hf' : ∀ b ∈ s, a < f b) :
    ∃ a', a < a' ∧ ∀ b ∈ s, a' ≤ f b := by
  rcases s.eq_empty_or_nonempty with (rfl | hs')
  · obtain ⟨a', ha'⟩ := exists_gt a
    exact ⟨a', ha', fun _ a ↦ a.elim⟩
  · obtain ⟨x, hx, hx'⟩ := hs.exists_isMinOn hs' hf
    exact ⟨f x, hf' x hx, hx'⟩

@[deprecated (since := "2026-11-23")]
alias IsCompact.exists_forall_le' := IsCompact.exists_forall_le

/-- The **extreme value theorem**: a continuous function realizes its maximum on a compact set. -/
theorem IsCompact.exists_isMaxOn [ClosedIciTopology α] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) {f : X → α} (hf : ContinuousOn f s) : ∃ x ∈ s, IsMaxOn f s x :=
  IsCompact.exists_isMinOn (α := αᵒᵈ) hs ne_s hf

/-- A continuous function attains its maximum on a nonempty compact set,
so `Function.argmaxOn f s` is a maximum point of `f` on `s`. -/
theorem IsCompact.hasArgmaxOn [ClosedIciTopology α] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) {f : X → α} (hf : ContinuousOn f s) : HasArgmaxOn f s :=
  hasArgmaxOn_iff_exists_isMaxOn.2 <| hs.exists_isMaxOn ne_s hf

/-- The **extreme value theorem**: if a function `f` is continuous on a closed set `s` and it is
larger than a value in its image away from compact sets, then it has a minimum on this set. -/
theorem ContinuousOn.exists_isMinOn [ClosedIicTopology α] {s : Set X} {f : X → α}
    (hf : ContinuousOn f s) (hsc : IsClosed s) {x₀ : X} (h₀ : x₀ ∈ s)
    (hc : ∀ᶠ x in cocompact X ⊓ 𝓟 s, f x₀ ≤ f x) : ∃ x ∈ s, IsMinOn f s x := by
  rcases (hasBasis_cocompact.inf_principal _).eventually_iff.1 hc with ⟨K, hK, hKf⟩
  have hsub : insert x₀ (K ∩ s) ⊆ s := insert_subset_iff.2 ⟨h₀, inter_subset_right⟩
  obtain ⟨x, hx, hxf⟩ : ∃ x ∈ insert x₀ (K ∩ s), ∀ y ∈ insert x₀ (K ∩ s), f x ≤ f y :=
    ((hK.inter_right hsc).insert x₀).exists_isMinOn (insert_nonempty _ _) (hf.mono hsub)
  refine ⟨x, hsub hx, fun y hy => ?_⟩
  by_cases hyK : y ∈ K
  exacts [hxf _ (Or.inr ⟨hyK, hy⟩), (hxf _ (Or.inl rfl)).trans (hKf ⟨hyK, hy⟩)]

@[deprecated (since := "2026-11-23")]
alias ContinuousOn.exists_isMinOn' := ContinuousOn.exists_isMinOn

/-- The **extreme value theorem**: if a function `f` is continuous on a closed set `s` and it is
smaller than a value in its image away from compact sets, then it has a maximum on this set. -/
theorem ContinuousOn.exists_isMaxOn' [ClosedIciTopology α] {s : Set X} {f : X → α}
    (hf : ContinuousOn f s) (hsc : IsClosed s) {x₀ : X} (h₀ : x₀ ∈ s)
    (hc : ∀ᶠ x in cocompact X ⊓ 𝓟 s, f x ≤ f x₀) : ∃ x ∈ s, IsMaxOn f s x :=
  ContinuousOn.exists_isMinOn (α := αᵒᵈ) hf hsc h₀ hc

/-- The **extreme value theorem**: if a continuous function `f` is larger than a value in its range
away from compact sets, then it has a global minimum. -/
theorem Continuous.exists_forall_le' [ClosedIicTopology α] {f : X → α} (hf : Continuous f)
    (x₀ : X) (h : ∀ᶠ x in cocompact X, f x₀ ≤ f x) : ∃ x : X, ∀ y : X, f x ≤ f y :=
  let ⟨x, _, hx⟩ := hf.continuousOn.exists_isMinOn isClosed_univ (mem_univ x₀)
    (by rwa [principal_univ, inf_top_eq])
  ⟨x, fun y => hx (mem_univ y)⟩

/-- The **extreme value theorem**: if a continuous function `f` is smaller than a value in its range
away from compact sets, then it has a global maximum. -/
theorem Continuous.exists_forall_ge' [ClosedIciTopology α] {f : X → α} (hf : Continuous f)
    (x₀ : X) (h : ∀ᶠ x in cocompact X, f x ≤ f x₀) : ∃ x : X, ∀ y : X, f y ≤ f x :=
  Continuous.exists_forall_le' (α := αᵒᵈ) hf x₀ h

/-- The **extreme value theorem**: if a continuous function `f` tends to infinity away from compact
sets, then it has a global minimum. -/
theorem Continuous.exists_forall_le [ClosedIicTopology α] [Nonempty X] {f : X → α}
    (hf : Continuous f) (hlim : Tendsto f (cocompact X) atTop) : ∃ x, ∀ y, f x ≤ f y := by
  inhabit X
  exact hf.exists_forall_le' default (hlim.eventually <| eventually_ge_atTop _)

/-- The **extreme value theorem**: if a continuous function `f` tends to negative infinity away from
compact sets, then it has a global maximum. -/
theorem Continuous.exists_forall_ge [ClosedIciTopology α] [Nonempty X] {f : X → α}
    (hf : Continuous f) (hlim : Tendsto f (cocompact X) atBot) : ∃ x, ∀ y, f y ≤ f x :=
  Continuous.exists_forall_le (α := αᵒᵈ) hf hlim

/-- A continuous function with compact support has a global minimum. -/
@[to_additive /-- A continuous function with compact support has a global minimum. -/]
theorem Continuous.exists_forall_le_of_hasCompactMulSupport [ClosedIicTopology α] [Nonempty X]
    [One α] {f : X → α} (hf : Continuous f) (h : HasCompactMulSupport f) :
    ∃ x : X, ∀ y : X, f x ≤ f y := by
  obtain ⟨_, ⟨x, rfl⟩, hx⟩ := (h.isCompact_range hf).exists_isLeast (range_nonempty _)
  rw [mem_lowerBounds, forall_mem_range] at hx
  exact ⟨x, hx⟩

/-- A continuous function with compact support has a global maximum. -/
@[to_additive /-- A continuous function with compact support has a global maximum. -/]
theorem Continuous.exists_forall_ge_of_hasCompactMulSupport [ClosedIciTopology α] [Nonempty X]
    [One α] {f : X → α} (hf : Continuous f) (h : HasCompactMulSupport f) :
    ∃ x : X, ∀ y : X, f y ≤ f x :=
  Continuous.exists_forall_le_of_hasCompactMulSupport (α := αᵒᵈ) hf h

/-- A compact set is bounded below -/
theorem IsCompact.bddBelow [ClosedIicTopology α] [Nonempty α] {s : Set α} (hs : IsCompact s) :
    BddBelow s := by
  rcases s.eq_empty_or_nonempty with rfl | hne
  · exact bddBelow_empty
  · obtain ⟨a, -, has⟩ := hs.exists_isLeast hne
    exact ⟨a, has⟩

/-- A compact set is bounded above -/
theorem IsCompact.bddAbove [ClosedIciTopology α] [Nonempty α] {s : Set α} (hs : IsCompact s) :
    BddAbove s :=
  IsCompact.bddBelow (α := αᵒᵈ) hs

/-- A continuous function is bounded below on a compact set. -/
theorem IsCompact.bddBelow_image [ClosedIicTopology α] [Nonempty α] {f : X → α} {K : Set X}
    (hK : IsCompact K) (hf : ContinuousOn f K) : BddBelow (f '' K) :=
  (hK.image_of_continuousOn hf).bddBelow

/-- A continuous function is bounded above on a compact set. -/
theorem IsCompact.bddAbove_image [ClosedIciTopology α] [Nonempty α] {f : X → α} {K : Set X}
    (hK : IsCompact K) (hf : ContinuousOn f K) : BddAbove (f '' K) :=
  IsCompact.bddBelow_image (α := αᵒᵈ) hK hf

/-- A continuous function with compact support is bounded below. -/
@[to_additive /-- A continuous function with compact support is bounded below. -/]
theorem Continuous.bddBelow_range_of_hasCompactMulSupport [ClosedIicTopology α] [One α]
    {f : X → α} (hf : Continuous f) (h : HasCompactMulSupport f) : BddBelow (range f) :=
  (h.isCompact_range hf).bddBelow

/-- A continuous function with compact support is bounded above. -/
@[to_additive /-- A continuous function with compact support is bounded above. -/]
theorem Continuous.bddAbove_range_of_hasCompactMulSupport [ClosedIciTopology α] [One α]
    {f : X → α} (hf : Continuous f) (h : HasCompactMulSupport f) : BddAbove (range f) :=
  Continuous.bddBelow_range_of_hasCompactMulSupport (α := αᵒᵈ) hf h

end LinearOrder

section ConditionallyCompleteLinearOrder

variable {X Y : Type*} [ConditionallyCompleteLinearOrder X]
  [TopologicalSpace X] [TopologicalSpace Y]

theorem IsCompact.sSup_lt_iff_of_continuous [ClosedIciTopology X] {f : Y → X} {K : Set Y}
    (hK : IsCompact K) (h0K : K.Nonempty) (hf : ContinuousOn f K) (y : X) :
    sSup (f '' K) < y ↔ ∀ x ∈ K, f x < y := by
  refine ⟨fun h x hx => (le_csSup (hK.bddAbove_image hf) <| mem_image_of_mem f hx).trans_lt h,
    fun h => ?_⟩
  obtain ⟨x, hx, h2x⟩ := hK.exists_isMaxOn h0K hf
  refine (csSup_le (h0K.image f) ?_).trans_lt (h x hx)
  rintro _ ⟨x', hx', rfl⟩; exact h2x hx'

theorem IsCompact.lt_sInf_iff_of_continuous [ClosedIicTopology X] {f : Y → X} {K : Set Y}
    (hK : IsCompact K) (h0K : K.Nonempty) (hf : ContinuousOn f K) (y : X) :
    y < sInf (f '' K) ↔ ∀ x ∈ K, y < f x :=
  IsCompact.sSup_lt_iff_of_continuous (X := Xᵒᵈ) hK h0K hf y

end ConditionallyCompleteLinearOrder

/-!
### Min and max elements of a compact set
-/

section InfSup

variable {X Y : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X]
  [TopologicalSpace Y]

theorem IsCompact.sInf_mem [ClosedIicTopology X] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) : sInf s ∈ s :=
  let ⟨_a, ha⟩ := hs.exists_isLeast ne_s
  ha.csInf_mem

theorem IsCompact.sSup_mem [ClosedIciTopology X] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) : sSup s ∈ s :=
  IsCompact.sInf_mem (X := Xᵒᵈ) hs ne_s

theorem IsCompact.isGLB_sInf [ClosedIicTopology X] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) : IsGLB s (sInf s) :=
  isGLB_csInf ne_s hs.bddBelow

theorem IsCompact.isLUB_sSup [ClosedIciTopology X] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) : IsLUB s (sSup s) :=
  IsCompact.isGLB_sInf (X := Xᵒᵈ) hs ne_s

theorem IsCompact.isLeast_sInf [ClosedIicTopology X] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) : IsLeast s (sInf s) :=
  ⟨hs.sInf_mem ne_s, (hs.isGLB_sInf ne_s).1⟩

theorem IsCompact.isGreatest_sSup [ClosedIciTopology X] {s : Set X} (hs : IsCompact s)
    (ne_s : s.Nonempty) : IsGreatest s (sSup s) :=
  IsCompact.isLeast_sInf (X := Xᵒᵈ) hs ne_s

theorem IsCompact.exists_sInf_image_eq_and_le [ClosedIicTopology X] {s : Set Y}
    (hs : IsCompact s) (ne_s : s.Nonempty) {f : Y → X} (hf : ContinuousOn f s) :
    ∃ x ∈ s, sInf (f '' s) = f x ∧ ∀ y ∈ s, f x ≤ f y :=
  let ⟨x, hxs, hx⟩ := (hs.image_of_continuousOn hf).sInf_mem (ne_s.image f)
  ⟨x, hxs, hx.symm, fun _y hy =>
    hx.trans_le <| csInf_le (hs.image_of_continuousOn hf).bddBelow <| mem_image_of_mem f hy⟩

theorem IsCompact.exists_sSup_image_eq_and_ge [ClosedIciTopology X] {s : Set Y}
    (hs : IsCompact s) (ne_s : s.Nonempty) {f : Y → X} (hf : ContinuousOn f s) :
    ∃ x ∈ s, sSup (f '' s) = f x ∧ ∀ y ∈ s, f y ≤ f x :=
  IsCompact.exists_sInf_image_eq_and_le (X := Xᵒᵈ) hs ne_s hf

theorem IsCompact.exists_sInf_image_eq [ClosedIicTopology X] {s : Set Y} (hs : IsCompact s)
    (ne_s : s.Nonempty) {f : Y → X} (hf : ContinuousOn f s) : ∃ x ∈ s, sInf (f '' s) = f x :=
  let ⟨x, hxs, hx, _⟩ := hs.exists_sInf_image_eq_and_le ne_s hf
  ⟨x, hxs, hx⟩

theorem IsCompact.exists_sSup_image_eq [ClosedIciTopology X] {s : Set Y} (hs : IsCompact s)
    (ne_s : s.Nonempty) : ∀ {f : Y → X}, ContinuousOn f s → ∃ x ∈ s, sSup (f '' s) = f x :=
  IsCompact.exists_sInf_image_eq (X := Xᵒᵈ) hs ne_s

end InfSup

section ExistsExtr

variable {X Y : Type*} [LinearOrder X] [TopologicalSpace X] [TopologicalSpace Y]

theorem IsCompact.exists_isMinOn_mem_subset [ClosedIicTopology X] {f : Y → X} {s t : Set Y}
    {z : Y} (ht : IsCompact t) (hf : ContinuousOn f t) (hz : z ∈ t)
    (hfz : ∀ z' ∈ t \ s, f z < f z') : ∃ x ∈ s, IsMinOn f t x :=
  let ⟨x, hxt, hfx⟩ := ht.exists_isMinOn ⟨z, hz⟩ hf
  ⟨x, by_contra fun hxs => (hfz x ⟨hxt, hxs⟩).not_ge (hfx hz), hfx⟩

theorem IsCompact.exists_isMaxOn_mem_subset [ClosedIciTopology X] {f : Y → X} {s t : Set Y}
    {z : Y} (ht : IsCompact t) (hf : ContinuousOn f t) (hz : z ∈ t)
    (hfz : ∀ z' ∈ t \ s, f z' < f z) : ∃ x ∈ s, IsMaxOn f t x :=
  let ⟨x, hxt, hfx⟩ := ht.exists_isMaxOn ⟨z, hz⟩ hf
  ⟨x, by_contra fun hxs => (hfz x ⟨hxt, hxs⟩).not_ge (hfx hz), hfx⟩

-- TODO: we could assume `t ∈ 𝓝ˢ s` (a.k.a. `s ⊆ interior t`) instead of `s ⊆ t` and `IsOpen s`.
theorem IsCompact.exists_isLocalMin_mem_open [ClosedIicTopology X] {f : Y → X} {s t : Set Y}
    {z : Y} (ht : IsCompact t) (hst : s ⊆ t) (hf : ContinuousOn f t) (hz : z ∈ t)
    (hfz : ∀ z' ∈ t \ s, f z < f z') (hs : IsOpen s) : ∃ x ∈ s, IsLocalMin f x :=
  let ⟨x, hxs, h⟩ := ht.exists_isMinOn_mem_subset hf hz hfz
  ⟨x, hxs, h.isLocalMin <| mem_nhds_iff.2 ⟨s, hst, hs, hxs⟩⟩

theorem IsCompact.exists_isLocalMax_mem_open [ClosedIciTopology X] {f : Y → X} {s t : Set Y}
    {z : Y} (ht : IsCompact t) (hst : s ⊆ t) (hf : ContinuousOn f t) (hz : z ∈ t)
    (hfz : ∀ z' ∈ t \ s, f z' < f z) (hs : IsOpen s) : ∃ x ∈ s, IsLocalMax f x :=
  let ⟨x, hxs, h⟩ := ht.exists_isMaxOn_mem_subset hf hz hfz
  ⟨x, hxs, h.isLocalMax <| mem_nhds_iff.2 ⟨s, hst, hs, hxs⟩⟩

end ExistsExtr

variable {X Y Z : Type*} [ConditionallyCompleteLinearOrder X] [TopologicalSpace X]
  [OrderTopology X] [TopologicalSpace Y] [TopologicalSpace Z]

theorem eq_Icc_of_connected_compact {s : Set X} (h₁ : IsConnected s) (h₂ : IsCompact s) :
    s = Icc (sInf s) (sSup s) :=
  eq_Icc_csInf_csSup_of_connected_bdd_closed h₁ h₂.bddBelow h₂.bddAbove h₂.isClosed

/-- If `f : Z → Y → X` is a function that is continuous as a function on `Z × Y`, `X` is a
conditionally complete linear order, and `K : Set Y` is a compact set, then
`fun x ↦ sSup (f x '' K)` is a continuous function. -/
/- TODO: generalize. The following version seems to be true:
```
theorem IsCompact.tendsto_sSup {f : Z → Y → X} {g : Y → X} {K : Set Y} {l : Filter Z}
    (hK : IsCompact K) (hf : ∀ y ∈ K, Tendsto ↿f (l ×ˢ 𝓝[K] y) (𝓝 (g y)))
    (hgc : ContinuousOn g K) :
    Tendsto (fun x => sSup (f x '' K)) l (𝓝 (sSup (g '' K))) := _
```
Moreover, it seems that `hgc` follows from `hf` (Yury Kudryashov). -/
theorem IsCompact.continuous_sSup {f : Z → Y → X} {K : Set Y} (hK : IsCompact K)
    (hf : Continuous ↿f) : Continuous fun x => sSup (f x '' K) := by
  rcases eq_empty_or_nonempty K with (rfl | h0K)
  · simp_rw [image_empty]
    exact continuous_const
  rw [continuous_iff_continuousAt]
  intro x
  obtain ⟨y, hyK, h2y, hy⟩ :=
    hK.exists_sSup_image_eq_and_ge h0K
      (show Continuous (f x) from hf.comp <| .prodMk_right x).continuousOn
  rw [ContinuousAt, h2y, tendsto_order]
  have := tendsto_order.mp ((show Continuous fun x => f x y
    from hf.comp <| .prodMk_left _).tendsto x)
  refine ⟨fun z hz => ?_, fun z hz => ?_⟩
  · refine (this.1 z hz).mono fun x' hx' =>
      hx'.trans_le <| le_csSup ?_ <| mem_image_of_mem (f x') hyK
    exact hK.bddAbove_image (hf.comp <| .prodMk_right x').continuousOn
  · have h : ({x} : Set Z) ×ˢ K ⊆ ↿f ⁻¹' Iio z := by
      rintro ⟨x', y'⟩ ⟨(rfl : x' = x), hy'⟩
      exact (hy y' hy').trans_lt hz
    obtain ⟨u, v, hu, _, hxu, hKv, huv⟩ :=
      generalized_tube_lemma isCompact_singleton hK (isOpen_Iio.preimage hf) h
    refine eventually_of_mem (hu.mem_nhds (singleton_subset_iff.mp hxu)) fun x' hx' => ?_
    rw [hK.sSup_lt_iff_of_continuous h0K
        (show Continuous (f x') from hf.comp <| .prodMk_right x').continuousOn]
    exact fun y' hy' => huv (mk_mem_prod hx' (hKv hy'))

theorem IsCompact.continuous_sInf {f : Z → Y → X} {K : Set Y} (hK : IsCompact K)
    (hf : Continuous ↿f) : Continuous fun x => sInf (f x '' K) :=
  IsCompact.continuous_sSup (X := Xᵒᵈ) hK hf

namespace ContinuousOn

/-!
### Image of a closed interval
-/

variable [DenselyOrdered X] [ConditionallyCompleteLinearOrder Y] [OrderTopology Y] {f : X → Y}
  {a b c : X}

open scoped Interval

theorem image_Icc (hab : a ≤ b) (h : ContinuousOn f <| Icc a b) :
    f '' Icc a b = Icc (sInf <| f '' Icc a b) (sSup <| f '' Icc a b) :=
  eq_Icc_of_connected_compact ⟨(nonempty_Icc.2 hab).image f, isPreconnected_Icc.image f h⟩
    (isCompact_Icc.image_of_continuousOn h)

theorem image_uIcc_eq_Icc (h : ContinuousOn f [[a, b]]) :
    f '' [[a, b]] = Icc (sInf (f '' [[a, b]])) (sSup (f '' [[a, b]])) :=
  image_Icc min_le_max h

theorem image_uIcc (h : ContinuousOn f <| [[a, b]]) :
    f '' [[a, b]] = [[sInf (f '' [[a, b]]), sSup (f '' [[a, b]])]] := by
  refine h.image_uIcc_eq_Icc.trans (uIcc_of_le ?_).symm
  refine csInf_le_csSup (nonempty_uIcc.image _) ?_ ?_ <;> rw [h.image_uIcc_eq_Icc]
  exacts [bddBelow_Icc, bddAbove_Icc]

theorem sInf_image_Icc_le (h : ContinuousOn f <| Icc a b) (hc : c ∈ Icc a b) :
    sInf (f '' Icc a b) ≤ f c := by
  have := mem_image_of_mem f hc
  rw [h.image_Icc (hc.1.trans hc.2)] at this
  exact this.1

theorem le_sSup_image_Icc (h : ContinuousOn f <| Icc a b) (hc : c ∈ Icc a b) :
    f c ≤ sSup (f '' Icc a b) := by
  have := mem_image_of_mem f hc
  rw [h.image_Icc (hc.1.trans hc.2)] at this
  exact this.2

end ContinuousOn
