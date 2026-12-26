/-
Copyright (c) 2020 Jeremy Avigad. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jeremy Avigad, Mario Carneiro
-/
module

public import Mathlib.Data.Set.Function
public import Mathlib.Order.Bounds.Defs

/-!
# Well-founded relations

A relation is well-founded if it can be used for induction: for each `x`, `(∀ y, r y x → P y) → P x`
implies `P x`. Well-founded relations can be used for induction and recursion, including
construction of fixed points in the space of dependent functions `Π x : α, β x`.

The predicate `WellFounded` is defined in the core library. In this file we prove some extra lemmas
and provide a few new definitions: `WellFounded.min`, `Function.argmin`, `Function.argminOn`,
and an induction principle `WellFounded.induction_bot`.
-/

@[expose] public section

attribute [mk_iff] WellFounded

theorem acc_def {α} {r : α → α → Prop} {a : α} : Acc r a ↔ ∀ b, r b a → Acc r b where
  mp h := h.rec fun _ h _ ↦ h
  mpr := .intro a

theorem exists_not_acc_lt_of_not_acc {α} {a : α} {r} (h : ¬Acc r a) : ∃ b, ¬Acc r b ∧ r b a := by
  rw [acc_def] at h
  push Not at h
  simpa only [and_comm]

theorem not_acc_iff_exists_descending_chain {α} {r : α → α → Prop} {x : α} :
    ¬Acc r x ↔ ∃ f : ℕ → α, f 0 = x ∧ ∀ n, r (f (n + 1)) (f n) where
  mp hx := let f : ℕ → {a : α // ¬Acc r a} :=
      Nat.rec ⟨x, hx⟩ fun _ a ↦ ⟨_, (exists_not_acc_lt_of_not_acc a.property).choose_spec.1⟩
    ⟨(f · |>.val), rfl, fun n ↦ (exists_not_acc_lt_of_not_acc (f n).property).choose_spec.2⟩
  mpr h acc := acc.rec
    (fun _x _ ih ⟨f, hf⟩ ↦ ih (f 1) (hf.1 ▸ hf.2 0) ⟨(f <| · + 1), rfl, fun _ ↦ hf.2 _⟩) h

theorem acc_iff_isEmpty_descending_chain {α} {r : α → α → Prop} {x : α} :
    Acc r x ↔ IsEmpty { f : ℕ → α // f 0 = x ∧ ∀ n, r (f (n + 1)) (f n) } := by
  contrapose!
  rw [nonempty_subtype]
  exact not_acc_iff_exists_descending_chain

theorem Subtype.acc_iff {α} {p : α → Prop} {r : Subtype p → Subtype p → Prop} {a : Subtype p} :
    Acc r a ↔ Acc (fun a b ↦ ∃ ha : p a, ∃ hb : p b, r ⟨a, ha⟩ ⟨b, hb⟩) a.val where
  mp h := by induction h with | intro => exact Acc.intro _ <| by grind
  mpr h := by
    obtain ⟨a', ha'⟩ := a
    simp only at h
    induction h with | intro => exact Acc.intro _ <| by grind

theorem acc_iff_onFun_subtype {α} {p : α → Prop} {r : α → α → Prop} {a : α} :
    Acc (fun a b ↦ r a b ∧ p a ∧ p b) a ↔ ∀ h : p a, Acc (Function.onFun r Subtype.val) ⟨a, h⟩ where
  mp h ha := by induction h with | intro => exact Acc.intro _ <| by grind
  mpr h := by
    by_cases! ha : ¬ p a
    · exact acc_def.mpr <| by grind
    convert Subtype.acc_iff (p := p) (r := r.onFun Subtype.val) (a := ⟨a, ha⟩) |>.mp (h ha)
    grind

/--
A relation is well-founded iff it doesn't have any infinite descending chain.

See `RelEmbedding.wellFounded_iff_isEmpty` for a version in terms of relation embeddings.
-/
theorem wellFounded_iff_isEmpty_descending_chain {α} {r : α → α → Prop} :
    WellFounded r ↔ IsEmpty { f : ℕ → α // ∀ n, r (f (n + 1)) (f n) } := by
  simp [wellFounded_iff, acc_iff_isEmpty_descending_chain, isEmpty_iff]

variable {α β γ : Type*}

namespace WellFounded

variable {r r' : α → α → Prop}

protected theorem asymm (h : WellFounded r) : Std.Asymm r := ⟨h.asymmetric⟩

protected theorem irrefl (h : WellFounded r) : Std.Irrefl r := @Std.Asymm.irrefl α r h.asymm

instance [WellFoundedRelation α] : Std.Asymm (α := α) WellFoundedRelation.rel :=
  WellFoundedRelation.wf.asymm

theorem mono (hr : WellFounded r) (h : ∀ a b, r' a b → r a b) : WellFounded r' :=
  Subrelation.wf (h _ _) hr

open scoped Function in -- required for scoped `on` notation
theorem onFun {α β : Sort*} {r : β → β → Prop} {f : α → β} :
    WellFounded r → WellFounded (r on f) :=
  InvImage.wf _

instance (r : β → β → Prop) (f : α → β) [H : WellFounded r] : WellFounded (r.onFun f) :=
  WellFounded.onFun H

theorem subtype_iff {p : α → Prop} :
    WellFounded (α := Subtype p) (Function.onFun r Subtype.val) ↔
      WellFounded (fun a b ↦ r a b ∧ p a ∧ p b) := by
  simp [wellFounded_iff, acc_iff_onFun_subtype]

theorem subtype_iff' {p : α → Prop} {r : Subtype p → Subtype p → Prop} :
    WellFounded r ↔ WellFounded (fun a b ↦ ∃ ha : p a, ∃ hb : p b, r ⟨a, ha⟩ ⟨b, hb⟩) := by
  convert subtype_iff (p := p) (r := Relation.Map r Subtype.val Subtype.val) <;> grind

theorem _root_.Function.Injective.isWellOrder (r : β → β → Prop) {f : α → β} (hf : f.Injective)
    [IsWellOrder β r] : IsWellOrder α (r.onFun f) where
  __ := hf.trichotomous_onFun r

theorem of_map {f : α → β} (h : WellFounded (Relation.Map r f f)) : WellFounded r :=
  .mono inferInstance <| Relation.le_onFun_map f

theorem _root_.Function.Injective.wellFounded_map_iff {f : α → β} (hf : f.Injective) :
    WellFounded (Relation.Map r f f) ↔ WellFounded r := by
  refine ⟨of_map, fun h ↦ ⟨fun c ↦ ⟨c, ?_⟩⟩⟩
  rintro _ ⟨a, b, hab, rfl, rfl⟩
  exact hf.acc_map_iff.mpr (h.apply a)

/-- If `r` is a well-founded relation, then any nonempty set has a minimal element
with respect to `r`. -/
theorem has_min {α} {r : α → α → Prop} (H : WellFounded r) (s : Set α) :
    s.Nonempty → ∃ a ∈ s, ∀ x ∈ s, ¬r x a
  | ⟨a, ha⟩ => show ∃ b ∈ s, ∀ x ∈ s, ¬r x b from
    Acc.recOn (H.apply a) (fun x _ IH =>
        not_imp_not.1 fun hne hx => hne ⟨x, hx, fun y hy hyx => hne <| IH y hyx hy⟩)
      ha

theorem not_rightTotal (wf : WellFounded r) [Nonempty α] : ¬ Relator.RightTotal r := by
  intro h
  obtain ⟨a, -, ha⟩ := wf.has_min Set.univ Set.univ_nonempty
  obtain ⟨b, hba⟩ := h a
  specialize ha b (Set.mem_univ b)
  contradiction

theorem not_leftTotal (wf : WellFounded (Function.swap r)) [Nonempty α] :
    ¬ Relator.LeftTotal r := by
  intro h
  obtain ⟨a, -, ha⟩ := wf.has_min Set.univ Set.univ_nonempty
  obtain ⟨b, hab⟩ := h a
  specialize ha b (Set.mem_univ b)
  contradiction

/--
A minimal element of a nonempty set in a well-founded order.

If you're working with a nonempty linear order, consider defining a
`ConditionallyCompleteLinearOrderBot` instance via
`WellFoundedLT.conditionallyCompleteLinearOrderBot` and using `Inf` instead.
-/
noncomputable def min {r : α → α → Prop} (H : WellFounded r) (s : Set α) (h : s.Nonempty) : α :=
  Classical.choose (H.has_min s h)

/-- A minimal element of a nonempty set of a type with a well-founded `<`. -/
@[to_dual /-- A maximal element of a nonempty set of a type with a well-founded `>`. -/]
noncomputable abbrev _root_.WellFoundedLT.min [LT α] [WellFoundedLT α] (s : Set α)
    (h : s.Nonempty) : α :=
  wellFounded_lt.min s h

theorem min_mem {r : α → α → Prop} (H : WellFounded r) (s : Set α) (h : s.Nonempty) :
    H.min s h ∈ s :=
  let ⟨h, _⟩ := Classical.choose_spec (H.has_min s h)
  h

theorem prop_min {r : α → α → Prop} (H : WellFounded r) {p : α → Prop} (h : ∃ a, p a) :
    p (H.min {a | p a} h) :=
  H.min_mem {a | p a} h

theorem not_lt_min {r : α → α → Prop} (H : WellFounded r) (s : Set α) {x} (hx : x ∈ s) :
    ¬r x (H.min s ⟨x, hx⟩) :=
  let ⟨_, h'⟩ := Classical.choose_spec (H.has_min s ⟨x, hx⟩)
  h' _ hx

/-- The minimal element of a trichotomous well-founded order is unique -/
theorem min_eq_of_forall_not_lt [Std.Trichotomous r] (wf : WellFounded r) {s : Set α} {m : α}
    (hms : m ∈ s) (hrm : ∀ x ∈ s, ¬r x m) : wf.min s ⟨m, hms⟩ = m :=
  Std.Trichotomous.trichotomous _ m (hrm _ <| wf.min_mem s _) (wf.not_lt_min s hms)

theorem notMem_of_lt_min {wf : WellFounded r} {s : Set α} {hs : s.Nonempty} {x : α}
    (hx : r x (wf.min s hs)) : x ∉ s :=
  (wf.not_lt_min s · hx)

theorem mem_of_lt_min_compl {wf : WellFounded r} {s : Set α} {hs : sᶜ.Nonempty} {x : α}
    (hx : r x (wf.min sᶜ hs)) : x ∈ s :=
  Set.notMem_compl_iff.mp <| notMem_of_lt_min hx

theorem wellFounded_iff_has_min {r : α → α → Prop} :
    WellFounded r ↔ ∀ s : Set α, s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, ¬r x m := by
  refine ⟨fun h => h.has_min, fun h => ⟨fun x => ?_⟩⟩
  by_contra hx
  obtain ⟨m, hm, hm'⟩ := h {x | ¬Acc r x} ⟨x, hx⟩
  refine hm ⟨_, fun y hy => ?_⟩
  by_contra hy'
  exact hm' y hy' hy

@[to_dual]
theorem wellFoundedLT_iff_exists_minimal [Preorder α] :
    WellFoundedLT α ↔ ∀ s : Set α, s.Nonempty → ∃ m, Minimal (· ∈ s) m := by
  simp only [wellFounded_iff_has_min, not_lt_iff_le_imp_ge, Minimal]

@[to_dual]
alias ⟨_root_.WellFoundedLT.exists_minimal, _⟩ := wellFoundedLT_iff_exists_minimal

@[to_dual]
theorem minimal_wellFounded_lt_min [Preorder α] [WellFoundedLT α] {s : Set α} (h : s.Nonempty) :
    Minimal (· ∈ s) (wellFounded_lt.min s h) := by
  grind [Minimal, lt_iff_le_not_ge, WellFounded.min]

theorem isWellOrder_iff_exists_not_lt_and_eq_or_gt :
    IsWellOrder α r ↔ ∀ s : Set α, s.Nonempty → ∃ m ∈ s, ∀ x ∈ s, ¬r x m ∧ (m = x ∨ r m x) := by
  refine ⟨fun h s hs ↦ ?_, fun h ↦ { wf := ?_, trichotomous a b := ?_ }⟩
  · grind [h.wf.has_min, trichotomous_of r]
  · grind [h {a, b} <| by simp]
  · grind [wellFounded_iff_has_min]

/-- The minimum of `f '' s` is `f` applied to the minimum of `s`. -/
theorem min_image {r : β → β → Prop} [Std.Trichotomous r] (wf : WellFounded r) (f : α → β)
    {s : Set α} (hne : s.Nonempty) :
    wf.min (f '' s) (hne.image f) = f (wf.onFun (f := f) |>.min s hne) := by
  apply min_eq_of_forall_not_lt wf <| Set.mem_image_of_mem f <| min_mem wf.onFun s hne
  rintro _ ⟨a, has, rfl⟩
  exact wf.onFun.not_lt_min s has

theorem not_rel_apply_succ [h : WellFounded r] (f : ℕ → α) : ∃ n, ¬ r (f (n + 1)) (f n) := by
  by_contra! hf
  exact (wellFounded_iff_isEmpty_descending_chain.1 h).elim ⟨f, hf⟩

open Set

/-- The supremum of a bounded, well-founded order -/
@[deprecated "write down the definition explicitly" (since := "2026-09-14")]
protected noncomputable def sup {r : α → α → Prop} (wf : WellFounded r) (s : Set α)
    (h : Bounded r s) : α :=
  wf.min { x | ∀ a ∈ s, r a x } h

@[deprecated "WellFounded.sup is deprecated" (since := "2026-09-14")]
protected theorem lt_sup {r : α → α → Prop} (wf : WellFounded r) {s : Set α} (h : Bounded r s) {x}
    (hx : x ∈ s) : r x (wf.sup s h) :=
  min_mem wf { x | ∀ a ∈ s, r a x } h x hx

end WellFounded

section LinearOrder

variable [LinearOrder β] [Preorder γ]

@[to_dual le_max]
theorem WellFoundedLT.min_le [WellFoundedLT β] {x : β} {s : Set β} (hx : x ∈ s) :
    WellFoundedLT.min s ⟨x, hx⟩ ≤ x :=
  not_lt.mp <| WellFounded.not_lt_min _ s hx

@[deprecated WellFoundedLT.min_le (since := "2026-08-16")]
theorem WellFounded.min_le (h : WellFounded ((· < ·) : β → β → Prop)) {x : β} {s : Set β}
    (hx : x ∈ s) : h.min s ⟨x, hx⟩ ≤ x :=
  WellFoundedLT.min_le hx

@[to_dual]
theorem Set.range_injOn_strictMono_of_wellFoundedLT [WellFoundedLT β] :
    Set.InjOn Set.range { f : β → γ | StrictMono f } := by
  intro f hf g hg hfg
  ext a
  apply WellFoundedLT.induction a
  intro a IH
  obtain ⟨b, hb⟩ := hfg ▸ mem_range_self a
  obtain h | rfl | h := lt_trichotomy b a
  · rw [← IH b h] at hb
    cases (hf.injective hb).not_lt h
  · rw [hb]
  · obtain ⟨c, hc⟩ := hfg.symm ▸ mem_range_self a
    have := hg h
    rw [hb, ← hc, hf.lt_iff_lt] at this
    rw [IH c this] at hc
    cases (hg.injective hc).not_lt this

@[deprecated (since := "2026-08-13")]
alias Set.range_injOn_strictMono := Set.range_injOn_strictMono_of_wellFoundedLT

@[to_dual]
theorem Set.range_injOn_strictAnti_of_wellFoundedGT [WellFoundedGT β] :
    Set.InjOn Set.range { f : β → γ | StrictAnti f } :=
  fun _ hf _ hg ↦ Set.range_injOn_strictMono_of_wellFoundedLT (β := βᵒᵈ) hf.dual hg.dual

@[deprecated (since := "2026-08-13")]
alias Set.range_injOn_strictAnti := Set.range_injOn_strictAnti_of_wellFoundedGT

@[to_dual]
theorem StrictMono.range_inj_of_wellFoundedLT [WellFoundedLT β] {f g : β → γ}
    (hf : StrictMono f) (hg : StrictMono g) : Set.range f = Set.range g ↔ f = g :=
  Set.range_injOn_strictMono_of_wellFoundedLT.eq_iff hf hg

@[deprecated (since := "2026-08-13")]
alias StrictMono.range_inj := StrictMono.range_inj_of_wellFoundedLT

@[to_dual]
theorem StrictAnti.range_inj_of_wellFoundedGT [WellFoundedGT β] {f g : β → γ}
    (hf : StrictAnti f) (hg : StrictAnti g) : Set.range f = Set.range g ↔ f = g :=
  Set.range_injOn_strictAnti_of_wellFoundedGT.eq_iff hf hg

@[deprecated (since := "2026-08-13")]
alias StrictAnti.range_inj := StrictAnti.range_inj_of_wellFoundedGT

/-- A strictly monotone function `f` on a well-order satisfies `x ≤ f x` for all `x`. -/
@[to_dual le_id
/-- A strictly monotone function `f` on a co-well-order satisfies `f x ≤ x` for all `x`. -/]
theorem StrictMono.id_le [WellFoundedLT β] {f : β → β} (hf : StrictMono f) : id ≤ f := by
  rw [Pi.le_def]
  by_contra! H
  obtain ⟨m, hm, hm'⟩ := wellFounded_lt.has_min {i | f i < i} H
  exact hm' _ (hf hm) hm

@[to_dual apply_le]
theorem StrictMono.le_apply [WellFoundedLT β] {f : β → β} (hf : StrictMono f) {x} : x ≤ f x :=
  hf.id_le x

@[to_dual]
theorem StrictMono.isCofinal_range_of_wellFoundedLT {f : β → β} [WellFoundedLT β]
    (hf : StrictMono f) : IsCofinal (.range f) :=
  fun x ↦ ⟨f x, Set.mem_range_self x, hf.le_apply⟩

@[deprecated (since := "2026-11-22")] alias isCofinal_range_of_strictMono :=
  StrictMono.isCofinal_range_of_wellFoundedLT

@[to_dual (attr :=
deprecated StrictMono.isCofinal_range_of_wellFoundedLT +typeChanged (since := "2026-12-21"))]
theorem StrictMono.not_bddAbove_range_of_wellFoundedLT {f : β → β} [WellFoundedLT β] [NoMaxOrder β]
    (hf : StrictMono f) : ¬ BddAbove (Set.range f) := by
  rintro ⟨a, ha⟩
  obtain ⟨b, hb⟩ := exists_gt a
  exact ((hf.le_apply.trans_lt (hf hb)).trans_le <| ha (Set.mem_range_self _)).false

/-- The set of "records" (the smallest inputs yielding the largest values) with respect to a
well-founded ordering of `α` is a cofinal set. -/
@[to_dual
/-- The set of "records" (the smallest inputs yielding the smallest values) with respect to a
well-founded ordering of `α` is a coinitial set. -/]
theorem WellFounded.isCofinal_setOfPred_imp_lt [LinearOrder α]
    (r : α → α → Prop) [h : WellFounded r] : IsCofinal { a | ∀ b, r b a → b < a } := by
  intro a
  obtain ⟨b, hb, hb'⟩ := h.has_min {b | a ≤ b} ⟨a, le_rfl⟩
  refine ⟨b, fun c hc ↦ ?_, hb⟩
  by_contra! hc'
  exact hb' c (hb.trans hc') hc

@[deprecated (since := "2026-12-21")] alias isCofinal_setOfPred_imp_lt :=
  WellFounded.isCofinal_setOfPred_imp_lt

@[deprecated (since := "2026-07-09")] alias isCofinal_setOf_imp_lt :=
  WellFounded.isCofinal_setOfPred_imp_lt

end LinearOrder

namespace Function

variable {f : α → β} {s : Set α} {a b : α}

section LT

variable [LT β]

variable (f s) in
/-- `HasArgminOn f s` means that `f` attains a minimal value on `s`, i.e., there exists `a ∈ s`
such that `f b < f a` holds for no `b ∈ s`.

If `<` on `β` is well-founded, then this is equivalent to `s.Nonempty`,
see `Function.hasArgminOn_iff_nonempty`. -/
@[to_dual
/-- `HasArgmaxOn f s` means that `f` attains a maximal value on `s`, i.e., there exists `a ∈ s`
such that `f a < f b` holds for no `b ∈ s`.

If `>` on `β` is well-founded, then this is equivalent to `s.Nonempty`,
see `Function.hasArgmaxOn_iff_nonempty`. -/]
def HasArgminOn : Prop := ∃ a ∈ s, ∀ b ∈ s, ¬f b < f a

@[to_dual]
theorem HasArgminOn.nonempty (h : HasArgminOn f s) : s.Nonempty :=
  let ⟨a, ha, _⟩ := h; ⟨a, ha⟩

@[to_dual (attr := simp)]
theorem not_hasArgminOn_empty : ¬HasArgminOn f ∅ := fun h ↦ h.nonempty.ne_empty rfl

@[to_dual (attr := simp)]
theorem hasArgminOn_singleton : HasArgminOn f {a} ↔ ¬f a < f a := by
  simp [HasArgminOn]

@[to_dual (attr := simp)]
theorem hasArgminOn_iff_nonempty [WellFoundedLT β] : HasArgminOn f s ↔ s.Nonempty where
  mp := HasArgminOn.nonempty
  mpr hs := ⟨_, (InvImage.wf f wellFounded_lt).min_mem s hs,
    fun _ hb ↦ (InvImage.wf f wellFounded_lt).not_lt_min s hb⟩

@[to_dual]
alias ⟨_, _root_.Set.Nonempty.hasArgminOn⟩ := hasArgminOn_iff_nonempty

variable [Nonempty α]

variable (f s) in
/-- Given a function `f : α → β` and a set `s : Set α`, `Function.argminOn f s` is an element `a`
of `s` such that `f b < f a` holds for no `b ∈ s`, provided that such an element exists
(see `Function.HasArgminOn`). Otherwise, it is an arbitrary element of `s`
if `s` is nonempty, and an arbitrary element of `α` if `s = ∅`.

If `<` on `β` is well-founded, then such an element exists for any nonempty `s`,
see `Function.hasArgminOn_iff_nonempty`.

See also `Set.Finite.exists_minimalFor` and related lemmas for the case when `α` or `s` is finite.
-/
@[to_dual
/-- Given a function `f : α → β` and a set `s : Set α`, `Function.argmaxOn f s` is an element `a`
of `s` such that `f a < f b` holds for no `b ∈ s`, provided that such an element exists
(see `Function.HasArgmaxOn`). Otherwise, it is an arbitrary element of `s`
if `s` is nonempty, and an arbitrary element of `α` if `s = ∅`.

If `>` on `β` is well-founded, then such an element exists for any nonempty `s`,
see `Function.hasArgmaxOn_iff_nonempty`.

See also `Set.Finite.exists_maximalFor` and related lemmas for the case when `α` or `s` is finite.
-/]
noncomputable def argminOn : α :=
  open scoped Classical in
  if h : HasArgminOn f s then h.choose
  else if hs : s.Nonempty then hs.some else Classical.arbitrary α

variable (f) in
/-- Given a function `f : α → β`, `Function.argmin f` is an element `a` such that `f b < f a`
holds for no `b`, provided that such an element exists. Otherwise, it is an arbitrary element
of `α`.

If `<` on `β` is well-founded, then such an element always exists.

See also `Set.Finite.exists_minimalFor` and related lemmas for the case when `α` is finite. -/
@[to_dual
/-- Given a function `f : α → β`, `Function.argmax f` is an element `a` such that `f a < f b`
holds for no `b`, provided that such an element exists. Otherwise, it is an arbitrary element
of `α`.

If `>` on `β` is well-founded, then such an element always exists.

See also `Set.Finite.exists_maximalFor` and related lemmas for the case when `α` is finite. -/]
noncomputable def argmin : α := argminOn f .univ

@[to_dual]
theorem HasArgminOn.argminOn_spec (h : HasArgminOn f s) :
    argminOn f s ∈ s ∧ ∀ b ∈ s, ¬f b < f (argminOn f s) := by
  simpa only [argminOn, h, ↓reduceDIte] using h.choose_spec

@[to_dual]
theorem argminOn_mem (hs : s.Nonempty) : argminOn f s ∈ s := by
  by_cases h : HasArgminOn f s
  · exact h.argminOn_spec.1
  · simpa only [argminOn, h, hs, ↓reduceDIte] using hs.some_mem

@[to_dual (attr := simp)]
theorem argminOn_mem_iff : argminOn f s ∈ s ↔ s.Nonempty :=
  ⟨(⟨_, ·⟩), argminOn_mem⟩

@[to_dual not_apply_argmaxOn_lt]
theorem not_lt_apply_argminOn (h : HasArgminOn f s) (hb : b ∈ s) : ¬f b < f (argminOn f s) :=
  h.argminOn_spec.2 b hb

@[to_dual not_apply_argmax_lt]
theorem not_lt_apply_argmin (h : HasArgminOn f .univ) (a : α) : ¬f a < f (argmin f) :=
  not_lt_apply_argminOn h (Set.mem_univ a)

end LT

section Preorder

variable [Preorder β]

@[to_dual]
theorem hasArgminOn_iff_exists_minimalFor : HasArgminOn f s ↔ ∃ a, MinimalFor (· ∈ s) f a := by
  simp only [HasArgminOn, MinimalFor, lt_iff_le_not_ge, not_and, not_not]

@[to_dual]
theorem _root_.MinimalFor.hasArgminOn (h : MinimalFor (· ∈ s) f a) : HasArgminOn f s :=
  hasArgminOn_iff_exists_minimalFor.2 ⟨a, h⟩

@[to_dual]
theorem HasArgminOn.of_forall_le (ha : a ∈ s) (h : ∀ b ∈ s, f a ≤ f b) : HasArgminOn f s :=
  ⟨a, ha, fun b hb ↦ (h b hb).not_gt⟩

variable [Nonempty α]

@[to_dual]
theorem minimalFor_argminOn (h : HasArgminOn f s) : MinimalFor (· ∈ s) f (argminOn f s) :=
  ⟨argminOn_mem h.nonempty,
    fun _b hb hle ↦ not_lt_iff_le_imp_ge.mp (not_lt_apply_argminOn h hb) hle⟩

@[to_dual]
theorem minimalFor_argmin (h : HasArgminOn f .univ) : MinimalFor (fun _ ↦ True) f (argmin f) :=
  minimalFor_argminOn h

@[deprecated (since := "2026-08-13")] alias isMinimalFor_argmin := minimalFor_argmin
@[deprecated (since := "2026-08-13")] alias isMinimalFor_argminOn := minimalFor_argminOn

end Preorder

section LinearOrder

variable [LinearOrder β]

@[to_dual]
theorem hasArgminOn_iff_exists_forall_le : HasArgminOn f s ↔ ∃ a ∈ s, ∀ b ∈ s, f a ≤ f b := by
  simp [HasArgminOn]

variable [Nonempty α]

@[to_dual le_apply_argmaxOn]
theorem apply_argminOn_le (h : HasArgminOn f s) (hb : b ∈ s) : f (argminOn f s) ≤ f b :=
  not_lt.mp <| not_lt_apply_argminOn h hb

@[to_dual le_apply_argmax]
theorem apply_argmin_le (h : HasArgminOn f .univ) (a : α) : f (argmin f) ≤ f a :=
  not_lt.mp <| not_lt_apply_argmin h a

@[to_dual]
theorem isLeast_argminOn (h : HasArgminOn f s) : IsLeast (f '' s) (f (argminOn f s)) :=
  ⟨Set.mem_image_of_mem f (argminOn_mem h.nonempty),
    Set.forall_mem_image.2 fun _ hb ↦ apply_argminOn_le h hb⟩

@[deprecated (since := "2026-12-19")] alias not_lt_argminOn := not_lt_apply_argminOn
@[deprecated (since := "2026-12-19")] alias not_argmaxOn_lt := not_apply_argmaxOn_lt
@[deprecated (since := "2026-12-19")] alias not_lt_argmin := not_lt_apply_argmin
@[deprecated (since := "2026-12-19")] alias not_argmax_lt := not_apply_argmax_lt
@[deprecated (since := "2026-12-19")] alias argminOn_le := apply_argminOn_le
@[deprecated (since := "2026-12-19")] alias le_argmaxOn := le_apply_argmaxOn
@[deprecated (since := "2026-12-19")] alias argmin_le := apply_argmin_le
@[deprecated (since := "2026-12-19")] alias le_argmax := le_apply_argmax

end LinearOrder

end Function

section Induction

/-- Let `r` be a relation on `α`, let `f : α → β` be a function, let `C : β → Prop`, and
let `bot : α`. This induction principle shows that `C (f bot)` holds, given that

* some `a` that is accessible by `r` satisfies `C (f a)`, and
* for each `b` such that `f b ≠ f bot` and `C (f b)` holds, there is `c`
  satisfying `r c b` and `C (f c)`. -/
theorem Acc.induction_bot' {α β} {r : α → α → Prop} {a bot : α} (ha : Acc r a) {C : β → Prop}
    {f : α → β} (ih : ∀ b, f b ≠ f bot → C (f b) → ∃ c, r c b ∧ C (f c)) : C (f a) → C (f bot) :=
  (@Acc.recOn _ _ (fun x _ => C (f x) → C (f bot)) _ ha) fun x _ ih' hC =>
    (eq_or_ne (f x) (f bot)).elim (fun h => h ▸ hC) (fun h =>
      let ⟨y, hy₁, hy₂⟩ := ih x h hC
      ih' y hy₁ hy₂)

/-- Let `r` be a relation on `α`, let `C : α → Prop` and let `bot : α`.
This induction principle shows that `C bot` holds, given that

* some `a` that is accessible by `r` satisfies `C a`, and
* for each `b ≠ bot` such that `C b` holds, there is `c` satisfying `r c b` and `C c`. -/
theorem Acc.induction_bot {α} {r : α → α → Prop} {a bot : α} (ha : Acc r a) {C : α → Prop}
    (ih : ∀ b, b ≠ bot → C b → ∃ c, r c b ∧ C c) : C a → C bot :=
  ha.induction_bot' ih

/-- Let `r` be a well-founded relation on `α`, let `f : α → β` be a function,
let `C : β → Prop`, and let `bot : α`.
This induction principle shows that `C (f bot)` holds, given that

* some `a` satisfies `C (f a)`, and
* for each `b` such that `f b ≠ f bot` and `C (f b)` holds, there is `c`
  satisfying `r c b` and `C (f c)`. -/
theorem WellFounded.induction_bot' {α β} {r : α → α → Prop} (hwf : WellFounded r) {a bot : α}
    {C : β → Prop} {f : α → β} (ih : ∀ b, f b ≠ f bot → C (f b) → ∃ c, r c b ∧ C (f c)) :
    C (f a) → C (f bot) :=
  (hwf.apply a).induction_bot' ih

/-- Let `r` be a well-founded relation on `α`, let `C : α → Prop`, and let `bot : α`.
This induction principle shows that `C bot` holds, given that

* some `a` satisfies `C a`, and
* for each `b` that satisfies `C b`, there is `c` satisfying `r c b` and `C c`.

The naming is inspired by the fact that when `r` is transitive, it follows that `bot` is
the smallest element w.r.t. `r` that satisfies `C`. -/
theorem WellFounded.induction_bot {α} {r : α → α → Prop} (hwf : WellFounded r) {a bot : α}
    {C : α → Prop} (ih : ∀ b, b ≠ bot → C b → ∃ c, r c b ∧ C c) : C a → C bot :=
  hwf.induction_bot' ih

end Induction

/-- A nonempty linear order with well-founded `<` has a bottom element. -/
@[to_dual (attr := instance_reducible)
/-- A nonempty linear order with well-founded `>` has a top element. -/]
noncomputable def WellFoundedLT.toOrderBot (α) [LinearOrder α] [Nonempty α] [h : WellFoundedLT α] :
    OrderBot α where
  bot := h.min _ Set.univ_nonempty
  bot_le a := h.min_le (Set.mem_univ a)

@[to_dual]
instance [LT α] [h : WellFoundedLT α] : WellFoundedLT (ULift α) :=
  InvImage.wf ULift.down h
