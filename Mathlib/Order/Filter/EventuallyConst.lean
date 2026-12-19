/-
Copyright (c) 2023 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Floris van Doorn
-/
module

public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Order.Filter.AtTopBot.Basic
public import Mathlib.Order.Filter.Subsingleton

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Functions that are eventually constant along a filter

In this file we define a predicate `Filter.EventuallyConst f l` saying that a function `f : α → β`
is eventually equal to a constant along a filter `l`. We also prove some basic properties of these
functions.

We also define `Filter.EventuallyEmptyOrUniv s l`, the specialization of `EventuallyConst` to a
set `s : Set α`, saying that `s` is eventually empty or eventually equal to `univ` along `l`.

## Implementation notes

A naive definition of `Filter.EventuallyConst f l` is `∃ y, ∀ᶠ x in l, f x = y`.
However, this proposition is false for empty `α`, `β`.
Instead, we say that `Filter.map f l` is supported on a subsingleton.
This allows us to drop `[Nonempty _]` assumptions here and there.

## TODO

Link this to `Function.IsConst` and `Function.IsConstOn`.
-/

@[expose] public section

open Set

variable {α β γ δ : Type*} {l : Filter α} {f : α → β}

namespace Filter

/-- The proposition that a function is eventually constant along a filter on the domain. -/
def EventuallyConst (f : α → β) (l : Filter α) : Prop := (map f l).Subsingleton

theorem HasBasis.eventuallyConst_iff {ι : Sort*} {p : ι → Prop} {s : ι → Set α}
    (h : l.HasBasis p s) : EventuallyConst f l ↔ ∃ i, p i ∧ ∀ x ∈ s i, ∀ y ∈ s i, f x = f y :=
  (h.map f).subsingleton_iff.trans <| by simp only [Set.Subsingleton, forall_mem_image]

theorem HasBasis.eventuallyConst_iff' {ι : Sort*} {p : ι → Prop} {s : ι → Set α}
    {x : ι → α} (h : l.HasBasis p s) (hx : ∀ i, p i → x i ∈ s i) :
    EventuallyConst f l ↔ ∃ i, p i ∧ ∀ y ∈ s i, f y = f (x i) :=
  h.eventuallyConst_iff.trans <| exists_congr fun i ↦ and_congr_right fun hi ↦
    ⟨fun h ↦ (h · · (x i) (hx i hi)), fun h a ha b hb ↦ h a ha ▸ (h b hb).symm⟩

lemma eventuallyConst_iff_tendsto [Nonempty β] :
    EventuallyConst f l ↔ ∃ x, Tendsto f l (pure x) :=
  subsingleton_iff_exists_le_pure

alias ⟨EventuallyConst.exists_tendsto, _⟩ := eventuallyConst_iff_tendsto

theorem EventuallyConst.of_tendsto {x : β} (h : Tendsto f l (pure x)) : EventuallyConst f l :=
  have : Nonempty β := ⟨x⟩; eventuallyConst_iff_tendsto.2 ⟨x, h⟩

theorem eventuallyConst_iff_exists_eventuallyEq [Nonempty β] :
    EventuallyConst f l ↔ ∃ c, f =ᶠ[l] fun _ ↦ c :=
  subsingleton_iff_exists_singleton_mem

alias ⟨EventuallyConst.eventuallyEq_const, _⟩ := eventuallyConst_iff_exists_eventuallyEq

theorem EventuallyConst.eventuallyEq {a : α} (h : EventuallyConst f l) (ha : pure a ≤ l) :
    f =ᶠ[l] Function.const α (f a) :=
  tendsto_pure.mp (h.eq_pure (map_mono ha)).le

theorem eventuallyConst_pred' {p : α → Prop} :
    EventuallyConst p l ↔ (p =ᶠ[l] fun _ ↦ False) ∨ (p =ᶠ[l] fun _ ↦ True) := by
  simp only [eventuallyConst_iff_exists_eventuallyEq, Prop.exists]

theorem eventuallyConst_pred {p : α → Prop} :
    EventuallyConst p l ↔ (∀ᶠ x in l, p x) ∨ (∀ᶠ x in l, ¬p x) := by
  simp [eventuallyConst_pred', or_comm, EventuallyEq]

/-- A set `s` is _eventually empty or eventually universal_ along a filter `l` if it is eventually
equal to `∅` or to `univ`.

This is the specialization of `Filter.EventuallyConst` to `s : Set α`. -/
def EventuallyEmptyOrUniv (s : Set α) (l : Filter α) : Prop := EventuallyConst (· ∈ s) l

theorem eventuallyEmptyOrUniv_iff' {s : Set α} :
    EventuallyEmptyOrUniv s l ↔ (s =ᶠ[l] (∅ : Set α)) ∨ s =ᶠ[l] univ := by
  simp_rw [EventuallyEmptyOrUniv, eventuallyConst_pred', eventuallyEqSet_iff']
  rfl

@[deprecated eventuallyEmptyOrUniv_iff' +typeChanged (since := "2026-08-25")]
theorem eventuallyConst_set' {s : Set α} :
    EventuallyConst (· ∈ s) l ↔ (s =ᶠ[l] (∅ : Set α)) ∨ s =ᶠ[l] univ := by
  simp_rw [eventuallyConst_pred', eventuallyEqSet_iff']
  rfl

theorem eventuallyEmptyOrUniv_iff {s : Set α} :
    EventuallyEmptyOrUniv s l ↔ (∀ᶠ x in l, x ∈ s) ∨ (∀ᶠ x in l, x ∉ s) :=
  eventuallyConst_pred

@[deprecated eventuallyEmptyOrUniv_iff +typeChanged (since := "2026-08-25")]
theorem eventuallyConst_set {s : Set α} :
    EventuallyConst (· ∈ s) l ↔ (∀ᶠ x in l, x ∈ s) ∨ (∀ᶠ x in l, x ∉ s) :=
  eventuallyConst_pred

theorem eventuallyEmptyOrUniv_preimage {s : Set β} {f : α → β} :
    EventuallyEmptyOrUniv (f ⁻¹' s) l ↔ EventuallyEmptyOrUniv s (map f l) :=
  .rfl

@[deprecated eventuallyEmptyOrUniv_preimage +typeChanged (since := "2026-08-25")]
theorem eventuallyConst_preimage {s : Set β} {f : α → β} :
    EventuallyConst (· ∈ f ⁻¹' s) l ↔ EventuallyConst (· ∈ s) (map f l) :=
  .rfl

theorem EventuallyEq.eventuallyConst_iff {g : α → β} (h : f =ᶠ[l] g) :
    EventuallyConst f l ↔ EventuallyConst g l := by
  simp only [EventuallyConst, map_congr h]

@[simp] theorem eventuallyConst_id : EventuallyConst id l ↔ l.Subsingleton := Iff.rfl

namespace EventuallyConst

@[simp] protected lemma bot : EventuallyConst f ⊥ := subsingleton_bot

@[simp]
protected lemma const (c : β) : EventuallyConst (fun _ ↦ c) l :=
  .of_tendsto tendsto_const_pure

protected lemma congr {g} (h : EventuallyConst f l) (hg : f =ᶠ[l] g) : EventuallyConst g l :=
  hg.eventuallyConst_iff.1 h

@[nontriviality]
lemma of_subsingleton_right [Subsingleton β] : EventuallyConst f l := .of_subsingleton

nonrec lemma anti {l'} (h : EventuallyConst f l) (hl' : l' ≤ l) : EventuallyConst f l' :=
  h.anti (map_mono hl')

@[nontriviality]
lemma of_subsingleton_left [Subsingleton α] : EventuallyConst f l :=
  .map .of_subsingleton f

lemma comp (h : EventuallyConst f l) (g : β → γ) : EventuallyConst (g ∘ f) l := h.map g

@[to_additive]
protected lemma inv [Inv β] (h : EventuallyConst f l) : EventuallyConst (f⁻¹) l := h.comp Inv.inv

lemma comp_tendsto {lb : Filter β} {g : β → γ} (hg : EventuallyConst g lb)
    (hf : Tendsto f l lb) : EventuallyConst (g ∘ f) l :=
  hg.anti hf

lemma apply {ι : Type*} {p : ι → Type*} {g : α → ∀ x, p x}
    (h : EventuallyConst g l) (i : ι) : EventuallyConst (g · i) l :=
  h.comp <| Function.eval i

lemma comp₂ {g : α → γ} (hf : EventuallyConst f l) (op : β → γ → δ) (hg : EventuallyConst g l) :
    EventuallyConst (fun x ↦ op (f x) (g x)) l :=
  ((hf.prod hg).map op.uncurry).anti <|
    (tendsto_map (f := op.uncurry)).comp (tendsto_map.prodMk tendsto_map)

lemma prodMk {g : α → γ} (hf : EventuallyConst f l) (hg : EventuallyConst g l) :
    EventuallyConst (fun x ↦ (f x, g x)) l :=
  hf.comp₂ Prod.mk hg

@[to_additive]
lemma mul [Mul β] {g : α → β} (hf : EventuallyConst f l) (hg : EventuallyConst g l) :
    EventuallyConst (f * g) l :=
  hf.comp₂ (· * ·) hg

end EventuallyConst

namespace EventuallyEmptyOrUniv

@[simp] protected lemma bot {s : Set α} : EventuallyEmptyOrUniv s ⊥ :=
  EventuallyConst.bot

protected lemma congr {s t : Set α} (h : EventuallyEmptyOrUniv s l) (hst : s =ᶠ[l] t) :
    EventuallyEmptyOrUniv t l :=
  EventuallyConst.congr h (eventuallyEqSet_iff'.1 hst)

lemma anti {s : Set α} {l'} (h : EventuallyEmptyOrUniv s l) (hl' : l' ≤ l) :
    EventuallyEmptyOrUniv s l' :=
  EventuallyConst.anti h hl'

variable [One β] {s : Set α} {c : β}

@[to_additive]
lemma of_mulIndicator_const (h : EventuallyConst (s.mulIndicator fun _ ↦ c) l) (hc : c ≠ 1) :
    EventuallyEmptyOrUniv s l := by
  simpa [Function.comp_def, hc, imp_false] using! h.comp (· = c)

@[to_additive]
theorem mulIndicator_const (h : EventuallyEmptyOrUniv s l) (c : β) :
    EventuallyConst (s.mulIndicator fun _ ↦ c) l := by
  classical exact h.comp (if · then c else 1)

@[to_additive]
theorem mulIndicator_const_iff_of_ne (hc : c ≠ 1) :
    EventuallyConst (s.mulIndicator fun _ ↦ c) l ↔ EventuallyEmptyOrUniv s l :=
  ⟨(of_mulIndicator_const · hc), (mulIndicator_const · c)⟩

@[to_additive (attr := simp)]
theorem mulIndicator_const_iff :
    EventuallyConst (s.mulIndicator fun _ ↦ c) l ↔ c = 1 ∨ EventuallyEmptyOrUniv s l := by
  rcases eq_or_ne c 1 with rfl | hc <;> simp [mulIndicator_const_iff_of_ne, *]

end EventuallyEmptyOrUniv

namespace EventuallyConst

variable [One β] {s : Set α} {c : β}

@[to_additive (attr := deprecated EventuallyEmptyOrUniv.of_mulIndicator_const +typeChanged
  (since := "2026-08-25"))]
lemma of_mulIndicator_const (h : EventuallyConst (s.mulIndicator fun _ ↦ c) l) (hc : c ≠ 1) :
    EventuallyConst (· ∈ s) l :=
  EventuallyEmptyOrUniv.of_mulIndicator_const h hc

@[to_additive (attr := deprecated EventuallyEmptyOrUniv.mulIndicator_const +typeChanged
  (since := "2026-08-25"))]
theorem mulIndicator_const (h : EventuallyConst (· ∈ s) l) (c : β) :
    EventuallyConst (s.mulIndicator fun _ ↦ c) l :=
  EventuallyEmptyOrUniv.mulIndicator_const h c

@[to_additive (attr := deprecated EventuallyEmptyOrUniv.mulIndicator_const_iff_of_ne +typeChanged
  (since := "2026-08-25"))]
theorem mulIndicator_const_iff_of_ne (hc : c ≠ 1) :
    EventuallyConst (s.mulIndicator fun _ ↦ c) l ↔ EventuallyConst (· ∈ s) l :=
  EventuallyEmptyOrUniv.mulIndicator_const_iff_of_ne hc

@[to_additive (attr := deprecated EventuallyEmptyOrUniv.mulIndicator_const_iff +typeChanged
  (since := "2026-08-25"))]
theorem mulIndicator_const_iff :
    EventuallyConst (s.mulIndicator fun _ ↦ c) l ↔ c = 1 ∨ EventuallyConst (· ∈ s) l :=
  EventuallyEmptyOrUniv.mulIndicator_const_iff

end EventuallyConst

lemma eventuallyConst_atTop [SemilatticeSup α] [Nonempty α] :
    EventuallyConst f atTop ↔ (∃ i, ∀ j, i ≤ j → f j = f i) :=
  (atTop_basis.eventuallyConst_iff' fun _ _ ↦ self_mem_Ici).trans <| by
    simp only [true_and, mem_Ici]

lemma eventuallyConst_atTop_nat {f : ℕ → α} :
    EventuallyConst f atTop ↔ ∃ n, ∀ m, n ≤ m → f (m + 1) = f m := by
  rw [eventuallyConst_atTop]
  refine exists_congr fun n ↦ ⟨fun h m hm ↦ ?_, fun h m hm ↦ ?_⟩
  · exact (h (m + 1) (hm.trans m.le_succ)).trans (h m hm).symm
  · induction m, hm using Nat.le_induction with
    | base => rfl
    | succ m hm ihm => exact (h m hm).trans ihm

end Filter
