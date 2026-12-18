/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Yaël Dillies
-/
module

public import Mathlib.Data.Set.Image
public import Mathlib.Util.Delaborators

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Directed indexed families and sets

This file defines directed indexed families and directed sets. An indexed family/set is
directed iff each pair of elements has a shared upper bound.

## Main declarations

* `Directed r f`: Predicate stating that the indexed family `f` is `r`-directed.
* `DirectedOn r s`: Predicate stating that the set `s` is `r`-directed.
* `IsDirected α r`: Prop-valued mixin stating that `α` is `r`-directed. Follows the style of the
  unbundled relation classes such as `Std.Total`.

## TODO

Define connected orders (the transitive symmetric closure of `≤` is everything) and show that
(co)directed orders are connected.

## References

* {cite "GierzEtAl1980"}[Gierz et al, _A Compendium of Continuous Lattices_]
-/

@[expose] public section

open Function

variable {α β : Type*} {ι κ : Sort*} (r r' s : α → α → Prop)

/-- Local notation for a relation -/
local infixl:50 " ≼ " => r

/-- A family of elements of `α` is directed (with respect to a relation `≼` on `α`)
  if there is a member of the family `≼`-above any pair in the family. -/
def Directed (f : ι → α) :=
  ∀ x y, ∃ z, f x ≼ f z ∧ f y ≼ f z

/-- A subset of `α` is directed if there is an element of the set `≼`-above any
  pair of elements in the set. -/
def DirectedOn (s : Set α) :=
  ∀ x ∈ s, ∀ y ∈ s, ∃ z ∈ s, x ≼ z ∧ y ≼ z

variable {r r'}

theorem directedOn_iff_directed {s} : @DirectedOn α r s ↔ Directed r (Subtype.val : s → α) := by
  simp only [DirectedOn, Directed, Subtype.exists, exists_and_left, exists_prop, Subtype.forall]
  exact forall₂_congr fun x _ => by simp [And.comm, and_assoc]

alias ⟨DirectedOn.directed_val, _⟩ := directedOn_iff_directed

theorem directedOn_range {f : ι → α} : DirectedOn r (.range f) ↔ Directed r f := by
  simp_rw [Directed, DirectedOn, Set.forall_mem_range, Set.exists_range_iff]

protected alias ⟨_, Directed.directedOn_range⟩ := directedOn_range

theorem directedOn_image {s : Set β} {f : β → α} :
    DirectedOn r (f '' s) ↔ DirectedOn (f ⁻¹'o r) s := by
  simp only [DirectedOn, Set.mem_image, exists_exists_and_eq_and, forall_exists_index, and_imp,
    forall_apply_eq_imp_iff₂, Order.Preimage]

@[to_dual directedOn_ge_image]
theorem Monotone.directedOn_le_image [LinearOrder α] [Preorder β] {f : α → β} (hf : Monotone f)
    (s : Set α) : DirectedOn (· ≤ ·) (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨_, Set.mem_image_of_mem _ (max_rec' _ hx hy), hf (le_max_left x y), hf (le_max_right x y)⟩

@[to_dual directedOn_ge_image]
theorem Antitone.directedOn_le_image [LinearOrder α] [Preorder β] {f : α → β} (hf : Antitone f)
    (s : Set α) : DirectedOn (· ≤ ·) (f '' s) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩
  exact ⟨_, Set.mem_image_of_mem _ (min_rec' _ hx hy), hf (min_le_left x y), hf (min_le_right x y)⟩

@[to_dual directedOn_ge_range]
theorem Monotone.directedOn_le_range [LinearOrder α] [Preorder β] {f : α → β} (hf : Monotone f) :
    DirectedOn (· ≤ ·) (.range f) := by
  simpa using hf.directedOn_le_image .univ

@[to_dual directedOn_ge_range]
theorem Antitone.directedOn_le_range [LinearOrder α] [Preorder β] {f : α → β} (hf : Antitone f) :
    DirectedOn (· ≤ ·) (.range f) := by
  simpa using hf.directedOn_le_image .univ

theorem DirectedOn.mono' {s : Set α} (hs : DirectedOn r s)
    (h : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → r a b → r' a b) : DirectedOn r' s := fun _ hx _ hy =>
  let ⟨z, hz, hxz, hyz⟩ := hs _ hx _ hy
  ⟨z, hz, h hx hz hxz, h hy hz hyz⟩

theorem DirectedOn.mono {s : Set α} (h : DirectedOn r s) (H : ∀ ⦃a b⦄, r a b → r' a b) :
    DirectedOn r' s :=
  h.mono' fun _ _ _ _ h ↦ H h

theorem directed_comp {ι} {f : ι → β} {g : β → α} : Directed r (g ∘ f) ↔ Directed (g ⁻¹'o r) f :=
  Iff.rfl

lemma directed_comp_iff_of_surjective {f : ι → κ} (hf : f.Surjective) {g : κ → α} :
    Directed r (g ∘ f) ↔ Directed r g := by simp [Directed, hf.forall, hf.exists]

alias ⟨_, Directed.comp_of_surjective⟩ := directed_comp_iff_of_surjective

theorem Directed.mono {s : α → α → Prop} {ι} {f : ι → α} (H : ∀ a b, r a b → s a b)
    (h : Directed r f) : Directed s f := fun a b =>
  let ⟨c, h₁, h₂⟩ := h a b
  ⟨c, H _ _ h₁, H _ _ h₂⟩

theorem Directed.mono_comp (r : α → α → Prop) {ι} {rb : β → β → Prop} {g : α → β} {f : ι → α}
    (hg : ∀ ⦃x y⦄, r x y → rb (g x) (g y)) (hf : Directed r f) : Directed rb (g ∘ f) :=
  directed_comp.2 <| hf.mono hg

theorem DirectedOn.mono_comp {r : α → α → Prop} {rb : β → β → Prop} {g : α → β} {s : Set α}
    (hg : ∀ ⦃x y⦄, r x y → rb (g x) (g y)) (hf : DirectedOn r s) : DirectedOn rb (g '' s) :=
  directedOn_image.mpr (hf.mono hg)

lemma directedOn_onFun_iff {r : α → α → Prop} {f : β → α} {s : Set β} :
    DirectedOn (r on f) s ↔ DirectedOn r (f '' s) := by
  refine ⟨DirectedOn.mono_comp (by simp), fun h x hx y hy ↦ ?_⟩
  obtain ⟨_, ⟨z, hz, rfl⟩, hz'⟩ := h (f x) (Set.mem_image_of_mem f hx) (f y)
    (Set.mem_image_of_mem f hy)
  grind

/-- A set stable by supremum is `≤`-directed. -/
theorem directedOn_of_sup_mem [SemilatticeSup α] {S : Set α}
    (H : ∀ ⦃i j⦄, i ∈ S → j ∈ S → i ⊔ j ∈ S) : DirectedOn (· ≤ ·) S := fun a ha b hb =>
  ⟨a ⊔ b, H ha hb, le_sup_left, le_sup_right⟩

theorem Directed.extend_bot [Preorder α] [OrderBot α] {e : ι → β} {f : ι → α}
    (hf : Directed (· ≤ ·) f) (he : Function.Injective e) :
    Directed (· ≤ ·) (Function.extend e f ⊥) := by
  intro a b
  rcases (em (∃ i, e i = a)).symm with (ha | ⟨i, rfl⟩)
  · use b
    simp [Function.extend_apply' _ _ _ ha]
  rcases (em (∃ i, e i = b)).symm with (hb | ⟨j, rfl⟩)
  · use e i
    simp [Function.extend_apply' _ _ _ hb]
  rcases hf i j with ⟨k, hi, hj⟩
  use e k
  simp only [he.extend_apply, *, true_and]

/-- A set stable by infimum is `≥`-directed. -/
theorem directedOn_of_inf_mem [SemilatticeInf α] {S : Set α}
    (H : ∀ ⦃i j⦄, i ∈ S → j ∈ S → i ⊓ j ∈ S) : DirectedOn (· ≥ ·) S :=
  directedOn_of_sup_mem (α := αᵒᵈ) H

theorem Std.Total.directed [Std.Total r] (f : ι → α) : Directed r f := fun i j =>
  Or.casesOn (total_of r (f i) (f j)) (fun h => ⟨j, h, refl _⟩) fun h => ⟨i, refl _, h⟩

theorem Std.Total.directedOn [Std.Total r] (s : Set α) : DirectedOn r s := fun a ha b hb =>
  Or.casesOn (total_of r a b) (fun h => ⟨b, hb, h, refl _⟩) fun h => ⟨a, ha, refl _, h⟩

@[simp]
theorem DirectedOn.of_linearOrder [LinearOrder α] (s : Set α) : DirectedOn (· ≤ ·) s :=
  Std.Total.directedOn s

/-- `IsDirected α r` states that for any elements `a`, `b` there exists an element `c` such that
`r a c` and `r b c`. -/
class IsDirected (α : Sort*) (r : α → α → Prop) : Prop where
  /-- For every pair of elements `a` and `b` there is a `c` such that `r a c` and `r b c` -/
  directed (a b : α) : ∃ c, r a c ∧ r b c

/-- A class for an `IsDirected` relation `≤`. -/
@[to_dual /-- A class for an `IsDirected` relation `≥`. -/]
abbrev IsDirectedOrder (α : Type*) [LE α] : Prop := IsDirected α (· ≤ ·)

theorem directed_of (r : α → α → Prop) [IsDirected α r] (a b : α) : ∃ c, r a c ∧ r b c :=
  IsDirected.directed _ _

theorem directed_of₃ (r : α → α → Prop) [IsDirected α r] [IsTrans α r] (a b c : α) :
    ∃ d, r a d ∧ r b d ∧ r c d :=
  have ⟨e, hae, hbe⟩ := directed_of r a b
  have ⟨f, hef, hcf⟩ := directed_of r e c
  ⟨f, Trans.trans hae hef, Trans.trans hbe hef, hcf⟩

theorem isDirected_onFun {f : ι → α} : IsDirected ι (r on f) ↔ Directed r f :=
  ⟨(·.directed), (⟨·⟩)⟩

theorem directed_id [IsDirected α r] : Directed r id := directed_of r

theorem directed_id_iff : Directed r id ↔ IsDirected α r :=
  isDirected_onFun.symm

theorem directedOn_univ [IsDirected α r] : DirectedOn r Set.univ := fun a _ b _ =>
  let ⟨c, hc⟩ := directed_of r a b
  ⟨c, trivial, hc⟩

theorem directedOn_univ_iff : DirectedOn r Set.univ ↔ IsDirected α r :=
  ⟨fun h =>
    ⟨fun a b =>
      let ⟨c, _, hc⟩ := h a trivial b trivial
      ⟨c, hc⟩⟩,
    @directedOn_univ _ _⟩

-- see Note [lower instance priority]
instance (priority := 100) Std.Total.to_isDirected [Std.Total r] : IsDirected α r :=
  directed_id_iff.1 <| Std.Total.directed _

theorem isDirected_mono [IsDirected α r] (h : ∀ ⦃a b⦄, r a b → s a b) : IsDirected α s :=
  ⟨fun a b =>
    let ⟨c, ha, hb⟩ := IsDirected.directed a b
    ⟨c, h ha, h hb⟩⟩

@[to_dual exists_le_le]
theorem exists_ge_ge [LE α] [IsDirectedOrder α] (a b : α) : ∃ c, a ≤ c ∧ b ≤ c :=
  directed_of (· ≤ ·) a b

@[to_dual isDirected_le]
instance OrderDual.isDirected_ge [LE α] [IsDirectedOrder α] : IsCodirectedOrder αᵒᵈ := by
  assumption

/-- A monotone function on an upwards-directed type is directed. -/
@[to_dual (reorder := H (i j)) directed_of_isDirected_ge
/-- An antitone function on a downwards-directed type is directed. -/]
theorem directed_of_isDirected_le [LE α] [IsDirectedOrder α] {f : α → β} {r : β → β → Prop}
    (H : ∀ ⦃i j⦄, i ≤ j → r (f i) (f j)) : Directed r f :=
  directed_id.mono_comp _ H

@[to_dual directed_ge]
theorem Monotone.directed_le [Preorder α] [IsDirectedOrder α] [Preorder β] {f : α → β} :
    Monotone f → Directed (· ≤ ·) f :=
  directed_of_isDirected_le

@[to_dual directed_ge]
theorem Antitone.directed_le [Preorder α] [IsCodirectedOrder α] [Preorder β] {f : α → β}
    (hf : Antitone f) : Directed (· ≤ ·) f :=
  directed_of_isDirected_ge hf

@[to_dual]
lemma directedOn_iff_isDirectedOrder [LE α] {s : Set α} :
    DirectedOn (· ≤ ·) s ↔ IsDirectedOrder s := by
  rw [directedOn_iff_directed, IsDirectedOrder]
  exact ⟨fun h ↦ ⟨h⟩, fun ⟨h⟩ ↦ h⟩

@[to_dual]
alias ⟨DirectedOn.isDirectedOrder, DirectedOn.of_isDirectedOrder⟩ := directedOn_iff_isDirectedOrder

theorem DirectedOn.empty : DirectedOn r ∅ :=
  fun _ ↦ False.elim

section Reflexive

theorem Set.Subsingleton.directedOn [Std.Refl r] {s : Set α} (h : s.Subsingleton) :
    DirectedOn r s :=
  fun a ha _ hb ↦ ⟨a, ha, refl a, h ha hb ▸ refl a⟩

protected theorem DirectedOn.insert [Std.Refl r] (a : α) {s : Set α} (hd : DirectedOn r s)
    (ha : ∀ b ∈ s, ∃ c ∈ s, a ≼ c ∧ b ≼ c) : DirectedOn r (insert a s) := by
  rintro x (rfl | hx) y (rfl | hy)
  · exact ⟨y, Set.mem_insert _ _, refl _, refl _⟩
  · obtain ⟨w, hws, hwr⟩ := ha y hy
    exact ⟨w, Set.mem_insert_of_mem _ hws, hwr⟩
  · obtain ⟨w, hws, hwr⟩ := ha x hx
    exact ⟨w, Set.mem_insert_of_mem _ hws, hwr.symm⟩
  · obtain ⟨w, hws, hwr⟩ := hd x hx y hy
    exact ⟨w, Set.mem_insert_of_mem _ hws, hwr⟩

theorem directedOn_singleton [Std.Refl r] (a : α) : DirectedOn r ({a} : Set α) :=
  Set.subsingleton_singleton.directedOn

theorem directedOn_pair [Std.Refl r] {a b : α} (hab : a ≼ b) : DirectedOn r ({a, b} : Set α) :=
  (directedOn_singleton _).insert _ fun c hc => ⟨c, hc, hc.symm ▸ hab, refl _⟩

theorem directedOn_pair' [Std.Refl r] {a b : α} (hab : a ≼ b) :
    DirectedOn r ({b, a} : Set α) := by
  rw [Set.pair_comm]
  apply directedOn_pair hab

end Reflexive

section Preorder

variable [Preorder α] {a : α}

@[to_dual]
protected theorem IsMax.isTop [IsDirectedOrder α] (h : IsMax a) : IsTop a := fun b ↦
  let ⟨_, hca, hcb⟩ := exists_ge_ge a b
  hcb.trans (h hca)

@[to_dual]
lemma DirectedOn.is_top_of_is_max {s : Set α} (hd : DirectedOn (· ≤ ·) s)
    {m} (hm : m ∈ s) (hmax : ∀ a ∈ s, m ≤ a → a ≤ m) : ∀ a ∈ s, a ≤ m := fun a as ↦
  let ⟨x, xs, xm, xa⟩ := hd m hm a as
  xa.trans (hmax x xs xm)

@[to_dual isBot_or_exists_lt]
theorem isTop_or_exists_gt [IsDirectedOrder α] (a : α) : IsTop a ∨ ∃ b, a < b :=
  (em (IsMax a)).imp IsMax.isTop not_isMax_iff.mp

@[to_dual]
theorem isTop_iff_isMax [IsDirectedOrder α] : IsTop a ↔ IsMax a :=
  ⟨IsTop.isMax, IsMax.isTop⟩

/-- If `f` is monotone, `g` is antitone, and `f ≤ g`, then for all `a`, `b` we have `f a ≤ g b`. -/
theorem Monotone.forall_le_of_antitone [IsDirectedOrder α] [Preorder β] {f g : α → β}
    (hf : Monotone f) (hg : Antitone g) (h : f ≤ g) (m n : α) : f m ≤ g n := by
  obtain ⟨k, hkm, hkn⟩ := exists_ge_ge m n
  calc
    f m ≤ f k := hf hkm
    _ ≤ g k := h _
    _ ≤ g n := hg hkn

/-- If two monotone functions on a directed order each reach `⊤`, then they reach `⊤` at a common
point. -/
@[to_dual /-- If two monotone functions on a codirected order each reach `⊥`, then they reach `⊥`
at a common point. -/]
theorem Monotone.exists_eq_top_and_eq_top {γ : Type*} [IsDirectedOrder α] [PartialOrder β]
    [OrderTop β] [PartialOrder γ] [OrderTop γ] {f : α → β} {g : α → γ} (hf : Monotone f)
    (hg : Monotone g) (h : ∃ a, f a = ⊤) (h' : ∃ a, g a = ⊤) : ∃ a, f a = ⊤ ∧ g a = ⊤ := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨c, hac, hbc⟩ := exists_ge_ge a b
  exact ⟨c, top_le_iff.1 (ha ▸ hf hac), top_le_iff.1 (hb ▸ hg hbc)⟩

/-- If two antitone functions on a codirected order each reach `⊤`, then they reach `⊤` at a
common point. -/
@[to_dual /-- If two antitone functions on a directed order each reach `⊥`, then they reach `⊥`
at a common point. -/]
theorem Antitone.exists_eq_top_and_eq_top {γ : Type*} [IsCodirectedOrder α] [PartialOrder β]
    [OrderTop β] [PartialOrder γ] [OrderTop γ] {f : α → β} {g : α → γ} (hf : Antitone f)
    (hg : Antitone g) (h : ∃ a, f a = ⊤) (h' : ∃ a, g a = ⊤) : ∃ a, f a = ⊤ ∧ g a = ⊤ := by
  obtain ⟨a, ha⟩ := h
  obtain ⟨b, hb⟩ := h'
  obtain ⟨c, hca, hcb⟩ := exists_le_le a b
  exact ⟨c, top_le_iff.1 (ha ▸ hf hca), top_le_iff.1 (hb ▸ hg hcb)⟩

end Preorder

section PartialOrder

variable [PartialOrder β]

section Nontrivial

variable [Nontrivial β]

variable (β) in
@[to_dual exists_lt_of_directed_le]
theorem exists_lt_of_directed_ge [IsCodirectedOrder β] :
    ∃ a b : β, a < b := by
  rcases exists_pair_ne β with ⟨a, b, hne⟩
  rcases isBot_or_exists_lt a with (ha | ⟨c, hc⟩)
  exacts [⟨a, b, (ha b).lt_of_ne hne⟩, ⟨_, _, hc⟩]

@[to_dual]
protected theorem IsMax.not_isMin [IsDirectedOrder β] {b : β} (hb : IsMax b) : ¬ IsMin b := by
  intro hb'
  obtain ⟨a, c, hac⟩ := exists_lt_of_directed_le β
  have := hb.isTop a
  obtain rfl := (hb' this).antisymm this
  exact hb'.not_lt hac

@[to_dual]
protected theorem IsMin.not_isMax' [IsDirectedOrder β] {b : β} (hb : IsMin b) : ¬ IsMax b :=
  fun hb' ↦ hb'.toDual.not_isMax hb.toDual

end Nontrivial

variable [Preorder α] {f : α → β} {s : Set α}

-- TODO: Generalise the following two lemmas to connected orders

/-- If `f` is monotone and antitone on a directed order, then `f` is constant. -/
lemma constant_of_monotone_antitone [IsDirectedOrder α] (hf : Monotone f) (hf' : Antitone f)
    (a b : α) : f a = f b := by
  have := hf.forall_le_of_antitone hf' le_rfl
  exact le_antisymm (this a b) (this b a)

/-- If `f` is monotone and antitone on a directed set `s`, then `f` is constant on `s`. -/
lemma constant_of_monotoneOn_antitoneOn (hf : MonotoneOn f s) (hf' : AntitoneOn f s)
    (hs : DirectedOn (· ≤ ·) s) : ∀ ⦃a⦄, a ∈ s → ∀ ⦃b⦄, b ∈ s → f a = f b := by
  rintro a ha b hb
  obtain ⟨c, hc, hac, hbc⟩ := hs _ ha _ hb
  exact le_antisymm ((hf ha hc hac).trans <| hf' hb hc hbc) ((hf hb hc hbc).trans <| hf' ha hc hac)

end PartialOrder

-- see Note [lower instance priority]
@[to_dual]
instance (priority := 100) SemilatticeSup.instIsDirectedOrder [SemilatticeSup α] :
    IsDirectedOrder α :=
  ⟨fun a b => ⟨a ⊔ b, le_sup_left, le_sup_right⟩⟩

-- see Note [lower instance priority]
@[to_dual]
instance (priority := 100) OrderTop.instIsDirectedOrder [LE α] [OrderTop α] : IsDirectedOrder α :=
  ⟨fun _ _ => ⟨⊤, le_top _, le_top _⟩⟩

namespace DirectedOn

section Pi

variable {ι : Type*} {α : ι → Type*} {r : (i : ι) → α i → α i → Prop}

lemma proj {d : Set (Π i, α i)} (hd : DirectedOn (fun x y => ∀ i, r i (x i) (y i)) d) (i : ι) :
    DirectedOn (r i) ((fun a => a i) '' d) :=
  DirectedOn.mono_comp (fun _ _ h => h) (mono hd fun ⦃_ _⦄ h ↦ h i)

lemma pi {d : (i : ι) → Set (α i)} (hd : ∀ (i : ι), DirectedOn (r i) (d i)) :
    DirectedOn (fun x y => ∀ i, r i (x i) (y i)) (Set.pi Set.univ d) := by
  intro a ha b hb
  choose f hfd haf hbf using fun i => hd i (a i) (ha i trivial) (b i) (hb i trivial)
  exact ⟨f, fun i _ => hfd i, haf, hbf⟩

end Pi

section Prod

variable {r₂ : β → β → Prop}

/-- Local notation for a relation -/
local infixl:50 " ≼₁ " => r
/-- Local notation for a relation -/
local infixl:50 " ≼₂ " => r₂

lemma fst {d : Set (α × β)} (hd : DirectedOn (fun p q ↦ p.1 ≼₁ q.1 ∧ p.2 ≼₂ q.2) d) :
    DirectedOn (· ≼₁ ·) (Prod.fst '' d) :=
  DirectedOn.mono_comp (fun ⦃_ _⦄ h ↦ h) (mono hd fun ⦃_ _⦄ h ↦ h.1)

lemma snd {d : Set (α × β)} (hd : DirectedOn (fun p q ↦ p.1 ≼₁ q.1 ∧ p.2 ≼₂ q.2) d) :
    DirectedOn (· ≼₂ ·) (Prod.snd '' d) :=
  DirectedOn.mono_comp (fun ⦃_ _⦄ h ↦ h) (mono hd fun ⦃_ _⦄ h ↦ h.2)

lemma prod {d₁ : Set α} {d₂ : Set β} (h₁ : DirectedOn (· ≼₁ ·) d₁) (h₂ : DirectedOn (· ≼₂ ·) d₂) :
    DirectedOn (fun p q ↦ p.1 ≼₁ q.1 ∧ p.2 ≼₂ q.2) (d₁ ×ˢ d₂) := fun _ hpd _ hqd => by
  obtain ⟨r₁, hdr₁, hpr₁, hqr₁⟩ := h₁ _ hpd.1 _ hqd.1
  obtain ⟨r₂, hdr₂, hpr₂, hqr₂⟩ := h₂ _ hpd.2 _ hqd.2
  exact ⟨⟨r₁, r₂⟩, ⟨hdr₁, hdr₂⟩, ⟨hpr₁, hpr₂⟩, ⟨hqr₁, hqr₂⟩⟩

end Prod

end DirectedOn
