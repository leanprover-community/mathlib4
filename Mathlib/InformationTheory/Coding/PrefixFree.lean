/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni, Xiaoxiao Zhouyi
-/
module

public import Mathlib.Data.Set.Subsingleton
public import Mathlib.InformationTheory.Coding.UniquelyDecodable

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Prefix-Free Codes

This file defines prefix-free codes and proves that every prefix-free code not containing the
empty word is uniquely decodable.

## Main definitions

* `IsPrefixFree`: a set of words is prefix-free if two words in the set cannot be distinct when
  one is a prefix of the other.

## Main results

* `IsPrefixFree.isUniquelyDecodable`: a prefix-free code not containing the empty word is uniquely
  decodable.
* `isPrefixFree_image_map_iff`: prefix-freeness is invariant under injective symbol maps.
* `isPrefixFree_of_length_eq`: any code whose words all have the same length is prefix-free.
-/

@[expose] public section

namespace InformationTheory

variable {α : Type*} {S T : Set (List α)}

/-- A set of words is prefix-free if two words in the set cannot be distinct when one is a prefix
of the other. -/
def IsPrefixFree (S : Set (List α)) : Prop :=
  ∀ x ∈ S, ∀ y ∈ S, x <+: y → x = y

/-- A prefix-free set containing the empty word is the singleton containing the empty word. -/
lemma IsPrefixFree.eq_singleton_empty_of_empty_mem (hS : IsPrefixFree S) (hε : [] ∈ S) :
    S = {[]} := by
  rw [Set.eq_singleton_iff_unique_mem]
  exact ⟨hε, fun _ hx ↦ (hS _ hε _ hx List.nil_prefix).symm⟩

/-- Any subset of a prefix-free set is prefix-free. -/
lemma IsPrefixFree.anti (hS : IsPrefixFree S) (hTS : T ⊆ S) : IsPrefixFree T :=
  fun _ hx _ hy ↦ hS _ (hTS hx) _ (hTS hy)

/-- A prefix-free code not containing the empty word is uniquely decodable. -/
theorem IsPrefixFree.isUniquelyDecodable (hS : IsPrefixFree S) (hε : [] ∉ S) :
    IsUniquelyDecodable S := by
  intro L₁ L₂ hL₁ hL₂ hflatten
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons w L =>
      simp at hflatten
      grind
  | cons w₁ L₁ ih =>
    cases L₂ with
    | nil =>
      simp at hflatten
      grind
    | cons w₂ L₂ =>
      simp only [List.flatten_cons] at hflatten
      have hw : w₁ = w₂ := by
        rcases List.append_eq_append_iff.mp hflatten with
          ⟨t, hw₁, -⟩ | ⟨t, hw₂, -⟩
        · exact hS _ (hL₁ _ (.head ..)) _ (hL₂ _ (.head ..)) ⟨t, hw₁.symm⟩
        · exact (hS _ (hL₂ _ (.head ..)) _ (hL₁ _ (.head ..)) ⟨t, hw₂.symm⟩).symm
      subst w₂
      congr
      apply ih L₂
      · grind
      · grind
      · exact List.append_cancel_left hflatten

/-- A nontrivial prefix-free code is uniquely decodable. -/
theorem IsPrefixFree.isUniquelyDecodable_of_nontrivial (hS : IsPrefixFree S)
    (hS' : S.Nontrivial) : IsUniquelyDecodable S :=
  hS.isUniquelyDecodable fun hε ↦
    hS'.ne_singleton (hS.eq_singleton_empty_of_empty_mem hε)

/-- The empty code is prefix-free. -/
@[simp]
theorem isPrefixFree_empty : IsPrefixFree (∅ : Set (List α)) := by
  simp [IsPrefixFree]

/-- Every singleton code is prefix-free. -/
@[simp]
theorem isPrefixFree_singleton {w : List α} : IsPrefixFree ({w} : Set (List α)) := by
  intro x hx y hy _
  rw [Set.mem_singleton_iff.mp hx, Set.mem_singleton_iff.mp hy]

/-- Mapping codewords under an injective symbol map preserves prefix-freeness.
(Note that unlike unique decodability, reversing codewords turns prefix-free codes into
suffix-free codes and need not preserve prefix-freeness.) -/
theorem IsPrefixFree.image_map {β : Type*} {f : α → β} (hf : Function.Injective f)
    (hS : IsPrefixFree S) : IsPrefixFree (List.map f '' S) := by
  rintro _ ⟨x, hx, rfl⟩ _ ⟨y, hy, rfl⟩ ⟨t, ht⟩
  obtain ⟨u, v, rfl, hux, rfl⟩ := List.map_eq_append_iff.mp ht.symm
  have hux' : u = x := by
    clear ht hy hx hS
    induction u generalizing x with
    | nil => cases x <;> simp_all
    | cons a u ih =>
      cases x with
      | nil => simp at hux
      | cons b x =>
        simp only [List.map_cons, List.cons.injEq] at hux
        exact congrArg₂ List.cons (hf hux.1) (ih x hux.2)
  subst hux'
  exact congrArg (List.map f) (hS u hx (u ++ v) hy ⟨v, rfl⟩)

/-- If `List.map f '' S` is prefix-free for any symbol map `f`, then `S` is prefix-free
(since `List.map f` preserves strict prefixes by preserving word length). -/
theorem IsPrefixFree.of_image_map {β : Type*} {f : α → β}
    (h : IsPrefixFree (List.map f '' S)) : IsPrefixFree S := by
  rintro x hx _ hy ⟨t, rfl⟩
  have hEq := h _ ⟨x, hx, rfl⟩ _ ⟨x ++ t, hy, rfl⟩ ⟨t.map f, by simp⟩
  have hnil : t = [] := by simpa using (congrArg List.length hEq).symm
  simp [hnil]

/-- Prefix-freeness is invariant under an injective symbol map. -/
theorem isPrefixFree_image_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f) :
    IsPrefixFree (List.map f '' S) ↔ IsPrefixFree S :=
  ⟨IsPrefixFree.of_image_map, IsPrefixFree.image_map hf⟩

/-- Any code whose words all have the same length is prefix-free. -/
theorem isPrefixFree_of_length_eq (h : ∀ x ∈ S, ∀ y ∈ S, x.length = y.length) :
    IsPrefixFree S := by
  rintro x hx _ hy ⟨t, rfl⟩
  have hlen := h x hx (x ++ t) hy
  simp only [List.length_append, Nat.left_eq_add, List.length_eq_zero_iff] at hlen
  simp [hlen]

/-- Any code of nonempty words that all have the same length is uniquely decodable. -/
theorem isUniquelyDecodable_of_length_eq (hε : [] ∉ S)
    (h : ∀ x ∈ S, ∀ y ∈ S, x.length = y.length) : IsUniquelyDecodable S :=
  (isPrefixFree_of_length_eq h).isUniquelyDecodable hε

/-- The code of all single-symbol words is prefix-free. -/
@[simp]
theorem isPrefixFree_range_singleton :
    IsPrefixFree (Set.range (fun a : α ↦ [a])) :=
  isPrefixFree_of_length_eq (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl)

/-- The code of all single-symbol words is uniquely decodable. -/
@[simp]
theorem isUniquelyDecodable_range_singleton :
    IsUniquelyDecodable (Set.range (fun a : α ↦ [a])) :=
  isUniquelyDecodable_of_length_eq (by rintro ⟨a, ⟨⟩⟩) (by rintro _ ⟨_, rfl⟩ _ ⟨_, rfl⟩; rfl)

end InformationTheory
