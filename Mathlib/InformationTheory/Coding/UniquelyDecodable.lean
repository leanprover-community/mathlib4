/-
Copyright (c) 2026 Elazar Gershuni. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Elazar Gershuni, Xiaoxiao Zhouyi
-/
module

public import Mathlib.Data.Set.Insert
public import Mathlib.Data.Subtype
public import Mathlib.Util.CompileInductive

import Mathlib.Tactic.Finiteness.Attr
import Mathlib.Tactic.Push

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Uniquely Decodable Codes

This file defines uniquely decodable codes and proves basic properties.

## Main definitions

* `IsUniquelyDecodable`: A set of codewords is uniquely decodable if distinct concatenations
  of codewords yield distinct strings.

## Main results

* `IsUniquelyDecodable.epsilon_notMem`: Uniquely decodable codes cannot contain the empty
  string.
* `IsUniquelyDecodable.flatten_injective`: The flatten function is injective on lists of
  codewords from a uniquely decodable code.
* `IsUniquelyDecodable.anti`: Any subset of a uniquely decodable code is uniquely decodable.
* `isUniquelyDecodable_singleton`: A singleton code is uniquely decodable iff its codeword is
  nonempty.
* `isUniquelyDecodable_image_map_iff`: Unique decodability is invariant under injective symbol
  maps.
* `isUniquelyDecodable_image_reverse`: Unique decodability is invariant under word reversal.
-/

@[expose] public section

namespace InformationTheory

variable {α : Type*}

/-- A set of lists is uniquely decodable if distinct concatenations yield distinct strings. -/
def IsUniquelyDecodable (S : Set (List α)) : Prop :=
  ∀ (L₁ L₂ : List (List α)),
    (∀ w ∈ L₁, w ∈ S) → (∀ w ∈ L₂, w ∈ S) →
    L₁.flatten = L₂.flatten → L₁ = L₂

@[deprecated (since := "2026-08-16")] alias UniquelyDecodable := IsUniquelyDecodable

variable {S : Set (List α)}

/--
If a code is uniquely decodable, it does not contain the empty string.

The empty string can be "decoded" as either zero or two copies of itself,
violating unique decodability.
-/
lemma IsUniquelyDecodable.epsilon_notMem
    (h : IsUniquelyDecodable S) :
    [] ∉ S := by
  simpa using h [[]] [[], []]

@[deprecated (since := "2026-09-28")]
alias IsUniquelyDecodable.epsilon_not_mem := IsUniquelyDecodable.epsilon_notMem

@[deprecated (since := "2026-08-16")]
alias UniquelyDecodable.epsilon_not_mem := IsUniquelyDecodable.epsilon_notMem

lemma IsUniquelyDecodable.flatten_injective (h : IsUniquelyDecodable S) :
    Function.Injective (fun (L : {L : List (List α) // ∀ x ∈ L, x ∈ S}) => L.val.flatten) := by
  intro L₁ L₂ hflat
  apply Subtype.ext
  exact h L₁.val L₂.val L₁.prop L₂.prop hflat

@[deprecated (since := "2026-08-16")]
alias UniquelyDecodable.flatten_injective := IsUniquelyDecodable.flatten_injective

/-- The empty code is uniquely decodable. -/
@[simp]
theorem isUniquelyDecodable_empty : IsUniquelyDecodable (∅ : Set (List α)) := by
  intro L₁ L₂ h₁ h₂ _
  cases L₁ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons w _ => exact False.elim (h₂ w (.head ..))
  | cons w _ => exact False.elim (h₁ w (.head ..))

/-- Any subset of a uniquely decodable code is uniquely decodable. -/
theorem IsUniquelyDecodable.anti {T : Set (List α)} (hS : IsUniquelyDecodable S) (hTS : T ⊆ S) :
    IsUniquelyDecodable T :=
  fun L₁ L₂ h₁ h₂ ↦ hS L₁ L₂ (fun w hw ↦ hTS (h₁ w hw)) (fun w hw ↦ hTS (h₂ w hw))

/-- A singleton code `{w}` is uniquely decodable if and only if `w` is nonempty. -/
@[simp]
theorem isUniquelyDecodable_singleton {w : List α} :
    IsUniquelyDecodable ({w} : Set (List α)) ↔ w ≠ [] := by
  refine ⟨fun h hw ↦ h.epsilon_notMem (hw ▸ Set.mem_singleton _), fun hw L₁ L₂ h₁ h₂ hflat ↦ ?_⟩
  induction L₁ generalizing L₂ with
  | nil =>
    cases L₂ with
    | nil => rfl
    | cons v L₂ =>
      rw [Set.mem_singleton_iff.mp (h₂ v (.head ..))] at hflat
      exact False.elim (hw (List.append_eq_nil_iff.mp hflat.symm).1)
  | cons u L₁ ih =>
    have hu : u = w := Set.mem_singleton_iff.mp (h₁ u (.head ..))
    cases L₂ with
    | nil =>
      rw [hu] at hflat
      exact False.elim (hw (List.append_eq_nil_iff.mp hflat).1)
    | cons v L₂ =>
      have hv : v = w := Set.mem_singleton_iff.mp (h₂ v (.head ..))
      rw [List.flatten_cons, List.flatten_cons, hu, hv] at hflat
      exact congrArg₂ List.cons (hu.trans hv.symm) (ih L₂ (fun x hx ↦ h₁ x (.tail _ hx))
        (fun x hx ↦ h₂ x (.tail _ hx)) (List.append_cancel_left hflat))

private lemma list_map_injective {β : Type*} {f : α → β} (hf : Function.Injective f) :
    Function.Injective (List.map f) := by
  intro l₁ l₂ h
  induction l₁ generalizing l₂ with
  | nil => cases l₂ <;> simp_all
  | cons a l₁ ih =>
    cases l₂ with
    | nil => simp at h
    | cons b l₂ =>
      simp only [List.map_cons, List.cons.injEq] at h
      exact congrArg₂ List.cons (hf h.1) (ih h.2)

private lemma exists_map_eq_of_forall_mem_image {β : Type*} {f : List α → List β} {S : Set (List α)}
    {L : List (List β)} (hL : ∀ w ∈ L, w ∈ f '' S) :
    ∃ M : List (List α), (∀ u ∈ M, u ∈ S) ∧ M.map f = L := by
  induction L with
  | nil => exact ⟨[], by simp, rfl⟩
  | cons w L ih =>
    obtain ⟨u, huS, rfl⟩ := hL w (.head ..)
    obtain ⟨M, hMS, rfl⟩ := ih fun v hv ↦ hL v (.tail _ hv)
    exact ⟨u :: M, List.forall_mem_cons.mpr ⟨huS, hMS⟩, rfl⟩

/-- Mapping codewords under an injective symbol map preserves unique decodability. -/
theorem IsUniquelyDecodable.image_map {β : Type*} {f : α → β} (hf : Function.Injective f)
    (hS : IsUniquelyDecodable S) : IsUniquelyDecodable (List.map f '' S) := by
  intro L₁' L₂' h₁' h₂' hflat
  obtain ⟨L₁, h₁, rfl⟩ := exists_map_eq_of_forall_mem_image h₁'
  obtain ⟨L₂, h₂, rfl⟩ := exists_map_eq_of_forall_mem_image h₂'
  rw [← List.map_flatten, ← List.map_flatten] at hflat
  rw [hS L₁ L₂ h₁ h₂ (list_map_injective hf hflat)]

/-- If `List.map f` is injective on codewords in `S` and `List.map f '' S` is uniquely decodable,
then `S` is uniquely decodable. -/
theorem IsUniquelyDecodable.of_image_map_of_injOn {β : Type*} {f : α → β}
    (hinj : Set.InjOn (List.map f) S) (h : IsUniquelyDecodable (List.map f '' S)) :
    IsUniquelyDecodable S := by
  intro L₁ L₂ h₁ h₂ hflat
  have hmem {L : List (List α)} (hL : ∀ w ∈ L, w ∈ S) :
      ∀ u ∈ L.map (List.map f), u ∈ List.map f '' S := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp hu
    exact ⟨w, hL w hw, rfl⟩
  have hmap : L₁.map (List.map f) = L₂.map (List.map f) :=
    h _ _ (hmem h₁) (hmem h₂) (by rw [← List.map_flatten, ← List.map_flatten, hflat])
  clear hflat hmem
  induction L₁ generalizing L₂ with
  | nil => cases L₂ <;> simp_all
  | cons u L₁ ih =>
    cases L₂ with
    | nil => simp at hmap
    | cons v L₂ =>
      simp only [List.map_cons, List.cons.injEq] at hmap
      exact congrArg₂ List.cons (hinj (h₁ u (.head ..)) (h₂ v (.head ..)) hmap.1)
        (ih _ (fun w hw ↦ h₁ w (.tail _ hw)) (fun w hw ↦ h₂ w (.tail _ hw)) hmap.2)

/-- Unique decodability is invariant under an injective symbol map. -/
theorem isUniquelyDecodable_image_map_iff {β : Type*} {f : α → β} (hf : Function.Injective f) :
    IsUniquelyDecodable (List.map f '' S) ↔ IsUniquelyDecodable S :=
  ⟨IsUniquelyDecodable.of_image_map_of_injOn fun _ _ _ _ h ↦ list_map_injective hf h,
    IsUniquelyDecodable.image_map hf⟩

/-- Reversing every codeword preserves unique decodability. -/
theorem IsUniquelyDecodable.image_reverse (hS : IsUniquelyDecodable S) :
    IsUniquelyDecodable (List.reverse '' S) := by
  intro L₁ L₂ h₁ h₂ hflat
  have mem_reverse_map_reverse (L : List (List α)) (hL : ∀ w ∈ L, w ∈ List.reverse '' S) :
      ∀ u ∈ (L.map List.reverse).reverse, u ∈ S := by
    intro u hu
    obtain ⟨w, hw, rfl⟩ := List.mem_map.mp (List.mem_reverse.mp hu)
    obtain ⟨v, hv, rfl⟩ := hL w hw
    simpa using hv
  have hEq := hS _ _ (mem_reverse_map_reverse L₁ h₁) (mem_reverse_map_reverse L₂ h₂) (by
    rw [← List.reverse_flatten, ← List.reverse_flatten, hflat])
  have hmap : L₁.map List.reverse = L₂.map List.reverse := by
    simpa using congrArg List.reverse hEq
  exact list_map_injective (fun _ _ h ↦ by simpa using congrArg List.reverse h) hmap

/-- Unique decodability is invariant under reversing all codewords. -/
@[simp]
theorem isUniquelyDecodable_image_reverse :
    IsUniquelyDecodable (List.reverse '' S) ↔ IsUniquelyDecodable S := by
  refine ⟨fun h ↦ ?_, IsUniquelyDecodable.image_reverse⟩
  have hS : List.reverse '' (List.reverse '' S) = S := by
    ext x
    simp only [Set.mem_image]
    exact ⟨by rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩; simpa using hy,
      fun hx ↦ ⟨x.reverse, ⟨x, hx, rfl⟩, List.reverse_reverse x⟩⟩
  exact hS ▸ h.image_reverse

end InformationTheory
