/-
Copyright (c) 2024 Ching-Tsun Chou, Chris Wong, Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Ching-Tsun Chou, Chris Wong, Yaël Dillies
-/
module

public import Mathlib.Data.Finset.Density
public import Mathlib.Data.Fintype.Perm
public import Mathlib.Data.Nat.Choose.Cast

import Mathlib.Data.Fintype.Prod

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The Katona circle method

This file provides tooling to use the Katona circle method, which is double-counting ways to order
`n` elements on a circle under some condition.
-/

@[expose] public section

open Fintype Finset Nat

variable {X : Type*} [Fintype X]

variable (X) in
/-- A numbering of a fintype `X` is a bijection between `X` and `Fin (card X)`. -/
abbrev Numbering : Type _ := X ≃ Fin (card X)

@[simp] lemma Fintype.card_numbering [DecidableEq X] : card (Numbering X) = (card X)! :=
  card_equiv (equivFin _)

namespace Numbering
variable {f : Numbering X} {s t : Finset X}

/-- `IsPrefix f s` means that the elements of `s` precede the elements of `sᶜ`
in the numbering `f`. -/
def IsPrefix (f : Numbering X) (s : Finset X) := ∀ x, x ∈ s ↔ f x < #s

lemma IsPrefix.subset_of_card_le_card (hs : IsPrefix f s) (ht : IsPrefix f t) (hst : #s ≤ #t) :
    s ⊆ t := fun a ha ↦ (ht a).mpr <| ((hs a).mp ha).trans_le hst

variable [DecidableEq X]

instance : Decidable (IsPrefix f s) := inferInstanceAs <| Decidable (∀ _, _)

/-- The set of numberings of which `s` is a prefix. -/
def prefixed (s : Finset X) : Finset (Numbering X) := {f | IsPrefix f s}

@[simp] lemma mem_prefixed : f ∈ prefixed s ↔ IsPrefix f s := by simp [prefixed]

/-- Decompose a numbering of which `s` is a prefix into a numbering of `s` and a numbering on `sᶜ`.
-/
def prefixedEquiv (s : Finset X) : prefixed s ≃ Numbering s × Numbering ↑(sᶜ) where
  toFun f :=
    { fst.toFun x := ⟨f.val x, by simp [← mem_prefixed.1 f.property x]⟩
      fst.invFun n :=
        ⟨f.val.symm ⟨n, n.isLt.trans_le <| by simpa using s.card_le_univ⟩, by
          rw [mem_prefixed.1 f.property]; simpa using n.isLt⟩
      fst.left_inv x := by simp
      fst.right_inv n := by simp
      snd.toFun x := ⟨f.val x - #s, by
        have := (mem_prefixed.1 f.property x).not.1 (Finset.mem_compl.1 x.property)
        simp at this ⊢
        lia⟩
      snd.invFun n :=
        ⟨f.val.symm ⟨n + #s, Nat.add_lt_of_lt_sub <| by simpa using n.isLt⟩, by
          rw [s.mem_compl, mem_prefixed.1 f.property]; simp⟩
      snd.left_inv := by
        rintro ⟨x, hx⟩
        rw [s.mem_compl, mem_prefixed.1 f.property, not_lt] at hx
        simp [Nat.sub_add_cancel hx]
      snd.right_inv := by rintro ⟨n, hn⟩; simp }
  invFun := fun (g, g') ↦
    { val.toFun x :=
        if hx : x ∈ s then
          g ⟨x, hx⟩ |>.castLE (Fintype.card_subtype_le _)
        else
          g' ⟨x, by simpa⟩ |>.addNat #s |>.cast (by simp [card_le_univ])
      val.invFun n :=
        if hn : n < #s then
          g.symm ⟨n, by simpa using hn⟩
        else
          g'.symm ⟨n - #s, by simp; lia⟩
      val.left_inv x := by
        by_cases hx : x ∈ s
        · have : g ⟨x, hx⟩ < #s := by simpa using (g ⟨x, hx⟩).isLt
          simp [hx, this]
        · simp [hx]
      val.right_inv n := by
        obtain hns | hsn := lt_or_ge n.val #s
        · simp [hns]
        · simp [hsn.not_gt, hsn, mem_compl.1 <| Subtype.prop _]
      property := mem_prefixed.2 fun x ↦ by
        constructor
        · intro hx
          simpa [hx, -Fin.is_lt] using (g _).is_lt
        · by_cases hx : x ∈ s <;> simp [hx] }
  left_inv f := by
    ext x
    by_cases hx : x ∈ s
    · simp [hx]
    · rw [mem_prefixed.1 f.property, not_lt] at hx
      simp [hx]
  right_inv g := by simp +contextual [Prod.ext_iff, DFunLike.ext_iff]

lemma card_prefixed (s : Finset X) : #(prefixed s) = (#s)! * (card X - #s)! := by
  simpa [-mem_prefixed] using Fintype.card_congr (prefixedEquiv s)

@[simp]
lemma dens_prefixed (s : Finset X) : (prefixed s).dens = ((card X).choose #s : ℚ≥0)⁻¹ := by
  simp [dens, card_prefixed, Nat.cast_choose _ s.card_le_univ]

lemma disjoint_prefixed_prefixed (hst : ¬ s ⊆ t) (hts : ¬ t ⊆ s) :
    Disjoint (prefixed s) (prefixed t) := by
  simp only [Finset.disjoint_left, mem_prefixed]
  intro f hs ht
  obtain hst' | hts' := Nat.le_total #s #t
  · exact hst <| hs.subset_of_card_le_card ht hst'
  · exact hts <| ht.subset_of_card_le_card hs hts'

lemma prefixed_nonempty (s : Finset X) : (prefixed s).Nonempty := by
  rw [← Finset.card_pos, card_prefixed]
  positivity

omit [DecidableEq X] in
/-- If `s ⊆ t`, then some numbering has both `s` and `t` as prefixes. -/
lemma exists_isPrefix_isPrefix (h : s ⊆ t) : ∃ f : Numbering X, IsPrefix f s ∧ IsPrefix f t := by
  classical
  -- number the elements of `t` with `s` first, then extend to a numbering of `X`
  obtain ⟨g, hg⟩ := prefixed_nonempty (s.subtype (· ∈ t))
  rw [mem_prefixed] at hg
  have hc : #(s.subtype (· ∈ t)) = #s := by
    rw [card_subtype, filter_true_of_mem fun x hx ↦ h hx]
  let f := (prefixedEquiv t).symm (g, equivFin _)
  refine ⟨f, fun x ↦ ?_, mem_prefixed.1 f.property⟩
  by_cases hx : x ∈ t
  · have hgx := hg ⟨x, hx⟩
    rw [hc] at hgx
    simpa [f, prefixedEquiv, hx] using hgx
  · have hxs : x ∉ s := fun h' ↦ hx (h h')
    have hfx := (mem_prefixed.1 f.property x).not.1 hx
    have hst := card_le_card h
    simp only [hxs, false_iff]
    lia

lemma disjoint_prefixed_prefixed_iff :
    Disjoint (prefixed s) (prefixed t) ↔ ¬ s ⊆ t ∧ ¬ t ⊆ s := by
  constructor
  · intro h
    constructor
    · intro hst
      obtain ⟨f, hs, ht⟩ := exists_isPrefix_isPrefix hst
      exact Finset.disjoint_left.1 h (mem_prefixed.2 hs) (mem_prefixed.2 ht)
    · intro hts
      obtain ⟨f, ht, hs⟩ := exists_isPrefix_isPrefix hts
      exact Finset.disjoint_left.1 h (mem_prefixed.2 hs) (mem_prefixed.2 ht)
  · rintro ⟨hst, hts⟩
    exact disjoint_prefixed_prefixed hst hts

end Numbering
