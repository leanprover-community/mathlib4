/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
-/
module

public import Mathlib.Order.ConditionallyCompleteLattice.Basic
public import Mathlib.Algebra.Order.Nonneg.Lattice
public import Mathlib.Tactic.Bound.Init
public import Mathlib.Tactic.Common

/-!
# Conditionally complete lattice structure on the type of nonnegative elements

This file endows `Nonneg M` with the `ConditionallyCompleteLinearOrderBot` structure inherited from
`M`. The order and lattice structures are set up in `Mathlib/Algebra/Order/Nonneg/Basic.lean`.
-/

@[expose] public section
assert_not_exists IsOrderedMonoid

open Set

variable {M : Type*}

namespace Nonneg
variable [Zero M]

section ConditionallyCompleteLinearOrder
variable [ConditionallyCompleteLinearOrder M] {s : Set (Nonneg M)}

open scoped Classical in
/-- The `sSup` of a set of nonnegative elements is its supremum in `M` when that supremum is a
nonnegative element, and `⊥` otherwise. This junk value is what makes `Nonneg M` a
`ConditionallyCompleteLinearOrderBot`. -/
noncomputable instance instSupSet : SupSet (Nonneg M) where
  sSup s := if h : s.Nonempty ∧ BddAbove s ∧ 0 ≤ sSup (val '' s) then ⟨_, h.2.2⟩ else ⊥

open scoped Classical in
/-- The `sInf` of a set of nonnegative elements is its infimum in `M` when that infimum is a
nonnegative element, and `⊥` otherwise. This junk value is what makes `Nonneg M` a
`ConditionallyCompleteLinearOrderBot`.

Note that `sInf ∅` is the top element of `Nonneg M` whenever `M` has one. -/
noncomputable instance instInfSet : InfSet (Nonneg M) where
  sInf s := if h : 0 ≤ sInf (val '' s) then ⟨_, h⟩ else ⊥

private lemma zero_le_sSup_image (hs : s.Nonempty) (hb : BddAbove s) : 0 ≤ sSup (val '' s) :=
  let ⟨a, ha⟩ := hs
  a.val_nonneg.trans <| le_csSup (monotone_val.map_bddAbove hb) ⟨a, ha, rfl⟩

private lemma zero_le_sInf_image (hs : s.Nonempty) : 0 ≤ sInf (val '' s) :=
  le_csInf (hs.image _) <| by rintro _ ⟨a, -, rfl⟩; exact a.val_nonneg

private lemma bddBelow_image : BddBelow (val '' s) :=
  ⟨0, by rintro _ ⟨a, -, rfl⟩; exact a.val_nonneg⟩

@[simp, norm_cast]
lemma val_sSup (hs : s.Nonempty) (hb : BddAbove s) :
    ((sSup s : Nonneg M) : M) = sSup (val '' s) :=
  congrArg val <| dite_eq_left (c := _) ⟨hs, hb, zero_le_sSup_image hs hb⟩

@[simp, norm_cast]
lemma val_sInf (hs : s.Nonempty) : ((sInf s : Nonneg M) : M) = sInf (val '' s) :=
  congrArg val <| dite_eq_left (c := _) (zero_le_sInf_image hs)

lemma sSup_of_not_bddAbove (hb : ¬BddAbove s) : sSup s = ⊥ :=
  dite_eq_right fun h ↦ absurd h.2.1 hb

lemma sSup_empty : sSup (∅ : Set (Nonneg M)) = ⊥ :=
  dite_eq_right fun h ↦ absurd rfl h.1.ne_empty

lemma sInf_empty (h : sInf (∅ : Set M) ≤ 0) : sInf (∅ : Set (Nonneg M)) = ⊥ := by
  change dite _ _ _ = _
  split_ifs with h'
  · exact val_injective <| le_antisymm (show sInf (val '' ∅) ≤ (0 : M) by rwa [image_empty]) h'
  · rfl

protected lemma isLUB_sSup (hs : s.Nonempty) (hb : BddAbove s) : IsLUB s (sSup s) :=
  .of_image val_le_val <| by
    rw [val_sSup hs hb]; exact isLUB_csSup (hs.image _) (monotone_val.map_bddAbove hb)

protected lemma isGLB_sInf (hs : s.Nonempty) : IsGLB s (sInf s) :=
  .of_image val_le_val <| by rw [val_sInf hs]; exact isGLB_csInf (hs.image _) bddBelow_image

noncomputable instance : ConditionallyCompleteLinearOrder (Nonneg M) := fast_instance%
  { DistribLattice.toLattice, instLinearOrder with
    isLUB_sSup_of_isLUB s a h := by
      obtain rfl | hs := s.eq_empty_or_nonempty
      · rw [sSup_empty]; exact isLUB_empty
      · exact Nonneg.isLUB_sSup hs h.bddAbove
    isGLB_sInf_of_isGLB s a h := by
      obtain rfl | hs := s.eq_empty_or_nonempty
      · rw [isGLB_empty_iff] at h ⊢
        -- `a` is the top element of `Nonneg M`, so `a.val` is the top element of `M`
        have ha : IsTop a.val := fun x ↦
          (le_total 0 x).elim (fun hx ↦ val_le_val.2 <| h ⟨x, hx⟩) fun hx ↦ hx.trans a.val_nonneg
        have hM : IsTop (sInf (val '' (∅ : Set (Nonneg M)))) := by
          rw [image_empty, ← isGLB_empty_iff]; exact (isGLB_empty_iff.2 ha).isGLB_sInf
        intro b
        rw [← val_le_val, show ((sInf ∅ : Nonneg M) : M) = sInf (val '' ∅) from
          congrArg val <| dite_eq_left (c := _) (a.val_nonneg.trans (hM _))]
        exact hM _
      · exact Nonneg.isGLB_sInf hs
    exists_isLUB_of_nonempty_bddAbove _ hs hb := ⟨_, Nonneg.isLUB_sSup hs hb⟩
    exists_isGLB_of_nonempty_bddBelow _ hs _ := ⟨_, Nonneg.isGLB_sInf hs⟩
    csSup_of_not_bddAbove _ hb := by rw [sSup_of_not_bddAbove hb, sSup_empty]
    csInf_of_not_bddBelow _ hb := absurd (OrderBot.bddBelow _) hb }

noncomputable instance : ConditionallyCompleteLinearOrderBot (Nonneg M) where

end ConditionallyCompleteLinearOrder
end Nonneg
