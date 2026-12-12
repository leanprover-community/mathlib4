/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
-/
module

public import Mathlib.Algebra.Order.Nonneg.Order
public import Mathlib.Order.CompleteLatticeIntervals

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lattice structures on the type of nonnegative elements

This file endows `Nonneg M` with the lattice structure inherited from `M`, up to and including the
`ConditionallyCompleteLinearOrderBot` structure.
-/

@[expose] public section
assert_not_exists Ring
assert_not_exists IsOrderedMonoid

open Set

variable {M : Type*}

namespace Nonneg
variable [Zero M]

lemma image_val [LE M] {s : Set (Nonneg M)} : val '' s = {x : M | ∃ h : 0 ≤ x, ⟨x, h⟩ ∈ s} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩, fun ⟨h, hs⟩ ↦ ⟨⟨x, h⟩, hs, rfl⟩⟩

section Preorder
variable [Preorder M]

lemma monotone_val : Monotone (val : Nonneg M → M) := fun _ _ ↦ id
lemma strictMono_val : StrictMono (val : Nonneg M → M) := fun _ _ ↦ id

/-- The coercion `Nonneg M → M` as an order embedding. -/
@[simps] def valOrderEmbedding : Nonneg M ↪o M where
  toFun := val
  inj' := val_injective
  map_rel_iff' := val_le_val

/-- `Nonneg M` is order-isomorphic to the interval `Set.Ici 0` of `M`. -/
@[simps] def orderIsoIci : Nonneg M ≃o Ici (0 : M) where
  toFun a := ⟨a.val, a.val_nonneg⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

@[simp] lemma range_val : Set.range (val : Nonneg M → M) = Ici 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.val_nonneg, fun hx ↦ ⟨⟨_, hx⟩, rfl⟩⟩

instance : OrderBot (Nonneg M) where
  bot := ⟨0, le_rfl⟩
  bot_le a := a.val_nonneg

@[simp] theorem val_bot : ((⊥ : Nonneg M) : M) = 0 := rfl

theorem bot_eq : (⊥ : Nonneg M) = ⟨0, le_rfl⟩ := rfl

instance [DenselyOrdered M] : DenselyOrdered (Nonneg M) where
  dense a _ h := by
    obtain ⟨c, hac, hcb⟩ := exists_between (val_lt_val.2 h)
    exact ⟨⟨c, a.val_nonneg.trans hac.le⟩, hac, hcb⟩

end Preorder

instance noMaxOrder [PartialOrder M] [NoMaxOrder M] : NoMaxOrder (Nonneg M) where
  exists_gt a := let ⟨b, hb⟩ := exists_gt a.val; ⟨⟨b, a.val_nonneg.trans hb.le⟩, hb⟩

section SemilatticeSup
variable [SemilatticeSup M]

instance instMax : Max (Nonneg M) where
  max a b := ⟨a.val ⊔ b.val, le_sup_of_le_left a.val_nonneg⟩

@[simp, norm_cast]
theorem val_sup (a b : Nonneg M) : ((a ⊔ b : Nonneg M) : M) = (a : M) ⊔ (b : M) := rfl

instance semilatticeSup : SemilatticeSup (Nonneg M) :=
  fast_instance% val_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

end SemilatticeSup

section SemilatticeInf
variable [SemilatticeInf M]

instance instMin : Min (Nonneg M) where
  min a b := ⟨a.val ⊓ b.val, le_inf a.val_nonneg b.val_nonneg⟩

@[simp, norm_cast]
theorem val_inf (a b : Nonneg M) : ((a ⊓ b : Nonneg M) : M) = (a : M) ⊓ (b : M) := rfl

instance semilatticeInf : SemilatticeInf (Nonneg M) :=
  fast_instance% val_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

end SemilatticeInf

instance lattice [Lattice M] : Lattice (Nonneg M) :=
  fast_instance% val_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance distribLattice [DistribLattice M] : DistribLattice (Nonneg M) :=
  fast_instance% val_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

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
