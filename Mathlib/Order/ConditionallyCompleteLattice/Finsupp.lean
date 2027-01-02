/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Data.DFinsupp.Order
public import Mathlib.Order.ConditionallyCompleteLattice.Indexed
public import Mathlib.Order.Preorder.Finsupp

/-!
# Finitely supported functions into a conditionally complete lattice

This file shows that `ι →₀ M` is a conditionally complete lattice when `M` is. The supremum of a
nonempty set that is bounded above is computed pointwise, and has finite support because it is
sandwiched between an element of the set and an upper bound, both of finite support.
-/

public section

namespace DFinsupp
variable {ι : Type*} {M : ι → Type*} [∀ i, Zero (M i)] [∀ i, ConditionallyCompleteLattice (M i)]

@[to_dual]
noncomputable instance : SupSet (Π₀ i, M i) where
  sSup S := private
    open scoped Classical in
    if h : BddAbove S ∧ S.Nonempty then
      mk (h.1.some.support ∪ h.2.some.support) fun i ↦ sSup ((· i.val) '' S)
    else if h : ∃ f : Π₀ i, M i, IsBot f then h.choose else 0

@[to_dual]
lemma sSup_apply {S : Set (Π₀ i, M i)} (hS : BddAbove S) (hS₀ : S.Nonempty) (i : ι) :
    sSup S i = ⨆ f : S, f.val i := by
  classical
  unfold sSup instSupSet instSupSet._private_1
  simp only [hS, hS₀, and_self, ↓reduceDIte, mk_apply]
  split_ifs with hi
  · rw [sSup_image']
  · simp only [Finset.mem_union, mem_support_toFun, not_or, not_not] at hi
    have := hS₀.to_subtype
    refine le_antisymm (le_ciSup_of_le ?_ (⟨_, hS₀.some_mem⟩ : S) hi.2.ge) ?_
    · simpa [Set.range_comp' (· i) (Subtype.val : S → _)] using bddAbove_image_apply hS
    · exact ciSup_le fun f ↦ (hS.some_mem f.property i).trans_eq hi.1

@[to_dual]
lemma coe_sSup {S : Set (Π₀ i, M i)} (hS : BddAbove S) (hS₀ : S.Nonempty) :
    ⇑(sSup S) = sSup ((⇑) '' S) := by ext; rw [sSup_apply hS hS₀, sSup_image', iSup_apply]

@[to_dual]
lemma iSup_apply {κ : Type*} [Nonempty κ] {f : κ → Π₀ i, M i} (hf : BddAbove (.range f)) (i : ι) :
    (⨆ j, f j) i = ⨆ j, f j i := by
  rw [iSup, sSup_apply hf (Set.range_nonempty _), iSup_range' (· i) f]

@[to_dual]
lemma coe_iSup {κ : Type*} [Nonempty κ] {f : κ → Π₀ i, M i} (hf : BddAbove (.range f)) :
    ⇑(⨆ j, f j) = ⨆ j, ⇑(f j) := by ext; rw [iSup_apply hf, _root_.iSup_apply]

@[to_dual]
private lemma isLUB_sSup {S : Set (Π₀ i, M i)} (hS₀ : S.Nonempty) (hS : BddAbove S) :
    IsLUB S (sSup S) := by
  refine .of_image (f := (⇑)) coe_le_coe ?_
  rw [coe_sSup hS hS₀]
  exact isLUB_csSup (hS₀.image _) (orderEmbeddingToFun.monotone.map_bddAbove hS)

@[to_dual]
private lemma isLUB_sSup_of_isLUB {S : Set (Π₀ i, M i)} {a : Π₀ i, M i} (h : IsLUB S a) :
    IsLUB S (sSup S) := by
  obtain rfl | hS₀ := S.eq_empty_or_nonempty
  · rw [isLUB_empty_iff] at h ⊢
    have : ∃ f : Π₀ i, M i, IsBot f := ⟨a, h⟩
    unfold sSup instSupSet instSupSet._private_1
    simpa [this] using this.choose_spec
  · exact isLUB_sSup hS₀ h.bddAbove

noncomputable instance : ConditionallyCompleteLattice (Π₀ i, M i) where
  isLUB_sSup_of_isLUB _ _ := private isLUB_sSup_of_isLUB
  isGLB_sInf_of_isGLB _ _ := private isGLB_sInf_of_isGLB
  exists_isLUB_of_nonempty_bddAbove _ hS₀ hS := private ⟨_, isLUB_sSup hS₀ hS⟩
  exists_isGLB_of_nonempty_bddBelow _ hS₀ hS := private ⟨_, isGLB_sInf hS₀ hS⟩

end DFinsupp

namespace Finsupp
variable {ι M : Type*} [Zero M] [ConditionallyCompleteLattice M]

@[to_dual]
noncomputable instance : SupSet (ι →₀ M) where
  sSup S := private
    open scoped Classical in
    if h : BddAbove S ∧ S.Nonempty then
      onFinset (h.1.some.support ∪ h.2.some.support) (fun i ↦ sSup ((· i) '' S)) fun i hi ↦ by
        contrapose hi
        simp only [Finset.mem_union, mem_support_iff, not_or, not_not] at hi
        refine le_antisymm (csSup_le (h.2.image _) ?_) <|
          le_csSup_of_le (bddAbove_image_apply h.1) ⟨_, h.2.some_mem, rfl⟩ hi.2.ge
        rintro _ ⟨f, hf, rfl⟩
        exact (h.1.some_mem hf i).trans_eq hi.1
    else if h : ∃ f : ι →₀ M, IsBot f then h.choose else 0

@[to_dual]
lemma sSup_apply {S : Set (ι →₀ M)} (hS : BddAbove S) (hS₀ : S.Nonempty) (i : ι) :
    sSup S i = ⨆ f : S, f.val i := by
  unfold sSup instSupSet instSupSet._private_1; simp [sSup_image', *]

@[to_dual]
lemma coe_sSup {S : Set (ι →₀ M)} (hS : BddAbove S) (hS₀ : S.Nonempty) :
    ⇑(sSup S) = sSup ((⇑) '' S) := by ext; rw [sSup_apply hS hS₀, sSup_image', iSup_apply]

@[to_dual]
lemma iSup_apply {κ : Type*} [Nonempty κ] {f : κ → ι →₀ M} (hf : BddAbove (.range f)) (i : ι) :
    (⨆ j, f j) i = ⨆ j, f j i := by
  rw [iSup, sSup_apply hf (Set.range_nonempty _), iSup_range' (· i) f]

@[to_dual]
lemma coe_iSup {κ : Type*} [Nonempty κ] {f : κ → ι →₀ M} (hf : BddAbove (.range f)) :
    ⇑(⨆ j, f j) = ⨆ j, ⇑(f j) := by ext; rw [iSup_apply hf, _root_.iSup_apply]

@[to_dual]
private lemma isLUB_sSup {S : Set (ι →₀ M)} (hS₀ : S.Nonempty) (hS : BddAbove S) :
    IsLUB S (sSup S) := by
  refine .of_image (f := (⇑)) coe_le_coe ?_
  rw [coe_sSup hS hS₀]
  exact isLUB_csSup (hS₀.image _) (orderEmbeddingToFun.monotone.map_bddAbove hS)

@[to_dual]
private lemma isLUB_sSup_of_isLUB {S : Set (ι →₀ M)} {a : ι →₀ M} (h : IsLUB S a) :
    IsLUB S (sSup S) := by
  obtain rfl | hS₀ := S.eq_empty_or_nonempty
  · rw [isLUB_empty_iff] at h ⊢
    have : ∃ f : ι →₀ M, IsBot f := ⟨a, h⟩
    unfold sSup instSupSet instSupSet._private_1
    simpa [this] using this.choose_spec
  · exact isLUB_sSup hS₀ h.bddAbove

noncomputable instance : ConditionallyCompleteLattice (ι →₀ M) where
  isLUB_sSup_of_isLUB _ _ := private isLUB_sSup_of_isLUB
  isGLB_sInf_of_isGLB _ _ := private isGLB_sInf_of_isGLB
  exists_isLUB_of_nonempty_bddAbove _ hS₀ hS := private ⟨_, isLUB_sSup hS₀ hS⟩
  exists_isGLB_of_nonempty_bddBelow _ hS₀ hS := private ⟨_, isGLB_sInf hS₀ hS⟩

end Finsupp
