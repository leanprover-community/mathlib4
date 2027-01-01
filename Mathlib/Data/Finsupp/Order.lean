/-
Copyright (c) 2021 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin, Aaron Anderson
-/
module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Pi
public import Mathlib.Algebra.Order.Sub.Basic
public import Mathlib.Data.Finsupp.Basic
public import Mathlib.Data.Finsupp.SMulWithZero
public import Mathlib.Order.Preorder.Finsupp

import Mathlib.Algebra.Order.Monoid.Unbundled.Units

/-!
# Pointwise order on finitely supported functions

This file lifts order structures on `α` to `ι →₀ α`.

## Main declarations

* `Finsupp.orderEmbeddingToFun`: The order embedding from finitely supported functions to
  functions.
-/

open Finset

public noncomputable section

variable {ι κ α β M : Type*}

namespace Finsupp

@[simp] lemma support_mapDomain_of_nonneg [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
    [DecidableEq β] {x : α →₀ M} (hx : 0 ≤ x) (f : α → β) :
    (mapDomain f x).support = x.support.image f := by
  ext b
  simp [mapDomain_apply, Finsupp.sum, single_apply]
  grind [Finset.sum_eq_zero_iff_of_nonneg, Finsupp.le_def]

/-! ### Order structures -/

section Zero

variable [Zero α]

section OrderedAddCommMonoid
variable [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β] {f : ι →₀ α} {h₁ h₂ : ι → α → β}

@[gcongr only]
lemma sum_le_sum (h : ∀ i ∈ f.support, h₁ i (f i) ≤ h₂ i (f i)) : f.sum h₁ ≤ f.sum h₂ :=
  Finset.sum_le_sum h

theorem sum_nonneg (h : ∀ i ∈ f.support, 0 ≤ h₁ i (f i)) : 0 ≤ f.sum h₁ := Finset.sum_nonneg h

theorem sum_nonneg' (h : ∀ i, 0 ≤ h₁ i (f i)) : 0 ≤ f.sum h₁ := sum_nonneg fun _ _ ↦ h _

theorem sum_nonpos (h : ∀ i ∈ f.support, h₁ i (f i) ≤ 0) : f.sum h₁ ≤ 0 := Finset.sum_nonpos h

end OrderedAddCommMonoid

section IsOrderedCancelAddMonoid

variable [AddCommMonoid β] [Preorder β] [IsOrderedCancelAddMonoid β] [AddLeftStrictMono β]
variable {f : ι →₀ α} {g : ι → α → β}

theorem sum_pos (h : ∀ i ∈ f.support, 0 < g i (f i)) (hf : f ≠ 0) : 0 < f.sum g :=
  Finset.sum_pos h (by simpa)

theorem sum_pos' (h : ∀ i ∈ f.support, 0 ≤ g i (f i)) (hf : ∃ i ∈ f.support, 0 < g i (f i)) :
    0 < f.sum g := Finset.sum_pos' h hf

end IsOrderedCancelAddMonoid

section Preorder
variable [Preorder α] {i : ι} {a b : α}

@[simp, gcongr] lemma single_le_single : single i a ≤ single i b ↔ a ≤ b := by
  classical exact Pi.single_le_single

lemma single_mono : Monotone (single i : α → ι →₀ α) := fun _ _ ↦ single_le_single.2

@[simp] lemma single_nonneg : 0 ≤ single i a ↔ 0 ≤ a := by classical exact Pi.single_nonneg
@[simp] lemma single_nonpos : single i a ≤ 0 ↔ a ≤ 0 := by classical exact Pi.single_nonpos

variable [AddCommMonoid β] [Preorder β] [IsOrderedAddMonoid β]

lemma sum_le_sum_index [DecidableEq ι] {f₁ f₂ : ι →₀ α} {h : ι → α → β} (hf : f₁ ≤ f₂)
    (hh : ∀ i ∈ f₁.support ∪ f₂.support, Monotone (h i))
    (hh₀ : ∀ i ∈ f₁.support ∪ f₂.support, h i 0 = 0) : f₁.sum h ≤ f₂.sum h := by
  rw [sum_of_support_subset _ Finset.subset_union_left _ hh₀,
    sum_of_support_subset _ Finset.subset_union_right _ hh₀]
  gcongr with i hi
  exact hh _ hi <| hf _

end Preorder

section EmbDomain

@[gcongr]
lemma embDomain_le_embDomain_iff_le [LE α] [@Std.Refl α (· ≤ ·)]
    (f : ι ↪ κ) (g₁ g₂ : ι →₀ α) : g₁.embDomain f ≤ g₂.embDomain f ↔ g₁ ≤ g₂ := by
  constructor
  · rw [Finsupp.le_def]
    intro h' x
    simpa [Finsupp.embDomain_apply] using h' (f x)
  intro h
  simp [Finsupp.le_def, embDomain_apply, apply_dite₂, Finsupp.le_def.mp h]

lemma embDomain_mono [Preorder α] (f : ι ↪ κ) : Monotone (embDomain f : (ι →₀ α) → (κ →₀ α)) :=
  fun _ _ ↦ (embDomain_le_embDomain_iff_le f _ _).mpr

@[gcongr]
lemma embDomain_lt_embDomain_iff_lt [Preorder α] (f : ι ↪ κ) (g₁ g₂ : ι →₀ α) :
    g₁.embDomain f < g₂.embDomain f ↔ g₁ < g₂ := by
  simp [lt_iff_le_not_ge, embDomain_le_embDomain_iff_le]

end EmbDomain

end Zero

section MapDomain

variable [AddCommMonoid α]

lemma mapDomain_le_mapDomain_iff_le [LE α] [@Std.Refl α (· ≤ ·)] {f : ι → κ} (h : f.Injective)
    (g₁ g₂ : ι →₀ α) : g₁.mapDomain f ≤ g₂.mapDomain f ↔ g₁ ≤ g₂ := by
  simpa [Finsupp.embDomain_eq_mapDomain] using Finsupp.embDomain_le_embDomain_iff_le ⟨f, h⟩ g₁ g₂

lemma mapDomain_lt_mapDomain_iff_lt [Preorder α] {f : ι → κ} (h : f.Injective)
    (g₁ g₂ : ι →₀ α) : g₁.mapDomain f < g₂.mapDomain f ↔ g₁ < g₂ := by
  simpa [Finsupp.embDomain_eq_mapDomain] using Finsupp.embDomain_lt_embDomain_iff_lt ⟨f, h⟩ g₁ g₂

end MapDomain

/-! ### Algebraic order structures -/

section OrderedAddCommMonoid
variable [AddCommMonoid α] [Preorder α] [IsOrderedAddMonoid α]
  {f : ι → κ} {g : ι →₀ α}

instance isOrderedAddMonoid : IsOrderedAddMonoid (ι →₀ α) :=
  { add_le_add_left := fun _a _b h c s => add_le_add_left (h s) (c s) }

@[gcongr]
lemma mapDomain_mono : Monotone (mapDomain f : (ι →₀ α) → (κ →₀ α)) := by
  classical exact fun g₁ g₂ h ↦ sum_le_sum_index h (fun _ _ ↦ single_mono) (by simp)

lemma mapDomain_nonneg (hg : 0 ≤ g) : 0 ≤ g.mapDomain f := by simpa using mapDomain_mono hg
lemma mapDomain_nonpos (hg : g ≤ 0) : g.mapDomain f ≤ 0 := by simpa using mapDomain_mono hg

theorem single_le_sum {α M N : Type*} [Zero M] [AddCommMonoid N]
    [PartialOrder N] [IsOrderedAddMonoid N] (f : α →₀ M) {g : α → M → N}
    (h : 0 ≤ (g · ·)) (a : α) :
    ((single a (f a)).sum g) ≤ f.sum g := by
  rcases eq_or_ne (f a) 0 with H | H
  · rw [H, single_zero, sum_zero_index]
    exact sum_nonneg' (fun i ↦ h i (f i))
  · rw [sum, support_single _ H, sum_singleton, single_eq_same]
    apply Finset.single_le_sum (fun i hi ↦ h i (f i))
    simpa [mem_support_iff, ne_eq] using H

lemma single_eval_le_sum {α M N : Type*} [Zero M] [AddCommMonoid N] [PartialOrder N]
    [IsOrderedAddMonoid N] (f : α →₀ M) {g : M → N} (hg : g 0 = 0) (h : 0 ≤ (g ·)) (a : α) :
    g (f a) ≤ f.sum fun _ m ↦ g m := by
  simp only [← sum_single_index (h := fun (_ : α) m ↦ g m) (a := a) (b := f a) hg]
  apply single_le_sum _ (fun _ m ↦ h m)

end OrderedAddCommMonoid

instance isOrderedCancelAddMonoid [AddCommMonoid α] [Preorder α] [IsOrderedCancelAddMonoid α] :
    IsOrderedCancelAddMonoid (ι →₀ α) :=
  { le_of_add_le_add_left := fun _f _g _i h s => le_of_add_le_add_left (h s) }

instance addLeftReflectLE [AddCommMonoid α] [Preorder α] [AddLeftReflectLE α] :
    AddLeftReflectLE (ι →₀ α) where
  le_of_add_le_add_left H x := le_of_add_le_add_left <| H x

section SMulZeroClass
variable [Zero α] [Preorder α] [Zero β] [Preorder β] [SMulZeroClass α β]

instance instPosSMulMono [PosSMulMono α β] : PosSMulMono α (ι →₀ β) :=
  PosSMulMono.lift _ coe_le_coe FunLike.coe_smul

instance instSMulPosMono [SMulPosMono α β] : SMulPosMono α (ι →₀ β) :=
  SMulPosMono.lift _ coe_le_coe FunLike.coe_smul FunLike.coe_zero

instance instPosSMulReflectLE [PosSMulReflectLE α β] : PosSMulReflectLE α (ι →₀ β) :=
  PosSMulReflectLE.lift _ coe_le_coe FunLike.coe_smul

instance instSMulPosReflectLE [SMulPosReflectLE α β] : SMulPosReflectLE α (ι →₀ β) :=
  SMulPosReflectLE.lift _ coe_le_coe FunLike.coe_smul FunLike.coe_zero

end SMulZeroClass

section SMulWithZero
variable [Zero α] [PartialOrder α] [Zero β] [PartialOrder β] [SMulWithZero α β]

instance instPosSMulStrictMono [PosSMulStrictMono α β] : PosSMulStrictMono α (ι →₀ β) :=
  PosSMulStrictMono.lift _ coe_le_coe FunLike.coe_smul

instance instSMulPosStrictMono [SMulPosStrictMono α β] : SMulPosStrictMono α (ι →₀ β) :=
  SMulPosStrictMono.lift _ coe_le_coe FunLike.coe_smul FunLike.coe_zero

-- `PosSMulReflectLT α (ι →₀ β)` already follows from the other instances

instance instSMulPosReflectLT [SMulPosReflectLT α β] : SMulPosReflectLT α (ι →₀ β) :=
  SMulPosReflectLT.lift _ coe_le_coe FunLike.coe_smul FunLike.coe_zero

end SMulWithZero

section AddMono
variable [AddZeroClass α]

section LE
variable [LE α]

instance [AddLeftMono α] : AddLeftMono (ι →₀ α) where
  elim _ _ _ h i := add_le_add_right (h i) _

instance [AddRightMono α] : AddRightMono (ι →₀ α) where
  elim _ _ _ h i := add_le_add_left (h i) _

end LE

section PartialOrder
variable [PartialOrder α]

instance [AddLeftStrictMono α] : AddLeftStrictMono (ι →₀ α) where
  elim _ _ _ h := by
    have := addLeftMono_of_addLeftStrictMono α
    simp only [gt_iff_lt, lt_def, add_apply] at h ⊢
    obtain ⟨h, i, hi⟩ := h
    exact ⟨add_le_add_right (h ·) _, ⟨i, add_lt_add_right hi _⟩⟩

instance [AddRightStrictMono α] : AddRightStrictMono (ι →₀ α) where
  elim _ _ _ h := by
    have := addRightMono_of_addRightStrictMono α
    simp only [gt_iff_lt, lt_def, add_apply] at h ⊢
    obtain ⟨h, i, hi⟩ := h
    exact ⟨add_le_add_left (h ·) _, ⟨i, add_lt_add_left hi _⟩⟩

end PartialOrder

end AddMono

section PartialOrder

variable [AddMonoid α] [PartialOrder α] [IsBotZeroClass α] {f g : ι →₀ α}

instance orderBot : OrderBot (ι →₀ α) where
  bot := 0
  bot_le := by simp [le_def]

instance : IsBotZeroClass (ι →₀ α) where
  isBot_zero := isBot_bot

theorem add_eq_zero_iff [AddLeftMono α] (f g : ι →₀ α) : f + g = 0 ↔ f = 0 ∧ g = 0 := by
  simp [DFunLike.ext_iff, forall_and]

theorem le_iff' (f g : ι →₀ α) {s : Finset ι} (hf : f.support ⊆ s) :
    f ≤ g ↔ ∀ i ∈ s, f i ≤ g i := by
  refine ⟨fun h s _ ↦ h s, fun h s ↦ ?_⟩
  by_cases H : s ∈ f.support
  · exact h s (hf H)
  · exact notMem_support_iff.1 H ▸ zero_le

theorem le_iff (f g : ι →₀ α) : f ≤ g ↔ ∀ i ∈ f.support, f i ≤ g i :=
  le_iff' f g <| Subset.refl _

lemma support_monotone : Monotone (support (α := ι) (M := α)) :=
  fun f g h a ha ↦ by rw [mem_support_iff, ← pos_iff_ne_zero] at ha ⊢; exact ha.trans_le (h _)

lemma support_mono (hfg : f ≤ g) : f.support ⊆ g.support := support_monotone hfg

instance decidableLE [DecidableLE α] : DecidableLE (ι →₀ α) := fun f g =>
  decidable_of_iff _ (le_iff f g).symm

instance decidableLT [DecidableLE α] : DecidableLT (ι →₀ α) :=
  decidableLTOfDecidableLE

@[simp]
theorem single_le_iff {i : ι} {x : α} {f : ι →₀ α} : single i x ≤ f ↔ x ≤ f i :=
  (le_iff' _ _ support_single_subset).trans <| by simp

end PartialOrder

section CanonicallyOrderedAdd

variable [AddMonoid α] [PartialOrder α]

instance [IsBotZeroClass α] [ExistsAddOfLE α] [AddLeftMono α] : ExistsAddOfLE (ι →₀ α) where
  exists_add_of_le {a b} h := by
    classical
    use ⟨{i ∈ b.support | (Classical.choose (exists_add_of_le (h i))) ≠ 0},
      fun i ↦ Classical.choose (exists_add_of_le (h i)),
        by
        intro i
        have hi := Classical.choose_spec (exists_add_of_le (h i))
        simp only [ne_eq, Finset.mem_filter, Finsupp.mem_support_iff, and_iff_right_iff_imp]
        exact (fun h ↦ (add_eq_zero_iff_of_nonneg_left zero_le zero_le).mp (hi.symm.trans h)|>.2).mt
      ⟩
    ext i
    simp only [FunLike.coe_add, Finsupp.coe_mk, Pi.add_apply]
    exact Classical.choose_spec (exists_add_of_le (h i))

instance [CanonicallyOrderedAdd α] : CanonicallyOrderedAdd (ι →₀ α) where
  le_add_self _ _ _ := le_add_self
  le_self_add := fun _f _g _x => le_self_add

/--
The support of a sum is the union of the supports, when the coefficients satisfy
`CanonicallyOrderedAdd`.

In the case where the supports are disjoint, there is also `Finsupp.support_add_eq`,
which holds in any `AddZeroClass`.
-/
lemma support_add_eq_union [CanonicallyOrderedAdd α] {f1 f2 : ι →₀ α} [DecidableEq ι] :
    (f1 + f2).support = f1.support ∪ f2.support :=
  le_antisymm support_add <| Finset.union_subset
    (support_mono le_self_add) (support_mono le_add_self)

end CanonicallyOrderedAdd

section OrderedSub

variable [AddCommMonoid α] [PartialOrder α] [IsBotZeroClass α] [Sub α] [OrderedSub α]
  {f g : ι →₀ α} {i : ι} {a b : α}

/-- This is called `tsub` for truncated subtraction, to distinguish it with subtraction in an
additive group. -/
instance tsub : Sub (ι →₀ α) :=
  ⟨zipWith (fun m n => m - n) (tsub_self 0)⟩

instance orderedSub : OrderedSub (ι →₀ α) :=
  ⟨fun _n _m _k => forall_congr' fun _x => tsub_le_iff_right⟩

@[simp, norm_cast] lemma coe_tsub (f g : ι →₀ α) : ⇑(f - g) = f - g := rfl

theorem tsub_apply (f g : ι →₀ α) (a : ι) : (f - g) a = f a - g a :=
  rfl

@[simp]
theorem single_tsub : single i (a - b) = single i a - single i b := by
  ext j
  obtain rfl | h := eq_or_ne j i
  · rw [tsub_apply, single_eq_same, single_eq_same, single_eq_same]
  · rw [tsub_apply, single_eq_of_ne h, single_eq_of_ne h, single_eq_of_ne h, tsub_self]

theorem support_tsub {f1 f2 : ι →₀ α} : (f1 - f2).support ⊆ f1.support := by
  simp +contextual only [subset_iff, tsub_eq_zero_iff_le, mem_support_iff,
    Ne, coe_tsub, Pi.sub_apply, not_imp_not, zero_le, imp_true_iff]

theorem subset_support_tsub [DecidableEq ι] {f1 f2 : ι →₀ α} :
    f1.support \ f2.support ⊆ (f1 - f2).support := by
  simp +contextual [subset_iff]

lemma mapDomain_tsub {f : ι → κ} (h : f.Injective) (f1 f2 : ι →₀ α) :
    (f1 - f2).mapDomain f = f1.mapDomain f - f2.mapDomain f := by
  ext y
  by_cases! hy : y ∉ Set.range f
  · simp [mapDomain_of_notMem_range _ _ hy]
  · obtain ⟨x, rfl⟩ := hy
    simp [h]

lemma embDomain_tsub (f : ι ↪ κ) (f1 f2 : ι →₀ α) :
    (f1 - f2).embDomain f = f1.embDomain f - f2.embDomain f := by
  simp_rw [embDomain_eq_mapDomain, mapDomain_tsub f.injective]

end OrderedSub

section LinearOrder

variable [AddCommMonoid α] [LinearOrder α] [IsBotZeroClass α]

@[simp]
theorem support_inf [DecidableEq ι] (f g : ι →₀ α) : (f ⊓ g).support = f.support ∩ g.support := by
  ext
  simp

@[simp]
theorem support_sup [DecidableEq ι] (f g : ι →₀ α) : (f ⊔ g).support = f.support ∪ g.support := by
  ext
  simp [imp_iff_not_or]

nonrec theorem disjoint_iff {f g : ι →₀ α} : Disjoint f g ↔ Disjoint f.support g.support := by
  classical
  simp [disjoint_iff, bot_eq_zero, ← Finsupp.support_eq_empty]

end LinearOrder

/-! ### Some lemmas about `ℕ` -/

section Nat

theorem sub_single_one_add {a : ι} {u u' : ι →₀ ℕ} (h : u a ≠ 0) :
    u - single a 1 + u' = u + u' - single a 1 :=
  tsub_add_eq_add_tsub <| single_le_iff.mpr <| Nat.one_le_iff_ne_zero.mpr h

theorem add_sub_single_one {a : ι} {u u' : ι →₀ ℕ} (h : u' a ≠ 0) :
    u + (u' - single a 1) = u + u' - single a 1 :=
  (add_tsub_assoc_of_le (single_le_iff.mpr <| Nat.one_le_iff_ne_zero.mpr h) _).symm

lemma sub_add_single_one_cancel {u : ι →₀ ℕ} {i : ι} (h : u i ≠ 0) :
    u - single i 1 + single i 1 = u := by
  rw [sub_single_one_add h, add_tsub_cancel_right]

theorem isLowerSet_range_embDomain (f : α ↪ β) :
    IsLowerSet ((Set.range (embDomain f)) : Set (β →₀ ℕ)) := by
  rintro - y h ⟨z, rfl⟩
  obtain ⟨w, hw⟩ := exists_add_of_le h
  rw [mem_range_embDomain_iff]
  trans ↑(y + w).support
  · exact fun _ ↦ by simp; grind
  · simp [← hw]

end Nat

end Finsupp
