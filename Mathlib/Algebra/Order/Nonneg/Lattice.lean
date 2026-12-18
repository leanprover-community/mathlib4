/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yaël Dillies, Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Nonneg.Order
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lattice structures on the types of nonnegative and positive elements
-/

@[expose] public section
assert_not_exists GeneralizedHeytingAlgebra
assert_not_exists IsOrderedMonoid
assert_not_exists mem_upperBounds
assert_not_exists Ring

open Set

variable {α : Type*}

namespace Nonneg

section
variable [Zero α]

lemma image_val [LE α] {s : Set (Nonneg α)} : val '' s = {x : α | ∃ h : 0 ≤ x, ⟨x, h⟩ ∈ s} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩, fun ⟨h, hs⟩ ↦ ⟨⟨x, h⟩, hs, rfl⟩⟩

section Preorder
variable [Preorder α] {a b : Nonneg α}

/-- `Nonneg α` is order-isomorphic to the interval `Set.Ici 0` of `α`. -/
@[simps] def orderIsoIci : Nonneg α ≃o Ici (0 : α) where
  toFun a := ⟨a.val, a.val_nonneg⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

@[simp] lemma range_val : Set.range (val : Nonneg α → α) = Ici 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.val_nonneg, fun hx ↦ ⟨⟨_, hx⟩, rfl⟩⟩

lemma monotone_val : Monotone (val : Nonneg α → α) := fun _ _ ↦ id
lemma strictMono_val : StrictMono (val : Nonneg α → α) := fun _ _ ↦ id

/-- The coercion `Nonneg α → α` as an order embedding. -/
@[simps] def valOrderEmbedding : Nonneg α ↪o α where
  toFun := val
  inj' := val_injective
  map_rel_iff' := val_le_val

instance : OrderBot (Nonneg α) where
  bot := ⟨0, le_rfl⟩
  bot_le a := a.val_nonneg

@[simp] lemma val_bot : ((⊥ : Nonneg α) : α) = 0 := rfl

lemma bot_eq : (⊥ : Nonneg α) = ⟨0, le_rfl⟩ := rfl

instance [DenselyOrdered α] : DenselyOrdered (Nonneg α) where
  dense a _ h := by
    obtain ⟨c, hac, hcb⟩ := exists_between (val_lt_val.2 h)
    exact ⟨⟨c, a.val_nonneg.trans hac.le⟩, hac, hcb⟩

end Preorder

end

section PartialOrder
variable [Zero α]

instance [PartialOrder α] [NoMaxOrder α] : NoMaxOrder (Nonneg α) where
  exists_gt a := let ⟨b, hb⟩ := exists_gt a.val; ⟨⟨b, a.val_nonneg.trans hb.le⟩, hb⟩

end PartialOrder

section SemilatticeSup
variable [Zero α] [SemilatticeSup α]

instance : Max (Nonneg α) where
  max a b := ⟨a.val ⊔ b.val, le_sup_of_le_left a.val_nonneg⟩

@[simp, norm_cast]
lemma val_sup (a b : Nonneg α) : ((a ⊔ b : Nonneg α) : α) = (a : α) ⊔ (b : α) := rfl

instance : SemilatticeSup (Nonneg α) :=
  fast_instance% val_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

/-- The function `a ↦ max a 0` of type `α → Nonneg α`. -/
def toNonneg (a : α) : (Nonneg α) :=
  ⟨max a 0, le_sup_right⟩

@[simp]
lemma coe_toNonneg {a : α} : (toNonneg a : α) = max a 0 :=
  rfl

@[simp]
lemma toNonneg_of_nonneg {a : α} (h : 0 ≤ a) : toNonneg a = ⟨a, h⟩ := by simp [toNonneg, h]

@[simp]
lemma toNonneg_coe {a : Nonneg α} : toNonneg (a : α) = a :=
  toNonneg_of_nonneg a.val_nonneg

@[simp]
lemma toNonneg_le {a : α} {b : Nonneg α} : toNonneg a ≤ b ↔ a ≤ b := by
  obtain ⟨b, hb⟩ := b
  simp [toNonneg, hb]

end SemilatticeSup

section SemilatticeInf
variable [Zero α] [SemilatticeInf α]

instance : Min (Nonneg α) where
  min a b := ⟨a.val ⊓ b.val, le_inf a.val_nonneg b.val_nonneg⟩

@[simp, norm_cast]
lemma val_inf (a b : Nonneg α) : ((a ⊓ b : Nonneg α) : α) = (a : α) ⊓ (b : α) := rfl

instance : SemilatticeInf (Nonneg α) :=
  fast_instance% val_injective.semilatticeInf _ .rfl .rfl fun _ _ ↦ rfl

end SemilatticeInf

instance [Zero α] [Lattice α] : Lattice (Nonneg α) :=
  fast_instance% val_injective.lattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [Zero α] [DistribLattice α] : DistribLattice (Nonneg α) :=
  fast_instance% val_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

section LinearOrder
variable [Zero α] [LinearOrder α]

@[simp] lemma toNonneg_lt {a : Nonneg α} {b : α} : a < toNonneg b ↔ ↑a < b := by
  obtain ⟨a, ha⟩ := a; simp [toNonneg, ha.not_gt]

end LinearOrder

end Nonneg

namespace Pos
variable [Zero α]

theorem image_val [LT α] {s : Set (Pos α)} :
    val '' s = {x : α | ∃ h : 0 < x, ⟨x, h⟩ ∈ s} :=
  Set.ext fun x ↦ ⟨by rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩, fun ⟨h, hs⟩ ↦ ⟨⟨x, h⟩, hs, rfl⟩⟩

section Preorder
variable [Preorder α]

lemma monotone_val : Monotone (val : Pos α → α) := fun _ _ ↦ id

lemma strictMono_val : StrictMono (val : Pos α → α) := fun _ _ ↦ id

/-- The coercion `Pos α → α` as an order embedding. -/
@[simps] def valOrderEmbedding : Pos α ↪o α where
  toFun := val
  inj' := val_injective
  map_rel_iff' := val_le_val

/-- `Pos α` is order-isomorphic to `Set.Ioi 0`. -/
@[simps] def orderIsoIoi : Pos α ≃o Ioi (0 : α) where
  toFun a := ⟨a.val, a.val_pos⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

@[simp] lemma range_val : Set.range (val : Pos α → α) = Ioi 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.val_pos, fun hx ↦ ⟨⟨_, hx⟩, rfl⟩⟩

instance instDenselyOrdered [DenselyOrdered α] : DenselyOrdered (Pos α) where
  dense a _ h := by
    obtain ⟨c, hac, hcb⟩ := exists_between (val_lt_val.mpr h)
    exact ⟨⟨c, a.val_pos.trans hac⟩, hac, hcb⟩

instance wellFoundedLT [WellFoundedLT α] : WellFoundedLT (Pos α) :=
  InvImage.wf val wellFounded_lt

instance wellFoundedGT [WellFoundedGT α] : WellFoundedGT (Pos α) :=
  InvImage.wf val wellFounded_gt

instance noMaxOrder [NoMaxOrder α] : NoMaxOrder (Pos α) where
  exists_gt a := let ⟨b, hb⟩ := exists_gt a.val; ⟨⟨b, a.val_pos.trans hb⟩, hb⟩

end Preorder

section SemilatticeSup
variable [SemilatticeSup α]

instance instMax : Max (Pos α) where
  max a b := ⟨a.val ⊔ b.val, lt_sup_of_lt_left a.val_pos⟩

@[simp, norm_cast]
theorem val_sup (a b : Pos α) : ((a ⊔ b : Pos α) : α) = (a : α) ⊔ (b : α) := rfl

instance semilatticeSup : SemilatticeSup (Pos α) :=
  fast_instance% val_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

end SemilatticeSup

@[simp, norm_cast]
theorem val_inf [LinearOrder α] (a b : Pos α) :
    ((a ⊓ b : Pos α) : α) = (a : α) ⊓ (b : α) := rfl

end Pos
