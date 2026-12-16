/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Positive.Order
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Lattice structures on the type of positive elements
-/

@[expose] public section
assert_not_exists Ring
assert_not_exists IsOrderedMonoid

open Set

variable {M : Type*}

namespace Positive
variable [Zero M]

theorem image_val [LT M] {s : Set (Positive M)} :
    val '' s = {x : M | ∃ h : 0 < x, ⟨x, h⟩ ∈ s} :=
  Set.ext fun x ↦ ⟨by rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩, fun ⟨h, hs⟩ ↦ ⟨⟨x, h⟩, hs, rfl⟩⟩

section Preorder
variable [Preorder M]

lemma monotone_val : Monotone (val : Positive M → M) := fun _ _ ↦ id

lemma strictMono_val : StrictMono (val : Positive M → M) := fun _ _ ↦ id

/-- The coercion `Positive M → M` as an order embedding. -/
@[simps] def valOrderEmbedding : Positive M ↪o M where
  toFun := val
  inj' := val_injective
  map_rel_iff' := val_le_val

/-- `Positive M` is order-isomorphic to `Set.Ioi 0`. -/
@[simps] def orderIsoIoi : Positive M ≃o Ioi (0 : M) where
  toFun a := ⟨a.val, a.val_pos⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

@[simp] lemma range_val : Set.range (val : Positive M → M) = Ioi 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.val_pos, fun hx ↦ ⟨⟨_, hx⟩, rfl⟩⟩

instance instDenselyOrdered [DenselyOrdered M] : DenselyOrdered (Positive M) where
  dense a _ h := by
    obtain ⟨c, hac, hcb⟩ := exists_between (val_lt_val.mpr h)
    exact ⟨⟨c, a.val_pos.trans hac⟩, hac, hcb⟩

instance wellFoundedLT [WellFoundedLT M] : WellFoundedLT (Positive M) :=
  InvImage.wf val wellFounded_lt

instance wellFoundedGT [WellFoundedGT M] : WellFoundedGT (Positive M) :=
  InvImage.wf val wellFounded_gt

instance noMaxOrder [NoMaxOrder M] : NoMaxOrder (Positive M) where
  exists_gt a := let ⟨b, hb⟩ := exists_gt a.val; ⟨⟨b, a.val_pos.trans hb⟩, hb⟩

end Preorder

section SemilatticeSup
variable [SemilatticeSup M]

instance instMax : Max (Positive M) where
  max a b := ⟨a.val ⊔ b.val, lt_sup_of_lt_left a.val_pos⟩

@[simp, norm_cast]
theorem val_sup (a b : Positive M) : ((a ⊔ b : Positive M) : M) = (a : M) ⊔ (b : M) := rfl

instance semilatticeSup : SemilatticeSup (Positive M) :=
  fast_instance% val_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

end SemilatticeSup

@[simp, norm_cast]
theorem val_inf [LinearOrder M] (a b : Positive M) :
    ((a ⊓ b : Positive M) : M) = (a : M) ⊓ (b : M) := rfl

end Positive
