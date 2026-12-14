/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Pos.Order
public import Mathlib.Order.Hom.Basic
public import Mathlib.Order.Interval.Set.Defs

/-!
# Lattice structures on the type of positive elements
-/

@[expose] public section
assert_not_exists Ring
assert_not_exists IsOrderedMonoid

open Set

variable {M : Type*}

namespace Pos
variable [Zero M]

theorem coe_image [LT M] {s : Set (Pos M)} :
    val '' s = {x : M | ∃ h : 0 < x, ⟨x, h⟩ ∈ s} :=
  Set.ext fun x ↦ ⟨by rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩, fun ⟨h, hs⟩ ↦ ⟨⟨x, h⟩, hs, rfl⟩⟩

section Preorder
variable [Preorder M]

lemma monotone_val : Monotone (val : Pos M → M) := fun _ _ ↦ id

lemma strictMono_val : StrictMono (val : Pos M → M) := fun _ _ ↦ id

/-- The coercion `Pos M → M` as an order homomorphism. -/
@[simps] def valOrderHom : Pos M →o M := ⟨val, monotone_val⟩

/-- `Pos M` is order-isomorphic to `Set.Ioi 0`. -/
@[simps] def orderIsoIoi : Pos M ≃o Ioi (0 : M) where
  toFun a := ⟨a.val, a.val_pos⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

@[simp] lemma range_val : Set.range (val : Pos M → M) = Ioi 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.val_pos, fun hx ↦ ⟨⟨_, hx⟩, rfl⟩⟩

instance instDenselyOrdered [DenselyOrdered M] : DenselyOrdered (Pos M) where
  dense a _ h := by
    obtain ⟨c, hac, hcb⟩ := exists_between (coe_lt_coe.mpr h)
    exact ⟨⟨c, a.val_pos.trans hac⟩, hac, hcb⟩

instance wellFoundedLT [WellFoundedLT M] : WellFoundedLT (Pos M) :=
  InvImage.wf val wellFounded_lt

instance wellFoundedGT [WellFoundedGT M] : WellFoundedGT (Pos M) :=
  InvImage.wf val wellFounded_gt

instance noMaxOrder [NoMaxOrder M] : NoMaxOrder (Pos M) where
  exists_gt a := let ⟨b, hb⟩ := exists_gt a.val; ⟨⟨b, a.val_pos.trans hb⟩, hb⟩

end Preorder

section SemilatticeSup
variable [SemilatticeSup M]

instance instMax : Max (Pos M) where
  max a b := ⟨a.val ⊔ b.val, lt_sup_of_lt_left a.val_pos⟩

@[simp, norm_cast]
theorem coe_sup (a b : Pos M) : ((a ⊔ b : Pos M) : M) = (a : M) ⊔ (b : M) := rfl

instance semilatticeSup : SemilatticeSup (Pos M) :=
  fast_instance% val_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

end SemilatticeSup

@[simp, norm_cast]
theorem coe_inf [LinearOrder M] (a b : Pos M) : ((a ⊓ b : Pos M) : M) = (a : M) ⊓ (b : M) := rfl

end Pos
