/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.Order.Nonneg.Defs
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.Lift

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The type of nonnegative elements

This file endows the type `Nonneg α` of nonnegative elements of `α` with the order, lattice and
algebraic structures inherited from `α`, and proves basic `simp`/`norm_cast` lemmas about them.

The conditionally complete lattice structure is in
`Mathlib/Algebra/Order/Nonneg/CompleteLattice.lean`, the images of intervals under the coercion in
`Mathlib/Algebra/Order/Nonneg/Interval.lean`, and the ordered algebraic structures in
`Mathlib/Algebra/Order/Nonneg/Ring.lean`.

When `α` is `ℝ`, this will give us some properties about `ℝ≥0`.
-/

@[expose] public section
assert_not_exists GeneralizedHeytingAlgebra
assert_not_exists IsOrderedMonoid
-- TODO -- assert_not_exists PosMulMono
assert_not_exists mem_upperBounds

variable {α : Type*}

namespace Nonneg

/-! ## Order structure -/

section LE
variable [Zero α] [LE α]

instance instCanLift : CanLift α (Nonneg α) val (0 ≤ ·) where prf x hx := ⟨⟨x, hx⟩, rfl⟩

end LE

section Preorder
variable [Zero α] [Preorder α] {a b : Nonneg α} {x y : α}

instance : Preorder (Nonneg α) := fast_instance% Preorder.lift val

@[simp, norm_cast, gcongr] lemma val_le_val : (a : α) ≤ b ↔ a ≤ b := .rfl
@[simp, norm_cast, gcongr] lemma val_lt_val : (a : α) < b ↔ a < b := .rfl

@[simp, gcongr] lemma mk_le_mk {hx : 0 ≤ x} {hy : 0 ≤ y} : mk x hx ≤ mk y hy ↔ x ≤ y := .rfl
@[simp, gcongr] lemma mk_lt_mk {hx : 0 ≤ x} {hy : 0 ≤ y} : mk x hx < mk y hy ↔ x < y := .rfl

instance : Inhabited (Nonneg α) := ⟨⟨0, le_rfl⟩⟩

instance [DecidableLE α] : DecidableLE (Nonneg α) := fun _ _ ↦ decidable_of_iff _ val_le_val
instance [DecidableLT α] : DecidableLT (Nonneg α) := fun _ _ ↦ decidable_of_iff _ val_lt_val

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

section PartialOrder
variable [Zero α]

instance [PartialOrder α] : PartialOrder (Nonneg α) :=
  fast_instance% .lift val val_injective

instance [LinearOrder α] : LinearOrder (Nonneg α) :=
  fast_instance% @.lift (Nonneg α) _ _
    ⟨fun x y ↦ ⟨max x.val y.val, max_rec' _ x.val_nonneg y.val_nonneg⟩⟩
    ⟨fun x y ↦ ⟨min x.val y.val, min_rec' _ x.val_nonneg y.val_nonneg⟩⟩ val val_injective
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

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

/-! ## Algebraic structure -/

instance zero [Zero α] [Preorder α] : Zero (Nonneg α) :=
  ⟨⟨0, le_rfl⟩⟩

@[simp, norm_cast]
protected theorem coe_zero [Zero α] [Preorder α] : ((0 : Nonneg α) : α) = 0 :=
  rfl

@[simp]
theorem mk_eq_zero [Zero α] [Preorder α] {x : α} (hx : 0 ≤ x) :
    (⟨x, hx⟩ : Nonneg α) = 0 ↔ x = 0 :=
  Nonneg.ext_iff

@[simp] lemma mk_zero [Zero α] [Preorder α] : (⟨0, le_rfl⟩ : Nonneg α) = 0 := rfl

-- See note [specialised high priority simp lemma]
@[simp high]
protected lemma nonpos_iff_eq_zero [Zero α] [PartialOrder α] (a : Nonneg α) : a ≤ 0 ↔ a = 0 :=
  ⟨fun h ↦ le_antisymm h a.val_nonneg, fun h ↦ h.symm ▸ a.val_nonneg⟩

instance add [AddZeroClass α] [Preorder α] [AddLeftMono α] : Add (Nonneg α) :=
  ⟨fun x y => ⟨x + y, add_nonneg x.val_nonneg y.val_nonneg⟩⟩

@[simp]
theorem mk_add_mk [AddZeroClass α] [Preorder α] [AddLeftMono α] {x y : α}
    (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (⟨x, hx⟩ : Nonneg α) + ⟨y, hy⟩ = ⟨x + y, add_nonneg hx hy⟩ :=
  rfl

@[simp, norm_cast]
protected theorem coe_add [AddZeroClass α] [Preorder α] [AddLeftMono α]
    (a b : Nonneg α) : ((a + b : Nonneg α) : α) = a + b :=
  rfl

instance [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsLeftCancelAdd α] :
    IsLeftCancelAdd (Nonneg α) where
  add_left_cancel _ _ _ eq := Nonneg.ext (add_left_cancel congr($eq))

instance [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsRightCancelAdd α] :
    IsRightCancelAdd (Nonneg α) where
  add_right_cancel _ _ _ eq := Nonneg.ext (add_right_cancel congr($eq))

instance [AddZeroClass α] [Preorder α] [AddLeftMono α] [IsCancelAdd α] :
    IsCancelAdd (Nonneg α) where

instance nsmul [AddMonoid α] [Preorder α] [AddLeftMono α] : SMul ℕ (Nonneg α) :=
  ⟨fun n x => ⟨n • (x : α), nsmul_nonneg x.val_nonneg n⟩⟩

@[simp]
theorem nsmul_mk [AddMonoid α] [Preorder α] [AddLeftMono α] (n : ℕ) {x : α}
    (hx : 0 ≤ x) : (n • (⟨x, hx⟩ : Nonneg α)) = ⟨n • x, nsmul_nonneg hx n⟩ :=
  rfl

@[simp, norm_cast]
protected theorem coe_nsmul [AddMonoid α] [Preorder α] [AddLeftMono α]
    (n : ℕ) (a : Nonneg α) : ((n • a : Nonneg α) : α) = n • (a : α) :=
  rfl

section One

variable [Zero α] [One α] [LE α] [ZeroLEOneClass α]

instance one : One (Nonneg α) where
  one := ⟨1, zero_le_one⟩

@[simp, norm_cast]
protected theorem coe_one : ((1 : Nonneg α) : α) = 1 :=
  rfl

@[simp]
theorem mk_eq_one {x : α} (hx : 0 ≤ x) :
    (⟨x, hx⟩ : Nonneg α) = 1 ↔ x = 1 :=
  Nonneg.ext_iff

end One

instance [Zero α] [One α] [Preorder α] [ZeroLEOneClass α] [NeZero (1 : α)] :
    Nontrivial (Nonneg α) where
  exists_pair_ne := ⟨1, 0, fun h ↦ one_ne_zero congr($(h).val)⟩

section Mul

variable [MulZeroClass α] [Preorder α] [PosMulMono α]

instance mul : Mul (Nonneg α) where
  mul x y := ⟨x * y, mul_nonneg x.val_nonneg y.val_nonneg⟩

@[simp, norm_cast]
protected theorem coe_mul (a b : Nonneg α) :
    ((a * b : Nonneg α) : α) = a * b :=
  rfl

@[simp]
theorem mk_mul_mk {x y : α} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (⟨x, hx⟩ : Nonneg α) * ⟨y, hy⟩ = ⟨x * y, mul_nonneg hx hy⟩ :=
  rfl

end Mul

section AddMonoid

variable [AddMonoid α] [Preorder α] [AddLeftMono α]

instance addMonoid : AddMonoid (Nonneg α) :=
  fast_instance% Nonneg.val_injective.addMonoid _ Nonneg.coe_zero (fun _ _ => rfl) fun _ _ => rfl

/-- Coercion `Nonneg α → α` as an `AddMonoidHom`. -/
@[simps]
def coeAddMonoidHom : Nonneg α →+ α :=
  { toFun := ((↑) : Nonneg α → α)
    map_zero' := Nonneg.coe_zero
    map_add' := Nonneg.coe_add }

@[deprecated Nonneg.coe_nsmul (since := "2026-11-16")]
theorem nsmul_coe (n : ℕ) (r : Nonneg α) :
    ↑(n • r) = n • (r : α) :=
  Nonneg.coeAddMonoidHom.map_nsmul _ _

end AddMonoid

section AddCommMonoid

variable [AddCommMonoid α] [Preorder α] [AddLeftMono α]

instance addCommMonoid : AddCommMonoid (Nonneg α) :=
  fast_instance%
    Nonneg.val_injective.addCommMonoid _ Nonneg.coe_zero (fun _ _ => rfl) (fun _ _ => rfl)

end AddCommMonoid

section AddCancelCommMonoid
variable [AddCancelCommMonoid α] [Preorder α] [AddLeftMono α]

instance addCancelCommMonoid : AddCancelCommMonoid (Nonneg α) :=
  fast_instance%
    Nonneg.val_injective.addCancelCommMonoid _ Nonneg.coe_zero (fun _ _ => rfl) (fun _ _ => rfl)

end AddCancelCommMonoid

section AddMonoidWithOne

variable [AddMonoidWithOne α] [PartialOrder α] [AddLeftMono α] [ZeroLEOneClass α]

instance natCast : NatCast (Nonneg α) :=
  ⟨fun n => ⟨n, Nat.cast_nonneg' n⟩⟩

@[simp, norm_cast]
protected theorem coe_natCast (n : ℕ) : ((↑n : Nonneg α) : α) = n :=
  rfl

@[simp]
theorem mk_natCast (n : ℕ) : (⟨n, n.cast_nonneg'⟩ : Nonneg α) = n :=
  rfl

instance addMonoidWithOne : AddMonoidWithOne (Nonneg α) :=
  { Nonneg.one (α := α) with
    toNatCast := Nonneg.natCast
    natCast_zero := by ext; simp
    natCast_succ := fun _ => by ext; simp }

instance [CharZero α] : CharZero (Nonneg α) where
  cast_injective _ _ h := Nat.cast_injective (R := α) congr($(h).val)

end AddMonoidWithOne

section Pow

variable [MonoidWithZero α] [Preorder α] [ZeroLEOneClass α] [PosMulMono α]

instance pow : Pow (Nonneg α) ℕ where
  pow x n := ⟨(x : α) ^ n, pow_nonneg x.val_nonneg n⟩

@[simp, norm_cast]
protected theorem coe_pow (a : Nonneg α) (n : ℕ) :
    (↑(a ^ n) : α) = (a : α) ^ n :=
  rfl

@[simp]
theorem mk_pow {x : α} (hx : 0 ≤ x) (n : ℕ) :
    (⟨x, hx⟩ : Nonneg α) ^ n = ⟨x ^ n, pow_nonneg hx n⟩ :=
  rfl

end Pow

section Semiring

variable [Semiring α] [PartialOrder α] [ZeroLEOneClass α]
  [AddLeftMono α] [PosMulMono α]

instance semiring : Semiring (Nonneg α) :=
  fast_instance% Nonneg.val_injective.semiring _ Nonneg.coe_zero Nonneg.coe_one
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ => rfl

instance monoidWithZero : MonoidWithZero (Nonneg α) := by infer_instance

/-- Coercion `Nonneg α → α` as a `RingHom`. -/
def coeRingHom : Nonneg α →+* α :=
  { toFun := ((↑) : Nonneg α → α)
    map_one' := Nonneg.coe_one
    map_mul' := Nonneg.coe_mul
    map_zero' := Nonneg.coe_zero,
    map_add' := Nonneg.coe_add }

end Semiring

section CommSemiring

variable [CommSemiring α] [PartialOrder α] [ZeroLEOneClass α]
  [AddLeftMono α] [PosMulMono α]

instance commSemiring : CommSemiring (Nonneg α) :=
  fast_instance% Nonneg.val_injective.commSemiring _ Nonneg.coe_zero Nonneg.coe_one
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ => rfl

instance commMonoidWithZero : CommMonoidWithZero (Nonneg α) := inferInstance

end CommSemiring

section Sub
variable [Zero α] [SemilatticeSup α] [Sub α]

instance : Sub (Nonneg α) where sub x y := toNonneg (x - y)

@[simp]
theorem mk_sub_mk {x y : α} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (⟨x, hx⟩ : Nonneg α) - ⟨y, hy⟩ = toNonneg (x - y) :=
  rfl

end Sub

end Nonneg
