/-
Copyright (c) 2021 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn
-/
module

public import Mathlib.Algebra.Order.GroupWithZero.Basic
public import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
public import Mathlib.Algebra.Order.Nonneg.Lattice
public import Mathlib.Algebra.Order.Nonneg.Mul
public import Mathlib.Algebra.Order.ZeroLEOne
public import Mathlib.Algebra.Ring.Defs
public import Mathlib.Algebra.Ring.InjSurj
public import Mathlib.Data.Nat.Cast.Order.Basic
public import Mathlib.Order.Hom.Basic
public import Mathlib.Tactic.Lift

/-!
# The type of nonnegative elements

This file endows the type `Nonneg α` of nonnegative elements of `α` with the semiring structures
inherited from `α`, and proves basic `simp`/`norm_cast` lemmas about them.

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

instance psmul [AddMonoid α] [Preorder α] [AddLeftMono α] : SMul ℕ+ (Nonneg α) :=
  ⟨fun n x => ⟨n • (x : α), psmul_nonneg x.val_nonneg n⟩⟩

@[simp]
theorem psmul_mk [AddMonoid α] [Preorder α] [AddLeftMono α] (n : ℕ+) {x : α}
    (hx : 0 ≤ x) : (n • (⟨x, hx⟩ : Nonneg α)) = ⟨n • x, psmul_nonneg hx n⟩ :=
  rfl

@[simp, norm_cast]
protected theorem coe_psmul [AddMonoid α] [Preorder α] [AddLeftMono α]
    (n : ℕ+) (a : Nonneg α) : ((n • a : Nonneg α) : α) = n • (a : α) :=
  rfl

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

section AddMonoid

variable [AddMonoid α] [Preorder α] [AddLeftMono α]

instance addMonoid : AddMonoid (Nonneg α) :=
  fast_instance% Nonneg.val_injective.addMonoid _ Nonneg.coe_zero (fun _ _ => rfl)
    (fun _ _ => rfl) fun _ _ => rfl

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
      fun _ _ => rfl

end AddCommMonoid

section AddCancelCommMonoid
variable [AddCancelCommMonoid α] [Preorder α] [AddLeftMono α]

instance addCancelCommMonoid : AddCancelCommMonoid (Nonneg α) :=
  fast_instance%
    Nonneg.val_injective.addCancelCommMonoid _ Nonneg.coe_zero (fun _ _ => rfl) (fun _ _ => rfl)
      fun _ _ => rfl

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

section Semiring

variable [Semiring α] [PartialOrder α] [ZeroLEOneClass α]
  [AddLeftMono α] [PosMulMono α]

instance semiring : Semiring (Nonneg α) :=
  fast_instance% Nonneg.val_injective.semiring _ Nonneg.coe_zero Nonneg.coe_one
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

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
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ => rfl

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
