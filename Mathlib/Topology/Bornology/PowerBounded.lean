/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Topology.Bornology.BoundedOperation

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Power bounded elements

An element `a` of a monoid equipped with a bornology is *power bounded* if the set of its powers
`{a ^ n | n : ℕ}` is bounded.

## Main definitions

* `IsPowerBounded a`: the set of powers of `a` is bounded.

## Main statements

* `IsPowerBounded.mul`: if multiplication is bounded, the product of two commuting power bounded
  elements is power bounded.
* `isPowerBounded_pow_iff`: if multiplication is bounded, power boundedness is invariant under
  taking nonzero powers.
-/

@[expose] public section

open Bornology Set

section Monoid

variable {A : Type*} [Monoid A] [Bornology A] {a b : A}

/-- An element of a monoid with a bornology is power bounded if the set of its powers is
bounded. -/
def IsPowerBounded (a : A) : Prop := IsBounded (range (a ^ · : ℕ → A))

theorem isPowerBounded_iff_isBounded_range :
    IsPowerBounded a ↔ IsBounded (range (a ^ · : ℕ → A)) := .rfl

namespace IsPowerBounded

@[simp]
protected theorem one : IsPowerBounded (1 : A) := by
  simp [IsPowerBounded]

theorem of_boundedSpace [BoundedSpace A] : IsPowerBounded a :=
  IsBounded.all _

protected theorem pow (ha : IsPowerBounded a) (k : ℕ) : IsPowerBounded (a ^ k) :=
  IsBounded.subset ha <| range_subset_iff.2 fun n ↦ ⟨k * n, pow_mul a k n⟩

protected theorem mul [BoundedMul A] (ha : IsPowerBounded a) (hb : IsPowerBounded b)
    (hab : Commute a b) : IsPowerBounded (a * b) := by
  refine (isBounded_mul ha hb).subset ?_
  rintro _ ⟨n, rfl⟩
  simpa only [hab.mul_pow] using mul_mem_mul (mem_range_self n) (mem_range_self n)

/-- Power boundedness is preserved by multiplicative maps sending bounded sets to bounded sets. -/
theorem map_of_isBounded_image {B F : Type*} [Monoid B] [Bornology B] [FunLike F A B]
    [MonoidHomClass F A B] (ha : IsPowerBounded a) (f : F)
    (hf : ∀ s, IsBounded s → IsBounded (f '' s)) : IsPowerBounded (f a) :=
  (hf _ ha).subset <| range_subset_iff.2 fun n ↦ ⟨a ^ n, mem_range_self n, map_pow f a n⟩

end IsPowerBounded

/-- If multiplication is bounded, power boundedness is invariant under taking nonzero powers. -/
theorem isPowerBounded_pow_iff [BoundedMul A] {k : ℕ} (hk : k ≠ 0) :
    IsPowerBounded (a ^ k) ↔ IsPowerBounded a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow k⟩
  refine (isBounded_mul h ((finite_Iio k).image (a ^ ·)).isBounded).subset ?_
  rintro _ ⟨n, rfl⟩
  change a ^ n ∈ _
  rw [← Nat.div_add_mod n k, pow_add, pow_mul]
  exact mul_mem_mul (mem_range_self _) (mem_image_of_mem _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hk)))

end Monoid

section MonoidWithZero

variable {A : Type*} [MonoidWithZero A] [Bornology A]

@[simp]
protected theorem IsPowerBounded.zero : IsPowerBounded (0 : A) := by
  apply (toFinite {1, 0}).isBounded.subset
  rintro _ ⟨_ | n, rfl⟩
  all_goals simp

end MonoidWithZero
