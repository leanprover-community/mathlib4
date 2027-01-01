/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.Algebra.GroupWithZero.Idempotent
public import Mathlib.Topology.Bornology.MonoidHom

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Power bounded elements

An element `a` of a monoid equipped with a bornology is *power bounded* if the set of its powers
`{a ^ n | n : ℕ}` is bounded.

## Main definitions

* `IsPowerBounded a`: the set of powers of `a` is bounded.

## Main statements

* `IsPowerBounded.map`: power boundedness is preserved by locally bounded multiplicative maps.
* `IsIdempotentElem.isPowerBounded`: idempotent elements are power bounded.
* `IsNilpotent.isPowerBounded`: nilpotent elements are power bounded.
* `IsPowerBounded.mul`: if multiplication is bounded, the product of two commuting power bounded
  elements is power bounded.
* `isPowerBounded_pow_iff`: if multiplication is bounded, power boundedness is invariant under
  taking nonzero powers.
-/

@[expose] public section

open Bornology Set

section powersHom

variable {A B : Type*} [Monoid A] [Monoid B]

@[simp]
theorem powersHom_one : powersHom A 1 = 1 := by
  ext; simp

theorem powersHom_pow (a : A) (k : ℕ) :
    powersHom A (a ^ k) = (powersHom A a).comp (powersHom _ (.ofAdd k)) := by
  ext; simp

theorem Commute.powersHom_powersHom {a b : A} (hab : Commute a b) (m n : Multiplicative ℕ) :
    Commute (powersHom A a m) (powersHom A b n) :=
  hab.pow_pow m.toAdd n.toAdd

/-- For two commuting elements `a b : A`,
`powersHom A (a * b) n = powersHom A a n * powersHom A n n` holds for any `Multiplicative ℕ`. This
is encoded here through the diagonal of the noncommutative coproduct. -/
theorem Commute.powersHom_mul {a b : A} (hab : Commute a b) :
    powersHom A (a * b) = ((powersHom A a).noncommCoprod (powersHom A b)
      hab.powersHom_powersHom).comp ((MonoidHom.id _).prod (MonoidHom.id _)) :=
  MonoidHom.ext fun n ↦ hab.mul_pow n.toAdd

theorem MonoidHom.comp_powersHom {F : Type*} [FunLike F A B] [MonoidHomClass F A B] (f : F)
    (a : A) : (f : A →* B).comp (powersHom A a) = powersHom B (f a) := by
  ext; simp

end powersHom

section Monoid

variable {A B : Type*} [Monoid A] [Bornology A] [Monoid B] [Bornology B] {a b : A}

/-- An element of a monoid with a bornology is power bounded if the set of its powers is
bounded. -/
def IsPowerBounded (a : A) : Prop := IsBounded (range (a ^ · : ℕ → A))

theorem isPowerBounded_iff_isRangeBounded_powersHom :
    IsPowerBounded a ↔ (powersHom A a).IsRangeBounded := .rfl

theorem isPowerBounded_iff_isBounded_range :
    IsPowerBounded a ↔ IsBounded (range (a ^ · : ℕ → A)) := .rfl

alias ⟨IsPowerBounded.isRangeBounded_powersHom, IsPowerBounded.of_isRangeBounded_powersHom⟩ :=
  isPowerBounded_iff_isRangeBounded_powersHom

namespace IsPowerBounded

/-- An element with finitely many distinct powers is power bounded. -/
theorem of_finite_range (h : (range (a ^ · : ℕ → A)).Finite) : IsPowerBounded a :=
  h.isBounded

/-- An idempotent element is power bounded. -/
theorem _root_.IsIdempotentElem.isPowerBounded (ha : IsIdempotentElem a) : IsPowerBounded a :=
  .of_finite_range <| (toFinite {1, a}).subset <| range_subset_iff.2 fun
    | 0 => by simp
    | n + 1 => by simp [ha.pow_succ_eq]

@[simp]
protected theorem one : IsPowerBounded (1 : A) := IsIdempotentElem.one.isPowerBounded

theorem of_boundedSpace [BoundedSpace A] : IsPowerBounded a := IsBounded.all _

protected theorem pow (ha : IsPowerBounded a) (k : ℕ) : IsPowerBounded (a ^ k) :=
  .of_isRangeBounded_powersHom <| by
    rw [powersHom_pow]
    exact ha.isRangeBounded_powersHom.comp _

protected theorem mul [BoundedMul A] (ha : IsPowerBounded a) (hb : IsPowerBounded b)
    (hab : Commute a b) : IsPowerBounded (a * b) :=
  .of_isRangeBounded_powersHom <| by
    rw [hab.powersHom_mul]
    exact (ha.isRangeBounded_powersHom.noncommCoprod hb.isRangeBounded_powersHom _).comp _

/-- Power boundedness is preserved by locally bounded multiplicative maps. -/
protected theorem map {F : Type*} [FunLike F A B] [MonoidHomClass F A B]
    [LocallyBoundedMapClass F A B] (ha : IsPowerBounded a) (f : F) : IsPowerBounded (f a) :=
  .of_isRangeBounded_powersHom <| by
    rw [← MonoidHom.comp_powersHom]
    exact ha.isRangeBounded_powersHom.map f

end IsPowerBounded

/-- If multiplication is bounded, power boundedness is invariant under taking nonzero powers. -/
theorem isPowerBounded_pow_iff [BoundedMul A] {k : ℕ} (hk : k ≠ 0) :
    IsPowerBounded (a ^ k) ↔ IsPowerBounded a := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.pow k⟩
  refine (isBounded_mul h ((finite_Iio k).image (a ^ ·)).isBounded).subset ?_
  refine range_subset_iff.2 fun n ↦ ?_
  rw [← Nat.div_add_mod n k, pow_add, pow_mul]
  exact mul_mem_mul (mem_range_self _) (mem_image_of_mem _ (Nat.mod_lt _ (Nat.pos_of_ne_zero hk)))

end Monoid

section MonoidWithZero

variable {A : Type*} [MonoidWithZero A] [Bornology A]

@[simp]
protected theorem IsPowerBounded.zero : IsPowerBounded (0 : A) :=
  IsIdempotentElem.zero.isPowerBounded

/-- A nilpotent element is power bounded. -/
theorem IsNilpotent.isPowerBounded {a : A} (ha : IsNilpotent a) : IsPowerBounded a := by
  obtain ⟨k, hk⟩ := ha
  refine .of_finite_range <| ((finite_Iic k).image (a ^ ·)).subset <| range_subset_iff.2 fun n ↦ ?_
  rcases le_total n k with h | h
  · exact mem_image_of_mem _ h
  · exact ⟨k, mem_Iic.2 le_rfl, by simp [hk, pow_eq_zero_of_le h hk]⟩

end MonoidWithZero
