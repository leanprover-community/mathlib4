/-
Copyright (c) 2018 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Johan Commelin
-/
module

public import Mathlib.Algebra.Group.DivInvMonoid
public import Mathlib.Data.Option.Basic
public import Mathlib.Logic.Equiv.Defs
public import Mathlib.Tactic.Attr.Core
public import Mathlib.Tactic.Common

import Mathlib.Basic.Nontrivial.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Adjoining a zero/one to semigroups and related algebraic structures

This file contains different results about adjoining an element to an algebraic structure which then
behaves like a zero or a one. An example is adjoining a one to a semigroup to obtain a monoid. That
this provides an example of an adjunction is proved in
`Mathlib/Algebra/Category/MonCat/Adjunctions.lean`.

Another result says that adjoining to a group an element `zero` gives a `GroupWithZero`. For more
information about these structures (which are not that standard in informal mathematics, see
`Mathlib/Algebra/GroupWithZero/Basic.lean`)
-/

@[expose] public section

-- Check that we haven't needed to import all the basic lemmas about groups,
-- by asserting a random sample don't exist here:
assert_not_exists inv_involutive div_right_inj pow_ite MonoidWithZero DenselyOrdered

universe u v w

variable {α : Type u}

/-- Add an extra element `0` to a type -/
inductive WithZero (α : Type u) where
  | zero : WithZero α
  | some (a : α) : WithZero α

/-- Add an extra element `1` to a type -/
@[to_additive existing]
inductive WithOne (α : Type u) where
  | one : WithOne α
  | some (a : α) : WithOne α

instance WithZero.instRepr [Repr α] : Repr (WithZero α) :=
  ⟨fun o _ =>
    match o with
    | zero => "0"
    | some a => "↑" ++ repr a⟩

namespace WithOne

@[to_additive existing]
instance [Repr α] : Repr (WithOne α) :=
  ⟨fun o _ =>
    match o with
    | one => "1"
    | some a => "↑" ++ repr a⟩

attribute [coe] WithOne.some WithZero.some

@[deprecated (since := "2026-11-18")] alias _root_.WithZero.coe := WithZero.some
@[to_additive existing, deprecated (since := "2026-11-18")] alias coe := some

@[to_additive]
instance instCoeTC : CoeTC α (WithOne α) :=
  ⟨some⟩

@[to_additive]
instance instOne : One (WithOne α) :=
  ⟨one⟩

section recOneCoe

variable {motive : WithOne α → Sort*}

/-- Recursor for `WithOne` using the preferred forms `1` and `↑a`. -/
@[to_additive (attr := elab_as_elim, induction_eliminator, cases_eliminator)
/-- Recursor for `WithZero` using the preferred forms `0` and `↑a`. -/]
def recOneCoe (one : motive 1) (coe : ∀ a : α, motive a) : ∀ n : WithOne α, motive n
  | 1 => one
  | (a : α) => coe a

@[to_additive (attr := simp)]
theorem recOneCoe_one (one : motive 1) (coe : ∀ a : α, motive a) :
    recOneCoe one coe 1 = one :=
  rfl

@[to_additive (attr := simp)]
theorem recOneCoe_coe (one : motive 1) (coe : ∀ a : α, motive a) (x : α) :
    recOneCoe one coe (x : WithOne α) = coe x :=
  rfl

end recOneCoe

@[to_additive (attr := simp)] lemma one_ne_coe {a : α} : (1 : WithOne α) ≠ a := nofun

@[to_additive (attr := simp)] lemma coe_ne_one {a : α} : a ≠ (1 : WithOne α) := nofun

@[to_additive (attr := norm_cast)] lemma coe_inj {a b : α} : (a : WithOne α) = b ↔ a = b := by simp

@[to_additive]
lemma coe_injective : Function.Injective ((↑) : α → WithOne α) := fun _ _ ↦ by simp

/-- Lift an equivalence `α ≃ β` to an equivalence `WithOne α ≃ WithOne β` mapping `1` to `1`. -/
@[to_additive /-- Lift an equivalence `α ≃ β` to an equivalence `WithZero α ≃ WithZero β`
mapping `0` to `0`. -/]
def _root_.Equiv.withOneCongr {β} (e : α ≃ β) : WithOne α ≃ WithOne β where
  toFun | 1 => 1 | some x => e x
  invFun | 1 => 1 | some x => e.symm x
  left_inv x := by cases x <;> simp
  right_inv x := by cases x <;> simp

/-- Equivalence between `WithOne α` and `Option α`, sending `1` to `none`. This may be used
to transfer results about `Option α` to `WithOne α`. -/
@[to_additive /-- Equivalence between `WithZero α` and `Option α`, sending `0` to `none`.
This may be used to transfer results about `Option α` to `WithZero α`. -/]
def toOption (α : Type*) : WithOne α ≃ Option α where
  toFun | one => none | some x => .some x
  invFun | none => one | .some x => some x
  left_inv | one | some _ => rfl
  right_inv | none | .some _ => rfl

@[to_additive (attr := simp)] lemma toOption_apply_coe (x : α) : toOption α x = x := rfl

@[to_additive (attr := simp)] lemma toOption_apply_one : toOption α 1 = none := rfl

@[to_additive (attr := deprecated (since := "2026-11-30"))] alias toOption_apply_bot :=
  toOption_apply_one

@[to_additive (attr := simp)]
lemma toOption_comp_coe : (toOption α) ∘ (↑) = Option.some := rfl

@[to_additive (attr := simp)]
lemma symm_toOption_apply_some (x : α) : (toOption α).symm x = x := rfl

@[to_additive (attr := simp)]
lemma symm_toOption_apply_none : (toOption α).symm none = 1 := rfl

@[to_additive (attr := simp)]
lemma symm_toOption_comp_some : (toOption α).symm ∘ Option.some = (↑) := rfl

@[to_additive (attr := simp)]
lemma toOption_eq_some_iff {x : WithOne α} {a : α} :
    toOption α x = Option.some a ↔ x = a := by cases x <;> simp

@[to_additive (attr := simp)]
lemma toOption_eq_none_iff {x : WithOne α} :
    toOption α x = Option.none ↔ x = 1 := by cases x <;> simp

@[to_additive (attr := simp)]
lemma symm_toOption_eq_coe_iff {x : Option α} {a : α} :
    (toOption α).symm x = a ↔ x = Option.some a := by cases x <;> simp

@[to_additive (attr := simp)]
lemma symm_toOption_eq_one_iff {x : Option α} :
    (toOption α).symm x = 1 ↔ x = Option.none := by cases x <;> simp

@[to_additive]
instance instMul [Mul α] : Mul (WithOne α) where
  mul
  | one, one => one
  | some x, one => some x
  | one, some x => some x
  | some x, some y => some (x * y)

@[to_additive]
instance instInv [Inv α] : Inv (WithOne α) where
  inv | one => one | some x => some x⁻¹

@[to_additive]
instance instInvOneClass [Inv α] : InvOneClass (WithOne α) :=
  { WithOne.instOne, WithOne.instInv with inv_one := rfl }

@[to_additive]
instance inhabited : Inhabited (WithOne α) :=
  ⟨1⟩

@[to_additive]
instance instNontrivial [Nonempty α] : Nontrivial (WithOne α) := (toOption α).nontrivial

@[to_additive]
instance [IsEmpty α] : Subsingleton (WithOne α) := (toOption α).subsingleton

@[to_additive]
lemma «forall» {p : WithOne α → Prop} : (∀ x, p x) ↔ p 1 ∧ ∀ a : α, p a :=
  ⟨fun h => ⟨h _, fun _ => h _⟩, fun h x => WithOne.casesOn x h.1 h.2⟩

@[to_additive]
lemma «exists» {p : WithOne α → Prop} : (∃ x, p x) ↔ p 1 ∨ ∃ a : α, p a :=
  ⟨fun | ⟨1, hx⟩ => .inl hx | ⟨some x, hx⟩ => .inr ⟨x, hx⟩,
   fun | .inl h => ⟨_, h⟩ | .inr ⟨_, hx⟩ => ⟨_, hx⟩⟩

/-- Deconstruct an `x : WithOne α` to the underlying value in `α`, given a proof that `x ≠ 1`. -/
@[to_additive
/-- Deconstruct an `x : WithZero α` to the underlying value in `α`, given a proof that `x ≠ 0`. -/]
def unone : ∀ {x : WithOne α}, x ≠ 1 → α | (x : α), _ => x

@[to_additive (attr := simp)]
theorem unone_coe {x : α} (hx : (x : WithOne α) ≠ 1) : unone hx = x :=
  rfl

@[to_additive (attr := simp)]
lemma coe_unone : ∀ {x : WithOne α} (hx : x ≠ 1), unone hx = x
  | (x : α), _ => rfl

@[to_additive]
theorem ne_one_iff_exists {x : WithOne α} : x ≠ 1 ↔ ∃ a : α, ↑a = x := by cases x <;> simp

@[to_additive]
instance instCanLift : CanLift (WithOne α) α (↑) fun a => a ≠ 1 where
  prf _ := ne_one_iff_exists.1

@[to_additive (attr := elab_as_elim)]
protected theorem cases_on {motive : WithOne α → Prop} :
    ∀ x : WithOne α, (one : motive 1) → (coe : ∀ a : α, motive a) → motive x :=
  casesOn

@[to_additive]
instance instMulOneClass [Mul α] : MulOneClass (WithOne α) where
  one_mul x := by cases x <;> rfl
  mul_one x := by cases x <;> rfl

@[to_additive (attr := simp, norm_cast)]
lemma coe_mul [Mul α] (a b : α) : (↑(a * b) : WithOne α) = a * b := rfl

@[to_additive]
instance instMonoid [Semigroup α] : Monoid (WithOne α) where
  __ := instMulOneClass
  mul_assoc
    | 1, b, c => by simp
    | (a : α), 1, c => by simp
    | (a : α), (b : α), 1 => by simp
    | (a : α), (b : α), (c : α) => by simp_rw [← coe_mul, mul_assoc]

@[to_additive]
instance instCommMonoid [CommSemigroup α] : CommMonoid (WithOne α) where
  mul_comm
    | (a : α), (b : α) => congr(some $(mul_comm a b))
    | (_ : α), 1 => rfl
    | 1, (_ : α) => rfl
    | 1, 1 => rfl

@[to_additive (attr := simp, norm_cast)]
theorem coe_inv [Inv α] (a : α) : ((a⁻¹ : α) : WithOne α) = (a : WithOne α)⁻¹ :=
  rfl

/--
Specialization of `Option.getD` to values in `WithOne α` that respects API boundaries.
-/
@[to_additive
  /-- Specialization of `Option.getD` to values in `WithZero α` that respects API boundaries. -/]
def unoneD (d : α) (x : WithOne α) : α := recOneCoe d id x

@[to_additive (attr := simp)]
theorem unoneD_one (d : α) : unoneD d 1 = d :=
  rfl

@[to_additive (attr := simp)]
theorem unoneD_coe (d x : α) : unoneD d x = x :=
  rfl

@[to_additive]
theorem unoneD_eq_iff {d y : α} {x : WithOne α} : unoneD d x = y ↔ x = y ∨ x = 1 ∧ y = d := by
  induction x <;> simp [@eq_comm _ d]

@[to_additive (attr := simp)]
theorem unoneD_eq_self_iff {d : α} {x : WithOne α} : unoneD d x = d ↔ x = d ∨ x = 1 := by
  simp [unoneD_eq_iff]

@[to_additive]
theorem unoneD_eq_unoneD_iff {d : α} {x y : WithOne α} :
    unoneD d x = unoneD d y ↔ x = y ∨ x = d ∧ y = 1 ∨ x = 1 ∧ y = d := by
  induction y <;> simp [unoneD_eq_iff, or_comm]

@[to_additive]
lemma unoneD_eq_unone {d : α} {x : WithOne α} (hx : x ≠ 1) : unoneD d x = unone hx := by
  simp [unoneD_eq_iff]

end WithOne
