/-
Copyright (c) 2024 David Ang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Ang
-/
module

public import Mathlib.Algebra.Group.Submonoid.DistribMulAction
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.GroupTheory.GroupAction.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The subgroup of fixed points of an action
-/

@[expose] public section

variable (M α : Type*) [Monoid M]

section AddMonoid
variable [AddMonoid α] [DistribMulAction M α]

/-- The additive submonoid of elements fixed under the whole action. -/
def FixedPoints.addSubmonoid : AddSubmonoid α where
  carrier := MulAction.fixedPoints M α
  zero_mem' := smul_zero
  add_mem' ha hb _ := by rw [smul_add, ha, hb]

@[simp]
lemma FixedPoints.mem_addSubmonoid (a : α) : a ∈ addSubmonoid M α ↔ ∀ m : M, m • a = a :=
  Iff.rfl

variable {M α} in
lemma FixedPoints.mem_fixedPoints_of_mem_addSubmonoid {a : α} (ha : a ∈ addSubmonoid M α) :
    a ∈ MulAction.fixedPoints M α :=
  MulAction.mem_fixedPoints.mpr ((mem_addSubmonoid M α a).mp ha)

variable {M α} in
lemma FixedPoints.addSubmonoid_le_addSubmonoid_submonoid (S : Submonoid M) :
    addSubmonoid M α ≤ addSubmonoid S α :=
  fun a ha ↦ (mem_addSubmonoid S α a).mpr fun s ↦ (mem_addSubmonoid M α a).mp ha s

end AddMonoid

section Monoid
variable [Monoid α] [MulDistribMulAction M α]

variable {M α} in
lemma FixedPoints.submonoid_le_submonoid_submonoid (S : Submonoid M) :
    submonoid M α ≤ submonoid S α :=
  fun a ha ↦ (mem_submonoid S α a).mpr fun s ↦ (mem_submonoid M α a).mp ha s

end Monoid

section AddGroup
variable [AddGroup α] [DistribMulAction M α]

/-- The additive subgroup of elements fixed under the whole action. -/
def FixedPoints.addSubgroup : AddSubgroup α where
  __ := addSubmonoid M α
  neg_mem' ha _ := by rw [smul_neg, ha]

@[simp]
lemma FixedPoints.mem_addSubgroup (a : α) : a ∈ FixedPoints.addSubgroup M α ↔ ∀ m : M, m • a = a :=
  Iff.rfl

@[simp]
lemma FixedPoints.addSubgroup_toAddSubmonoid :
    (FixedPoints.addSubgroup M α).toAddSubmonoid = addSubmonoid M α :=
  rfl

variable {M α} in
lemma FixedPoints.addSubgroup_le_addSubgroup_submonoid (S : Submonoid M) :
    addSubgroup M α ≤ addSubgroup S α :=
  fun a ha ↦ (mem_addSubgroup S α a).mpr fun s ↦ (mem_addSubgroup M α a).mp ha s

end AddGroup
