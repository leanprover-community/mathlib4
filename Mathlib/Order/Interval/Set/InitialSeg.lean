/-
Copyright (c) 2025 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Order.InitialSeg

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Intervals as initial segments

We show that `Iic` and `Iio` are respectively initial and principal segments, and that any principal
segment `f` is order isomorphic to `Iio f.top`.
-/

@[expose] public section

namespace Set

variable {α : Type*} [Preorder α] {i j : α}

set_option backward.isDefEq.respectTransparency false in
/-- `Iic j` is an initial segment. -/
@[implicit_reducible, simps]
def initialSegIic (j : α) : Iic j ≤i α where
  toFun j := j
  inj' _ _ _ := by aesop
  map_rel_iff' := by aesop
  mem_range_of_rel' x k h := by simpa using h.le.trans x.property

/-- `Iio j` is a principal segment. -/
@[implicit_reducible, simps]
def principalSegIio (j : α) : Iio j <i α where
  top := j
  toFun j := j
  inj' _ _ _ := by aesop
  map_rel_iff' := by aesop
  mem_range_iff_rel' := by aesop

@[simp]
lemma principalSegIio_apply (k : Iio j) : principalSegIio j k = k.val :=
  rfl

/-- If `i ≤ j`, then `Iic i` is an initial segment of `Iic j`. -/
@[implicit_reducible, simps]
def initialSegIicIicOfLE (h : i ≤ j) : Iic i ≤i Iic j where
  toFun k := ⟨k, k.property.trans h⟩
  inj' _ _ _ := by aesop
  map_rel_iff' := by aesop
  mem_range_of_rel' x k h := ⟨⟨k.val, (Subtype.coe_le_coe.2 h.le).trans x.property⟩, rfl⟩

set_option backward.isDefEq.respectTransparency false in
/-- If `i ≤ j`, then `Iio i` is a principal segment of `Iic j`. -/
@[simps top]
def principalSegIioIicOfLE (h : i ≤ j) : Iio i <i Iic j where
  top := ⟨i, h⟩
  toFun k := ⟨k, k.property.le.trans h⟩
  inj' _ _ _ := by aesop
  map_rel_iff' := by aesop
  mem_range_iff_rel' := by aesop

@[simp]
lemma principalSegIioIicOfLE_apply (h : i ≤ j) (k : Iio i) :
    principalSegIioIicOfLE h k = ⟨k, k.property.le.trans h⟩ := rfl

/-- If `i ≤ j`, then `Iio i` is an initial segment of `Iio j`. -/
@[implicit_reducible, simps]
def initialSegIioIioOfLE (h : i ≤ j) : Iio i ≤i Iio j where
  toFun k := ⟨k, k.property.trans_le h⟩
  inj' _ _ _ := by aesop
  map_rel_iff' := by aesop
  mem_range_of_rel' x k h := ⟨⟨k.val, (Subtype.coe_lt_coe.2 h).trans x.property⟩, rfl⟩

@[simp]
lemma initialSegIioIioOfLE_apply (h : i ≤ j) (k : Iio i) :
    initialSegIioIioOfLE h k = ⟨k, k.property.trans_le h⟩ := rfl

end Set

/-- If `f : α <i β` is a principal segment, this is the induced order
isomorphism `α ≃o Iio f.top`. -/
@[simps! apply_coe]
noncomputable def PrincipalSeg.orderIsoIio {α β : Type*} [PartialOrder α] [PartialOrder β]
    (f : α <i β) : α ≃o Set.Iio f.top :=
  .ofRelIsoLT f.subrelIso.symm
