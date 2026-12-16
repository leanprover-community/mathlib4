/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Positive.Lattice
public import Mathlib.Order.Interval.Set.UnorderedInterval

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Intervals in the type of positive elements
-/

public section

open Set

variable {M : Type*} [Zero M]

namespace Positive

section Preorder
variable [Preorder M]

@[simp] lemma image_val_Ici (a : Positive M) : val '' Ici a = Ici a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hb, hx⟩ ↦ hx ▸ hb, fun hx ↦ ⟨⟨_, a.val_pos.trans_le hx⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ioi (a : Positive M) : val '' Ioi a = Ioi a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hb, hx⟩ ↦ hx ▸ hb, fun hx ↦ ⟨⟨_, a.val_pos.trans hx⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Iic (a : Positive M) : val '' Iic a = Ioc 0 a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ hx ▸ ⟨b.val_pos, hb⟩, fun hx ↦ ⟨⟨_, hx.left⟩, hx.right, rfl⟩⟩

@[simp] lemma image_val_Iio (a : Positive M) : val '' Iio a = Ioo 0 a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ hx ▸ ⟨b.val_pos, hb⟩, fun hx ↦ ⟨⟨_, hx.left⟩, hx.right, rfl⟩⟩

@[simp] lemma image_val_Icc (a b : Positive M) : val '' Icc a b = Icc a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_pos.trans_le hx.left⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ico (a b : Positive M) : val '' Ico a b = Ico a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_pos.trans_le hx.left⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ioc (a b : Positive M) : val '' Ioc a b = Ioc a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_pos.trans hx.left⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ioo (a b : Positive M) : val '' Ioo a b = Ioo a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_pos.trans hx.left⟩, hx, rfl⟩⟩

end Preorder

section LinearOrder
variable [LinearOrder M] (a b : Positive M)

@[simp] lemma image_val_uIcc : val '' uIcc a b = uIcc a.val b.val := by
  rw [uIcc, image_val_Icc, val_inf, val_sup, uIcc]

@[simp] lemma image_val_uIoc : val '' uIoc a b = uIoc a.val b.val := by
  rw [uIoc, image_val_Ioc, val_inf, val_sup, uIoc]

@[simp] lemma image_val_uIoo : val '' uIoo a b = uIoo a.val b.val := by
  rw [uIoo, image_val_Ioo, val_inf, val_sup, uIoo]

end LinearOrder

end Positive
