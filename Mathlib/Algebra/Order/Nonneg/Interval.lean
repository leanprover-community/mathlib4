/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Order.Nonneg.Basic
public import Mathlib.Order.Interval.Set.UnorderedInterval

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Intervals in the type of nonnegative elements

This file computes the image under the coercion `Nonneg M → M` of sets and intervals of `Nonneg M`,
and identifies `Nonneg M` with the interval `Set.Ici 0` of `M` as an order isomorphism.
-/

@[expose] public section

open Set

variable {M : Type*} [Zero M]

namespace Nonneg

lemma image_val [LE M] {s : Set (Nonneg M)} : val '' s = {x : M | ∃ h : 0 ≤ x, ⟨x, h⟩ ∈ s} := by
  ext x
  simp only [Set.mem_image, Set.mem_ofPred_eq]
  exact ⟨by rintro ⟨⟨y, hy⟩, h, rfl⟩; exact ⟨hy, h⟩, fun ⟨h, hs⟩ ↦ ⟨⟨x, h⟩, hs, rfl⟩⟩

section Preorder
variable [Preorder M] {a b : Nonneg M}

/-- `Nonneg M` is order-isomorphic to the interval `Set.Ici 0` of `M`. -/
@[simps] def orderIsoIci : Nonneg M ≃o Ici (0 : M) where
  toFun a := ⟨a.val, a.val_nonneg⟩
  invFun a := ⟨a.val, a.property⟩
  left_inv _ := rfl
  right_inv _ := rfl
  map_rel_iff' := .rfl

@[simp] lemma range_val : Set.range (val : Nonneg M → M) = Ici 0 :=
  Set.ext fun _ ↦ ⟨fun ⟨a, ha⟩ ↦ ha ▸ a.val_nonneg, fun hx ↦ ⟨⟨_, hx⟩, rfl⟩⟩

@[simp] lemma image_val_Ici (a : Nonneg M) : val '' Ici a = Ici a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hb, hx⟩ ↦ hx ▸ hb, fun hx ↦ ⟨⟨_, a.val_nonneg.trans hx⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ioi (a : Nonneg M) : val '' Ioi a = Ioi a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hb, hx⟩ ↦ hx ▸ hb, fun hx ↦ ⟨⟨_, a.val_nonneg.trans hx.le⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Iic (a : Nonneg M) : val '' Iic a = Icc 0 a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ hx ▸ ⟨b.val_nonneg, hb⟩, fun hx ↦ ⟨⟨_, hx.1⟩, hx.2, rfl⟩⟩

@[simp] lemma image_val_Iio (a : Nonneg M) : val '' Iio a = Ico 0 a.val :=
  Set.ext fun _ ↦ ⟨fun ⟨b, hb, hx⟩ ↦ hx ▸ ⟨b.val_nonneg, hb⟩, fun hx ↦ ⟨⟨_, hx.1⟩, hx.2, rfl⟩⟩

@[simp] lemma image_val_Icc (a b : Nonneg M) : val '' Icc a b = Icc a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_nonneg.trans hx.1⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ico (a b : Nonneg M) : val '' Ico a b = Ico a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_nonneg.trans hx.1⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ioc (a b : Nonneg M) : val '' Ioc a b = Ioc a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_nonneg.trans hx.1.le⟩, hx, rfl⟩⟩

@[simp] lemma image_val_Ioo (a b : Nonneg M) : val '' Ioo a b = Ioo a.val b.val :=
  Set.ext fun _ ↦ ⟨fun ⟨_, hc, hx⟩ ↦ hx ▸ hc,
    fun hx ↦ ⟨⟨_, a.val_nonneg.trans hx.1.le⟩, hx, rfl⟩⟩

end Preorder

section Lattice
variable [Lattice M] (a b : Nonneg M)

@[simp] lemma image_val_uIcc : val '' uIcc a b = uIcc a.val b.val := by
  rw [uIcc, image_val_Icc, val_inf, val_sup, uIcc]

end Lattice

section LinearOrder
variable [LinearOrder M] (a b : Nonneg M)

@[simp] lemma image_val_uIoc : val '' uIoc a b = uIoc a.val b.val := by
  rw [uIoc, image_val_Ioc, val_inf, val_sup, uIoc]

@[simp] lemma image_val_uIoo : val '' uIoo a b = uIoo a.val b.val := by
  rw [uIoo, image_val_Ioo, val_inf, val_sup, uIoo]

end LinearOrder

end Nonneg
