/-
Copyright (c) 2021 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Order.Positive.Lattice
public import Mathlib.Data.PNat.Defs
public import Mathlib.Order.Interval.Finset.Nat

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Finite intervals of positive naturals

This file proves that `ℕ+` is a `LocallyFiniteOrder` and calculates the cardinality of its
intervals as finsets and fintypes.
-/

public section

open Finset Function PNat

namespace PNat

variable (a b : ℕ+)

instance instLocallyFiniteOrder : LocallyFiniteOrder ℕ+ :=
  (Pos.orderIsoIoi (M := ℕ)).locallyFiniteOrder

theorem map_val_Icc : (Icc a b).map ⟨(↑), coe_injective⟩ = Icc (a : ℕ) b := by
  ext n
  simp only [mem_map, mem_Icc, Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx, hxn⟩ ↦ hxn ▸ hx, fun hn ↦ ⟨⟨n, a.pos.trans_le hn.left⟩, hn, rfl⟩⟩

theorem map_val_Ico : (Ico a b).map ⟨(↑), coe_injective⟩ = Ico (a : ℕ) b := by
  ext n
  simp only [mem_map, mem_Ico, Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx, hxn⟩ ↦ hxn ▸ hx, fun hn ↦ ⟨⟨n, a.pos.trans_le hn.left⟩, hn, rfl⟩⟩

theorem map_val_Ioc : (Ioc a b).map ⟨(↑), coe_injective⟩ = Ioc (a : ℕ) b := by
  ext n
  simp only [mem_map, mem_Ioc, Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx, hxn⟩ ↦ hxn ▸ hx, fun hn ↦ ⟨⟨n, a.pos.trans hn.left⟩, hn, rfl⟩⟩

theorem map_val_Ioo : (Ioo a b).map ⟨(↑), coe_injective⟩ = Ioo (a : ℕ) b := by
  ext n
  simp only [mem_map, mem_Ioo, Embedding.coeFn_mk]
  refine ⟨fun ⟨x, hx, hxn⟩ ↦ hxn ▸ hx, fun hn ↦ ⟨⟨n, a.pos.trans hn.left⟩, hn, rfl⟩⟩

theorem map_val_uIcc : (uIcc a b).map ⟨(↑), coe_injective⟩ = uIcc (a : ℕ) b :=
  map_val_Icc _ _

@[deprecated (since := "2026-12-14")] alias map_subtype_embedding_Icc := map_val_Icc
@[deprecated (since := "2026-12-14")] alias map_subtype_embedding_Ico := map_val_Ico
@[deprecated (since := "2026-12-14")] alias map_subtype_embedding_Ioc := map_val_Ioc
@[deprecated (since := "2026-12-14")] alias map_subtype_embedding_Ioo := map_val_Ioo
@[deprecated (since := "2026-12-14")] alias map_subtype_embedding_uIcc := map_val_uIcc
theorem Icc_eq_finset_preimage : Icc a b = (Icc (a : ℕ) b).preimage (↑) coe_injective.injOn := by
  ext; simp

theorem Ico_eq_finset_preimage : Ico a b = (Ico (a : ℕ) b).preimage (↑) coe_injective.injOn := by
  ext; simp

theorem Ioc_eq_finset_preimage : Ioc a b = (Ioc (a : ℕ) b).preimage (↑) coe_injective.injOn := by
  ext; simp

theorem Ioo_eq_finset_preimage : Ioo a b = (Ioo (a : ℕ) b).preimage (↑) coe_injective.injOn := by
  ext; simp

theorem uIcc_eq_finset_preimage :
    uIcc a b = (uIcc (a : ℕ) b).preimage (↑) coe_injective.injOn := by
  ext; simp

@[deprecated (since := "2026-12-16")] alias Icc_eq_finset_subtype := Icc_eq_finset_preimage
@[deprecated (since := "2026-12-16")] alias Ico_eq_finset_subtype := Ico_eq_finset_preimage
@[deprecated (since := "2026-12-16")] alias Ioc_eq_finset_subtype := Ioc_eq_finset_preimage
@[deprecated (since := "2026-12-16")] alias Ioo_eq_finset_subtype := Ioo_eq_finset_preimage
@[deprecated (since := "2026-12-16")] alias uIcc_eq_finset_subtype := uIcc_eq_finset_preimage

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem card_Icc : #(Icc a b) = b + 1 - a := by
  rw [← Nat.card_Icc, ← map_val_Icc, card_map]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem card_Ico : #(Ico a b) = b - a := by
  rw [← Nat.card_Ico, ← map_val_Ico, card_map]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem card_Ioc : #(Ioc a b) = b - a := by
  rw [← Nat.card_Ioc, ← map_val_Ioc, card_map]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem card_Ioo : #(Ioo a b) = b - a - 1 := by
  rw [← Nat.card_Ioo, ← map_val_Ioo, card_map]

set_option backward.isDefEq.respectTransparency false in
@[simp]
theorem card_uIcc : #(uIcc a b) = (b - a : ℤ).natAbs + 1 := by
  rw [← Nat.card_uIcc, ← map_val_uIcc, card_map]

theorem card_fintype_Icc : Fintype.card (Set.Icc a b) = b + 1 - a := by
  rw [← card_Icc, Fintype.card_ofFinset]

theorem card_fintype_Ico : Fintype.card (Set.Ico a b) = b - a := by
  rw [← card_Ico, Fintype.card_ofFinset]

theorem card_fintype_Ioc : Fintype.card (Set.Ioc a b) = b - a := by
  rw [← card_Ioc, Fintype.card_ofFinset]

theorem card_fintype_Ioo : Fintype.card (Set.Ioo a b) = b - a - 1 := by
  rw [← card_Ioo, Fintype.card_ofFinset]

set_option backward.isDefEq.respectTransparency false in
theorem card_fintype_uIcc : Fintype.card (Set.uIcc a b) = (b - a : ℤ).natAbs + 1 := by
  rw [← card_uIcc, Fintype.card_ofFinset]

end PNat
