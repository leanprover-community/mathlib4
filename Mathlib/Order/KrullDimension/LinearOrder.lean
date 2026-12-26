/-
Copyright (c) 2026 hemo9999. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: hemo9999
-/
module

public import Mathlib.Data.Finset.Sort
public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension

/-!
# Height and coheight in linear orders

In a linear order, the height of an element is the cardinality of the set of elements strictly
below it, and the coheight is the cardinality of the set of elements strictly above it.
-/

@[expose] public section

namespace Order

/-- In a linear order, the height of an element is the cardinality of the set of elements
strictly below it. -/
lemma height_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    height a = (Set.Iio a).encard := by
  refine le_antisymm ?_ ?_
  · apply height_le
    intro p hp
    let f : Fin p.length → α := fun i =>
      p ⟨i.val, by have := i.isLt; omega⟩
    have hf_inj : Function.Injective f := by
      intro i j hij
      have h : (⟨i.val, by have := i.isLt; omega⟩ : Fin (p.length + 1)) =
          ⟨j.val, by have := j.isLt; omega⟩ := p.strictMono.injective hij
      exact Fin.ext (by simpa using congrArg Fin.val h)
    have hf_mem : ∀ i : Fin p.length, f i ∈ Set.Iio a := by
      intro i
      change f i < a
      rw [← hp]
      apply p.strictMono
      change (⟨i.val, by have := i.isLt; omega⟩ : Fin (p.length + 1)) <
        Fin.last p.length
      rw [Fin.lt_def]
      simp [Fin.last]
    exact (Set.le_encard_iff_exists_fin_injective (Set.Iio a) p.length).mpr
      ⟨f, hf_mem, hf_inj⟩
  · apply ENat.forall_natCast_le_iff_le.mp
    intro n hn
    obtain ⟨f, hf_mem, hf_inj⟩ :=
      (Set.le_encard_iff_exists_fin_injective (Set.Iio a) n).mp hn
    let t : Finset α := Finset.univ.image f
    have htcard : t.card = n := by
      rw [Finset.card_image_of_injective _ hf_inj]
      simp
    have ht_sub : ∀ x ∈ t, x < a := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, -, rfl⟩
      exact hf_mem i
    let e : Fin n ↪o α := t.orderEmbOfFin htcard
    let f0 : Fin (n + 1) → α := fun i =>
      if hi : i.val < n then e ⟨i.val, hi⟩ else a
    have hstrict : StrictMono f0 := by
      intro i j hij
      by_cases hj : j.val < n
      · have hi : i.val < n := by
          have := i.isLt
          have := j.isLt
          omega
        simpa [f0, hi, hj] using hij
      · have hj_eq : j.val = n := by
          have := j.isLt
          omega
        have hi : i.val < n := by
          have := i.isLt
          omega
        simpa [f0, hi, hj] using
          ht_sub (e ⟨i.val, hi⟩) (Finset.orderEmbOfFin_mem t htcard _)
    let p : LTSeries α := LTSeries.mk n f0 hstrict
    have hp_last : p.last = a := by
      change f0 (Fin.last n) = a
      simp [f0, Fin.last]
    have h := length_le_height_last (p := p)
    rw [hp_last] at h
    exact h

/-- In a linear order, the coheight of an element is the cardinality of the set of elements
strictly above it. -/
lemma coheight_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    coheight a = (Set.Ioi a).encard := by
  have h := height_of_linearOrder (α := αᵒᵈ) (OrderDual.toDual a)
  rw [height_toDual] at h
  rw [h]
  change (OrderDual.ofDual ⁻¹' Set.Ioi a).encard = (Set.Ioi a).encard
  exact Set.encard_preimage_of_bijective (f := OrderDual.ofDual) Function.bijective_id _

end Order
