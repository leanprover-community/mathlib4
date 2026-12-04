/-
Copyright (c) 2026 geopi1. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: geopi1
-/
module

public import Mathlib.Data.Set.Card
public import Mathlib.Order.KrullDimension

import Mathlib.Data.Finset.Sort

/-!
# Height and coheight in a linear order

In a linear order, the height of an element `a` is the (extended natural) cardinality of
`Set.Iio a`, and its coheight is the cardinality of `Set.Ioi a`.

## Main results

* `Order.height_of_linearOrder`: `height a = (Set.Iio a).encard`.
* `Order.coheight_of_linearOrder`: `coheight a = (Set.Ioi a).encard`.
-/

@[expose] public section

namespace Order

/-- In a linear order, the height of `a` is the number of elements strictly below `a`. -/
theorem height_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    height a = (Set.Iio a).encard := by
  refine le_antisymm (height_le_iff.mpr fun p hp ↦ ?_)
    (ENat.forall_natCast_le_iff_le.mp fun n hn ↦ ?_)
  · -- The first `p.length` entries of `p` are distinct elements of `Set.Iio a`.
    have hinj : Function.Injective fun i : Fin p.length ↦ p i.castSucc :=
      p.strictMono.injective.comp (Fin.castSucc_injective _)
    have hcard :
        (p.length : ℕ∞) = (Set.range fun i : Fin p.length ↦ p i.castSucc).encard := by
      rw [hinj.encard_range]; simp
    rw [hcard]
    refine Set.encard_le_encard ?_
    rintro _ ⟨i, rfl⟩
    exact (p.strictMono (Fin.castSucc_lt_last i)).trans_le hp
  · -- `n` elements below `a`, together with `a`, sorted, form a strict chain of length `n`.
    obtain ⟨t, hts, htn⟩ := Set.exists_subset_encard_eq hn
    have htfin : t.Finite := Set.finite_of_encard_eq_coe htn
    set s : Finset α := insert a htfin.toFinset with hs_def
    have ha : a ∉ htfin.toFinset := by simpa using fun h ↦ (hts h).ne rfl
    have hs : s.card = n + 1 := by
      have : (htfin.toFinset.card : ℕ∞) = n := by
        rw [← Set.encard_coe_eq_coe_finsetCard, Set.Finite.coe_toFinset, htn]
      have h2 : htfin.toFinset.card = n := by exact_mod_cast this
      rw [hs_def, Finset.card_insert_of_notMem ha]
      omega
    let p : LTSeries α := LTSeries.mk n (s.orderEmbOfFin hs) (s.orderEmbOfFin hs).strictMono
    have hlast : p.last = a := by
      change s.orderEmbOfFin hs (Fin.last n) = a
      have := Finset.orderEmbOfFin_last hs n.succ_pos
      simp only [Nat.add_sub_cancel] at this
      rw [show Fin.last n = ⟨n, _⟩ from rfl, this]
      refine le_antisymm (Finset.max'_le _ _ _ fun y hy ↦ ?_) (Finset.le_max' _ _ (by simp [s]))
      rcases Finset.mem_insert.mp hy with rfl | hy
      · rfl
      · exact (hts (by simpa using hy)).le
    have h := length_le_height_last (p := p)
    rwa [hlast] at h

/-- In a linear order, the coheight of `a` is the number of elements strictly above `a`. -/
theorem coheight_of_linearOrder {α : Type*} [LinearOrder α] (a : α) :
    coheight a = (Set.Ioi a).encard :=
  height_of_linearOrder (α := αᵒᵈ) (OrderDual.toDual a)

end Order
