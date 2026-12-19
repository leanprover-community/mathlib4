/-
Copyright (c) 2026 Weiyi Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Weiyi Wang
-/
module

public import Mathlib.Combinatorics.Enumerative.Partition.GenFun
public import Mathlib.Combinatorics.Enumerative.Pentagonal.PowerSeries

/-!
# Connection between pentagonal numbers and partitions
-/

public section

variable (R : Type*) [CommRing R]

namespace Nat.Partition
open PowerSeries PowerSeries.WithPiTopology Finset

/-- The generating function for `#(evenCountDistincts n) - #(oddCountDistincts n)` is
$`\prod_{n=1}^{\infty} (1 - x^n)`. -/
theorem hasProd_powerSeriesMk_card_evenCountDistincts_sub_card_oddCountDistincts
    [TopologicalSpace R] :
    HasProd (fun i ↦ 1 - X ^ (i + 1))
      (PowerSeries.mk fun n ↦ (#(evenCountDistincts n) - #(oddCountDistincts n) : R)) := by
  convert hasProd_genFunDistincts (fun i ↦ (-1 : R)) using 1
  · simp [sub_eq_add_neg]
  ext n
  simp only [coeff_mk, coeff_genFunDistincts, Multiset.map_const', Multiset.prod_replicate,
    evenCountDistincts, oddCountDistincts, natCast_card_filter, ← sum_sub_distrib]
  refine sum_congr rfl fun p _ ↦ ?_
  rcases even_or_odd p.parts.card with h | h <;> simp [h, h.neg_one_pow]

/-- The difference between `#(evenCountDistincts n)` and `#(oddCountDistincts n)` equals the `n`-th
coefficient of `pentagonalSeries R`, which is `(-1)^k` for the `k`-th pentagonal number, and `0`
for non-pentagonal numbers. (See also `PowerSeries.coeff_pentagonalSeries_eq_zero` and
`PowerSeries.coeff_pentagonalSeries_pentagonal`) -/
theorem card_evenCountDistincts_sub_card_oddCountDistincts (n : ℕ) :
    #(evenCountDistincts n) - #(oddCountDistincts n) = (pentagonalSeries R).coeff n := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  have h := (hasProd_powerSeriesMk_card_evenCountDistincts_sub_card_oddCountDistincts R).unique
    (hasProd_one_sub_X_pow R)
  simpa using congr(coeff n $h)

/-- `#(evenCountDistincts n)` and `#(oddCountDistincts n)` are equal iff `n` is not a pentagonal
number. -/
theorem card_evenCountDistincts_eq_card_oddCountDistincts_iff (n : ℕ) :
    #(evenCountDistincts n) = #(oddCountDistincts n) ↔ n ∉ Set.range pentagonal := by
  rw [← coeff_pentagonalSeries_eq_zero_iff ℤ, ← card_evenCountDistincts_sub_card_oddCountDistincts,
    sub_eq_zero, cast_inj]

end Nat.Partition
