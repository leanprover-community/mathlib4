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

## Main statements

* `Nat.Partition.card_evenCountDistincts_sub_card_oddCountDistincts`: The difference between
  `#(evenCountDistincts n)` and `#(oddCountDistincts n)` equals the `n`-th coefficient of
  `pentagonalSeries R`.

## TODO

Show that partition function has recurrence relations containing pentagonal numbers.
-/

public section

variable (R : Type*) [CommRing R]

namespace Nat.Partition

open PowerSeries PowerSeries.WithPiTopology Finset

/-- The generating function for `#(evenCountDistincts n) - #(oddCountDistincts n)` is
$`\prod_{n=1}^{\infty} (1 - X^n)`. -/
theorem hasProd_powerSeriesMk_card_evenCountDistincts_sub_card_oddCountDistincts
    [TopologicalSpace R] :
    HasProd (fun i ↦ 1 - X ^ (i + 1))
      (PowerSeries.mk fun n ↦ (#(evenCountDistincts n) - #(oddCountDistincts n) : R)) := by
  simpa [genFunDistincts, evenCountDistincts, oddCountDistincts, neg_one_pow_eq_ite, sum_ite,
    ← sub_eq_add_neg, -CharP.cast_eq_zero] using hasProd_genFunDistincts fun _ ↦ (-1 : R)

/-- The difference between `#(evenCountDistincts n)` and `#(oddCountDistincts n)` equals the `n`-th
coefficient of `pentagonalSeries R`, which is `(-1)^k` for the `k`-th pentagonal number, and `0`
for non-pentagonal numbers. (See also `PowerSeries.coeff_pentagonalSeries_eq_zero` and
`PowerSeries.coeff_pentagonalSeries_pentagonal`) -/
theorem card_evenCountDistincts_sub_card_oddCountDistincts (n : ℕ) :
    #(evenCountDistincts n) - #(oddCountDistincts n) = (pentagonalSeries R).coeff n := by
  let : TopologicalSpace R := ⊥
  have : DiscreteTopology R := ⟨rfl⟩
  rw [← (hasProd_powerSeriesMk_card_evenCountDistincts_sub_card_oddCountDistincts R).unique
    (hasProd_one_sub_X_pow R), coeff_mk]

/-- `#(evenCountDistincts n)` and `#(oddCountDistincts n)` are equal iff `n` is not a pentagonal
number. -/
theorem card_evenCountDistincts_eq_card_oddCountDistincts_iff (n : ℕ) :
    #(evenCountDistincts n) = #(oddCountDistincts n) ↔ n ∉ Set.range pentagonal := by
  rw [← coeff_pentagonalSeries_eq_zero_iff ℤ, ← card_evenCountDistincts_sub_card_oddCountDistincts,
    sub_eq_zero, cast_inj]

end Nat.Partition
