/-
Copyright (c) 2026 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan
-/
module

public import Mathlib.RingTheory.MvPowerSeries.Basic
public import Mathlib.RingTheory.RegularLocalRing.Defs

import Mathlib.RingTheory.KrullDimension.NonZeroDivisors
import Mathlib.RingTheory.MvPowerSeries.Equiv
import Mathlib.RingTheory.PowerSeries.Ideal

/-!
# Power series over a regular local ring

In this file we prove that the power series ring, and the multivariate power series ring in
finitely many variables, over a regular local ring is again a regular local ring.

## Main results

* `MvPowerSeries.isRegularLocalRing_of_isRegularLocalRing`: `MvPowerSeries ι R` is regular local
  if `R` is and `ι` is finite.
-/

variable {R : Type*} [CommRing R]

open IsLocalRing
open scoped PowerSeries

instance PowerSeries.isRegularLocalRing_of_isRegularLocalRing [IsRegularLocalRing R] :
    IsRegularLocalRing R⟦X⟧ := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  apply le_trans _ ringKrullDim_succ_le_ringKrullDim_powerseries
  rw [← (isRegularLocalRing_iff R).mp ‹_›, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le,
    ← Ideal.map_comap_of_surjective _ constantCoeff_surj (maximalIdeal R),
    ← maximalIdeal_eq_comap_constantCoeff]
  exact spanFinrank_le_spanFinrank_map_constantCoeff_add_one_of_isPrime

public instance MvPowerSeries.isRegularLocalRing_of_isRegularLocalRing [IsRegularLocalRing R]
    {ι : Type*} [Finite ι] : IsRegularLocalRing (MvPowerSeries ι R) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e => exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.renameEquiv R e).toRingEquiv
  | h_empty =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv PEmpty R).symm.toRingEquiv
  | h_option =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.optionEquivLeft _ R).symm.toRingEquiv
