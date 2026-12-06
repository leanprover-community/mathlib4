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
# Power Series over Regular Local Ring

In this file we proved that power series and finite variable multi-variable power series
over regular local rings are again regular.

-/

variable {R : Type*} [CommRing R]

open PowerSeries IsLocalRing

instance PowerSeries.isRegularLocalRing_of_isRegularLocalRing [IsRegularLocalRing R] :
    IsRegularLocalRing R⟦X⟧ := by
  apply IsRegularLocalRing.of_spanFinrank_maximalIdeal_le
  apply le_trans _ ringKrullDim_succ_le_ringKrullDim_powerseries
  rw [← (isRegularLocalRing_iff R).mp ‹_›, ← Nat.cast_one, ← Nat.cast_add, Nat.cast_le,
    PowerSeries.maximalIdeal_eq_sup]
  apply ((IsNoetherian.noetherian _).spanFinrank_sup_le (IsNoetherian.noetherian _)).trans
  apply add_le_add (Ideal.spanFinrank_map_le_of_fg _ (maximalIdeal R).fg_of_isNoetherianRing)
  exact (Submodule.spanFinrank_span_le_ncard_of_finite (Set.finite_singleton X)).trans
    (Set.ncard_singleton X).le

public instance MvPowerSeries.isRegularLocalRing_of_isRegularLocalRing [IsRegularLocalRing R]
    {ι : Type*} [Finite ι] : IsRegularLocalRing (MvPowerSeries ι R) := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e => exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.renameEquiv R e).toRingEquiv
  | h_empty =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.isEmptyEquiv PEmpty R).symm.toRingEquiv
  | h_option =>
    exact IsRegularLocalRing.of_ringEquiv (MvPowerSeries.optionEquivLeft _ R).symm.toRingEquiv
