/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.LinearAlgebra.Quotient.Basic
public import Mathlib.Order.ModularLattice.OppModulo

/-!
# Opposition modulo a submodule and complements in quotients

For submodules `B ≤ X, Y ≤ T` of a module, `X` and `Y` are opposed modulo `B` in `T`
(`IsOppModulo B T X Y`) if and only if their images in `T ⧸ B` are complements.
-/

public section

namespace Submodule

variable {R M : Type*} [Ring R] [AddCommGroup M] [Module R M]

/-- For submodules `B ≤ X, Y ≤ T`, `X` and `Y` are opposed modulo `B` in `T` if and only if
their images in the quotient `T ⧸ B` are complements. -/
theorem isOppModulo_iff_isCompl_map_mkQ {B T X Y : Submodule R M}
    (hXB : B ≤ X) (hXT : X ≤ T) (hYB : B ≤ Y) (hYT : Y ≤ T) :
    IsOppModulo B T X Y ↔
      IsCompl ((X.comap T.subtype).map (B.comap T.subtype).mkQ)
        ((Y.comap T.subtype).map (B.comap T.subtype).mkQ) := by
  set B' := B.comap T.subtype
  set X' := X.comap T.subtype
  set Y' := Y.comap T.subtype
  have hB'X' : B' ≤ X' := comap_mono hXB
  have hB'Y' : B' ≤ Y' := comap_mono hYB
  -- `comap T.subtype` is injective on submodules of `T`.
  have hmap {Z : Submodule R M} (hZ : Z ≤ T) : (Z.comap T.subtype).map T.subtype = Z := by
    rw [map_comap_subtype, inf_eq_right.mpr hZ]
  have hinj := map_injective_of_injective T.injective_subtype
  rw [isOppModulo_iff, sup_eq_left.mpr hXB, sup_eq_left.mpr hYB,
    sup_eq_left.mpr (hXB.trans le_sup_left), isCompl_iff, disjoint_iff, codisjoint_iff, and_comm]
  congr! 1
  · rw [map_inf_eq_map_inf_comap, comap_map_mkQ, sup_eq_right.mpr hB'Y', ← le_bot_iff,
      map_le_iff_le_comap, comap_bot, ker_mkQ, ← comap_inf,
      ← map_le_map_iff_of_injective T.injective_subtype, hmap (inf_le_left.trans hXT),
      hmap (hXB.trans hXT), le_antisymm_iff, and_iff_left (le_inf hXB hYB)]
  · rw [← map_sup, map_mkQ_eq_top, sup_eq_right.mpr (hB'X'.trans le_sup_left), ← hinj.eq_iff,
      map_sup, hmap hXT, hmap hYT, map_top, range_subtype]

end Submodule

end
