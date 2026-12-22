/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.RingTheory.Valuation.Integers
public import Mathlib.RingTheory.Valuation.ValuativeRel.Basic

/-!
# Rings of integers of a valuative relation

We show that a ring of integers of `ValuativeRel.valuation R`, in the sense of
`Valuation.Integers`, acts on `R` by integers (`ValuativeRel.IsIntegerSMul`).
-/

public section

open ValuativeRel

namespace Valuation

variable {R O Γ₀ : Type*} [CommRing R] [ValuativeRel R] [CommRing O] [Algebra O R]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}

theorem Integers.of_compatible [v.Compatible] (hO : v.Integers O) :
    (valuation R).Integers O where
  hom_inj := hO.hom_inj
  map_le_one x := (valuation R).vle_one_iff.mp <| v.vle_one_iff.mpr <| hO.map_le_one x
  exists_of_le_one _ h :=
    hO.exists_of_le_one <| v.vle_one_iff.mp <| (valuation R).vle_one_iff.mpr h

theorem Integers.isIntegerSMul (hO : (valuation R).Integers O) :
    IsIntegerSMul O R where
  smul_vle _ _ := (valuation R).vle_iff_le.mpr hO.smul_le

/-- The ring of integers of `R` acts on `R` by integers. -/
instance : IsIntegerSMul (valuation R).integer R where
  smul_vle o x :=
    (Valuation.vle_iff_le (valuation R)).mpr ((valuation R).valuation_integer_smul_le o x)

end Valuation
