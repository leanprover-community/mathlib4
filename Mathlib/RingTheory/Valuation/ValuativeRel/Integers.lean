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

We show that a ring of integers of a valuation compatible with the valuative relation on `R`, in the
sense of `Valuation.IsIntegers`, acts on `R` by integers (`ValuativeRel.IsIntegerSMul`).
-/

public section

open ValuativeRel

namespace Valuation

variable {R O Γ₀ Γ₀' : Type*}

instance [Ring R] [ValuativeRel R] [LinearOrderedCommGroupWithZero Γ₀]
    (v : Valuation R Γ₀) [v.Compatible] : IsIntegerSMul v.integer R where
  smul_vle o x := v.vle_iff_le.mpr (v.integer_smul_le o x)

variable [CommRing R] [CommRing O] [Algebra O R] [LinearOrderedCommGroupWithZero Γ₀]
  [LinearOrderedCommGroupWithZero Γ₀'] {v : Valuation R Γ₀} {w : Valuation R Γ₀'}

theorem IsIntegers.of_isEquiv (hv : v.IsIntegers O) (h : v.IsEquiv w) :
    w.IsIntegers O where
  hom_inj := hv.hom_inj
  map_le_one x := h.le_one_iff_le_one.mp (hv.map_le_one x)
  exists_of_le_one _ hr := hv.exists_of_le_one (h.le_one_iff_le_one.mpr hr)

theorem isIntegers_valuation_iff [ValuativeRel R] [v.Compatible] :
    (valuation R).IsIntegers O ↔ v.IsIntegers O :=
  ⟨(·.of_isEquiv (isEquiv _ _)), (·.of_isEquiv (isEquiv _ _))⟩

theorem IsIntegers.isIntegerSMul [ValuativeRel R] [v.Compatible] (hO : v.IsIntegers O) :
    IsIntegerSMul O R where
  smul_vle _ _ := v.vle_iff_le.mpr hO.smul_le

end Valuation
