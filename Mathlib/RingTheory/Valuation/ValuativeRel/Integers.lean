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
`Valuation.IsIntegers`, acts on `R` by integers (`ValuativeRel.IsIntegerSMul`).
-/

public section

open ValuativeRel

namespace Valuation

instance {R : Type*} [Ring R] [ValuativeRel R] : IsIntegerSMul (valuation R).integer R where
  smul_vle o x := (valuation R).vle_iff_le.mpr ((valuation R).integer_smul_le o x)

variable {R O Γ₀ : Type*} [CommRing R] [ValuativeRel R] [CommRing O] [Algebra O R]
  [LinearOrderedCommGroupWithZero Γ₀] {v : Valuation R Γ₀}

theorem isIntegers_valuation_iff [v.Compatible] :
    (valuation R).IsIntegers O ↔ v.IsIntegers O := by
  have h (x : R) : valuation R x ≤ 1 ↔ v x ≤ 1 :=
    (valuation R).vle_one_iff.symm.trans v.vle_one_iff
  constructor <;> rintro ⟨hinj, hle, hex⟩
  · exact ⟨hinj, fun x ↦ (h _).mp (hle x), fun x hx ↦ hex ((h x).mpr hx)⟩
  · exact ⟨hinj, fun x ↦ (h _).mpr (hle x), fun x hx ↦ hex ((h x).mp hx)⟩

theorem IsIntegers.of_compatible [v.Compatible] (hO : v.IsIntegers O) :
    (valuation R).IsIntegers O :=
  isIntegers_valuation_iff.mpr hO

theorem IsIntegers.isIntegerSMul (hO : (valuation R).IsIntegers O) :
    IsIntegerSMul O R where
  smul_vle _ _ := (valuation R).vle_iff_le.mpr hO.smul_le

end Valuation
