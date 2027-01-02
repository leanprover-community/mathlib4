/-
Copyright (c) 2022 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import Mathlib.Analysis.Real.Cardinality
public import Mathlib.Basic.Complex.Basic

/-!
# The cardinality of the complex numbers

This file shows that the complex numbers have cardinality continuum, i.e. `#ℂ = 𝔠`.
-/

public section

namespace Cardinal

/-- The cardinality of the complex numbers, as a type. -/
@[simp]
theorem mk_complex : #ℂ = 𝔠 := by
  rw [mk_congr Complex.equivRealProd, mk_prod, lift_id, mk_real, continuum_mul_self]

/-- The cardinality of the complex numbers, as a set. -/
theorem mk_univ_complex : #(Set.univ : Set ℂ) = 𝔠 := by rw [mk_univ, mk_complex]

/-- The complex numbers are not countable. -/
instance : Uncountable ℂ := by
  rw [← aleph0_lt_mk_iff, mk_complex]
  exact aleph0_lt_continuum

end Cardinal

open Cardinal in
/-- The complex numbers are not countable. -/
@[deprecated Cardinal.instUncountableComplex +typeChanged (since := "2027-01-02")]
theorem not_countable_complex : ¬(Set.univ : Set ℂ).Countable := by
  rw [← le_aleph0_iff_set_countable, not_le, Cardinal.mk_univ_complex]
  apply cantor
