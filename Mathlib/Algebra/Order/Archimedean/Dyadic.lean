/-
Copyright (c) 2026 Violeta Hernández Palacios. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Violeta Hernández Palacios
-/
module

public import Mathlib.Algebra.Order.Archimedean.Basic
public import Mathlib.Data.Dyadic.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Archimedean instance for dyadic rationals

This file proves `Dyadic` is a dense order and an Archimedean ring.
-/

public section

namespace Dyadic

@[norm_cast] theorem toRat_nsmul (n : ℕ) (x : Dyadic) : toRat (n • x) = n • toRat x := by simp
@[norm_cast] theorem toRat_zsmul (n : ℤ) (x : Dyadic) : toRat (n • x) = n • toRat x := by simp

instance : DenselyOrdered Dyadic where
  dense x y h := by
    refine ⟨(x + y) >>> 1, ?_, ?_⟩ <;>
    · rw [← toRat_lt_toRat_iff] at *
      rw [toRat_shiftRight_nat, Rat.pow_one, toRat_add]
      grind

instance : Archimedean Dyadic where
  arch x y h := by
    have ⟨n, hn⟩ := exists_lt_nsmul (a := y.toRat) (mod_cast h) x.toRat
    exact ⟨n, mod_cast hn.le⟩

end Dyadic
