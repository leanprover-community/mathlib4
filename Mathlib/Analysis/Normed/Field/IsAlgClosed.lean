/-
Copyright (c) 2026 Yijun Yuan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yijun Yuan
-/
module

public import Mathlib.Analysis.Normed.Field.Basic
public import Mathlib.FieldTheory.IsAlgClosed.Basic

import Mathlib.Algebra.HierarchyDesign

set_option doc.verso true

/-!
# Algebraically closed normed fields

In this file, we show that any algebraically closed nontrivially normed field is a densely normed
field.

## Main results

- `IsAlgClosed.instDenselyNormedField`: any algebraically closed nontrivially normed field is a
  densely normed field.

## Tags

normed field, algebraically closed field, densely normed field
-/

public section

/-- Any algebraically closed nontrivially normed field is a densely normed field.
See {library_note}`lower instance priority`. -/
instance (priority := 100) IsAlgClosed.instDenselyNormedField {K : Type*}
    [NontriviallyNormedField K] [IsAlgClosed K] : DenselyNormedField K where
  lt_norm_lt a b ha hab := by
    have hb : 0 < b := ha.trans_lt hab
    obtain ⟨x, hx_pos, hx_lt_one⟩ := NormedField.exists_norm_lt_one K
    -- Choose a root of `x` with norm close enough to `1` that a power has norm in `(a, b)`.
    obtain ⟨n, hn⟩ := exists_pow_lt_of_lt_one hx_pos ((div_lt_one hb).2 hab)
    have hn0 : n ≠ 0 := by
      rintro rfl
      simpa using hn.trans hx_lt_one
    obtain ⟨z, rfl⟩ := IsAlgClosed.exists_pow_nat_eq x (Nat.pos_of_ne_zero hn0)
    rw [norm_pow] at hn hx_lt_one
    have hza : a / b < ‖z‖ := lt_of_pow_lt_pow_left₀ n (norm_nonneg z) hn
    obtain ⟨m, hm⟩ := exists_zpow_btwn_of_lt_mul ((div_lt_iff₀' hb).mp hza) hb
      ((div_nonneg ha hb.le).trans_lt hza)
      ((pow_lt_one_iff_of_nonneg (norm_nonneg z) hn0).mp hx_lt_one)
    exact ⟨z ^ m, by simpa using hm⟩
