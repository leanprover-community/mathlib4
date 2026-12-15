/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Order.Star.Basic
public import Mathlib.Algebra.Star.Symmetric

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Symmetric star ordered rings -/

public section

instance (priority := low) {K : Type*} [DivisionRing K] [StarRing K] [PartialOrder K]
    [StarOrderedRing K] : IsSymmetricStarRing K :=
  isSymmetricStarRing_iff_forall_isUnit.mpr fun x ↦
    (zero_lt_one.trans_le <| le_add_of_nonneg_right <| star_mul_self_nonneg x).ne'.isUnit
