/-
Copyright (c) 2026 Artie Khovanov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Artie Khovanov
-/
module

public import Mathlib.Algebra.Order.Ring.Ordering.Defs
public import Mathlib.Algebra.Ring.IsFormallyReal
public import Mathlib.Algebra.Ring.Semireal.Defs

import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Properties of semireal rings

We prove basic properties of semireal rings, including their relationship to formally real rings
and to ring preorderings.

## References

- {cite "lam_1984"}[_An introduction to real algebra_, by T.Y. Lam.]
-/

public section

variable (R : Type*)

instance [NonAssocSemiring R] [Nontrivial R] [IsFormallyReal R] : IsSemireal R where
  one_add_ne_zero_of_isSumSq := (one_ne_zero <| IsFormallyReal.eq_zero_of_add_right IsSumSq.one · ·)

section Semifield

variable [Semifield R]

variable {R} in
theorem isFormallyReal_iff_isSemireal : IsFormallyReal R ↔ IsSemireal R where
  mp _ := inferInstance
  mpr _ := .of_eq_zero_of_mul_self_add <| fun {s} {a} _ h ↦ by
    by_contra ha
    apply IsSumSq.one_add_ne_zero (s := s * a⁻¹ ^ 2) (by grind)
    field_simp
    grind [pow_two]

instance [IsSemireal R] : IsFormallyReal R := isFormallyReal_iff_isSemireal.mpr ‹_›

end Semifield

section CommRing

variable [CommRing R]

protected theorem Subsemiring.IsPreordering.sumSq [IsSemireal R] :
    (Subsemiring.sumSq R).IsPreordering where
  mem_of_isSquare h := by grind [membership]
  neg_one_notMem := by grind [membership, IsSemireal.not_isSumSq_neg_one]

variable {R} in
theorem Subsemiring.IsPreordering.isSemireal {P : Subsemiring R} (hP : P.IsPreordering) :
    IsSemireal R := .of_not_isSumSq_neg_one (by membership)

variable {R} in
theorem isSemireal_iff_exists_isPreordering :
    IsSemireal R ↔ ∃ P : Subsemiring R, P.IsPreordering where
  mp _ := ⟨_, .sumSq R⟩
  mpr | ⟨_, hP⟩ => hP.isSemireal

end CommRing
