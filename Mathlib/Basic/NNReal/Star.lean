/-
Copyright (c) 2023 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Basic.NNReal.Defs
public import Mathlib.Basic.Real.Star

/-!
# The non-negative real numbers are a \*-ring, with the trivial \*-structure
-/

public section

assert_not_exists Finset

open scoped NNReal

instance : Star ℝ≥0 := trivialStar

instance : StarRing ℝ≥0 := starRing_trivialStar_of_comm

instance : TrivialStar ℝ≥0 where
  star_trivial _ := rfl

instance : StarModule ℝ≥0 ℝ where
  star_smul := by simp

instance {E : Type*} [AddCommMonoid E] [Star E] [Module ℝ E] [StarModule ℝ E] :
    StarModule ℝ≥0 E where
  star_smul _ := star_smul (_ : ℝ)
