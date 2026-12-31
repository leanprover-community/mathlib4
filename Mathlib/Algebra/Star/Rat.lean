/-
Copyright (c) 2024 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Field.Opposite
public import Mathlib.Algebra.Star.Basic
public import Mathlib.Data.Rat.Cast.Defs

/-!
# \*-ring structure on `ℚ` and `ℚ≥0`.
-/

public section

instance Rat.instStar : Star ℚ := trivialStar
instance NNRat.instStar : Star ℚ≥0 := trivialStar
instance Rat.instStarRing : StarRing ℚ := starRing_trivialStar_of_comm
instance NNRat.instStarRing : StarRing ℚ≥0 := starRing_trivialStar_of_comm
instance Rat.instTrivialStar : TrivialStar ℚ := ⟨fun _ ↦ rfl⟩
instance NNRat.instTrivialStar : TrivialStar ℚ≥0 := ⟨fun _ ↦ rfl⟩

variable {R : Type*}

open MulOpposite

@[simp, norm_cast]
lemma star_nnratCast [DivisionSemiring R] [Star R] [StarRing R] (q : ℚ≥0) : star (q : R) = q :=
  congr(unop $(map_nnratCast (starRingEquiv : R ≃+* Rᵐᵒᵖ) q)).trans (unop_nnratCast _)

@[simp, norm_cast]
theorem star_ratCast [DivisionRing R] [Star R] [StarRing R] (r : ℚ) : star (r : R) = r :=
  congr(unop $(map_ratCast (starRingEquiv : R ≃+* Rᵐᵒᵖ) r)).trans (unop_ratCast _)
