/-
Copyright (c) 2020 Mario Carneiro. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mario Carneiro, Floris van Doorn, Yury Kudryashov
-/
module

public import Mathlib.Algebra.Star.Basic
public import Mathlib.Basic.Real.Basic

/-!
# The real numbers are a \*-ring, with the trivial \*-structure
-/

public section

instance : Star ℝ := trivialStar

/-- The real numbers are a \*-ring, with the trivial \*-structure. -/
instance : StarRing ℝ :=
  starRing_trivialStar_of_comm

instance : TrivialStar ℝ :=
  ⟨fun _ => rfl⟩
