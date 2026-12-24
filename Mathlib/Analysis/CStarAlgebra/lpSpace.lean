/-
Copyright (c) 2024 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Analysis.CStarAlgebra.Classes
public import Mathlib.Analysis.Normed.Lp.LittleLp.Complete
public import Mathlib.Analysis.Normed.Lp.LittleLp.Infty

/-! # `lp ∞ A` as a C⋆-algebra

We place these here because, for reasons related to the import hierarchy, they should not be placed
in earlier files.
-/

public section
open scoped ENNReal

section

variable {I : Type*} {A : I → Type*}

noncomputable instance [∀ i, NonUnitalCStarAlgebra (A i)] : NonUnitalCStarAlgebra (lp A ∞) where

noncomputable instance [∀ i, NonUnitalCommCStarAlgebra (A i)] :
    NonUnitalCommCStarAlgebra (lp A ∞) where

-- it's slightly weird that we need the `Nontrivial` instance here
-- it's because we have no way to say that `‖(1 : A i)‖` is uniformly bounded as a type class
-- aside from `∀ i, NormOneClass (A i)`, this holds automatically for C⋆-algebras though.
noncomputable instance [∀ i, Nontrivial (A i)] [∀ i, CStarAlgebra (A i)] : NormedRing (lp A ∞) where
  dist_eq := dist_eq_norm_neg_add
  norm_mul_le := norm_mul_le

noncomputable instance [∀ i, Nontrivial (A i)] [∀ i, CommCStarAlgebra (A i)] :
    CommCStarAlgebra (lp A ∞) where

end
