/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.GroupWithZero.FunLike
public import Mathlib.Algebra.GroupWithZero.Hom
public import Mathlib.Tactic.FastInstance

/-!
# Group-with-zero instances on spaces of zero-preserving morphisms
-/

@[expose] public section

assert_not_exists Ring

namespace ZeroHom

variable {M N : Type*}

instance [Zero M] [MulZeroClass N] : MulZeroClass (ZeroHom M N) :=
  fast_instance% FunLike.mulZeroClass

instance [Zero M] [SemigroupWithZero N] : Pow (ZeroHom M N) ℕ+ where
  pow f n :=
    { toFun := f ^ n
      map_zero' := by simp }

instance [Zero M] [SemigroupWithZero N] : IsPowApply ℕ+ (ZeroHom M N) where

instance [Zero M] [SemigroupWithZero N] : SemigroupWithZero (ZeroHom M N) :=
  fast_instance% FunLike.semigroupWithZero

end ZeroHom
