/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Module.ULift
public import Mathlib.Algebra.Star.Basic

import Mathlib.Tactic.FastInstance

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# `ULift` instances for star operations

This file defines instances for `Star`, `InvolutiveStar`, `TrivialStar`, `StarMul`,
`StarAddMonoid`, `StarRing`, `StarModule`, and `IsProperStar` on `ULift` types.
-/

@[expose] public section

universe u v w

variable {R : Type u} {M : Type v}

namespace ULift

instance [Star R] : Star (ULift.{w} R) where
  star x := up (star x.down)

@[simp]
theorem up_star [Star R] (x : R) : up.{w} (star x) = star (up.{w} x) :=
  rfl

@[simp]
theorem down_star [Star R] (x : ULift.{w} R) : (star x).down = star x.down :=
  rfl

instance [InvolutiveStar R] : InvolutiveStar (ULift.{w} R) :=
  fast_instance% Equiv.ulift.injective.involutiveStar _ fun _ => rfl

instance [Star R] [TrivialStar R] : TrivialStar (ULift.{w} R) where
  star_trivial _ := Equiv.ulift.injective (star_trivial _)

instance [Mul R] [StarMul R] : StarMul (ULift.{w} R) :=
  fast_instance% Equiv.ulift.injective.starMul _ (fun _ => rfl) fun _ _ => rfl

instance [AddMonoid R] [StarAddMonoid R] : StarAddMonoid (ULift.{w} R) :=
  fast_instance% Equiv.ulift.injective.starAddMonoid _ (fun _ => rfl) fun _ _ => rfl

instance [NonUnitalNonAssocSemiring R] [StarRing R] : StarRing (ULift.{w} R) :=
  fast_instance% Equiv.ulift.injective.starRing _ (fun _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance [Star R] [Star M] [SMul R M] [StarModule R M] : StarModule (ULift.{w} R) M where
  star_smul r x := star_smul r.down x

instance [Star R] [Star M] [SMul R M] [StarModule R M] : StarModule R (ULift.{w} M) :=
  Equiv.ulift.injective.starModule _ R (fun _ => rfl) fun _ _ => rfl

instance [Mul R] [Zero R] [Star R] [IsProperStar R] : IsProperStar (ULift.{w} R) where
  eq_zero_of_star_mul_self_eq_zero h :=
    Equiv.ulift.injective <| IsProperStar.eq_zero_of_star_mul_self_eq_zero (congrArg down h)

end ULift
