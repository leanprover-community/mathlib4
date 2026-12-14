/-
Copyright (c) 2026 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.GroupWithZero.Action.Hom
public import Mathlib.Algebra.Ring.Hom.Instances
public import Mathlib.Algebra.Star.Pi
public import Mathlib.Tactic.FastInstance

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Star instances on `ZeroHom`
-/

@[expose] public section

namespace ZeroHom

variable {R M N P : Type*}

instance [Zero M] [AddMonoid N] [StarAddMonoid N] : Star (ZeroHom M N) where
  star f :=
    { toFun x := star (f x)
      map_zero' := by simp }

@[simp, norm_cast]
theorem coe_star [Zero M] [AddMonoid N] [StarAddMonoid N] (f : ZeroHom M N) :
    ⇑(star f) = star ⇑f :=
  rfl

@[simp]
theorem star_apply [Zero M] [AddMonoid N] [StarAddMonoid N] (f : ZeroHom M N) (x : M) :
    star f x = star (f x) :=
  rfl

@[simp]
theorem ofFun_star [Zero M] [AddMonoid N] [StarAddMonoid N] [DecidableEq M] (f : M → N) :
    ofFun (star f) = star (ofFun f) :=
  DFunLike.coe_injective <| by simp [← Function.update_star]

theorem star_comp [Zero M] [Zero N] [AddMonoid P] [StarAddMonoid P] (g : ZeroHom N P)
    (f : ZeroHom M N) : (star g).comp f = star (g.comp f) :=
  rfl

instance [Zero M] [AddMonoid N] [StarAddMonoid N] : InvolutiveStar (ZeroHom M N) :=
  fast_instance% DFunLike.coe_injective.involutiveStar _ fun _ ↦ rfl

instance [Zero M] [AddMonoid N] [StarAddMonoid N] [TrivialStar N] : TrivialStar (ZeroHom M N) where
  star_trivial _ := ext fun _ ↦ star_trivial _

instance [Zero M] [AddMonoid N] [StarAddMonoid N] : StarAddMonoid (ZeroHom M N) :=
  fast_instance% DFunLike.coe_injective.starAddMonoid _ (fun _ ↦ rfl) fun _ _ ↦ rfl

instance [Zero M] [NonUnitalNonAssocSemiring N] [StarRing N] : StarRing (ZeroHom M N) :=
  fast_instance% DFunLike.coe_injective.starRing _ (fun _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [Zero M] [AddMonoid N] [StarAddMonoid N] [Star R] [SMulZeroClass R N] [StarModule R N] :
    StarModule R (ZeroHom M N) :=
  DFunLike.coe_injective.starModule DFunLike.coe R (fun _ ↦ rfl) fun _ _ ↦ rfl

instance [Zero M] [NonUnitalNonAssocSemiring N] [StarAddMonoid N] [IsProperStar N] :
    IsProperStar (ZeroHom M N) where
  eq_zero_of_star_mul_self_eq_zero h :=
    ext fun x ↦ IsProperStar.eq_zero_of_star_mul_self_eq_zero (DFunLike.congr_fun h x)

end ZeroHom
