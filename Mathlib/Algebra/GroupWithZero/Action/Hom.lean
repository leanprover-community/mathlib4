/-
Copyright (c) 2025 Eric Wieser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Eric Wieser
-/
module

public import Mathlib.Algebra.Group.Hom.Instances
public import Mathlib.Algebra.GroupWithZero.Action.Defs
public import Mathlib.Algebra.GroupWithZero.Action.FunLike
public import Mathlib.Algebra.GroupWithZero.FunLike

import Mathlib.Algebra.Group.Action.FunLike
import Mathlib.Tactic.FastInstance

set_option doc.verso true
set_option doc.verso.suggestions false

/-! # Zero-related `•` instances on group-like morphisms -/

public section

variable {M N A B C : Type*}

namespace ZeroHom

section Zero
variable [Zero A] [Zero B] [Zero C]

instance [SMulZeroClass M B] : SMul M (ZeroHom A B) where
  smul r f :=
    { toFun a := r • f a
      map_zero' := by simp only [map_zero, smul_zero] }

instance [SMulZeroClass M B] : IsSMulApply M (ZeroHom A B) where

instance [SMulZeroClass M B] : SMulZeroClass M (ZeroHom A B) :=
  fast_instance% FunLike.smulZeroClass

@[norm_cast] theorem coe_smul [SMulZeroClass M B] (m : M) (f : ZeroHom A B) : ⇑(m • f) = m • f :=
  rfl

@[simp] theorem smul_apply [SMulZeroClass M B] (m : M) (f : ZeroHom A B) (a : A) :
    (m • f) a = m • f a := rfl

@[simp]
theorem ofFun_smul [SMulZeroClass M B] [DecidableEq A] (m : M) (f : A → B) :
    ofFun (m • f) = m • ofFun f :=
  DFunLike.coe_injective <| by simp [← Function.update_smul]

theorem smul_comp [SMulZeroClass M C] (m : M) (g : ZeroHom B C) (f : ZeroHom A B) :
    (m • g).comp f = m • g.comp f := rfl

instance [SMulZeroClass M B] [SMulZeroClass N B] [SMulCommClass M N B] :
    SMulCommClass M N (ZeroHom A B) :=
  FunLike.smulCommClass

instance [SMul M N] [SMulZeroClass M B] [SMulZeroClass N B] [IsScalarTower M N B] :
    IsScalarTower M N (ZeroHom A B) :=
  FunLike.isScalarTower

instance [SMulZeroClass M B] [SMulZeroClass Mᵐᵒᵖ B] [IsCentralScalar M B] :
    IsCentralScalar M (ZeroHom A B) :=
  FunLike.isCentralScalar

instance [Zero M] [SMulWithZero M B] : SMulWithZero M (ZeroHom A B) :=
  fast_instance% FunLike.smulWithZero

instance [MonoidWithZero M] [MulActionWithZero M B] : MulActionWithZero M (ZeroHom A B) :=
  fast_instance% FunLike.mulActionWithZero

end Zero

section MulZeroClass
variable [Zero A] [MulZeroClass B]

instance [SMulZeroClass M B] [IsScalarTower M B B] :
    IsScalarTower M (ZeroHom A B) (ZeroHom A B) :=
  FunLike.isScalarTowerSelf

instance [SMulZeroClass M B] [SMulCommClass M B B] :
    SMulCommClass M (ZeroHom A B) (ZeroHom A B) :=
  FunLike.smulCommClassSelf

end MulZeroClass

section AddMonoid
variable [Zero A] [AddMonoid B]

instance [DistribSMul M B] : DistribSMul M (ZeroHom A B) :=
  fast_instance% FunLike.distribSMul

instance [Monoid M] [DistribMulAction M B] : DistribMulAction M (ZeroHom A B) :=
  fast_instance% FunLike.distribMulAction

end AddMonoid

end ZeroHom

namespace AddMonoidHom

section
variable [AddZeroClass A] [AddZeroClass B] [AddZeroClass C]

instance [DistribSMul M B] : SMulZeroClass M (A →+ B) where
  smul r f :=
    { toFun a := r • f a
      map_zero' := by simp only [map_zero, smul_zero]
      map_add' _ _ := by simp only [map_add, smul_add] }
  smul_zero _ := ext fun _ => smul_zero _

@[norm_cast] theorem coe_smul [DistribSMul M B] (m : M) (f : A →+ B) : ⇑(m • f) = m • f := rfl

@[simp] theorem smul_apply [DistribSMul M B] (m : M) (f : A →+ B) (a : A) : (m • f) a = m • f a :=
  rfl

theorem smul_comp [DistribSMul M C] (m : M) (g : B →+ C) (f : A →+ B) :
    (m • g).comp f = m • g.comp f := rfl

instance [DistribSMul M B] [DistribSMul N B] [SMulCommClass M N B] :
    SMulCommClass M N (A →+ B) where
  smul_comm _ _ _ := ext fun _ => smul_comm _ _ _

instance [SMul M N] [DistribSMul M B] [DistribSMul N B] [IsScalarTower M N B] :
    IsScalarTower M N (A →+ B) where
  smul_assoc _ _ _ := ext fun _ => smul_assoc _ _ _

instance [DistribSMul M B] [DistribSMul Mᵐᵒᵖ B] [IsCentralScalar M B] :
    IsCentralScalar M (A →+ B) where
  op_smul_eq_smul _ _ := ext fun _ => op_smul_eq_smul _ _

end

variable [AddZeroClass A] [AddCommMonoid B]

instance [DistribSMul M B] : DistribSMul M (A →+ B) where
  smul_add _ _ _ := ext fun _ => smul_add _ _ _

instance [Monoid M] [DistribMulAction M B] : DistribMulAction M (A →+ B) where
  __ : DistribSMul _ _ := inferInstance
  one_smul _ := ext fun _ => one_smul _ _
  mul_smul _ _ _ := ext fun _ => mul_smul _ _ _

end AddMonoidHom
