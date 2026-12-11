/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Algebra.Group.PowIterate
public import Mathlib.Algebra.GroupWithZero.Action.Pi

import Mathlib.Algebra.Group.FunLike
import Mathlib.Algebra.GroupWithZero.InjSurj
import Mathlib.Algebra.GroupWithZero.Pi

/-! # Group with zero instances for `FunLike` types
In this file we define various instances related to `GroupWithZero` for `FunLike` types.
There are two different variants: either the multiplication is given by composition or it is
pointwise multiplication.

Note that currently, these are not registered as instances, but only `abbrev`s to avoid long
typeclass searches. See note [IsApply classes].
-/

@[expose] public section

namespace FunLike

variable {F α R : Type*} {β : α → Type*}

section Comp

variable [FunLike F α α] [Zero F] [One F] [Mul F] [NPow F] [Zero α]
  [IsZeroApply F] [IsOneApplyEqSelf F] [IsMulApplyEqComp F] [IsNPowApplyEqIterate F]
  [ZeroHomClass F α α]

/-- A `FunLike` type with `(f * g) x = f (g x)` is a `MonoidWithZero` -/
protected abbrev compMonoidWithZero : MonoidWithZero F where
  mul_zero f := by apply DFunLike.ext; simp
  zero_mul _ := by apply DFunLike.ext; simp
  mul_one _ := by apply DFunLike.ext; simp
  one_mul _ := by apply DFunLike.ext; simp
  mul_assoc _ _ _ := by apply DFunLike.ext; simp
  npow_zero _ := by apply DFunLike.ext; simp [pow_apply_eq_iterate]
  npow_succ _ _ := by apply DFunLike.ext; simp [pow_apply_eq_iterate]

end Comp

section SMulWithZero

variable [DFunLike F α β] [∀ a, Zero (β a)] [Zero F] [IsZeroApply F]

/-- A `FunLike` type with `(r • f) x = r • f x` is a `SMulZeroClass` if `β` is a
`SMulZeroClass`. -/
protected abbrev smulZeroClass [∀ a, SMulZeroClass R (β a)] [SMul R F] [IsSMulApply R F] :
    SMulZeroClass R F :=
  Function.Injective.smulZeroClass ⟨_, FunLike.coe_zero⟩ DFunLike.coe_injective FunLike.coe_smul

/-- A `FunLike` type with `(r • f) x = r • f x` is a `SMulWithZero` if `β` is a `SMulWithZero`. -/
protected abbrev smulWithZero [Zero R] [∀ a, SMulWithZero R (β a)] [SMul R F] [IsSMulApply R F] :
    SMulWithZero R F :=
  Function.Injective.smulWithZero ⟨_, FunLike.coe_zero⟩ DFunLike.coe_injective FunLike.coe_smul

/-- A `FunLike` type with `(r • f) x = r • f x` is a `MulActionWithZero` if `β` is a
`MulActionWithZero`. -/
protected abbrev mulActionWithZero [MonoidWithZero R] [∀ a, MulActionWithZero R (β a)] [SMul R F]
    [IsSMulApply R F] :
    MulActionWithZero R F :=
  Function.Injective.mulActionWithZero ⟨_, FunLike.coe_zero⟩ DFunLike.coe_injective FunLike.coe_smul

end SMulWithZero

section PointwiseMul

variable [DFunLike F α β] [Zero F] [One F] [Mul F] [Pow F ℕ+] [Pow F ℕ]

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `MulZeroClass` if `β` is a `MulZeroClass`. -/
protected abbrev mulZeroClass [∀ a, MulZeroClass (β a)] [IsZeroApply F] [IsMulApply F] :
    MulZeroClass F :=
  DFunLike.coe_injective.mulZeroClass _ coe_zero coe_mul

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `MulZeroOneClass` if `β` is a
`MulZeroOneClass`. -/
protected abbrev mulZeroOneClass [∀ a, MulZeroOneClass (β a)] [IsZeroApply F] [IsMulApply F]
    [IsOneApply F] :
    MulZeroOneClass F :=
  DFunLike.coe_injective.mulZeroOneClass _ coe_zero coe_one coe_mul

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `MonoidWithZero` if `β` is a
`MonoidWithZero`. -/
protected abbrev monoidWithZero [∀ a, MonoidWithZero (β a)] [IsZeroApply F] [IsMulApply F]
    [IsOneApply F] [IsPowApply ℕ+ F] [IsPowApply ℕ F] :
    MonoidWithZero F :=
  DFunLike.coe_injective.monoidWithZero _ coe_zero coe_one coe_mul coe_pow coe_pow

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `CommMonoidWithZero` if `β` is a
`CommMonoidWithZero`. -/
protected abbrev commMonoidWithZero [∀ a, CommMonoidWithZero (β a)] [IsZeroApply F] [IsMulApply F]
    [IsOneApply F] [IsPowApply ℕ+ F] [IsPowApply ℕ F] :
    CommMonoidWithZero F :=
  DFunLike.coe_injective.commMonoidWithZero _ coe_zero coe_one coe_mul
    coe_pow coe_pow

/-- A `FunLike` type with `(f * g) x = f x * g x` is a `SemigroupWithZero` if `β` is a
`SemigroupWithZero`. -/
protected abbrev semigroupWithZero [∀ a, SemigroupWithZero (β a)] [IsZeroApply F] [IsMulApply F]
    [IsPowApply ℕ+ F] :
    SemigroupWithZero F :=
  DFunLike.coe_injective.semigroupWithZero _ coe_zero coe_mul coe_pow

end PointwiseMul

end FunLike
