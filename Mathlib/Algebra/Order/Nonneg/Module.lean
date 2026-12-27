/-
Copyright (c) 2023 Apurva Nakade. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Apurva Nakade
-/
module

public import Mathlib.Algebra.Module.RingHom
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Nonneg.Basic

/-!
# Modules over nonnegative elements

For an ordered ring `R`, this file proves that any (ordered) `R`-module `M` is also an (ordered)
`R≥0`-module.

Among other things, these instances are useful for working with `ConvexCone`.
-/

public section

assert_not_exists Finset

variable {R S M : Type*}

local notation3 "R≥0" => Nonneg R

namespace Nonneg
variable [Semiring R] [PartialOrder R]

section SMul

variable [SMul R S]

/-- This instance creates a diamond for the `ℚ≥0`-action on a division ring `K`
when `K` is a free variable, therefore we make it have low priority. A better long term solution
would be to remove the `nnqsmul` field from `DivisionRing` and to have the forgetful instance
`DivisionRing → DivisionSemiring` define `nnqsmul` in terms of `qsmul`, as this instance does. -/
instance (priority := 100) instSMul : SMul R≥0 S where
  smul c x := c.val • x

@[simp, norm_cast]
lemma coe_smul (a : R≥0) (x : S) : (a : R) • x = a • x :=
  rfl

@[simp]
lemma mk_smul (a) (ha) (x : S) : (⟨a, ha⟩ : R≥0) • x = a • x :=
  rfl

end SMul

section IsScalarTower

variable [IsOrderedRing R] [SMul R S] [SMul R M] [SMul S M] [IsScalarTower R S M]

instance (priority := 100) instIsScalarTower : IsScalarTower R≥0 S M :=
  SMul.comp.isScalarTower ↑Nonneg.coeRingHom

end IsScalarTower

section SMulWithZero

variable [Zero S] [SMulWithZero R S]

instance (priority := 100) instSMulWithZero : SMulWithZero R≥0 S where
  smul_zero _ := smul_zero _
  zero_smul _ := zero_smul _ _

end SMulWithZero

section IsOrderedModule

variable [IsOrderedRing R] [AddCommMonoid M] [PartialOrder M] [IsOrderedAddMonoid M]
  [SMulWithZero R M]

instance instIsOrderedModule [hM : IsOrderedModule R M] : IsOrderedModule R≥0 M where
  smul_le_smul_of_nonneg_left _b hb _a₁ _a₂ ha := hM.smul_le_smul_of_nonneg_left hb ha
  smul_le_smul_of_nonneg_right _b hb _a₁ _a₂ ha := hM.smul_le_smul_of_nonneg_right hb ha

instance instIsStrictOrderedModule [hM : IsStrictOrderedModule R M] :
    IsStrictOrderedModule R≥0 M where
  smul_lt_smul_of_pos_left _b hb _a₁ _a₂ ha := hM.smul_lt_smul_of_pos_left hb ha
  smul_lt_smul_of_pos_right _b hb _a₁ _a₂ ha := hM.smul_lt_smul_of_pos_right hb ha

end IsOrderedModule

section Module

variable [IsOrderedRing R] [AddCommMonoid M] [Module R M]

/-- A module over an ordered semiring is also a module over just the non-negative scalars. -/
instance (priority := 100) instModule : Module R≥0 M where
  smul := instSMul.smul
  __ := Module.compHom M coeRingHom

end Module
end Nonneg

namespace Pos
variable [Semiring R] [PartialOrder R]

section SMul

variable [SMul R M]

instance instSMul : SMul { x : R // 0 < x } M where
  smul c x := c.val • x

-- not `simp` since `{ x : R // 0 < x }` frequently lacks algebraic structure
@[norm_cast]
lemma coe_smul (a : { x : R // 0 < x }) (x : M) : (a : R) • x = a • x :=
  rfl

@[simp]
lemma mk_smul (a) (ha) (x : M) : (⟨a, ha⟩ : { x : R // 0 < x }) • x = a • x :=
  rfl

end SMul

section IsScalarTower

variable [IsOrderedRing R] [SMul R M] [SMul R N] [SMul M N] [IsScalarTower R M N]

instance instIsScalarTower : IsScalarTower { x : R // 0 < x } M N :=
  SMul.comp.isScalarTower Subtype.val

end IsScalarTower
end Pos
