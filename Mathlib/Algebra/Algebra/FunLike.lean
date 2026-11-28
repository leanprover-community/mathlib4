/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Algebra.Algebra.Pi
public import Mathlib.Algebra.Algebra.Subalgebra.Basic
public import Mathlib.Algebra.Module.FunLike
public import Mathlib.Algebra.Ring.FunLike

/-! # `FunLike` classes between algebras
In this file we prove that for `FunLike F α β`, `r : R`, and `x : α`, the `algebraMap R F r x`
is given by `algebraMap R β r`.

We also define the coercion and evaluation as algebra homomorphisms.
-/

public section

variable {R F α β : Type*}

variable [FunLike F α β] [CommSemiring R] [Semiring F] [Semiring β] [Algebra R F] [Algebra R β]

section IsApply

variable [IsOneApply F] [IsSMulApply R F]

@[simp]
theorem algebraMap_apply (r : R) (x : α) : algebraMap R F r x = algebraMap R β r := by
  grind [Algebra.algebraMap_eq_smul_one]

@[simp, norm_cast]
theorem FunLike.coe_algebraMap (r : R) : algebraMap R F r = algebraMap R (α → β) r := by
  ext; simp [Algebra.algebraMap_eq_smul_one]

end IsApply

namespace FunLike

section AlgHom

variable [IsZeroApply F] [IsOneApply F] [IsAddApply F] [IsMulApply F] [IsSMulApply R F]

variable (R F) in
/-- Coercion as an algebra homomorphism. -/
@[expose]
def coeAlgHom : F →ₐ[R] α → β where
  toFun f := f
  map_zero' := by simp
  map_one' := by simp
  map_add' := by simp
  map_mul' := by simp
  commutes' := by simp

@[simp]
theorem coeAlgHom_apply (f : F) : coeAlgHom R F f = f := rfl

@[norm_cast]
theorem coe_coeAlgHom : (coeAlgHom R F : F → α → β) = DFunLike.coe := rfl

@[simp, norm_cast]
theorem toRingHom_coeAlgHom : (coeAlgHom R F : F →+* α → β) = coeRingHom F := rfl

@[simp, norm_cast]
theorem toLinearMap_coeAlgHom : (coeAlgHom R F : F →ₗ[R] α → β) = coeLinearMap R F := rfl

@[simp high]
theorem mem_range_coeAlgHom {f : α → β} :
    f ∈ (coeAlgHom R F).range ↔ f ∈ Set.range ((⇑) : F → α → β) :=
  Iff.rfl

variable (R F) in
/-- Evaluation as an algebra homomorphism. -/
@[expose, simps!]
def evalAlgHom (x : α) : F →ₐ[R] β := (Pi.evalAlgHom R _ x).comp (coeAlgHom R F)

@[simp, norm_cast]
theorem toRingHom_evalAlgHom (x : α) : (evalAlgHom R F x : F →+* β) = evalRingHom F x := rfl

@[simp, norm_cast]
theorem toLinearMap_evalAlgHom (x : α) : (evalAlgHom R F x : F →ₗ[R] β) = evalLinearMap R F x := rfl

end AlgHom

end FunLike
