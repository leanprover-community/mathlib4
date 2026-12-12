/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps
public import Mathlib.Analysis.Normed.Unbundled.IsPowMulTrivial
public import Mathlib.Analysis.Normed.Unbundled.SeminormFromConst
public import Mathlib.FieldTheory.IntermediateField.Adjoin.Basic

import Mathlib.Analysis.Normed.Unbundled.IsPowMulFaithful
import Mathlib.Topology.Algebra.Module.FiniteDimension

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Uniqueness of power-multiplicative norms

In this file, we prove uniqueness of power-multiplicative norms over complete normed fields.

## Main Results

* `IsPowMul.unique` : uniqueness of power-multiplicative norms over complete normed fields.
-/

open IntermediateField

variable {K L : Type*} [NormedField K] [Field L] [Algebra K L] [Algebra.IsAlgebraic K L]

def AlgebraNorm.copy (_f : AlgebraNorm K L) (x : L) : Type _ := K⟮x⟯
deriving Field, Algebra K

local instance (f : AlgebraNorm K L) (x : L) : FiniteDimensional K (f.copy x) :=
  adjoin.finiteDimensional (Algebra.IsIntegral.isIntegral x)

local instance (f : AlgebraNorm K L) (x : L) : Algebra (f.copy x) L :=
  inferInstanceAs (Algebra K⟮x⟯ L)

def AlgebraNorm.ringNormCopy (f : AlgebraNorm K L) (x : L) : RingNorm (f.copy x) where
  toFun y := f ((algebraMap (f.copy x) L) y)
  map_zero' := map_zero _
  add_le' a b := map_add_le_add _ _ _
  neg' y := by simp
  mul_le' a b := map_mul_le_mul _ _ _
  eq_zero_of_map_eq_zero' a ha := by rwa [map_eq_zero_iff_eq_zero, map_eq_zero] at ha

local instance (f : AlgebraNorm K L) (x : L) : NormedRing (f.copy x) :=
  (f.ringNormCopy x).toNormedRing

local instance (f : AlgebraNorm K L) (x : L) : NormedAlgebra K (f.copy x) where
  norm_smul_le c y := (map_smul_eq_mul f c (algebraMap (f.copy x) L y)).le

/-- Uniqueness of power-multiplicative norms over complete normed fields. -/
public theorem IsPowMul.unique [CompleteSpace K] {f g : AlgebraNorm K L}
    (hf_pm : IsPowMul f) (hg_pm : IsPowMul g) : f = g := by
  by_cases! hK : ∀ x : K, ‖x‖ ≤ 1
  · have hKf x : f (algebraMap K L x) ≤ f 1 := by
      grw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, hK, one_mul]
    have hKg x : g (algebraMap K L x) ≤ g 1 := by
      grw [Algebra.algebraMap_eq_smul_one, map_smul_eq_mul, hK, one_mul]
    ext x
    by_cases hx : x = 0
    · simp [hx]
    · rw [hf_pm.map_eq_one_of_isIntegral hKf hx, hg_pm.map_eq_one_of_isIntegral hKg hx]
  let : NontriviallyNormedField K := ⟨hK⟩
  refine eq_of_powMul_faithful f hf_pm g hg_pm fun x ↦ ?_
  let T₀ : g.copy x ≃ₗ[K] f.copy x := LinearEquiv.refl K K⟮x⟯
  let T : g.copy x ≃L[K] f.copy x := T₀.toContinuousLinearEquiv
  obtain ⟨C1, h1_pos, h1⟩ := T.symm.toContinuousLinearMap.bound
  obtain ⟨C2, h2_pos, h2⟩ := T.toContinuousLinearMap.bound
  exact ⟨C2, C1, h2_pos, h1_pos,
    forall_and.mpr ⟨fun y ↦ h2 ⟨y, algebra_adjoin_le_adjoin K _ y.property⟩,
      fun y ↦ h1 ⟨y, algebra_adjoin_le_adjoin K _ y.property⟩⟩⟩

/-- Uniqueness of multiplicative algebra norms over complete normed fields. -/
public theorem MulAlgebraNorm.unique [CompleteSpace K] (f g : MulAlgebraNorm K L) : f = g := by
  simpa [DFunLike.ext_iff] using
    IsPowMul.unique (f := f.toAlgebraNorm) (g := g.toAlgebraNorm) (.ofHom f) (.ofHom g)

/-- A power-multiplicative algebra norm over a complete normed field is multiplicative. -/
@[expose]
public def AlgebraNorm.toMulAlgebraNorm [CompleteSpace K] (f : AlgebraNorm K L) (hf : IsPowMul f) :
    MulAlgebraNorm K L where
  __ := f
  map_one' := hf.map_one
  map_mul' x y := by
    by_cases hx : f x = 0
    · simp [eq_zero_of_map_eq_zero f hx]
    · let g : AlgebraNorm K L := algNormFromConst hx hf
      have hg : IsPowMul g := seminormFromConst_isPowMul hf
      rw [hf.unique hg]
      exact seminormFromConst_const_mul hx hf y

@[simp]
public theorem AlgebraNorm.coe_toMulAlgebraNorm
    [CompleteSpace K] (f : AlgebraNorm K L) (hf : IsPowMul f) :
    ⇑(f.toMulAlgebraNorm hf) = f :=
  rfl

@[simp]
public theorem AlgebraNorm.toAlgebraNorm_toMulAlgebraNorm
    [CompleteSpace K] (f : AlgebraNorm K L) (hf : IsPowMul f) :
    (f.toMulAlgebraNorm hf).toAlgebraNorm = f :=
  rfl
