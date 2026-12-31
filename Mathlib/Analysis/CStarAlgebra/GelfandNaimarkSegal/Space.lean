/-
Copyright (c) 2025 Gregory Wickham. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Gregory Wickham
-/
module

public import Mathlib.Algebra.Order.Module.PositiveLinearMap
public import Mathlib.Analysis.CStarAlgebra.ContinuousFunctionalCalculus.Order
public import Mathlib.Analysis.InnerProductSpace.Adjoint
public import Mathlib.Analysis.InnerProductSpace.Completion

/-!
# The GNS (Gelfand-Naimark-Segal) construction

This file contains the constructions and definitions that produce a ⋆-homomorphism from an arbitrary
C⋆-algebra into the algebra of bounded linear operators on an appropriately constructed Hilbert
space.

## Main results

* `f.PreGNS` : a type synonym of `A` that bundles in a fixed positive linear functional `f` so that
  we can construct an inner product and inner product-induced norm.
* `f.GNS` : the Hilbert space completion of `f.preGNS`.
* `f.gnsNonUnitalStarAlgHom` : The non-unital ⋆-homomorphism from a non-unital `A` into the bounded
  linear operators on `f.GNS`.
* `f.gnsStarAlgHom` : The unital ⋆-homomorphism from a unital `A` into the bounded linear operators
  on `f.GNS`.

## TODO

* Explicitly construct a unit norm cyclic vector ζ such that
  a ↦ ⟨(f.gns(NonUnital)StarAlgHom a) \* ζ, ζ⟩ is a state on `A` for both unital and non-unital
  cases.
-/

@[expose] public section
open scoped ComplexOrder InnerProductSpace
open Complex ContinuousLinearMap UniformSpace Completion

variable {A : Type*}

namespace PositiveLinearMap

section PreGNS

variable [NonUnitalRing A] [PartialOrder A] [Module ℂ A] (f : A →ₚ[ℂ] ℂ)

set_option linter.unusedVariables false in
/--
The Gelfand─Naimark─Segal (GNS) space constructed from a positive linear functional on a
non-unital C⋆-algebra. This is a type synonym of `A`.

This space is only a pre-inner product space. Its Hilbert space completion is
`PositiveLinearMap.GNS`.
-/
@[nolint unusedArguments]
def PreGNS (f : A →ₚ[ℂ] ℂ) := A

instance : AddCommGroup f.PreGNS := inferInstanceAs (AddCommGroup A)
instance : Module ℂ f.PreGNS := inferInstanceAs (Module ℂ A)

/-- The map from the C⋆-algebra to the GNS space, as a linear equivalence. -/
def toPreGNS : A ≃ₗ[ℂ] f.PreGNS := LinearEquiv.refl ℂ _

/-- The map from the GNS space to the C⋆-algebra, as a linear equivalence. -/
def ofPreGNS : f.PreGNS ≃ₗ[ℂ] A := f.toPreGNS.symm

@[simp]
lemma toPreGNS_ofPreGNS (a : f.PreGNS) : f.toPreGNS (f.ofPreGNS a) = a := rfl

@[simp]
lemma ofPreGNS_toPreGNS (a : A) : f.ofPreGNS (f.toPreGNS a) = a := rfl

variable [StarRing A] [StarOrderedRing A] [SelfAdjointDecompose A] [StarModule ℂ A]
    [IsScalarTower ℂ A A] (f : A →ₚ[ℂ] ℂ)

/--
The (semi-)inner product space whose elements are the elements of `A`, but which has an
inner product-induced norm that is different from the norm on `A` and which is induced by `f`.
-/
noncomputable abbrev preGNSpreInnerProdSpace : PreInnerProductSpace.Core ℂ f.PreGNS where
  inner a b := f (star (f.ofPreGNS a) * f.ofPreGNS b)
  conj_inner_symm := by simp [← Complex.star_def, ← map_star f]
  re_inner_nonneg _ := RCLike.nonneg_iff.mp (f.map_nonneg (star_mul_self_nonneg _)) |>.1
  add_left _ _ _ := by rw [map_add, star_add, add_mul, map_add]
  smul_left := by simp [smul_mul_assoc]

noncomputable instance : SeminormedAddCommGroup f.PreGNS :=
  InnerProductSpace.Core.toSeminormedAddCommGroup (c := f.preGNSpreInnerProdSpace)
noncomputable instance : InnerProductSpace ℂ f.PreGNS :=
  InnerProductSpace.ofCore f.preGNSpreInnerProdSpace

lemma preGNS_inner_def (a b : f.PreGNS) :
    ⟪a, b⟫_ℂ = f (star (f.ofPreGNS a) * f.ofPreGNS b) := rfl

lemma preGNS_norm_def (a : f.PreGNS) :
    ‖a‖ = √(f (star (f.ofPreGNS a) * f.ofPreGNS a)).re := rfl

lemma preGNS_norm_sq (a : f.PreGNS) :
    ‖a‖ ^ 2 = f (star (f.ofPreGNS a) * f.ofPreGNS a) := by
  have : 0 ≤ f (star (f.ofPreGNS a) * f.ofPreGNS a) := f.map_nonneg (star_mul_self_nonneg _)
  simp [preGNS_norm_def, ← ofReal_pow, Real.sq_sqrt this.1, conj_eq_iff_re.mp this.star_eq]

lemma preGNS_norm_sq_re (a : f.PreGNS) :
    ‖a‖ ^ 2 = re (f (star (f.ofPreGNS a) * f.ofPreGNS a)) := by
  simp [f.preGNS_norm_def, Real.sq_sqrt (f.map_nonneg (star_mul_self_nonneg (f.ofPreGNS a))).1]

lemma preGNS_norm_def' (f : A →ₚ[ℂ] ℂ) (a : f.PreGNS) :
    ‖a‖ = √‖f (star (f.ofPreGNS a) * f.ofPreGNS a)‖ := by
  rw [← sq_eq_sq₀ (by positivity) (by positivity), ← Complex.ofReal_inj]
  simp [preGNS_norm_sq, ← Complex.eq_coe_norm_of_nonneg, map_nonneg]

variable {F : Type*} [FunLike F A ℂ] [LinearMapClass F ℂ A ℂ] [OrderHomClass F A ℂ]

/-- The *Cauchy--Schwarz* lemma for positive linear functionals on a non-unital
star-ordered `ℂ`-algebra. -/
lemma norm_map_star_mul_le (f : F) (x y : A) :
    ‖f (star x * y)‖ ≤ √‖f (star x * x)‖ * √‖f (star y * y)‖ := by
  simpa [preGNS_inner_def, preGNS_norm_def'] using!
    norm_inner_le_norm ((PositiveLinearMap.ofClass f).toPreGNS x)
      ((PositiveLinearMap.ofClass f).toPreGNS y)

alias cauchy_schwarz_star_mul := norm_map_star_mul_le

lemma norm_map_star_mul_sq_le (f : F) (x y : A) :
    ‖f (star x * y)‖ ^ 2 ≤ ‖f (star x * x)‖ * ‖f (star y * y)‖ := by
  grw [norm_map_star_mul_le, mul_pow]; simp

/-- The *Cauchy--Schwarz* lemma for positive linear functionals on a non-unital
star-ordered `ℂ`-algebra. -/
lemma norm_map_mul_star_le (f : F) (x y : A) :
    ‖f (x * star y)‖ ≤ √‖f (x * star x)‖ * √‖f (y * star y)‖ := by
  simpa using cauchy_schwarz_star_mul f (star x) (star y)

alias cauchy_schwarz_mul_star := norm_map_mul_star_le

lemma norm_map_mul_star_sq_le (f : F) (x y : A) :
    ‖f (x * star y)‖ ^ 2 ≤ ‖f (x * star x)‖ * ‖f (y * star y)‖ := by
  grw [norm_map_mul_star_le, mul_pow]; simp

end PreGNS

variable [NonUnitalCStarAlgebra A] [PartialOrder A] [StarOrderedRing A] (f : A →ₚ[ℂ] ℂ)

/--
The Hilbert space constructed from a positive linear functional on a C⋆-algebra.
-/
abbrev GNS := UniformSpace.Completion f.PreGNS

end PositiveLinearMap
