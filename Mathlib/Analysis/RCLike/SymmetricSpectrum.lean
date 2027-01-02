/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Star.Symmetric
public import Mathlib.Analysis.RCLike.Basic
public import Mathlib.LinearAlgebra.Complex.Module
public import Mathlib.RingTheory.TensorProduct.Basic

import Mathlib.FieldTheory.IsAlgClosed.Spectrum

/-! # Selfadjoint elements in symmetric star rings have real spectrum

If `A` is a symmetric star algebra over `𝕜` (either `ℝ` or `ℂ`), and `a : A` is selfadjoint,
then `a` has real spectrum (or real quasispectrum if `A` is non-unital). This is nontrivial to
interpret when `𝕜 := ℝ` because in that case `A` is not a `ℂ`-algebra. When `𝕜 := ℝ`, what we
mean is rather that `(1 : ℂ) ⊗ₜ[ℝ] a` (i.e., `a` viewed as an element of the complexification) has
real (quasi)spectrum.
-/

public section

namespace IsSelfAdjoint

open Complex Polynomial
open scoped TensorProduct

section map

variable {𝕜 F A B : Type*} [RCLike 𝕜] [Algebra 𝕜 ℂ] [IsScalarTower ℝ 𝕜 ℂ]
  [NonUnitalRing A] [Star A] [StarRing A] [IsSymmetricStarRing A] [Module 𝕜 A] [StarModule 𝕜 A]

/- If `a` is a selfadjoint element of a symmetric star `𝕜`-algebra `A`, and `f : A → B` is a
non-unital `𝕜`-algebra homomorphism into a unital `ℂ`-algebra `B`, then the `ℂ`-spectrum of `f a`
is real.

The incorporation of the algebra homomorphism `f` may seem like fruitless generalization, but this
is far from true. The advantage is that we can choose `f` to be the identity to get the result over
`ℂ`, or else choose `f` to be the inclusion `a ↦ 1 ⊗ₜ[𝕜] a : A → ℂ ⊗[𝕜] A` to get the result over
`ℝ`. This is crucial because, even though `1 ⊗ₜ[𝕜] a` is selfadjoint when `a` itself is,
`ℂ ⊗[𝕜] A` need not necessarily be a symmetric star ring when `A` is, unless `A` is a real
C⋆-algebra. -/
theorem spectrumRestricts_map [Ring B] [Algebra ℂ B] [Module 𝕜 B] [IsScalarTower 𝕜 ℂ B]
    [FunLike F A B] [NonUnitalAlgHomClass F 𝕜 A B] (f : F) {a : A} (ha : IsSelfAdjoint a) :
    SpectrumRestricts (f a) re := by
  refine .of_rightInvOn ofReal_re fun z hz ↦ ?_
  suffices z.im = 0 from Complex.ext rfl this.symm
  by_contra him
  /- Since `z` is not real, there is a real polynomial `p` with `p 0 = 0` for which `p z = I`. -/
  obtain ⟨x, y, hxy⟩ : ∃ x y : ℝ, x * z + y * z ^ 2 = I := by
    have hz₀ : z.re ^ 2 + z.im ^ 2 ≠ 0 := by positivity
    refine ⟨(z.im ^ 2 - z.re ^ 2) / (z.im * (z.re ^ 2 + z.im ^ 2)),
      z.re / (z.im * (z.re ^ 2 + z.im ^ 2)), Complex.ext ?_ ?_⟩
    all_goals
      simp [-ofReal_div, sq z]
      field_simp
      ring
  -- `b = p a` is selfadjoint because `p` has real coefficients and `a` is selfadjoint.
  let b : A := (x : 𝕜) • a + (y : 𝕜) • (a * a)
  have hb : IsSelfAdjoint b := by
    aesop (add safe apply IsSelfAdjoint.of_commute) (rule_sets := [CStarAlgebra])
  have hsmul (r : ℝ) (x : B) : (r : 𝕜) • x = (r : ℂ) • x := by
    simpa using congr($(IsScalarTower.algebraMap_apply ℝ 𝕜 ℂ r) • x).symm
  /- Since `b * b` is quasiregular, `1 + f (b * b)` is invertible so is suffices to show
  `-1 ∈ spectrum ℂ (f (b * b))`. -/
  suffices -1 ∈ spectrum ℂ (f (b * b)) by
    apply spectrum.mem_iff.mp this
    simpa [neg_add_eq_sub] using (hb.isQuasiregular_mul_self.map f).isUnit_one_add.neg
  /- `-1 = (p z) ^ 2` is in the spectrum of `(p (f a)) ^ 2 = f (b * b)` by spectral mapping. -/
  let p : ℂ[X] := C (x : ℂ) * X + C (y : ℂ) * X ^ 2
  convert spectrum.subset_polynomial_aeval (f a) (p ^ 2) ⟨z, hz, rfl⟩
  · simp [p, b, sq, hsmul, ← Algebra.smul_def]
  · simp [p, hxy]

theorem quasispectrumRestricts_map [NonUnitalRing B] [Module ℂ B] [IsScalarTower ℂ B B]
    [SMulCommClass ℂ B B] [Module 𝕜 B] [IsScalarTower 𝕜 ℂ B] [FunLike F A B]
    [NonUnitalAlgHomClass F 𝕜 A B] (f : F) {a : A} (ha : IsSelfAdjoint a) :
    QuasispectrumRestricts (f a) re :=
  (quasispectrumRestricts_iff_spectrumRestricts_inr ℂ).mpr <| spectrumRestricts_map
    (((Unitization.inrNonUnitalAlgHom ℂ B).restrictScalars 𝕜).comp (f : A →ₙₐ[𝕜] B)) ha

end map

/-- The `ℂ`-quasispectrum of a selfadjoint element `a` of a non-unital symmetric star `ℂ`-algebra
`A` is real.

This version assumes the algebra is a symmetric star ring, as opposed to
`IsSelfAdjoint.quasispectrumRestricts` which assumes it possesses a continuous functional
calculus. -/
theorem quasispectrumRestricts' {A : Type*} [NonUnitalRing A] [Star A] [StarRing A]
    [IsSymmetricStarRing A] [Module ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarModule ℝ A] {a : A}
    (ha : IsSelfAdjoint a) : QuasispectrumRestricts a re :=
  quasispectrumRestricts_map (NonUnitalAlgHom.id ℝ A) ha

/-- The `ℂ`-spectrum of a selfadjoint element `a` of a symmetric star `ℂ`-algebra `A` is real.

This version assumes the algebra is a symmetric star ring, as opposed to
`IsSelfAdjoint.spectrumRestricts` which assumes it possesses a continuous functional calculus. -/
theorem spectrumRestricts' {A : Type*} [Ring A] [Star A] [StarRing A] [IsSymmetricStarRing A]
    [Algebra ℂ A] [StarModule ℝ A] {a : A} (ha : IsSelfAdjoint a) : SpectrumRestricts a re :=
  quasispectrumRestricts' ha

/- `quasispectrumRestricts_one_tmul` and `spectrumRestricts_one_tmul` could be generalized to
`(1 : ℂ) ⊗ₜ[𝕜] a` if we were to make `RCLike 𝕜` extend `Algebra 𝕜 ℂ`. -/

/-- The `ℂ`-quasispectrum of a selfadjoint element `a` of a non-unital symmetric star `ℝ`-algebra
`A`, viewed as an element in the complexification `ℂ ⊗[ℝ] A`, is real. -/
theorem quasispectrumRestricts_one_tmul {A : Type*} [NonUnitalRing A] [Star A] [StarRing A]
    [IsSymmetricStarRing A] [Module ℝ A] [IsScalarTower ℝ A A] [SMulCommClass ℝ A A]
    [StarModule ℝ A] {a : A} (ha : IsSelfAdjoint a) :
    QuasispectrumRestricts ((1 : ℂ) ⊗ₜ[ℝ] a) re :=
  let f : A →ₙₐ[ℝ] ℂ ⊗[ℝ] A :=
    { TensorProduct.mk ℝ ℂ A 1 with
      map_zero' := TensorProduct.tmul_zero A 1
      map_mul' := by simp }
  quasispectrumRestricts_map f ha

/-- The `ℂ`-spectrum of a selfadjoint element `a` of a symmetric star `ℝ`-algebra
`A`, viewed as an element in the complexification `ℂ ⊗[ℝ] A`, is real. -/
theorem spectrumRestricts_one_tmul {A : Type*} [Ring A] [Star A] [StarRing A]
    [IsSymmetricStarRing A] [Algebra ℝ A] [StarModule ℝ A] {a : A} (ha : IsSelfAdjoint a) :
    SpectrumRestricts ((1 : ℂ) ⊗ₜ[ℝ] a) re :=
  spectrumRestricts_map (Algebra.TensorProduct.includeRight : A →ₐ[ℝ] ℂ ⊗[ℝ] A) ha

end IsSelfAdjoint
