/-
Copyright (c) 2026 Jireh Loreaux. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jireh Loreaux
-/
module

public import Mathlib.Algebra.Star.Symmetric
public import Mathlib.Analysis.CStarAlgebra.Unitization

import Mathlib.Analysis.CStarAlgebra.SelfAdjointSpectrum

/-! # Complex C⋆-algebras are symmetric

A C⋆-algebra over `𝕜` (either `ℝ` or `ℂ`) is a Banach ⋆-`𝕜`-algebra with the C⋆-property that is,
in addition, symmetric, meaning that `star a * a` is quasiregular for all `a` (i.e.,
`1 + star a * a` is invertible in the unitization for all `a : A`). Equivalently, symmetry means
that the `ℝ`-(quasi)spectrum of `star a * a` is nonnegative for all `a : A`.

Symmetry is necessary to guarantee this property in general: if one equips `ℂ` with the trivial
`star` operation and the usual norm, then `ℂ` is a Banach ⋆-`ℝ`-algebra with `1 + star I * I = 0`
which is not invertible. However, it has long been known that this can fail only for algebras over
`ℝ`, not `ℂ`. In this file, we prove this fact, namely, that a non-unital Banach ⋆-`ℂ`-algebra
with the C⋆-property is symmetric.

## Implementation notes

The usual proof of this fact uses the continuous functional calculus for self-adjoint elements in a
C⋆-algebra. However, the continuous functional calculus is established for C⋆-algebras, which
implicitly assume the algebra is symmetric, which would be circular. On paper, this is not a
problem, because one can construct the continuous functional calculus for complex C⋆-algebras
*without* assuming symmetry. In Lean, we have no such luxury if we want to define our objects
generically in the type variable `𝕜`. Consequently, in this file we establish a more direct proof.
Under the hood it is essentially an application of the continuous functional calculus and the
spectral mapping theorem, but by careful choices, we have used only elementary algebra to effect
the proof.

## General proof technique

To show that `1 + star a * a` is invertible, we multiply `a` by a function of `star a * a`: for
`c := a * f (star a * a)` we have `star c * c = p (star a * a)`, where `p x := x * f x ^ 2`. Since
`star c * c + c * star c = 2 * (ℜ c) ^ 2 + 2 * (ℑ c) ^ 2` is nonnegative, an upper bound `p ≤ r`
forces the spectrum of `star c * c` to lie in `[-r, r]`. Hence, if `p (-1) < -r`, then `-1` is not
in the spectrum of `star a * a`. We take `f x := (1 - x) / (1 + x ^ 2)`, for which `p ≤ 1 / 8` and
`p (-1) = -1`. This makes sense without a functional calculus because `1 + (star a * a) ^ 2` is
always invertible.

-/

public section

open scoped ComplexStarModule

namespace CStarRing

section Unital

variable {A : Type*} [NormedRing A] [StarRing A] [CStarRing A] [CompleteSpace A] [NormedAlgebra ℂ A]
  [StarModule ℂ A]

open IsSelfAdjoint in
private lemma isUnit_algebraMap_add_sq (x y z : selfAdjoint A) {r : ℝ} (hr : 0 < r) :
    IsUnit (algebraMap ℝ A r + (x ^ 2 + y ^ 2 + z ^ 2)) := by
  suffices -r ∉ spectrum ℝ (x ^ 2 + y ^ 2 + z ^ 2 : A) by
    simpa [spectrum.notMem_iff, ← neg_add', -neg_add_rev]
  have key : SpectrumRestricts (x ^ 2 + y ^ 2 + z ^ 2 : A) ⇑ContinuousMap.realToNNReal := by
    apply_rules [SpectrumRestricts.nnreal_add, sq_spectrumRestricts, add, pow] <;> simp
  have := SpectrumRestricts.nnreal_iff.mp key (-r)
  grind

/-- A (unital) Banach ⋆-`ℂ`-algebra with the C⋆-property is symmetric, i.e., `1 + star a * a` is
invertible for all `a`. This lemma is private because we use it to establish the same result
for non-unital algebras below by passing to the unitization. -/
private lemma isUnit_one_add_star_mul_self {a : A} : IsUnit (1 + star a * a : A) := by
  /- `b := star a * a` is selfadjoint, and by the previous lemma `u := 1 + b²` is invertible.
  In addition, `u` and `u⁻¹` are selfadjoint and commute with `b`. -/
  lift star a * a to selfAdjoint A using (.star_mul_self _) with b hb
  lift (1 + b ^ 2 : A) to Aˣ using by simpa using isUnit_algebraMap_add_sq b 0 0 one_pos with u hub
  have hu : star (↑u⁻¹ : A) = u⁻¹ := by simp [hub, ← Units.coe_star_inv]
  have hub' : Commute (↑u⁻¹ : A) b := by simp [hub]
  have hu' : (1 + b ^ 2 : A) * ↑u⁻¹ = 1 := hub ▸ u.mul_inv
  /- Let `v := b * u⁻¹` and `c := a * (1 - b) * u⁻¹`. Without the factor `1 - b`, we would have
  `star c * c = f b` with `f x := x / (1 + x²)²`, which is odd, so it treats `1` and `-1` alike.
  The factor `1 - b` kills the contribution at `1` but not at `-1`. Moreover, since
  `(1 - b)² = u - 2 * b`, we get `star c * c = v * (1 - 2 * v) = v - 2 * v²`. -/
  let c := a * (1 - b) * ↑u⁻¹
  have hc : star c * c = b * ↑u⁻¹ - 2 * (b * ↑u⁻¹) ^ 2 := by
    simp only [c, star_mul, star_sub, star_one, selfAdjoint.star_val_eq, hu]
    linear_combination (norm := noncomm_ring)
      ↑u⁻¹ * b * hu' + hub'.eq - 2 * hub'.eq * b * ↑u⁻¹ - ↑u⁻¹ * (1 - b) * hb * (1 - b) * ↑u⁻¹
  /- Since `star c * c + c * star c = 2 * (ℜ c)² + 2 * (ℑ c)²`, we find that
  `8 * (1 + c * star c) = 7 + (4 * ℜ c)² + (4 * ℑ c)² + (4 * v - 1)²`,
  which is invertible by the previous lemma. We call this unit `w`. -/
  obtain ⟨w, hw⟩ := isUnit_algebraMap_add_sq (4 • ℜ c) (4 • ℑ c)
    (4 • ⟨(b * ↑u⁻¹ : A), by simp [selfAdjoint.mem_iff, hu, hub'.eq]⟩ - 1) (r := 7) (by norm_num)
  replace hw : 8 * (1 + c * star c) * ↑w⁻¹ = 1 := by
    simp only [selfAdjoint.val_smul, AddSubgroup.coe_sub, selfAdjoint.val_one, map_ofNat] at hw
    linear_combination (norm := noncomm_ring)
      w.mul_inv - hw * ↑w⁻¹ + 8 * star_mul_self_add_self_mul_star c * ↑w⁻¹ - 8 * hc * ↑w⁻¹
  /- Hence `1 + star c * c` is also invertible, with inverse `1 - 8 * star c * w⁻¹ * c`. Moreover,
  `1 + star c * c = (1 + 2 * v) * (1 - v) = (1 + b)² * u⁻¹ * (1 - v)`,
  so `1 + b` has a right inverse. As `1 + b` is selfadjoint, it has a left inverse too. -/
  have key : (1 + b) * ((1 + b) * ↑u⁻¹ * (1 - b * ↑u⁻¹) * (1 - 8 * star c * ↑w⁻¹ * c)) = 1 := by
    linear_combination (norm := noncomm_ring)
      (hu' * (1 - b * ↑u⁻¹) - hc) * (1 - 8 * star c * ↑w⁻¹ * c) - star c * hw * c
  exact isUnit_iff_exists_and_exists.mpr ⟨⟨_, key⟩, _, by simpa using congr(star $key)⟩

end Unital

/-- A (possibly non-unital) Banach ⋆-`ℂ`-algebra with the C⋆-property is symmetric, i.e.,
`1 + star a * a` is invertible in the unitization for all `a`. -/
instance (priority := 100) isSymmetricStarRing {A : Type*} [NonUnitalNormedRing A] [StarRing A]
    [CStarRing A] [CompleteSpace A] [NormedSpace ℂ A] [IsScalarTower ℂ A A] [SMulCommClass ℂ A A]
    [StarModule ℂ A] : IsSymmetricStarRing A where
  isQuasiregular_star_mul_self a := by
    rw [isQuasiregular_iff_isUnit' ℂ, Unitization.inr_mul, Unitization.inr_star]
    exact isUnit_one_add_star_mul_self

end CStarRing
