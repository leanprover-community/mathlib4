/-
Copyright (c) 2023 David Loeffler. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Loeffler
-/
module

public import Mathlib.Analysis.Complex.UpperHalfPlane.Manifold
public import Mathlib.NumberTheory.ModularForms.JacobiTheta.OneVariable

import Mathlib.Geometry.Manifold.MFDeriv.FDeriv

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Manifold differentiability of the Jacobi theta functions

In this file we reformulate differentiability of the Jacobi theta functions `jacobiTheta`,
`jacobiThetaNull₄` and `jacobiThetaNull₂` in terms of manifold differentiability.

## TODO

Prove smoothness (in terms of `Smooth`).
-/

public section

open scoped UpperHalfPlane Manifold

theorem mdifferentiable_jacobiTheta : MDiff (jacobiTheta ∘ (↑) : ℍ → ℂ) :=
  fun τ => (differentiableAt_jacobiTheta τ.coe_im_pos).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

theorem mdifferentiable_jacobiThetaNull₄ : MDiff (jacobiThetaNull₄ ∘ (↑) : ℍ → ℂ) :=
  fun τ => (differentiableAt_jacobiThetaNull₄ τ.coe_im_pos).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe

theorem mdifferentiable_jacobiThetaNull₂ : MDiff (jacobiThetaNull₂ ∘ (↑) : ℍ → ℂ) :=
  fun τ => (differentiableAt_jacobiThetaNull₂ τ.coe_im_pos).mdifferentiableAt.comp τ
    τ.mdifferentiable_coe
