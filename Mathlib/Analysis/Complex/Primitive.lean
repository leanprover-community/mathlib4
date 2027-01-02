/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.AlgebraicTopology.FundamentalGroupoid.SimplyConnected
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.Complex.Basic

import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.PoincareLemma

/-!
# Primitives of holomorphic functions

In this file we prove that a holomorphic function `f`
on an open simply connected domain in `ℂ` has a primitive,
see `IsSimplyConnected.exists_forall_hasDerivAt`.
We can also prescribe the value of the primitive at a point,
see `IsSimplyConnected.exists_eq_forall_hasDerivAt`.

This is a corollary of Poincaré lemma for 1-forms on open simply connected sets,
see `IsSimplyConnected.exists_forall_hasFDerivAt_of_fderiv_symmetric`,
applied to the 1-form `f(z) dz`, which is closed because `f` is complex differentiable.
-/

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℂ E] [CompleteSpace E]

/-- A holomorphic function on an open simply connected domain in `ℂ` has a primitive. -/
public theorem IsSimplyConnected.exists_forall_hasDerivAt {U : Set ℂ} {f : ℂ → E}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) :
    ∃ g : ℂ → E, ∀ z ∈ U, HasDerivAt g (f z) z := by
  have hω (z) (hz : z ∈ U) : HasFDerivAt (fun w ↦ ContinuousLinearMap.toSpanSingleton ℂ (f w))
      ((ContinuousLinearMap.toSpanSingleton ℂ
        (ContinuousLinearMap.toSpanSingleton ℂ (deriv f z))).restrictScalars ℝ) z :=
    (StrongDual.smulRightL ℂ ℂ E 1).hasFDerivAt.comp_hasDerivAt z
      (hf.differentiableAt (hUo.mem_nhds hz)).hasDerivAt |>.hasFDerivAt.restrictScalars ℝ
  refine hUc.exists_forall_hasFDerivAt_of_fderiv_symmetric hUo
    (fun z hz ↦ (hω z hz).differentiableAt.differentiableWithinAt) fun z hz v w ↦ ?_
  rw [(hω z hz).fderiv]
  simpa using smul_comm ..

/-- A holomorphic function on an open simply connected domain in `ℂ` has a primitive
that takes a given value `y₀` at a given point `z₀`. -/
public theorem IsSimplyConnected.exists_eq_forall_hasDerivAt {U : Set ℂ} {f : ℂ → E}
    (hUc : IsSimplyConnected U) (hUo : IsOpen U) (hf : DifferentiableOn ℂ f U) (z₀ : ℂ) (y₀ : E) :
    ∃ g : ℂ → E, g z₀ = y₀ ∧ ∀ z ∈ U, HasDerivAt g (f z) z := by
  rcases hUc.exists_forall_hasDerivAt hUo hf with ⟨g, hg⟩
  exact ⟨fun z ↦ g z - g z₀ + y₀, by simp, fun z hz ↦ ((hg z hz).sub_const _).add_const _⟩
