/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry
public import Mathlib.Topology.Algebra.WithConv

/-!
# Normed structures on `WithConv`

We transfer the norm, the normed group structure and the normed space structure of `A` to the
type synonym `WithConv A`, so that a convolution product on a normed space can be expressed as a
normed ring structure on `WithConv A`.

-/

@[expose] public section

namespace WithConv

variable {𝕜 A : Type*}

instance [SeminormedAddCommGroup A] : SeminormedAddCommGroup (WithConv A) where
  __ := instPseudoMetricSpace
  norm x := ‖ofConv x‖
  dist_eq _ _ := dist_eq_norm_neg_add _ _

@[simp]
lemma norm_ofConv [SeminormedAddCommGroup A] (x : WithConv A) : ‖WithConv.ofConv x‖ = ‖x‖ := rfl

@[simp]
lemma norm_toConv [SeminormedAddCommGroup A] (x : A) : ‖WithConv.toConv x‖ = ‖x‖ := rfl

@[simp]
lemma nnNorm_ofConv [SeminormedAddCommGroup A] (x : WithConv A) : ‖ofConv x‖₊ = ‖x‖₊ := rfl

@[simp]
lemma nnNorm_toConv [SeminormedAddCommGroup A] (x : A) : ‖toConv x‖₊ = ‖x‖₊ := rfl

instance [NormedAddCommGroup A] : NormedAddCommGroup (WithConv A) where
  __ := instMetricSpace
  __ := WithConv.instSeminormedAddCommGroup

instance [NormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] :
    NormedSpace 𝕜 (WithConv A) where
  norm_smul_le c x := norm_smul_le c (ofConv x)

variable (𝕜 A) [Semiring 𝕜] [SeminormedAddCommGroup A] [Module 𝕜 A]

/-- `WithConv.ofConv` and `WithConv.toConv` as a linear isometry equivalence. -/
@[simps! apply symm_apply]
protected def linearIsometryEquiv :
    WithConv A ≃ₗᵢ[𝕜] A where
  __ := WithConv.linearEquiv 𝕜 A
  norm_map' _ := rfl

@[simp]
theorem toLinearEquiv_linearIsometryEquiv :
    (WithConv.linearIsometryEquiv 𝕜 A).toLinearEquiv = WithConv.linearEquiv 𝕜 A :=
  rfl

@[simp]
theorem toContinuousLinearEquiv_linearIsometryEquiv :
    (WithConv.linearIsometryEquiv 𝕜 A).toContinuousLinearEquiv =
      WithConv.continuousLinearEquiv 𝕜 A :=
  rfl

end WithConv
