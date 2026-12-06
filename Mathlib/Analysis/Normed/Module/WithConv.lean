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

/-! ### Norm -/

section Norm

variable [Norm A]

instance : Norm (WithConv A) where norm x := ‖ofConv x‖

@[simp]
theorem norm_ofConv (x : WithConv A) : ‖ofConv x‖ = ‖x‖ :=
  rfl

@[simp]
theorem norm_toConv (x : A) : ‖toConv x‖ = ‖x‖ :=
  rfl

end Norm

section NNNorm

variable [NNNorm A]

instance : NNNorm (WithConv A) where nnNorm x := ‖ofConv x‖₊

@[simp]
theorem nnNorm_ofConv (x : WithConv A) : ‖ofConv x‖₊ = ‖x‖₊ :=
  rfl

@[simp]
theorem nnNorm_toConv (x : A) : ‖toConv x‖₊ = ‖x‖₊ :=
  rfl

end NNNorm

instance [SeminormedAddCommGroup A] : SeminormedAddCommGroup (WithConv A) :=
  SeminormedAddCommGroup.induced _ _
    { toFun := ofConv, map_zero' := rfl, map_add' := fun _ _ ↦ rfl : WithConv A →+ A }

instance [NormedAddCommGroup A] : NormedAddCommGroup (WithConv A) :=
  NormedAddCommGroup.induced _ _
    { toFun := ofConv, map_zero' := rfl, map_add' := fun _ _ ↦ rfl : WithConv A →+ A }
    ofConv_injective

instance [NormedField 𝕜] [SeminormedAddCommGroup A] [NormedSpace 𝕜 A] :
    NormedSpace 𝕜 (WithConv A) where
  norm_smul_le c x := norm_smul_le c (ofConv x)

variable (𝕜 A) in
/-- `WithConv.ofConv` and `WithConv.toConv` as a linear isometry equivalence. -/
@[simps! apply symm_apply]
protected def linearIsometryEquiv [Semiring 𝕜] [SeminormedAddCommGroup A] [Module 𝕜 A] :
    WithConv A ≃ₗᵢ[𝕜] A where
  __ := WithConv.linearEquiv 𝕜 A
  norm_map' _ := rfl

@[simp]
theorem toLinearEquiv_linearIsometryEquiv [Semiring 𝕜] [SeminormedAddCommGroup A] [Module 𝕜 A] :
    (WithConv.linearIsometryEquiv 𝕜 A).toLinearEquiv = WithConv.linearEquiv 𝕜 A :=
  rfl

@[simp]
theorem toContinuousLinearEquiv_linearIsometryEquiv [Semiring 𝕜] [SeminormedAddCommGroup A]
    [Module 𝕜 A] :
    (WithConv.linearIsometryEquiv 𝕜 A).toContinuousLinearEquiv =
      WithConv.continuousLinearEquiv 𝕜 A :=
  rfl

end WithConv
