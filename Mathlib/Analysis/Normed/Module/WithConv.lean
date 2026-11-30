/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.WithConv
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Analysis.Normed.Operator.LinearIsometry

/-!
# Topological and normed structures on `WithConv`

We transfer the topology, uniform structure, metric and norm of `A` to the type synonym
`WithConv A`, so that a convolution product on a normed space.
-/

@[expose] public section

namespace WithConv

variable {𝕜 A : Type*}

/-! ### Topology and uniform structure -/

section Topology

variable [TopologicalSpace A]

instance : TopologicalSpace (WithConv A) := .induced ofConv ‹_›

@[fun_prop]
theorem continuous_ofConv : Continuous (@ofConv A) :=
  continuous_induced_dom

@[fun_prop]
theorem continuous_toConv : Continuous (@toConv A) :=
  continuous_induced_rng.2 continuous_id

variable (A) in
/-- `WithConv.ofConv` and `WithConv.toConv` as a homeomorphism. -/
@[simps!]
protected def homeomorph : WithConv A ≃ₜ A where
  __ := WithConv.equiv A
  continuous_toFun := continuous_ofConv
  continuous_invFun := continuous_toConv

end Topology

section Uniform

variable [UniformSpace A]

instance : UniformSpace (WithConv A) := .comap ofConv ‹_›

theorem isUniformInducing_ofConv : IsUniformInducing (@ofConv A) :=
  ⟨rfl⟩

instance [CompleteSpace A] : CompleteSpace (WithConv A) :=
  (isUniformInducing_ofConv.completeSpace_congr ofConv_surjective).2 ‹_›

end Uniform

section Metric

instance [PseudoMetricSpace A] : PseudoMetricSpace (WithConv A) :=
  fast_instance% .induced ofConv ‹_›

instance [MetricSpace A] : MetricSpace (WithConv A) :=
  fast_instance% .induced ofConv ofConv_injective ‹_›

@[simp]
theorem dist_ofConv [PseudoMetricSpace A] (x y : WithConv A) :
    dist (ofConv x) (ofConv y) = dist x y :=
  rfl

@[simp]
theorem dist_toConv [PseudoMetricSpace A] (x y : A) : dist (toConv x) (toConv y) = dist x y :=
  rfl

end Metric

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
def linearIsometryEquiv [Semiring 𝕜] [SeminormedAddCommGroup A] [Module 𝕜 A] :
    WithConv A ≃ₗᵢ[𝕜] A where
  __ := WithConv.linearEquiv 𝕜 A
  norm_map' _ := rfl

@[simp]
theorem linearIsometryEquiv_apply [Semiring 𝕜] [SeminormedAddCommGroup A] [Module 𝕜 A]
    (x : WithConv A) : WithConv.linearIsometryEquiv 𝕜 A x = ofConv x :=
  rfl

@[simp]
theorem linearIsometryEquiv_symm_apply [Semiring 𝕜] [SeminormedAddCommGroup A] [Module 𝕜 A]
    (x : A) : (WithConv.linearIsometryEquiv 𝕜 A).symm x = toConv x :=
  rfl

end WithConv
