/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.WithConv
public import Mathlib.Topology.Algebra.Module.Equiv.Basic
public import Mathlib.Topology.MetricSpace.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Topological, uniform and metric structures on `WithConv`

We transfer the topology, uniform structure and (pseudo)metric of `A` to the type synonym
`WithConv A`.
-/

public section

namespace WithConv

variable {R A : Type*}

/-! ### Topology -/

section Topology

variable [TopologicalSpace A]

instance : TopologicalSpace (WithConv A) := .induced ofConv ‹_›

@[fun_prop]
theorem continuous_ofConv : Continuous (ofConv (A := A)) :=
  continuous_induced_dom

@[fun_prop]
theorem continuous_toConv : Continuous (toConv (A := A)) :=
  continuous_induced_rng.2 continuous_id

variable (A) in
/-- `WithConv.ofConv` and `WithConv.toConv` as a homeomorphism. -/
@[expose, simps! apply symm_apply]
protected def homeomorph : WithConv A ≃ₜ A where
  __ := WithConv.equiv A

variable (R A) in
/-- `WithConv.ofConv` and `WithConv.toConv` as a continuous linear equivalence. -/
@[expose, simps! apply symm_apply]
protected def continuousLinearEquiv [Semiring R] [AddCommMonoid A] [Module R A] :
    WithConv A ≃L[R] A where
  __ := WithConv.linearEquiv R A

@[simp]
theorem toLinearEquiv_continuousLinearEquiv [Semiring R] [AddCommMonoid A] [Module R A] :
    (WithConv.continuousLinearEquiv R A).toLinearEquiv = WithConv.linearEquiv R A :=
  rfl

@[simp]
theorem toHomeomorph_continuousLinearEquiv [Semiring R] [AddCommMonoid A] [Module R A] :
    (WithConv.continuousLinearEquiv R A).toHomeomorph = WithConv.homeomorph A :=
  rfl

end Topology

/-! ### Uniform structure -/

section Uniform

variable [UniformSpace A]

instance : UniformSpace (WithConv A) := .comap ofConv ‹_›

theorem isUniformInducing_ofConv : IsUniformInducing (ofConv (A := A)) :=
  ⟨rfl⟩

instance [CompleteSpace A] : CompleteSpace (WithConv A) :=
  (isUniformInducing_ofConv.completeSpace_congr ofConv_surjective).2 ‹_›

end Uniform

/-! ### Metric -/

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

end WithConv
