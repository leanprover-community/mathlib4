/-
Copyright (c) 2026 Wenrong Zou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Wenrong Zou
-/
module

public import Mathlib.Algebra.WithConv
public import Mathlib.Topology.MetricSpace.Basic

/-!
# Topological, uniform and metric structures on `WithConv`

We transfer the topology, uniform structure and (pseudo)metric of `A` to the type synonym
`WithConv A`.
-/

@[expose] public section

namespace WithConv

variable {A : Type*}

/-! ### Topology -/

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

/-! ### Uniform structure -/

section Uniform

variable [UniformSpace A]

instance : UniformSpace (WithConv A) := .comap ofConv ‹_›

theorem isUniformInducing_ofConv : IsUniformInducing (@ofConv A) :=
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
