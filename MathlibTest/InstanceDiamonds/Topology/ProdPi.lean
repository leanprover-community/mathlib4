module

import Mathlib.Analysis.Normed.Lp.PiLp

/-! # Product and pi topologies agree with topologies defined by uniform structures and norms

These topologies should agree at instance transparency, including the field
`TopologicalSpace.univSet`. -/

section Topology

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type*} {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

example : (TopologicalSpace.univSet : Set (X × Y)) =
    (TopologicalSpace.univSet : Set X) ×ˢ (TopologicalSpace.univSet : Set Y) := by
  with_reducible_and_instances rfl

example : (TopologicalSpace.univSet : Set (∀ i, A i)) =
    Set.univ.pi fun i ↦ (TopologicalSpace.univSet : Set (A i)) := by
  with_reducible_and_instances rfl

example (p : X → Prop) : (TopologicalSpace.univSet : Set (Subtype p)) =
    Subtype.val ⁻¹' (TopologicalSpace.univSet : Set X) := by
  with_reducible_and_instances rfl

example : (TopologicalSpace.univSet : Set (X × Y)) = Set.univ := by simp
example : (TopologicalSpace.univSet : Set (∀ i, A i)) = Set.univ := by simp

end Topology

section Uniform

variable {X Y : Type*} [UniformSpace X] [UniformSpace Y]
  {ι : Type*} {A : ι → Type*} [∀ i, UniformSpace (A i)]

example : (instUniformSpaceProd : UniformSpace (X × Y)).toTopologicalSpace =
    instTopologicalSpaceProd := by
  with_reducible_and_instances rfl

example : (Pi.uniformSpace A).toTopologicalSpace = Pi.topologicalSpace := by
  with_reducible_and_instances rfl

example (p : X → Prop) : (instUniformSpaceSubtype : UniformSpace (Subtype p)).toTopologicalSpace =
    instTopologicalSpaceSubtype := by
  with_reducible_and_instances rfl

end Uniform

section Metric

variable {X Y : Type*} [PseudoMetricSpace X] [PseudoMetricSpace Y]
  {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, PseudoMetricSpace (A i)]

example : (inferInstance : PseudoMetricSpace (X × Y)).toUniformSpace.toTopologicalSpace =
    instTopologicalSpaceProd := by
  with_reducible_and_instances rfl

example : (inferInstance : PseudoMetricSpace (∀ i, A i)).toUniformSpace.toTopologicalSpace =
    Pi.topologicalSpace := by
  with_reducible_and_instances rfl

end Metric

section Normed

variable {E F : Type*} [NormedAddCommGroup E] [NormedAddCommGroup F]
  {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)]

/-- The topology defined by the norm. -/
abbrev normTopology (E : Type*) [i : NormedAddCommGroup E] : TopologicalSpace E :=
  i.toMetricSpace.toPseudoMetricSpace.toUniformSpace.toTopologicalSpace

example : normTopology (E × F) = instTopologicalSpaceProd := by with_reducible_and_instances rfl

example : normTopology (∀ i, A i) = Pi.topologicalSpace := by with_reducible_and_instances rfl

example : (normTopology (E × F)).univSet =
    (normTopology E).univSet ×ˢ (normTopology F).univSet := by
  with_reducible_and_instances rfl

example : (normTopology (∀ i, A i)).univSet =
    Set.univ.pi fun i ↦ (normTopology (A i)).univSet := by
  with_reducible_and_instances rfl

example (p : ENNReal) [Fact (1 ≤ p)] :
    normTopology (PiLp p A) = Pi.topologicalSpace.induced WithLp.ofLp := by
  with_reducible_and_instances rfl

end Normed

section NormedRing

variable {R S : Type*} [NormedCommRing R] [NormedCommRing S] {ι : Type*} [Fintype ι]

example : (inferInstance : NormedCommRing (R × S)).toMetricSpace.toUniformSpace.toTopologicalSpace =
    instTopologicalSpaceProd := by
  with_reducible_and_instances rfl

example : (inferInstance : NormedCommRing (ι → R)).toMetricSpace.toUniformSpace.toTopologicalSpace =
    Pi.topologicalSpace := by
  with_reducible_and_instances rfl

end NormedRing
