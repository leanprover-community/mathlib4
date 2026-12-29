module

import Mathlib.Topology.VectorBundle.Hom

/-!
# The topology on the total space of a fiber bundle

We test that the topology derived from a `FiberBundle` instance unfolds to the topology of the
prebundle that was used to define this instance, at instance transparency.
-/

open Bundle Topology

section FiberBundleCore

variable {ι B F : Type*} [TopologicalSpace B] [TopologicalSpace F] (Z : FiberBundleCore ι B F)

example : (inferInstance : TopologicalSpace Z.TotalSpace) =
    Z.toFiberPrebundle.totalSpaceTopology := by
  with_reducible_and_instances rfl

end FiberBundleCore

section Hom

variable {𝕜 B F₁ F₂ : Type*} [NontriviallyNormedField 𝕜] [TopologicalSpace B]
  [NormedAddCommGroup F₁] [NormedSpace 𝕜 F₁] {E₁ : B → Type*}
  [∀ x, AddCommGroup (E₁ x)] [∀ x, Module 𝕜 (E₁ x)] [∀ x, TopologicalSpace (E₁ x)]
  [FiberBundle F₁ E₁] [VectorBundle 𝕜 F₁ E₁]
  [NormedAddCommGroup F₂] [NormedSpace 𝕜 F₂] {E₂ : B → Type*}
  [∀ x, AddCommGroup (E₂ x)] [∀ x, Module 𝕜 (E₂ x)] [∀ x, TopologicalSpace (E₂ x)]
  [FiberBundle F₂ E₂] [VectorBundle 𝕜 F₂ E₂]
  [∀ x, IsTopologicalAddGroup (E₂ x)] [∀ x, ContinuousSMul 𝕜 (E₂ x)]

example : (inferInstance : TopologicalSpace
      (TotalSpace (F₁ →L[𝕜] F₂) (fun x ↦ E₁ x →L[𝕜] E₂ x))) =
    (ContinuousLinearMap.vectorPrebundle (.id 𝕜) F₁ E₁ F₂ E₂).totalSpaceTopology := by
  with_reducible_and_instances rfl

end Hom
