module

import Mathlib.Geometry.Manifold.VectorBundle.Pullback

/-!
# Instances on pullback bundles

The topology on the total space of `(f : B' → B) *ᵖ E` depends on a bundled continuous map `f`.
We test that instance search finds `f` by unification.
-/

open Bundle Topology Manifold ContDiff

section FiberBundle

variable {B B' B'' F : Type*} {E : B → Type*} [TopologicalSpace B] [TopologicalSpace B']
  [TopologicalSpace B''] [TopologicalSpace F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, TopologicalSpace (E x)] [∀ x, Nonempty (E x)] [FiberBundle F E]
  (f : C(B', B)) (g : C(B'', B')) (e : B' ≃ₜ B)

noncomputable example : TopologicalSpace (TotalSpace F (f *ᵖ E)) := inferInstance
noncomputable example : FiberBundle F (f *ᵖ E) := inferInstance
noncomputable example : FiberBundle F (e *ᵖ E) := inferInstance
noncomputable example : FiberBundle F ((f.comp g) *ᵖ E) := inferInstance
noncomputable example : FiberBundle F (g *ᵖ (f *ᵖ E)) := inferInstance
noncomputable example : FiberBundle F ((fun x ↦ f x) *ᵖ E) := inferInstance

example : (Pullback.fiberPrebundle F E f).toFiberBundle = FiberBundle.pullback f := rfl

/-- There is no topology on the pullback under a map that isn't bundled. -/
example : True := by
  have (h : C(B', B)) : TopologicalSpace (TotalSpace F (h *ᵖ E)) := inferInstance
  fail_if_success
    have (h : B' → B) : TopologicalSpace (TotalSpace F (h *ᵖ E)) := inferInstance
  trivial

end FiberBundle

section VectorBundle

variable {𝕜 B B' F EB HB EB' HB' : Type*} {E : B → Type*} {n : ℕ∞ω}
  [NontriviallyNormedField 𝕜] [NormedAddCommGroup EB] [NormedSpace 𝕜 EB] [TopologicalSpace HB]
  [TopologicalSpace B] [ChartedSpace HB B] {IB : ModelWithCorners 𝕜 EB HB}
  [NormedAddCommGroup EB'] [NormedSpace 𝕜 EB'] [TopologicalSpace HB']
  [TopologicalSpace B'] [ChartedSpace HB' B'] {IB' : ModelWithCorners 𝕜 EB' HB'}
  [NormedAddCommGroup F] [NormedSpace 𝕜 F] [TopologicalSpace (TotalSpace F E)]
  [∀ x, AddCommMonoid (E x)] [∀ x, Module 𝕜 (E x)] [∀ x, TopologicalSpace (E x)]
  [FiberBundle F E] [VectorBundle 𝕜 F E] [ContMDiffVectorBundle n F E IB]
  (f : C^n⟮IB', B'; IB, B⟯)

example : VectorBundle 𝕜 F (f *ᵖ E) := inferInstance
example : ContMDiffVectorBundle n F (f *ᵖ E) IB' := inferInstance

end VectorBundle
