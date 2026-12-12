module
import Mathlib.Geometry.Manifold.Riemannian.Basic

/-!
# Tests for the `IsContMDiffRiemannianBundle` instances

A Riemannian bundle structure defined by a `C^n` metric is found to be `C^n` by instance search, and
a search that does not involve such a metric does not pay for that instance.
-/

open Bundle
open scoped ContDiff Manifold

section Construction

variable
  {EB : Type*} [NormedAddCommGroup EB] [NormedSpace ℝ EB]
  {HB : Type*} [TopologicalSpace HB] {IB : ModelWithCorners ℝ EB HB} {n : ℕ∞ω}
  {B : Type*} [TopologicalSpace B] [ChartedSpace HB B]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace ℝ F]
  {E : B → Type*} [TopologicalSpace (TotalSpace F E)]
  [∀ b, TopologicalSpace (E b)] [∀ b, AddCommGroup (E b)] [∀ b, Module ℝ (E b)]
  [∀ b, IsTopologicalAddGroup (E b)] [∀ b, ContinuousConstSMul ℝ (E b)]
  [FiberBundle F E] [VectorBundle ℝ F E]

/-- The bundle structure defined by a `C^n` metric is `C^n`. -/
example (g : ContMDiffRiemannianMetric IB n F E) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    IsContMDiffRiemannianBundle IB n F E :=
  letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  inferInstance

/-- The bundle structure defined by a `C^∞` metric is `C^1`. -/
example (g : ContMDiffRiemannianMetric IB ∞ F E) :
    letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
    IsContMDiffRiemannianBundle IB 1 F E :=
  letI : RiemannianBundle E := ⟨g.toRiemannianMetric⟩
  inferInstance

end Construction

section NormedSpace

/-! The bundle structure on a normed space is a named instance, not syntactically of the form
`⟨g.toRiemannianMetric⟩`. -/

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F]

example : IsContMDiffRiemannianBundle 𝓘(ℝ, F) ω F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  inferInstance

example : IsContMDiffRiemannianBundle 𝓘(ℝ, F) 1 F (fun x : F ↦ TangentSpace 𝓘(ℝ, F) x) :=
  inferInstance

end NormedSpace

section Speed

variable {E H M : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [TopologicalSpace H] {I : ModelWithCorners ℝ E H}
  [TopologicalSpace M] [ChartedSpace H M] [IsManifold I ∞ M]
  [RiemannianBundle (fun x : M ↦ TangentSpace I x)]
  [IsContMDiffRiemannianBundle I ∞ E (fun x : M ↦ TangentSpace I x)]

set_option maxHeartbeats 1000 in -- uses about 320 as of 2026-12-10
example : IsContMDiffRiemannianBundle I 1 E (fun x : M ↦ TangentSpace I x) := inferInstance

end Speed
