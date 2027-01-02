import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! Instances on `TangentSpace` are found through its own instances, not those of the model. -/

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {H : Type*} [TopologicalSpace H] {I : ModelWithCorners 𝕜 E H}
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M] (x : M)

example : IsNormableSpace 𝕜 (TangentSpace I x) := inferInstance
