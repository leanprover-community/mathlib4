module

import Mathlib.Geometry.Manifold.IsManifold.Basic

/-! # Product of self charts is the self chart of the product

A space is a `ChartedSpace` over itself with the identity chart. On a product, or on a finite
product, this structure should agree at instance transparency with the one built from the factors. -/

section Refl

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]
  {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

example : (OpenPartialHomeomorph.refl X).prod (.refl Y) = .refl (X × Y) := by
  with_reducible_and_instances rfl

example : (OpenPartialHomeomorph.pi fun i ↦ .refl (A i)) = .refl (∀ i, A i) := by
  with_reducible_and_instances rfl

end Refl

section ChartedSpace

variable {H H' H'' : Type*} [TopologicalSpace H] [TopologicalSpace H'] [TopologicalSpace H'']
  {ι : Type*} [Finite ι] {A : ι → Type*} [∀ i, TopologicalSpace (A i)]

example : prodChartedSpace H H H' H' = chartedSpaceSelf (H × H') := by
  with_reducible_and_instances rfl

example : piChartedSpace A A = chartedSpaceSelf (∀ i, A i) := by
  with_reducible_and_instances rfl

example : prodChartedSpace H H (H' × H'') (H' × H'') = chartedSpaceSelf (H × H' × H'') := by
  with_reducible_and_instances rfl

example : prodChartedSpace H H (∀ i, A i) (∀ i, A i) = chartedSpaceSelf (H × ∀ i, A i) := by
  with_reducible_and_instances rfl

end ChartedSpace

section ModelWithCorners

open scoped Manifold

variable {𝕜 E F : Type*} [NontriviallyNormedField 𝕜] [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  [NormedAddCommGroup F] [NormedSpace 𝕜 F]
  {ι : Type*} [Fintype ι] {A : ι → Type*} [∀ i, NormedAddCommGroup (A i)]
  [∀ i, NormedSpace 𝕜 (A i)]

example : 𝓘(𝕜, E × F) = 𝓘(𝕜, E).prod 𝓘(𝕜, F) := rfl

example : 𝓘(𝕜, ∀ i, A i) = .pi fun i ↦ 𝓘(𝕜, A i) := rfl

-- The charted space structures agree with topologies that come from norms, too.
example : prodChartedSpace E E F F = chartedSpaceSelf (E × F) := by
  with_reducible_and_instances rfl

example : piChartedSpace A A = chartedSpaceSelf (∀ i, A i) := by
  with_reducible_and_instances rfl

end ModelWithCorners
