module

import Mathlib.Geometry.Manifold.ChartedSpace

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
