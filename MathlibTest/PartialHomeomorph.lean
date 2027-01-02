module

import Mathlib.Topology.PartialHomeomorph.Constructions

/-!
# Products of partial homeomorphisms unfold at instance transparency

Charts on products of manifolds appear in types of terms, so sources, targets, and maps of
`PartialHomeomorph.prod` and `PartialHomeomorph.pi` must unfold at instance transparency.
-/

open Set

namespace PartialHomeomorph

section Prod

variable {X X' Y Y' : Type*} [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y]
  [TopologicalSpace Y'] (e : PartialHomeomorph X X') (e' : PartialHomeomorph Y Y')

example : (e.prod e').source = e.source ×ˢ e'.source := by with_reducible_and_instances rfl

example : (e.prod e').target = e.target ×ˢ e'.target := by with_reducible_and_instances rfl

example : (e.prod e').toFun = fun p ↦ (e.toFun p.1, e'.toFun p.2) := by
  with_reducible_and_instances rfl

example : (e.prod e').invFun = fun p ↦ (e.invFun p.1, e'.invFun p.2) := by
  with_reducible_and_instances rfl

end Prod

section Pi

variable {ι : Type*} {X Y : ι → Type*} [∀ i, TopologicalSpace (X i)] [∀ i, TopologicalSpace (Y i)]
  (e : ∀ i, PartialHomeomorph (X i) (Y i))

example : (PartialHomeomorph.pi e).source = univ.pi fun i ↦ (e i).source := by
  with_reducible_and_instances rfl

example : (PartialHomeomorph.pi e).target = univ.pi fun i ↦ (e i).target := by
  with_reducible_and_instances rfl

example : (PartialHomeomorph.pi e).toFun = fun f i ↦ (e i).toFun (f i) := by
  with_reducible_and_instances rfl

example : (PartialHomeomorph.pi e).invFun = fun f i ↦ (e i).invFun (f i) := by
  with_reducible_and_instances rfl

end Pi

end PartialHomeomorph
