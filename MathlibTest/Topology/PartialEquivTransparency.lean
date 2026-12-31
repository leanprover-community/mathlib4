module

import Mathlib.Topology.OpenPartialHomeomorph.Constructions

/-! # Chart combinators unfold at instance transparency

Instances of `ChartedSpace` are built from `refl`, `symm`, `prod`, and `pi`, so these operations on
`PartialEquiv`, `PartialHomeomorph`, and `OpenPartialHomeomorph` should unfold at instance
transparency.
Otherwise, Lean can't see that two instances agree. -/

variable {X X' Y Y' : Type*} {ι : Type*} {A B : ι → Type*}

namespace PartialEquiv

example : (PartialEquiv.refl X).source = Set.univ := by with_reducible_and_instances rfl
example : (PartialEquiv.refl X).symm = .refl X := by with_reducible_and_instances rfl

example (x : X) : (PartialEquiv.refl X).toFun x = x := by with_reducible_and_instances rfl

variable (e : PartialEquiv X X') (e' : PartialEquiv Y Y') (ei : ∀ i, PartialEquiv (A i) (B i))

example : e.symm.symm = e := by with_reducible_and_instances rfl
example : (e.prod e').symm = e.symm.prod e'.symm := by with_reducible_and_instances rfl
example : (PartialEquiv.pi ei).symm = .pi fun i ↦ (ei i).symm := by
  with_reducible_and_instances rfl

example (p : X × Y) : (e.prod e').toFun p = (e.toFun p.1, e'.toFun p.2) := by
  with_reducible_and_instances rfl
example : (e.prod e').source = e.source ×ˢ e'.source := by with_reducible_and_instances rfl
example : (PartialEquiv.pi ei).toFun = fun f i ↦ (ei i).toFun (f i) := by
  with_reducible_and_instances rfl
-- The sources `univ ×ˢ univ` and `univ` don't agree at this transparency, so we only compare maps.
example : ((PartialEquiv.refl X).prod (.refl Y)).toFun = (PartialEquiv.refl (X × Y)).toFun := by
  with_reducible_and_instances rfl
example : (PartialEquiv.pi fun i ↦ .refl (A i)).toFun = (PartialEquiv.refl (∀ i, A i)).toFun := by
  with_reducible_and_instances rfl
example : (PartialEquiv.pi ei).source = Set.univ.pi fun i ↦ (ei i).source := by
  with_reducible_and_instances rfl

end PartialEquiv

variable [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [∀ i, TopologicalSpace (A i)] [∀ i, TopologicalSpace (B i)]

namespace PartialHomeomorph

example : (PartialHomeomorph.refl X).source = TopologicalSpace.univSet := by
  with_reducible_and_instances rfl
example : (PartialHomeomorph.refl X).toPartialEquiv = .refl X := by simp
example : (PartialHomeomorph.refl X).symm = .refl X := by with_reducible_and_instances rfl
example (e : PartialHomeomorph X Y) : e.symm.symm = e := by with_reducible_and_instances rfl

end PartialHomeomorph

namespace OpenPartialHomeomorph

example : (OpenPartialHomeomorph.refl X).source = TopologicalSpace.univSet := by
  with_reducible_and_instances rfl
example : (OpenPartialHomeomorph.refl X).toPartialEquiv = .refl X := by simp
example : (OpenPartialHomeomorph.refl X).symm = .refl X := by with_reducible_and_instances rfl

variable (e : OpenPartialHomeomorph X X') (e' : OpenPartialHomeomorph Y Y')

example : e.symm.symm = e := by with_reducible_and_instances rfl
example : (e.prod e').toPartialEquiv = e.toPartialEquiv.prod e'.toPartialEquiv := by
  with_reducible_and_instances rfl
example : (e.prod e').symm = e.symm.prod e'.symm := by with_reducible_and_instances rfl

variable [Finite ι] (ei : ∀ i, OpenPartialHomeomorph (A i) (B i))

example : (OpenPartialHomeomorph.pi ei).toPartialEquiv = .pi fun i ↦ (ei i).toPartialEquiv := by
  with_reducible_and_instances rfl
example : (OpenPartialHomeomorph.pi ei).symm = .pi fun i ↦ (ei i).symm := by
  with_reducible_and_instances rfl

end OpenPartialHomeomorph
