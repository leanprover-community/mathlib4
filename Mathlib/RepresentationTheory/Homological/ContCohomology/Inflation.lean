/-
Copyright (c) 2026 Richard Hill. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Richard Hill
-/
module

public import Mathlib.RepresentationTheory.Homological.ContCohomology.Functoriality
public import Mathlib.Topology.Algebra.Group.Quotient

/-!
# Inflation maps in continuous cohomology

Let `N` be a normal subgroup of a topological group `G`. For a topological representation `π`
of `G`, the `N`-invariant vectors of `π` form a representation of the quotient group `G ⧸ N`;
this construction is functorial in `π` (see `TopRep.relInvariantsFunctor`). The inflation map
`Hⁿ(G ⧸ N, π^N) ⟶ Hⁿ(G, π)` on continuous cohomology is obtained by restricting along the
quotient map `G → G ⧸ N` and then composing with the map induced by the inclusion `π^N → π`.

## Main definitions

* `ContinuousCohomology.inflNatTrans R N n`: the inflation maps in degree `n`, as a natural
  transformation `relInvariantsFunctor R N ⋙ HₜFunct R (G ⧸ N) n ⟶ HₜFunct R G n`.
-/

@[expose] public section

universe u₁ u₂

open CategoryTheory TopRep

variable (R : Type u₁) [Ring R] [TopologicalSpace R] {G : Type u₂} [Group G] [TopologicalSpace G]
  [IsTopologicalGroup G] (N : Subgroup G) [N.Normal]

noncomputable section

namespace ContinuousCohomology

/-- The inflation maps in degree `n`, as a natural transformation
`relInvariantsFunctor R N ⋙ HₜFunct R (G ⧸ N) n ⟶ HₜFunct R G n`: restriction along the quotient
map `G → G ⧸ N`, followed by the map induced by the inclusion of the `N`-invariants. -/
def inflNatTrans (n : ℕ) : relInvariantsFunctor R N ⋙ HₜFunct R (G ⧸ N) n ⟶ HₜFunct R G n :=
  Functor.whiskerLeft _ (resNatTrans R (QuotientTopGroup.mk N) n) ≫
    (Functor.associator _ _ _).inv ≫ Functor.whiskerRight (inflι R N) _ ≫
    (Functor.leftUnitor _).hom

@[simp]
lemma inflNatTrans_app (n : ℕ) (π : TopRep R G) :
    (inflNatTrans R N n).app π =
      (resNatTrans R (QuotientTopGroup.mk N) n).app ((relInvariantsFunctor R N).obj π) ≫
        (HₜFunct R G n).map ((inflι R N).app π) := rfl

end ContinuousCohomology

end
