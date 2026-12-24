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
this construction is functorial in `π`. The inflation map `Hⁿ(G ⧸ N, π^N) ⟶ Hⁿ(G, π)` on
continuous cohomology is obtained by restricting along the quotient map `G → G ⧸ N` and then
composing with the map induced by the inclusion `π^N → π`.

## Main definitions

* `ContRepresentation.relInvariants N`: the `R`-submodule of `N`-invariant vectors of a
  continuous representation.
* `TopRep.relInvariantsFunctor R N`: the functor `TopRep R G ⥤ TopRep R (G ⧸ N)` sending a
  topological representation of `G` to the induced representation of `G ⧸ N` on its
  `N`-invariants.
* `ContinuousCohomology.inflNatTrans R N n`: the inflation maps in degree `n`, as a natural
  transformation `relInvariantsFunctor R N ⋙ HₜFunct R (G ⧸ N) n ⟶ HₜFunct R G n`.
-/

@[expose] public section

universe u₁ u₂ u₃

open CategoryTheory TopRep ContRepresentation

variable {R : Type u₁} [Ring R] {G : Type u₂} [Group G]

namespace ContRepresentation

variable {V W : Type u₃} [AddCommGroup V] [TopologicalSpace V] [IsTopologicalAddGroup V]
    [Module R V] (ρ : ContRepresentation R G V)
    [AddCommGroup W] [TopologicalSpace W] [IsTopologicalAddGroup W] [Module R W]
    (ρ' : ContRepresentation R G W) (N : Subgroup G)

/--
For `ρ : ContRepresentation R G V` and a subgroup `N` of `G`,
`ρ.relInvariants N` is the `R`-submodule of `V` consisting of the `N`-invariant elements.
-/
def relInvariants : Submodule R V where
  carrier := {v : V | ∀ n ∈ N, ρ n v = v}
  add_mem' := by simp +contextual
  zero_mem' := by simp
  smul_mem' := by simp +contextual

@[simp] lemma mem_relInvariants {v : V} : v ∈ ρ.relInvariants N ↔ ∀ n ∈ N, ρ n v = v := Iff.rfl

variable [hN : N.Normal]

lemma rho_mem_relInvariants {v : V} (hv : v ∈ ρ.relInvariants N) (g : G) :
    ρ g v ∈ ρ.relInvariants N := fun n hn ↦ by
  rw [← mul_apply_eq_comp, ← map_mul, show n * g = g * (g⁻¹ * n * g) by simp [mul_assoc],
    map_mul, mul_apply_eq_comp, hv _ (hN.conj_mem' n hn g)]

/-- For a normal subgroup `N` of `G`, `ρ.relInvariantsRho N` is the representation of `G` on
the `N`-invariants `ρ.relInvariants N` induced by `ρ`. -/
def relInvariantsRho : ContRepresentation R G (ρ.relInvariants N) where
  toMonoidHom.toFun g := (ρ g).restrict (fun _ hv ↦ ρ.rho_mem_relInvariants N hv g)
  toMonoidHom.map_one' := by ext; simp
  toMonoidHom.map_mul' _ _ := by ext; simp

@[simp] lemma relInvariantsRho_coe_apply (g : G) (v : ρ.relInvariants N) :
  ρ.relInvariantsRho N g v = ρ g v := rfl

/-- A continuous intertwining map `f : ρ →ⁱL ρ'` restricts to a continuous intertwining map
`ρ.relInvariantsRho N →ⁱL ρ'.relInvariantsRho N` on `N`-invariants. -/
def relInvariantsIntertwining (f : ρ →ⁱL ρ') :
    ρ.relInvariantsRho N →ⁱL ρ'.relInvariantsRho N where
  toContinuousLinearMap := f.toContinuousLinearMap.restrict (fun v ↦ by
    simp +contextual [← f.isIntertwining _ v])
  isIntertwining' _ := by ext; simp [f.isIntertwining]

lemma le_relInvariantsRho_ker : N ≤ (ρ.relInvariantsRho N).toMonoidHom.ker := fun n hn ↦ by aesop

/-- The representation of `G ⧸ N` on the `N`-invariants `ρ.relInvariants N`, obtained by
factoring `ρ.relInvariantsRho N` through the quotient map `G → G ⧸ N`. -/
def relInvariantsInfl : ContRepresentation R (G ⧸ N) (ρ.relInvariants N) where
  toMonoidHom := QuotientGroup.lift N (ρ.relInvariantsRho N : _ →* _) (ρ.le_relInvariantsRho_ker N)

/-- The continuous intertwining map `ρ.relInvariantsInfl N →ⁱL ρ'.relInvariantsInfl N` of
`G ⧸ N`-representations induced by a continuous intertwining map `f : ρ →ⁱL ρ'`. -/
def relInvariantsIntertwining' (f : ρ →ⁱL ρ') :
    ρ.relInvariantsInfl N →ⁱL ρ'.relInvariantsInfl N where
  toContinuousLinearMap := (relInvariantsIntertwining ρ ρ' N f).toContinuousLinearMap
  isIntertwining' g := QuotientGroup.induction_on g
    fun _ ↦ (relInvariantsIntertwining ρ ρ' N f).isIntertwining' ..

end ContRepresentation

variable [TopologicalSpace R] (N : Subgroup G) [N.Normal] (R)

namespace TopRep

variable {R} in
/-- The `G ⧸ N`-representation induced by a `G`-representation `A` on its `N`-invariants. -/
abbrev relInvariants (A : TopRep R G) : TopRep R (G ⧸ N) := TopRep.of (A.ρ.relInvariantsInfl N)

/-- The functor `TopRep R G ⥤ TopRep R (G ⧸ N)` sending a topological representation of `G` to
the induced representation of `G ⧸ N` on its `N`-invariants. -/
@[implicit_reducible, simps]
def relInvariantsFunctor : TopRep R G ⥤ TopRep R (G ⧸ N) where
  obj A := A.relInvariants N
  map f := TopRep.ofHom (relInvariantsIntertwining' _ _ N f.hom)

variable {R} in
/-- The inclusion into `π` of the `N`-invariants of `π`, regarded as a `G`-representation by
restriction along the quotient map `G → G ⧸ N`. This is the component at `π` of `inflι`. -/
def inflιapp (π : TopRep R G) : res (QuotientGroup.mk' N) (π.relInvariants N) ⟶ π :=
  TopRep.ofHom {__ := Submodule.subtypeL _, isIntertwining' _ := rfl}

variable {R N} in
@[simp] lemma inflιapp_apply {π : TopRep R G} (v : π.relInvariants N) :
    (inflιapp N π).hom v = v.val := rfl

/-- The natural transformation whose component at a topological representation `π` of `G` is the
inclusion of the `N`-invariants of `π`, regarded as a `G`-representation by restriction along the
quotient map `G → G ⧸ N`. -/
def inflι : relInvariantsFunctor R N ⋙ resFunctor (QuotientGroup.mk' N) ⟶ 𝟭 (TopRep R G) where
  app := inflιapp N

end TopRep

variable [TopologicalSpace G] [IsTopologicalGroup G]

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
