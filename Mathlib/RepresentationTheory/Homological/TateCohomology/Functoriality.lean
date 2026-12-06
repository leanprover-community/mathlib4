/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunzhou Xie, Yaël Dillies
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

/-!
# Functoriality of Tate cohomology

A group isomorphism `e : G ≃* H` and a representation morphism `φ : M ⟶ res e N` induce a map of
Tate complexes `tateComplex M ⟶ tateComplex N`, and hence maps `Ĥⁿ(G, M) ⟶ Ĥⁿ(H, N)` for all
`n : ℤ`. We need `e` to be an isomorphism because the Tate complex is glued from the chain complex,
which is covariant in the group, and the cochain complex, which is contravariant.

## Main definitions

* `TateCohomology.cochainsMap e φ`: the induced map `tateComplex M ⟶ tateComplex N`.
* `TateCohomology.map e φ n`: the induced map `tateCohomology M n ⟶ tateCohomology N n`.

## Main results

* `TateCohomology.map_id`, `TateCohomology.map_comp`: `TateCohomology.map` respects identities and
  composition.
* `TateCohomology.map_congr`: `TateCohomology.map e φ n` only depends on `e` and the underlying
  linear map of `φ`.
-/

@[expose] public section

universe u

open CategoryTheory groupCohomology groupHomology LinearMap Rep

variable {R G H : Type u} [CommRing R] [Group G] [Fintype G] [Group H] [Fintype H]

namespace TateCohomology

/-- The Tate norm composed with `cochainsIso₀` is `chainsIso₀` composed with the norm map. -/
@[reassoc (attr := simp), elementwise (attr := simp)]
lemma _root_.Rep.tateNorm_comp_cochainsIso₀_hom (M : Rep R G) :
    M.tateNorm ≫ (cochainsIso₀ M).hom = (chainsIso₀ M).hom ≫ M.norm.asHom.toModuleCatHom := by
  simp [Rep.tateNorm]

/-- The map of Tate complexes `tateComplex M ⟶ tateComplex N` induced by a group isomorphism
`e : G ≃* H` and a representation morphism `φ : M ⟶ res e N`. -/
@[reducible]
noncomputable def cochainsMap {M : Rep R G} {N : Rep R H} (e : G ≃* H) (φ : M ⟶ res e N) :
    (tateComplexConnectData M).cochainComplex ⟶ (tateComplexConnectData N).cochainComplex :=
  CochainComplex.ConnectData.map (tateComplexConnectData M) (tateComplexConnectData N)
    (groupHomology.chainsMap e φ)
    (groupCohomology.cochainsMap e.symm.toMonoidHom (Rep.ofHom ⟨φ.hom.toLinearMap, fun h ↦ by
      simpa using φ.hom.isIntertwining' (e.symm h)⟩)) <| by
  ext f0 (m : M)
  simpa [tateNorm_eq, cochainsMap_f, map_zero, Finsupp.sum_single_index, compLeft_apply,
    funLeft_apply, Representation.norm, hom_comm_apply φ _ m] using
    Finset.sum_equiv e.symm (by simp) (by simp)

lemma cochainsMap_congr {M : Rep R G} {N : Rep R H} (e1 e2 : G ≃* H) {φ : M ⟶ res e1 N}
    {ψ : M ⟶ res e2 N} (he : e1 = e2) (h : φ.hom.toLinearMap = ψ.hom.toLinearMap) :
    cochainsMap e1 φ = cochainsMap e2 ψ := by
  subst he
  congr
  simp [Rep.hom_ext_iff, Representation.IntertwiningMap.ext_iff, h]

lemma cochainsMap_comp {Q : Type u} [Group Q] [Fintype Q] {M : Rep R G} {N : Rep R H} {P : Rep R Q}
    (e1 : G ≃* H) (e2 : H ≃* Q) (φ : M ⟶ res e1 N) (ψ : N ⟶ res e2 P) :
    cochainsMap (e1.trans e2) (φ ≫ (resFunctor e1.toMonoidHom|>.map ψ)) =
      cochainsMap e1 φ ≫ cochainsMap e2 ψ := by
  rw [CochainComplex.ConnectData.map_comp_map, cochainsMap]
  simp only [MulEquiv.toMonoidHom_trans, MulEquiv.toMonoidHom_eq_coe, Rep.hom_comp,
    Representation.IntertwiningMap.comp_toLinearMap]
  congr -- this is defEq abusive but I don't know how to fix
  simp [← chainsMap_comp]

lemma cochainsMap_id {M : Rep R G} : cochainsMap (MulEquiv.refl G) (𝟙 M) = 𝟙 _ := by
  rw [← CochainComplex.ConnectData.map_id]
  unfold cochainsMap
  congr
  simp [← chainsMap_id]

/-- The map `tateCohomology M n ⟶ tateCohomology N n` on `n`-th Tate cohomology induced by a group
isomorphism `e : G ≃* H` and a representation morphism `φ : M ⟶ Res e N`. -/
@[reducible]
noncomputable def map {M : Rep R G} {N : Rep R H} (e : G ≃* H) (φ : M ⟶ res e N) (n : ℤ) :
    tateCohomology M n ⟶ tateCohomology N n :=
  HomologicalComplex.homologyMap (cochainsMap e φ) _

lemma map_comp {Q : Type u} [Group Q] [Fintype Q] {M : Rep R G} {N : Rep R H} {P : Rep R Q}
    (e1 : G ≃* H) (e2 : H ≃* Q) (φ : M ⟶ res e1 N) (ψ : N ⟶ res e2 P) (n : ℤ) :
    map (e1.trans e2) (φ ≫ (resFunctor e1.toMonoidHom|>.map ψ)) n =
      map e1 φ n ≫ map e2 ψ n := by
  rw [map, cochainsMap_comp, HomologicalComplex.homologyMap_comp]

-- Here we give this attribute because the following example fails
-- `example {M : Rep R G} : res (MulEquiv.refl G) M = M := by with_implicit rfl`
-- which boils down to
-- `example : MonoidHom.ofClass (MulEquiv.refl G) = MonoidHom.id G := by with_implicit rfl`
-- if without this attribute then we have to do `unfold map` and `rw [map]` would fail
attribute [local implicit_reducible] MulEquiv.refl Equiv.refl in
lemma map_id {M : Rep R G} (n : ℤ) :
    map (MulEquiv.refl G) (𝟙 M) n = 𝟙 (tateCohomology M n) := by
  rw [map, cochainsMap_id, HomologicalComplex.homologyMap_id]
  dsimp [tateCohomology, tateCohomologyFunctor]

lemma map_congr {M : Rep R G} {N : Rep R H} {e1 e2 : G ≃* H} (he : e1 = e2) {φ : M ⟶ res e1 N}
    {ψ : M ⟶ res e2 N} (h : φ.hom.toLinearMap = ψ.hom.toLinearMap) (n : ℤ) :
    map e1 φ n = map e2 ψ n := by
  subst he
  congr
  simp [Rep.hom_ext_iff, Representation.IntertwiningMap.ext_iff, h]

/-- The isomorphism `tateCohomology M n ≅ tateCohomology N n` induced by a group isomorphism
`e : G ≃* H` and a linear equivalence `e' : M.V ≃ₗ[R] N.V` compatible with the actions via `e`. -/
@[simps]
noncomputable def mapIso {M : Rep R G} (e : G ≃* H) {N : Rep R H} (e' : M.V ≃ₗ[R] N.V)
    (he : ∀ (g : G), e' ∘ₗ M.ρ g = N.ρ (e g) ∘ₗ e') (n : ℤ) :
    tateCohomology M n ≅ tateCohomology N n where
  hom := map e (Rep.ofHom ⟨e', by simp [he]⟩) n
  inv := map e.symm (Rep.ofHom ⟨e'.symm, e.surjective.forall.mpr <| fun g ↦ by
      apply_fun (fun f ↦ e'.toLinearMap ∘ₗ f ∘ₗ e'.toLinearMap) using fun _ _ h ↦
        e'.eq_comp_toLinearMap_iff _ _|>.1 <| e'.comp_toLinearMap_eq_iff _ _|>.1 h
      simp [LinearMap.comp_assoc, he]⟩) n
  hom_inv_id := by
    rw [← map_comp, ← map_id]
    exact map_congr e.self_trans_symm (by simp) n
  inv_hom_id := by
    rw [← map_comp, ← map_id]
    exact map_congr e.symm_trans_self (by simp) n

end TateCohomology
