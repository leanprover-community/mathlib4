/-
Copyright (c) 2026 Yunzhou Xie. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yunzhou Xie, Yaël Dillies
-/
module

public import Mathlib.RepresentationTheory.Homological.TateCohomology.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Functoriality of Tate cohomology

A group isomorphism `e : G ≃* H` and a representation morphism `φ : M ⟶ res e N` induce a map of
Tate complexes `tateComplex M ⟶ tateComplex N`, and hence maps on Tate cohomology in every degree.
We need `e` to be an isomorphism because the Tate complex is glued from the chain complex, which is
covariant in the group, and the cochain complex, which is contravariant.

## Main definitions

* `TateCohomology.cochainsMap e φ`: the induced map `tateComplex M ⟶ tateComplex N`.
* `TateCohomology.map e φ n`: the induced map `tateCohomology M n ⟶ tateCohomology N n`.

## Main results

* `TateCohomology.map_id` and `TateCohomology.map_comp`: `TateCohomology.map` respects identities
  and composition.
* `TateCohomology.map_congr`: `TateCohomology.map e φ n` depends on `e` and the underlying
  linear map of `φ`.
-/

@[expose] public section

universe u

open CategoryTheory groupCohomology groupHomology LinearMap Rep

variable {R G H : Type u} [CommRing R] [Group G] [Fintype G] [Group H] [Fintype H]
  {M : Rep R G} {N : Rep R H}

namespace TateCohomology

/-- The map of Tate complexes `tateComplex M ⟶ tateComplex N` induced by a group isomorphism
`e : G ≃* H` and a representation morphism `φ : M ⟶ res e N`. -/
@[reducible]
noncomputable def cochainsMap (e : G ≃* H) (φ : M ⟶ res e N) :
    (tateComplexConnectData M).cochainComplex ⟶ (tateComplexConnectData N).cochainComplex :=
  (tateComplexConnectData M).map (tateComplexConnectData N)
    (groupHomology.chainsMap e φ)
    (groupCohomology.cochainsMap e.symm.toMonoidHom (Rep.ofHom ⟨φ.hom.toLinearMap, fun h ↦ by
      simpa using φ.hom.isIntertwining' (e.symm h)⟩)) <| by
  ext f0 (m : M)
  simpa [tateNorm_eq, cochainsMap_f, Representation.norm, hom_comm_apply φ _ m] using
    Finset.sum_equiv e.symm (by simp) (by simp)

lemma cochainsMap_congr {e1 e2 : G ≃* H} {φ : M ⟶ res e1 N} {ψ : M ⟶ res e2 N} (he : e1 = e2)
    (h : φ.hom.toLinearMap = ψ.hom.toLinearMap) :
    cochainsMap e1 φ = cochainsMap e2 ψ := by
  subst he
  congr
  simp [Rep.hom_ext_iff, Representation.IntertwiningMap.ext_iff, h]

lemma cochainsMap_comp {Q : Type u} [Group Q] [Fintype Q] {P : Rep R Q}
    (e1 : G ≃* H) (e2 : H ≃* Q) (φ : M ⟶ res e1 N) (ψ : N ⟶ res e2 P) :
    cochainsMap (e1.trans e2) (φ ≫ (resFunctor e1.toMonoidHom).map ψ) =
      cochainsMap e1 φ ≫ cochainsMap e2 ψ := by
  simp [cochainsMap, CochainComplex.ConnectData.map_comp_map, ← chainsMap_comp,
    ← groupCohomology.cochainsMap_comp, MulEquiv.symm_trans, resMap, ← Rep.ofHom_comp,
    Representation.IntertwiningMap.comp]

@[simp]
lemma cochainsMap_id : cochainsMap (MulEquiv.refl G) (𝟙 M) = 𝟙 _ := by
  simp [cochainsMap]

/-- The map `tateCohomology M n ⟶ tateCohomology N n` on `n`-th Tate cohomology induced by a group
isomorphism `e : G ≃* H` and a representation morphism `φ : M ⟶ Res e N`. -/
@[reducible]
noncomputable def map (e : G ≃* H) (φ : M ⟶ res e N) (n : ℤ) :
    tateCohomology M n ⟶ tateCohomology N n :=
  HomologicalComplex.homologyMap (cochainsMap e φ) _

lemma map_comp {Q : Type u} [Group Q] [Fintype Q] {P : Rep R Q}
    (e1 : G ≃* H) (e2 : H ≃* Q) (φ : M ⟶ res e1 N) (ψ : N ⟶ res e2 P) (n : ℤ) :
    map (e1.trans e2) (φ ≫ (resFunctor e1.toMonoidHom).map ψ) n =
      map e1 φ n ≫ map e2 ψ n := by
  rw [map, cochainsMap_comp, HomologicalComplex.homologyMap_comp]

lemma map_id (n : ℤ) : map (MulEquiv.refl G) (𝟙 M) n = 𝟙 (tateCohomology M n) := by
  simp [map, tateCohomology, tateCohomologyFunctor]

lemma map_congr {e1 e2 : G ≃* H} (he : e1 = e2) {φ : M ⟶ res e1 N}
    {ψ : M ⟶ res e2 N} (h : φ.hom.toLinearMap = ψ.hom.toLinearMap) (n : ℤ) :
    map e1 φ n = map e2 ψ n := by
  rw [map, map, cochainsMap_congr he h]

/-- The isomorphism `tateCohomology M n ≅ tateCohomology N n` induced by a group isomorphism
`e : G ≃* H` and a linear equivalence `e' : M.V ≃ₗ[R] N.V` compatible with the actions via `e`.
See `mapIso'` for the version taking an equivalence of representations. -/
@[simps]
noncomputable def mapIso (e : G ≃* H) (e' : M.V ≃ₗ[R] N.V)
    (he : ∀ (g : G), e' ∘ₗ M.ρ g = N.ρ (e g) ∘ₗ e') (n : ℤ) :
    tateCohomology M n ≅ tateCohomology N n where
  hom := map e (Rep.ofHom ⟨e', by simp [he]⟩) n
  inv := map e.symm (Rep.ofHom ⟨e'.symm, e.surjective.forall.mpr fun g ↦ by
    simpa using e'.isIntertwining_symm_isIntertwining (σ := N.ρ.comp e) he g⟩) n
  hom_inv_id := by
    rw [← map_comp, ← map_id]
    exact map_congr e.self_trans_symm (by simp) n
  inv_hom_id := by
    rw [← map_comp, ← map_id]
    exact map_congr e.symm_trans_self (by simp) n

/-- The isomorphism `tateCohomology M n ≅ tateCohomology N n` induced by a group isomorphism
`e : G ≃* H` and an equivalence of representations `e' : M.ρ.Equiv (res e N).ρ`.
See `mapIso` for the version taking a linear equivalence compatible with the actions. -/
@[simps]
noncomputable def mapIso' (e : G ≃* H) (e' : M.ρ.Equiv (res e N).ρ) (n : ℤ) :
    tateCohomology M n ≅ tateCohomology N n where
  hom := map e (Rep.ofHom e'.toIntertwiningMap) n
  inv := map e.symm (Rep.ofHom ⟨e'.symm.toLinearMap, fun h ↦ by
    simpa using e'.symm.isIntertwining' (e.symm h)⟩) n
  hom_inv_id := by
    rw [← map_comp, ← map_id]
    exact map_congr e.self_trans_symm (by simp [← Representation.Equiv.toLinearMap_trans]) n
  inv_hom_id := by
    rw [← map_comp, ← map_id]
    exact map_congr e.symm_trans_self (by simp [← Representation.Equiv.toLinearMap_trans]) n

end TateCohomology
