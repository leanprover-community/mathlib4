/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.FiniteEtale
public import Mathlib.AlgebraicGeometry.Morphisms.QuasiFinite
public import Mathlib.RingTheory.Etale.Finite

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits

noncomputable section

namespace AlgebraicGeometry.Scheme.FiniteEtale

section Ring

variable (R : Type u) [CommRing R]

/-- The functor `Spec` from finite étale `R`-algebras to finite étale schemes over `Spec R`. -/
@[simps! obj_left obj_hom map_left]
def ofCommAlgCat : (CommAlgCat.FiniteEtale.{u} R)ᵒᵖ ⥤ (Spec (.of R)).FiniteEtale where
  obj A :=
    haveI : IsFinite (Spec.map (CommRingCat.ofHom (algebraMap R A.unop))) :=
      (IsFinite.SpecMap_iff _).mpr (RingHom.finite_algebraMap.mpr inferInstance)
    haveI : Etale (Spec.map (CommRingCat.ofHom (algebraMap R A.unop))) :=
      HasRingHomProperty.Spec_iff.mpr (RingHom.etale_algebraMap.mpr inferInstance)
    .mk (Spec.map (CommRingCat.ofHom (algebraMap R A.unop)))
  map f := MorphismProperty.Over.homMk (Spec.map (CommRingCat.ofHom f.unop.hom.hom.toRingHom)) <|
    (Spec.map_comp _ _).symm.trans
      congr(Spec.map (CommRingCat.ofHom $(f.unop.hom.hom.comp_algebraMap)))
  map_id _ := MorphismProperty.Over.Hom.ext (Spec.map_id _)
  map_comp f g := MorphismProperty.Over.Hom.ext <|
    Spec.map_comp (CommRingCat.ofHom g.unop.hom.hom.toRingHom)
      (CommRingCat.ofHom f.unop.hom.hom.toRingHom)

instance : (ofCommAlgCat R).Faithful where
  map_injective {A B} f g h := by
    apply Quiver.Hom.unop_inj
    ext x
    exact congr($(Spec.map_injective congr(($h).left)).hom x)

instance : (ofCommAlgCat R).Full where
  map_surjective {A B} f := by
    obtain ⟨g, hg⟩ := Spec.map_surjective f.left
    have h : CommRingCat.ofHom (algebraMap R B.unop) ≫ g =
        CommRingCat.ofHom (algebraMap R A.unop) :=
      Spec.map_injective <| (Spec.map_comp _ _).trans <|
        congr($hg ≫ _).trans (MorphismProperty.Over.w f)
    let φ : B.unop.obj →ₐ[R] A.unop.obj := { __ := g.hom, commutes' r := congr(($h).hom r) }
    exact ⟨(ObjectProperty.homMk (CommAlgCat.ofHom φ)).op, MorphismProperty.Over.Hom.ext hg⟩

instance : (ofCommAlgCat R).EssSurj where
  mem_essImage Y := by
    have : IsAffine Y.left := isAffine_of_isAffineHom (Y := Spec (.of R)) Y.hom
    obtain ⟨φ, hφ⟩ := Spec.map_surjective (Y.left.isoSpec.inv ≫ Y.hom)
    have h : IsFinite (Spec.map φ) ∧ Etale (Spec.map φ) := by
      rw [hφ]
      exact ⟨inferInstance, inferInstance⟩
    let := φ.hom.toAlgebra
    have : Module.Finite R Γ(Y.left, ⊤) := (IsFinite.SpecMap_iff _).mp h.1
    have : Algebra.Etale R Γ(Y.left, ⊤) :=
      RingHom.etale_algebraMap.mp (HasRingHomProperty.Spec_iff.mp h.2)
    exact ⟨.op (.of R Γ(Y.left, ⊤)), ⟨MorphismProperty.Over.isoMk Y.left.isoSpec.symm hφ.symm⟩⟩

instance : (ofCommAlgCat R).IsEquivalence where

end Ring

section Field

variable (K : Type u) [Field K]

instance (Y : (Spec (.of K)).FiniteEtale) : Finite Y.left := by
  let f : Y.left ⟶ Spec (.of K) := Y.hom
  have h : (Set.univ : Set Y.left).Finite :=
    (f.finite_preimage_singleton default).subset fun _ _ ↦ Subsingleton.elim (α := Spec (.of K)) _ _
  exact Set.finite_univ_iff.mp h

/-- The functor sending a finite étale scheme over a field to its finite set of points. -/
@[simps]
def points : (Spec (.of K)).FiniteEtale ⥤ FintypeCat.{u} where
  obj Y := letI := Fintype.ofFinite Y.left; .of Y.left
  map f := FintypeCat.homMk f.left

/-- The points of `Spec A` are the prime ideals of `A`. -/
def ofCommAlgCatPointsIso :
    ofCommAlgCat K ⋙ points K ≅ CommAlgCat.FiniteEtale.finiteSpec K :=
  NatIso.ofComponents fun A ↦ FintypeCat.equivEquivIso (.refl _)

instance [IsSepClosed K] : (points K).IsEquivalence :=
  have := Functor.isEquivalence_of_iso (ofCommAlgCatPointsIso K).symm
  Functor.isEquivalence_of_comp_left (ofCommAlgCat K) (points K)

end Field

end AlgebraicGeometry.Scheme.FiniteEtale
