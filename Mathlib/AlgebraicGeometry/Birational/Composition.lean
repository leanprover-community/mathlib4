/-
Copyright (c) 2026 Justus Springer. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Justus Springer
-/
module

public import Mathlib.AlgebraicGeometry.Birational.Birational
public import Mathlib.AlgebraicGeometry.Birational.Dominant

/-!
# Composition of rational maps

This file defines composition for partial maps and rational maps between schemes.

## Main definitions

- `Scheme.PartialMap.comp`: given a dominant partial map `f : X.PartialMap Y` and any partial map
  `g : Y.PartialMap Z`, their composition `f.comp g : X.PartialMap Z` is defined on the preimage
  of `g`'s domain under `f`.
- `Scheme.RationalMap.comp`: composition of rational maps, defined via a dominant representative.

## Main statements

- `Scheme.PartialMap.comp_equiv_of_equiv`: Composition respects equivalence of partial maps.
- `Scheme.PartialMap.comp_assoc`: Composition of partial maps is associative.
- `Scheme.RationalMap.comp_assoc`: Composition of rational maps is associative.
-/

@[expose] public section

universe u

open CategoryTheory

namespace AlgebraicGeometry.Scheme

variable {X Y Z : Scheme.{u}}

section PreirreducibleSpace

variable [PreirreducibleSpace X] [Nonempty Y]

namespace PartialMap

/-- Composition of partial maps. The domain of `f.comp g` is the preimage of `g.domain` under `f`,
viewed as an open subscheme of `X`. Requires `f.hom` to be dominant so that the domain is dense. -/
@[simps]
noncomputable def comp (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) :
    X.PartialMap Z where
  domain := f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain
  dense_domain := (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain).is_open'.dense <| by
    simpa [← Set.nonempty_preimage_iff] using
      f.hom.denseRange.inter_open_nonempty _ g.domain.is_open' g.dense_domain.nonempty
  hom := (f.domain.ι.isoImage _).inv ≫ f.hom ∣_ g.domain ≫ g.hom

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
lemma comp_restrict_left (f : X.PartialMap Y) [IsDominant f.hom] (U : X.Opens)
    (hU : Dense (U : Set X)) (hU' : U ≤ f.domain) (g : Y.PartialMap Z) :
    (f.restrict U hU hU').comp g = (f.comp g).restrict (f.domain.ι ''ᵁ f.hom ⁻¹ᵁ g.domain ⊓ U)
      ((f.comp g).dense_domain.inter_of_isOpen_right hU U.is_open') inf_le_left := by
  ext
  · simp [ι_image_homOfLE_eq_ι_image_inf]
  · simp [morphismRestrict_comp, isoImage_ι_inv_morphismRestrict_homOfLE_assoc, isoOfEq_hom]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
lemma comp_restrict_right (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z)
    (V : Y.Opens) (hV : Dense (V : Set Y)) (hV' : V ≤ g.domain) :
    f.comp (g.restrict V hV hV') = (f.comp g).restrict
      (f.domain.ι ''ᵁ (f.hom ⁻¹ᵁ V)) ((f.domain.ι ''ᵁ f.hom ⁻¹ᵁ V).is_open'.dense <| by
        simpa [← Set.nonempty_preimage_iff] using
          f.hom.denseRange.inter_open_nonempty _ V.is_open' hV.nonempty)
      (f.domain.ι.image_mono (f.hom.preimage_mono hV')) := by
  ext
  · simp
  · simp [← f.domain.ι.isoImage_inv_homOfLE_assoc _ _ (f.hom.preimage_mono hV'),
      ← morphismRestrict_homOfLE_assoc f.hom _ _ hV']

set_option backward.defeqAttrib.useBackward true in
/-- Composition respects equivalence of partial maps on the left. -/
lemma comp_equiv_of_equiv_left {f₁ f₂ : X.PartialMap Y} [IsDominant f₁.hom] [IsDominant f₂.hom]
    (h : f₁.equiv f₂) (g : Y.PartialMap Z) :
    (f₁.comp g).equiv (f₂.comp g) := by
  obtain ⟨W, hW, hW₁, hW₂, e⟩ := h
  replace e : f₁.restrict W hW hW₁ = f₂.restrict W hW hW₂ :=
    PartialMap.ext _ _ rfl (by simpa using e)
  replace e := congr($(e).comp g)
  rw [comp_restrict_left, comp_restrict_left] at e
  exact equiv_of_restrict_eq _ _ e

set_option backward.defeqAttrib.useBackward true in
/-- Composition respects equivalence of partial maps on the right. -/
lemma comp_equiv_of_equiv_right (f : X.PartialMap Y) [IsDominant f.hom] {g₁ g₂ : Y.PartialMap Z}
    (h : g₁.equiv g₂) : (f.comp g₁).equiv (f.comp g₂) := by
  obtain ⟨W, hW, hW₁, hW₂, e⟩ := h
  replace e : g₁.restrict W hW hW₁ = g₂.restrict W hW hW₂ :=
    PartialMap.ext _ _ rfl (by simpa using e)
  replace e := congr(f.comp $e)
  rw [comp_restrict_right, comp_restrict_right] at e
  exact equiv_of_restrict_eq _ _ e

/-- Composition respects equivalence of partial maps in both arguments. -/
lemma comp_equiv_of_equiv (f₁ f₂ : X.PartialMap Y) [IsDominant f₁.hom] [IsDominant f₂.hom]
    (hf : f₁.equiv f₂) (g₁ g₂ : Y.PartialMap Z) (hg : g₁.equiv g₂) :
    (f₁.comp g₁).equiv (f₂.comp g₂) :=
  equivalence_rel.trans (comp_equiv_of_equiv_left hf _) (comp_equiv_of_equiv_right _ hg)

set_option backward.defeqAttrib.useBackward true in
instance isDominant_comp_hom (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z)
    [IsDominant g.hom] : IsDominant (f.comp g).hom := by
  dsimp only [comp_domain, comp_hom]
  have := IsZariskiLocalAtTarget.restrict ‹IsDominant f.hom› g.domain
  infer_instance

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
@[simp, grind _=_]
lemma comp_assoc {X₁ X₂ X₃ Y : Scheme.{u}} [PreirreducibleSpace X₁] [IrreducibleSpace X₂]
    [Nonempty X₃] (f : X₁.PartialMap X₂) [IsDominant f.hom] (g : X₂.PartialMap X₃)
    [IsDominant g.hom] (h : X₃.PartialMap Y) :
    (f.comp g).comp h = f.comp (g.comp h) := by
  ext
  · simp_rw [comp_domain, comp_hom, ← Category.assoc, Hom.comp_preimage, Hom.inv_preimage,
      ← Hom.comp_image, Hom.isoImage_hom_ι, Hom.comp_image, image_morphismRestrict_preimage]
  · dsimp
    simp_rw [morphismRestrict_comp, morphismRestrict_ι_image_ι_isoImage_inv_assoc,
      Hom.comp_preimage, Category.assoc]
    conv_lhs => rw [← Category.assoc]
    conv_rhs => rw [← Category.assoc, ← Category.assoc, ← Category.assoc]
    congr 1
    simp [← cancel_mono (Opens.ι _)]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
@[simp]
lemma comp_toPartialMap (f : X.PartialMap Y) [IsDominant f.hom] (g : Y ⟶ Z) :
    f.comp g.toPartialMap = f.compHom g := by
  ext1
  · simp
  · simp_rw [comp_hom, Hom.toPartialMap_domain, Hom.toPartialMap_hom, compHom_hom, topIso_hom,
      morphismRestrict_ι_assoc, f.domain.isoImage_ι_inv_ι_assoc, isoOfEq_hom]

@[grind =]
lemma comp_id (f : X.PartialMap Y) [IsDominant f.hom] : f.comp (PartialMap.id Y) = f := by simp

end PartialMap

namespace RationalMap

-- If better def-eqs are required, consider refactoring this by using `Quotient.liftOn₂`
-- and a bundled structure `DominantPartialMap`.
/-- Composition of rational maps. Requires `f` to be dominant, so that we may choose
a dominant representative. -/
noncomputable def comp (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) : X ⤏ Z :=
  Quotient.liftOn g (PartialMap.toRationalMap ∘ f.representative.comp) <| fun _ _ h ↦ by
    rw [Function.comp_apply, Function.comp_apply, PartialMap.toRationalMap_eq_iff]
    exact PartialMap.comp_equiv_of_equiv_right _ h

lemma comp_def (f : X ⤏ Y) [f.IsDominant] (g : Y.PartialMap Z) :
    f.comp g.toRationalMap = (f.representative.comp g).toRationalMap :=
  rfl

lemma toRationalMap_comp (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap Z) :
    f.toRationalMap.comp g.toRationalMap = (f.comp g).toRationalMap := by
  rw [RationalMap.comp_def, PartialMap.toRationalMap_eq_iff]
  exact PartialMap.comp_equiv_of_equiv_left f.representative_toRationalMap_equiv _

@[simp, grind =]
lemma comp_id (f : X ⤏ Y) [f.IsDominant] : f.comp (RationalMap.id Y) = f := by
  simp [RationalMap.comp_def]

instance (f : X ⤏ Y) [f.IsDominant] (g : Y ⤏ Z) [g.IsDominant] : (f.comp g).IsDominant := by
  rw [← g.toRationalMap_representative, RationalMap.comp_def]
  infer_instance

lemma comp_toRationalMap (f : X ⤏ Y) [f.IsDominant] (h : Y ⟶ Z) :
    f.comp h.toRationalMap = f.compHom h := by
  simp [comp_def, PartialMap.comp_toPartialMap]

@[grind _=_]
lemma comp_assoc {X₁ X₂ X₃ Y : Scheme.{u}} [PreirreducibleSpace X₁] [IrreducibleSpace X₂]
    [Nonempty X₃] (f₁ : X₁ ⤏ X₂) [f₁.IsDominant] (f₂ : X₂ ⤏ X₃) [f₂.IsDominant] (f₃ : X₃ ⤏ Y) :
    (f₁.comp f₂).comp f₃ = f₁.comp (f₂.comp f₃) := by
  rw [← f₃.toRationalMap_representative]
  simp_rw [comp_def, ← PartialMap.comp_assoc, PartialMap.toRationalMap_eq_iff]
  apply PartialMap.comp_equiv_of_equiv_left
  rw [← f₂.toRationalMap_representative, comp_def]
  apply (f₁.representative.comp f₂.representative).representative_toRationalMap_equiv.trans
  apply PartialMap.comp_equiv_of_equiv_right
  rw [toRationalMap_representative]

lemma isOver_comp {S : Scheme.{u}} {sX : X ⟶ S} {sY : Y ⟶ S} {sZ : Z ⟶ S}
    [IrreducibleSpace Y] [Nonempty Z] (f : X ⤏ Y) [f.IsDominant] (hf : f.IsOver sX sY)
    (g : Y ⤏ Z) [g.IsDominant] (hg : g.IsOver sY sZ) : (f.comp g).IsOver sX sZ := by
  rw [isOver_iff, ← comp_toRationalMap, comp_assoc, comp_toRationalMap,
    isOver_iff.mp hg, comp_toRationalMap, RationalMap.isOver_iff.mp hf]

end RationalMap

end PreirreducibleSpace

set_option backward.defeqAttrib.useBackward true in
@[simp, grind =]
lemma PartialMap.id_comp {X Y : Scheme.{u}} [IrreducibleSpace X] (f : X.PartialMap Y) :
    (PartialMap.id X).comp f = f := by
  ext1
  · simp_rw [comp_domain, Hom.toPartialMap_domain, Hom.toPartialMap_hom, Category.comp_id,
      ← X.topIso_hom, ← Hom.inv_image, ← Hom.comp_image, Iso.inv_hom_id, Hom.id_image]
  · simp_rw [comp_hom, Hom.toPartialMap_hom, Hom.toPartialMap_domain, morphismRestrict_comp,
      morphismRestrict_id, ← X.topIso_hom, Hom.comp_preimage, Hom.id_preimage,
      Category.comp_id, ← X.topIso.hom.isoImage_preimage_hom_homOfLE, Category.assoc,
      Iso.inv_hom_id_assoc]
    rfl

@[simp, grind =]
lemma RationalMap.id_comp {X Y : Scheme.{u}} [IrreducibleSpace X] (f : X ⤏ Y) :
    (RationalMap.id X).comp f = f := by
  rw [← f.toRationalMap_representative, toRationalMap_comp, PartialMap.id_comp]

set_option backward.isDefEq.respectTransparency.types false in
lemma PartialIso.toPartialMap_comp_symm [PreirreducibleSpace X] [Nonempty Y] (f : X.PartialIso Y) :
    f.toPartialMap.comp f.symm.toPartialMap =
      (PartialMap.id X).restrict f.source f.dense_source le_top := by
  ext1
  · -- This change seems hard to remove
    change f.source.ι ''ᵁ f.iso.hom ⁻¹ᵁ f.target.ι ⁻¹ᵁ f.target = f.source
    rw [Opens.ι_preimage_self, Hom.preimage_top, Opens.ι_image_top]
  · -- This change seems hard to remove
    change (f.source.ι.isoImage (f.iso.hom ⁻¹ᵁ f.target.ι ⁻¹ᵁ f.target)).inv ≫
      (f.iso.hom ≫ f.target.ι) ∣_ f.target ≫ f.iso.inv ≫ f.source.ι = _
    simp_rw [morphismRestrict_comp, Opens.morphismRestrict_ι, homOfLE_ι,
      morphismRestrict_ι, Category.assoc, Iso.hom_inv_id_assoc, Hom.isoImage_inv_ι, isoOfEq_hom,
      PartialMap.restrict_hom, PartialMap.id_domain, PartialMap.id_hom, topIso_hom, homOfLE_ι]
    exact (X.homOfLE_ι _).symm

set_option backward.isDefEq.respectTransparency.types false in
lemma PartialIso.symm_toPartialMap_comp [Nonempty X] [PreirreducibleSpace Y] (f : X.PartialIso Y) :
    f.symm.toPartialMap.comp f.toPartialMap =
      (PartialMap.id Y).restrict f.target f.dense_target le_top := by
  ext1
  · -- This change seems hard to remove
    change f.target.ι ''ᵁ f.iso.inv ⁻¹ᵁ f.source.ι ⁻¹ᵁ f.source = f.target
    rw [Opens.ι_preimage_self, Hom.preimage_top, Opens.ι_image_top]
  · -- This change seems hard to remove
    change (f.target.ι.isoImage (f.iso.inv ⁻¹ᵁ f.source.ι ⁻¹ᵁ f.source)).inv ≫
      (f.iso.inv ≫ f.source.ι) ∣_ f.source ≫ f.iso.hom ≫ f.target.ι = _
    simp_rw [morphismRestrict_comp, Opens.morphismRestrict_ι, homOfLE_ι,
      morphismRestrict_ι, Category.assoc, Iso.inv_hom_id_assoc, Hom.isoImage_inv_ι, isoOfEq_hom,
      PartialMap.restrict_hom, PartialMap.id_domain, PartialMap.id_hom, topIso_hom, homOfLE_ι]
    exact (Y.homOfLE_ι _).symm

set_option backward.isDefEq.respectTransparency false in
/-- One-sided helper lemma for `PartialMap.exists_partialIso_of_comp_equiv_id`. -/
private lemma PartialMap.exists_partialIso_of_comp_equiv_id_aux
    [PreirreducibleSpace X] [Nonempty Y]
    (f : X.PartialMap Y) [IsDominant f.hom] (g : Y.PartialMap X)
    {W : X.Opens} (hW : W ≤ (f.comp g).domain)
    (h : X.homOfLE hW ≫ (f.comp g).hom = W.ι) (W' : Y.Opens) :
    ∃ F : (W ⊓ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ W').toScheme ⟶ (W' ⊓ g.domain.ι ''ᵁ g.hom ⁻¹ᵁ W).toScheme,
      F ≫ Opens.ι _ = X.homOfLE (inf_le_right.trans (f.domain.ι_image_le _)) ≫ f.hom ∧
      F ≫ Y.homOfLE (inf_le_right.trans (g.domain.ι_image_le _)) ≫ g.hom = Opens.ι _ := by
  have hWf : W ≤ f.domain := hW.trans (f.domain.ι_image_le _)
  let k := X.homOfLE hW ≫ (f.domain.ι.isoImage _).inv ≫ f.hom ∣_ g.domain
  have hk₁ : k ≫ g.domain.ι = X.homOfLE hWf ≫ f.hom := by simp [k]
  have hk₂ : k ≫ g.hom = W.ι := by simpa [k] using h
  let A := W ⊓ f.domain.ι ''ᵁ f.hom ⁻¹ᵁ W'
  let B := W' ⊓ g.domain.ι ''ᵁ g.hom ⁻¹ᵁ W
  have hA : A ≤ W := inf_le_left
  have hB : B ≤ g.domain := inf_le_right.trans (g.domain.ι_image_le _)
  have : Set.range (X.homOfLE hA ≫ k) ⊆ Set.range (Y.homOfLE hB) := by
    rintro _ ⟨a, rfl⟩
    rw [← Hom.coe_opensRange, opensRange_homOfLE]
    refine ⟨?_, (X.homOfLE hA ≫ k) a, ?_, rfl⟩
    · rw [← Scheme.Hom.comp_apply, Category.assoc, hk₁, homOfLE_homOfLE_assoc]
      refine (f.domain.mem_ι_image_iff (x := X.homOfLE (hA.trans hWf) a) (V := f.hom ⁻¹ᵁ W')).mp ?_
      rw [homOfLE_apply]
      exact a.property.2
    · rw [TopologicalSpace.Opens.map_coe, Set.mem_preimage, ← Scheme.Hom.comp_apply,
        Category.assoc, hk₂]
      exact (X.homOfLE hA a).property
  refine ⟨IsOpenImmersion.lift (Y.homOfLE hB) _ this, ?_, ?_⟩
  · rw [← Y.homOfLE_ι hB, IsOpenImmersion.lift_fac_assoc, Category.assoc, hk₁,
      homOfLE_homOfLE_assoc]
  · rw [IsOpenImmersion.lift_fac_assoc, Category.assoc, hk₂, homOfLE_ι]

set_option backward.isDefEq.respectTransparency false in
set_option backward.defeqAttrib.useBackward true in
/-- If a pair of dominant partial maps `f` and `g` compose to the identity on both sides
(up to equivalence), they can be represented by a partial isomorphism. -/
lemma PartialMap.exists_partialIso_of_comp_equiv_id [IrreducibleSpace X] [IrreducibleSpace Y]
    {f : X.PartialMap Y} [IsDominant f.hom] {g : Y.PartialMap X} [IsDominant g.hom]
    (hfg : (f.comp g).equiv (.id X)) (hgf : (g.comp f).equiv (.id Y)) :
    ∃ (φ : X.PartialIso Y) (hf : φ.source ≤ f.domain) (hg : φ.target ≤ g.domain),
      φ.toPartialMap = f.restrict φ.source φ.dense_source hf ∧
      φ.symm.toPartialMap = g.restrict φ.target φ.dense_target hg := by
  rw [PartialMap.equiv_id_iff] at hfg hgf
  obtain ⟨W, hW₁, hW₂, h₁⟩ := hfg
  obtain ⟨W', hW'₁, hW'₂, h₂⟩ := hgf
  obtain ⟨F, hF₁, hF₂⟩ := f.exists_partialIso_of_comp_equiv_id_aux g hW₂ h₁ W'
  obtain ⟨G, hG₁, hG₂⟩ := g.exists_partialIso_of_comp_equiv_id_aux f hW'₂ h₂ W
  refine ⟨⟨_, ?_, _, ?_, ⟨F, G, ?_, ?_⟩⟩, inf_le_right.trans (f.domain.ι_image_le _),
    inf_le_right.trans (g.domain.ι_image_le _), ?_, ?_⟩
  · refine hW₁.inter_of_isOpen_left ?_ W.is_open'
    exact (f.comp ((PartialMap.id Y).restrict W' hW'₁ le_top)).dense_domain
  · refine hW'₁.inter_of_isOpen_left ?_ W'.is_open'
    exact (g.comp ((PartialMap.id X).restrict W hW₁ le_top)).dense_domain
  · rw [← cancel_mono (Opens.ι _), Category.assoc, hG₁, hF₂, Category.id_comp]
  · rw [← cancel_mono (Opens.ι _), Category.assoc, hF₁, hG₂, Category.id_comp]
  · exact PartialMap.ext _ _ rfl (by simp [hF₁])
  · exact PartialMap.ext _ _ rfl (by simp [hG₁])

end AlgebraicGeometry.Scheme
