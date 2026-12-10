/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.DerivedCategory.FullyFaithful
public import Mathlib.Algebra.Homology.DerivedCategory.KInjective
public import Mathlib.Algebra.Homology.DerivedCategory.TStructure
public import Mathlib.Algebra.Homology.HomotopyCategory.Plus
public import Mathlib.CategoryTheory.Triangulated.LocalizingSubcategory
public import Mathlib.CategoryTheory.Triangulated.TStructure.Induced

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The bounded below derived category

Let `C` be an abelian category. In this file, we show that
the bounded below derived category `DerivedCategory.Plus C` (defined
as a full subcategory of `DerivedCategory C`) is the localization
of the bounded below homotopy category `HomotopyCategory.Plus C`
with respect to quasi-isomorphisms. We also show that it is the
localization of the category `CochainComplex.Plus C` of bounded
below cochain complexes with respect to quasi-isomorphisms.
-/

@[expose] public section

open CategoryTheory Category Triangulated Limits

variable {C : Type*} [Category* C] [Abelian C]

namespace HomotopyCategory.Plus

variable (C)

/-- The property of objects in `HomotopyCategory.Plus C` that is satisfied
by acyclic complexes. -/
abbrev subcategoryAcyclic :
    ObjectProperty (HomotopyCategory.Plus C) :=
  (HomotopyCategory.subcategoryAcyclic C).inverseImage (HomotopyCategory.Plus.ι C)

lemma quasiIso_eq_subcategoryAcyclic_trW :
    HomotopyCategory.Plus.quasiIso C = (subcategoryAcyclic C).trW := by
  ext K L f
  obtain ⟨M, g, h, mem⟩ := CategoryTheory.Pretriangulated.distinguished_cocone_triangle f
  have := (HomotopyCategory.subcategoryAcyclic C).trW_iff_of_distinguished _
    ((HomotopyCategory.Plus.ι C).map_distinguished _ mem)
  rw [← HomotopyCategory.quasiIso_eq_trW_subcategoryAcyclic] at this
  rwa [dsimp% (subcategoryAcyclic C).trW_iff_of_distinguished _ mem]

end HomotopyCategory.Plus

namespace DerivedCategory

open TStructure

variable [HasDerivedCategory C]

namespace Plus

/-- The localization functor `HomotopyCategory.Plus C ⥤ DerivedCategory.Plus C`. -/
@[implicit_reducible]
noncomputable def Qh : HomotopyCategory.Plus C ⥤ Plus C :=
  t.plus.lift (HomotopyCategory.Plus.ι _ ⋙ DerivedCategory.Qh) (by
    rintro ⟨K, hK⟩
    obtain ⟨K, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    obtain ⟨n, _⟩ := (HomotopyCategory.plus_quotient_obj_iff _).mp hK
    exact ⟨n, t.isGE_of_iso ((quotientCompQhIso C).symm.app K) n⟩)

noncomputable instance : (Qh : _ ⥤ Plus C).CommShift ℤ :=
  ObjectProperty.commShiftLift ..

instance : (Qh : _ ⥤ Plus C).IsTriangulated := by
  dsimp only [Qh]
  infer_instance

lemma Qh_map_bijective_of_isKInjective (K L : HomotopyCategory.Plus C)
    (_ : CochainComplex.IsKInjective L.obj.as) : Function.Bijective (Qh.map : (K ⟶ L) → _) := by
  have := CochainComplex.IsKInjective.Qh_map_bijective K.obj L.obj.as
  rw [← Function.Bijective.of_comp_iff _
    ((HomotopyCategory.Plus.fullyFaithfulι C).map_bijective _ _)] at this
  rwa [← Function.Bijective.of_comp_iff' (t.plus.fullyFaithfulι.map_bijective _ _)]

instance : (HomotopyCategory.plus C).IsVerdierRightLocalizing
    (HomotopyCategory.subcategoryAcyclic C) where
  fac {K L} φ hK hL := by
    obtain ⟨K : CochainComplex _ _, rfl⟩ := HomotopyCategory.quotient_obj_surjective K
    obtain ⟨L : CochainComplex _ _, rfl⟩ := HomotopyCategory.quotient_obj_surjective L
    simp only [HomotopyCategory.plus_quotient_obj_iff] at hL
    obtain ⟨n, hn⟩ := hL
    obtain ⟨φ, rfl⟩ := (HomotopyCategory.quotient _ _).map_surjective φ
    rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic] at hK
    refine ⟨(HomotopyCategory.quotient _ _).obj (K.truncGE n),
      (HomotopyCategory.quotient _ _).map (K.πTruncGE n),
      (HomotopyCategory.quotient _ _).map (CochainComplex.truncGEMap φ n ≫ inv (L.πTruncGE n)),
      ?_, ?_, by simp [← Functor.map_comp]⟩
    · simp only [HomotopyCategory.plus_quotient_obj_iff]
      exact ⟨n, inferInstance⟩
    · rw [HomotopyCategory.quotient_obj_mem_subcategoryAcyclic_iff_acyclic]
      exact hK.truncGE _

variable (C)

/-- The functor `DerivedCategory.Plus.Qh : HomotopyCategory.Plus C ⥤ DerivedCategory.Plus C`
is induced by `DerivedCategory.Qh : HomotopyCategory C (.up ℤ) ⥤ DerivedCategory C`. -/
@[simps! -isSimp]
noncomputable def QhCompιIsoιCompQh :
    Qh ⋙ Plus.ι ≅ HomotopyCategory.Plus.ι C ⋙ DerivedCategory.Qh := Iso.refl _

instance : NatTrans.CommShift (QhCompιIsoιCompQh C).hom ℤ :=
  ObjectProperty.commShift_liftCompιIso_hom ..

instance : (Qh (C := C)).EssSurj where
  mem_essImage := by
    intro ⟨X, n, K, e, h⟩
    refine ⟨⟨(HomotopyCategory.quotient C (ComplexShape.up ℤ)).obj K, ?_⟩,
      ⟨Plus.ι.preimageIso ((quotientCompQhIso C).app _ ≪≫ e.symm)⟩⟩
    simp only [HomotopyCategory.plus_quotient_obj_iff]
    exact ⟨n, h⟩

instance : Qh.IsLocalization (HomotopyCategory.Plus.subcategoryAcyclic C).trW :=
  ((HomotopyCategory.plus C).triangulatedLocalizerMorphism
    (HomotopyCategory.subcategoryAcyclic C)).isLocalization_of_isLocalizedFullyFaithful
      (QhCompιIsoιCompQh C).symm

instance : Qh.IsLocalization (HomotopyCategory.Plus.quasiIso C) := by
  rw [HomotopyCategory.Plus.quasiIso_eq_subcategoryAcyclic_trW]
  infer_instance

/-- The single functors `C ⥤ DerivedCategory.Plus C` for all `n : ℤ` along with
their compatibilities with shifts. -/
@[implicit_reducible]
noncomputable def singleFunctors : SingleFunctors C (Plus C) ℤ :=
  SingleFunctors.lift (DerivedCategory.singleFunctors C) Plus.ι
      (fun n => t.plus.lift (DerivedCategory.singleFunctor C n)
      (fun _ => ⟨n, inferInstance⟩))
      (fun _ => Iso.refl _)

/-- The single functor `C ⥤ DerivedCategory.Plus C` which sends `X : C` to the
single cochain complex with `X` sitting in degree `n : ℤ`. -/
noncomputable abbrev singleFunctor (n : ℤ) : C ⥤ Plus C := (singleFunctors C).functor n

/-- The single functors on `DerivedCategory.Plus C` are induced by the
single functors on `DerivedCategory C`. -/
noncomputable def singleFunctorιIso (n : ℤ) :
    singleFunctor C n ⋙ Plus.ι ≅ DerivedCategory.singleFunctor C n :=
  Iso.refl _

instance (n : ℤ) : (singleFunctor C n).Additive :=
  have : (singleFunctor C n ⋙ Plus.ι).Additive :=
    Functor.additive_of_iso (singleFunctorιIso C n).symm
  Functor.additive_of_comp_faithful _ Plus.ι

/-- The homology functor `DerivedCategory.Plus C ⥤ C` in degree `n : ℤ`. -/
@[implicit_reducible]
noncomputable def homologyFunctor (n : ℤ) : Plus C ⥤ C :=
  Plus.ι ⋙ DerivedCategory.homologyFunctor C n
deriving Functor.IsHomological

/-- The homology functors on `DerivedCategory.Plus C` are induced by the homology
functors on `DerivedCategory C`. -/
@[simps! -isSimp]
noncomputable def ιCompHomologyFunctorIso (n : ℤ) :
    Plus.ι ⋙ DerivedCategory.homologyFunctor C n ≅ homologyFunctor C n :=
  Iso.refl _

/-- Given `n : ℤ`, this is the isomorphism
`DerivedCategory.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.homologyFunctor C n ≅ 𝟭 C`. -/
@[simps! -isSimp hom_app inv_app]
noncomputable def singleFunctorCompHomologyFunctorIso (n : ℤ) :
    singleFunctor C n ⋙ homologyFunctor C n ≅ 𝟭 _ :=
  DerivedCategory.singleFunctorCompHomologyFunctorIso ..

instance : (Qh (C := C)).mapArrow.EssSurj :=
  Localization.essSurj_mapArrow _
    (HomotopyCategory.Plus.subcategoryAcyclic C).trW

variable {C}

/-- The canonical t-structure on `DerivedCategory.Plus C`. -/
noncomputable abbrev TStructure.t : TStructure (DerivedCategory.Plus C) :=
  (DerivedCategory.TStructure.t (C := C)).plus.tStructure DerivedCategory.TStructure.t

/-- Given `X : DerivedCategory.Plus C` and `n : ℤ`, this property means
that `X` is `≥ n` for the canonical t-structure. -/
abbrev IsGE (X : Plus C) (n : ℤ) : Prop := Plus.TStructure.t.IsGE X n

/-- Given `X : DerivedCategory.Plus C` and `n : ℤ`, this property means
that `X` is `≤ n` for the canonical t-structure. -/
abbrev IsLE (X : Plus C) (n : ℤ) : Prop := Plus.TStructure.t.IsLE X n

lemma isGE_ι_obj_iff (X : Plus C) (n : ℤ) :
    (ι.obj X).IsGE n ↔ X.IsGE n := by
  constructor
  all_goals exact fun h ↦ ⟨h.ge⟩

lemma isLE_ι_obj_iff (X : Plus C) (n : ℤ) :
    (ι.obj X).IsLE n ↔ X.IsLE n := by
  constructor
  all_goals exact fun h ↦ ⟨h.le⟩

instance (X : Plus C) (n : ℤ) [X.IsGE n] : (ι.obj X).IsGE n := by
  rw [isGE_ι_obj_iff]
  infer_instance

instance (X : Plus C) (n : ℤ) [X.IsLE n] : (ι.obj X).IsLE n := by
  rw [isLE_ι_obj_iff]
  infer_instance

noncomputable instance : (DerivedCategory.Plus.homologyFunctor C 0).ShiftSequence ℤ :=
  inferInstanceAs ((ι ⋙ DerivedCategory.homologyFunctor C 0).ShiftSequence ℤ)

instance (X : C) (n : ℤ) : ((singleFunctor C n).obj X).IsGE n := by
  rw [← isGE_ι_obj_iff]
  change DerivedCategory.TStructure.t.IsGE ((DerivedCategory.singleFunctor C n).obj X) n
  infer_instance

instance (X : C) (n : ℤ) : ((singleFunctor C n).obj X).IsLE n := by
  rw [← isLE_ι_obj_iff]
  change DerivedCategory.TStructure.t.IsLE ((DerivedCategory.singleFunctor C n).obj X) n
  infer_instance

lemma isZero_homology_of_isGE
    (X : Plus C) (n : ℤ) [X.IsGE n] (i : ℤ) (hi : i < n) :
    IsZero ((homologyFunctor C i).obj X) :=
  (ι.obj X).isZero_of_isGE n i hi

lemma isZero_homology_of_isLE
    (X : Plus C) (n : ℤ) [X.IsLE n] (i : ℤ) (hi : n < i) :
    IsZero ((homologyFunctor C i).obj X) :=
  (ι.obj X).isZero_of_isLE n i hi

lemma isIso_iff {X Y : Plus C} (f : X ⟶ Y) :
    IsIso f ↔ ∀ (n : ℤ), IsIso ((homologyFunctor C n).map f) := by
  refine ⟨fun _ _ ↦ inferInstance, fun _ ↦ ?_⟩
  have : IsIso (ι.map f) := by rwa [DerivedCategory.isIso_iff]
  exact isIso_of_fully_faithful ι _

/-- The localization functor `CochainComplex.Plus C ⥤ DerivedCategory.Plus C`. -/
@[implicit_reducible, simps! -isSimp map_hom]
noncomputable def Q : CochainComplex.Plus C ⥤ DerivedCategory.Plus C :=
  ObjectProperty.lift _ (CochainComplex.Plus.ι C ⋙ DerivedCategory.Q)
    (fun ⟨K, n, hn⟩ ↦ ⟨n, by dsimp; infer_instance⟩)

noncomputable instance : (Q (C := C)).CommShift ℤ := ObjectProperty.commShiftLift ..

variable (C) in
/-- The localization functor `CochainComplex.Plus C ⥤ DerivedCategory.Plus C` is
induced by `DerivedCategory.Q : CochainComplex C ℤ ⥤ DerivedCategory C`. -/
@[simps!]
noncomputable def QCompιIso :
    DerivedCategory.Plus.Q ⋙ Plus.ι ≅ CochainComplex.Plus.ι C ⋙ DerivedCategory.Q :=
  ObjectProperty.liftCompιIso ..

instance : (Q (C := C)).Additive :=
  have := Functor.additive_of_iso (QCompιIso C).symm
  Functor.additive_of_comp_faithful _ Plus.ι

instance : NatTrans.CommShift (QCompιIso C).hom ℤ :=
  ObjectProperty.commShift_liftCompιIso_hom ..

variable (C) in
/-- The natural isomorphism `HomotopyCategory.Plus.quotient C ⋙ Qh ≅ Q`. -/
@[simps!]
noncomputable def quotientCompQhIso : HomotopyCategory.Plus.quotient C ⋙ Qh ≅ Q :=
  NatIso.ofComponents (fun X ↦
    ObjectProperty.isoMk _ ((DerivedCategory.quotientCompQhIso C).app X.obj)) (fun _ ↦ by
      ext
      apply (DerivedCategory.quotientCompQhIso C).hom.naturality)

open Functor in
@[reassoc]
lemma whiskerRight_quotientCompQhIso_hom_ι :
    whiskerRight (quotientCompQhIso C).hom ι =
    (associator _ _ _).hom ≫ whiskerLeft _ (QhCompιIsoιCompQh C).hom ≫
    (associator _ _ _).inv ≫
    whiskerRight (HomotopyCategory.Plus.quotientCompιIso C).hom _ ≫ (associator _ _ _).hom ≫
    whiskerLeft _ (DerivedCategory.quotientCompQhIso C).hom ≫ (QCompιIso C).inv := by
  ext K
  dsimp
  simp [QCompιIso_inv_app, comp_id, id_comp,
    QhCompιIsoιCompQh_hom_app, HomotopyCategory.Plus.quotientCompιIso_hom_app,
    DerivedCategory.Qh.map_id ((HomotopyCategory.quotient _ (.up ℤ)).obj K.obj),
    dsimp% Category.id_comp ((DerivedCategory.quotientCompQhIso C).hom.app K.obj)]

instance : NatTrans.CommShift (quotientCompQhIso C).hom ℤ :=
  NatTrans.CommShift.of_comp_faithful ι (by
    rw [whiskerRight_quotientCompQhIso_hom_ι]
    infer_instance)

example : (HomotopyCategory.Plus.quotient C ⋙ Qh).IsLocalization
    (CochainComplex.Plus.quasiIso C) := by
  infer_instance

instance : Q.IsLocalization (CochainComplex.Plus.quasiIso C) :=
  Functor.IsLocalization.of_iso _ (quotientCompQhIso C)

lemma singleFunctor_obj (X : C) (n : ℤ) :
    (singleFunctor C n).obj X =
      DerivedCategory.Plus.Q.obj ((CochainComplex.Plus.singleFunctor C n).obj X) := rfl

lemma singleFunctor_map {X Y : C} (f : X ⟶ Y) (n : ℤ) :
    (singleFunctor C n).map f =
      DerivedCategory.Plus.Q.map ((CochainComplex.Plus.singleFunctor C n).map f) := rfl

variable (C) in
/-- The functor `singleFunctor C n : C ⥤ DerivedCategory.Plus C` is induced by
`CochainComplex.Plus.singleFunctor C n : C ⥤ CochainComplex.Plus C`. -/
@[simps! hom_app inv_app]
noncomputable def singleFunctorIso (n : ℤ) :
    CochainComplex.Plus.singleFunctor C n ⋙ DerivedCategory.Plus.Q ≅ singleFunctor C n :=
  Iso.refl _

end Plus

end DerivedCategory
