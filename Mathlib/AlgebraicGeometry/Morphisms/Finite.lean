/-
Copyright (c) 2024 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten, Andrew Yang
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Integral
public import Mathlib.RingTheory.RingHom.Finite

import Mathlib.Algebra.Category.Ring.Epi
import Mathlib.RingTheory.Finiteness.Prod

/-!
# Finite morphisms of schemes

A morphism of schemes `f : X ⟶ Y` is finite if the preimage
of an arbitrary affine open subset of `Y` is affine and the induced ring map is finite.

It is equivalent to ask only that `Y` is covered by affine opens whose preimage is affine
and the induced ring map is finite.

Also see `AlgebraicGeometry.IsFinite.finite_preimage_singleton` in
`Mathlib/AlgebraicGeometry/Fiber.lean` for the fact that finite morphisms have finite fibers.
-/

public section

universe v u

open CategoryTheory TopologicalSpace Opposite MorphismProperty

namespace AlgebraicGeometry

/-- A morphism of schemes `X ⟶ Y` is finite if
the preimage of any affine open subset of `Y` is affine and the induced ring
hom is finite. -/
@[mk_iff]
class IsFinite {X Y : Scheme} (f : X ⟶ Y) : Prop extends IsAffineHom f where
  finite_app (f) (U : Y.Opens) (hU : IsAffineOpen U) : (f.app U).hom.Finite

/-- The morphism property `IsFinite`. -/
abbrev Scheme.isFinite : MorphismProperty Scheme.{u} := @IsFinite

@[simp]
lemma Scheme.isFinite_apply {X Y : Scheme.{u}} (f : X ⟶ Y) :
    Scheme.isFinite f ↔ IsFinite f := Iff.rfl

alias Scheme.Hom.finite_app := IsFinite.finite_app

namespace IsFinite

instance : HasAffineProperty Scheme.isFinite
    (fun X _ f _ ↦ IsAffine X ∧ RingHom.Finite (f.appTop).hom) := by
  change HasAffineProperty Scheme.isFinite (affineAnd RingHom.Finite)
  rw [HasAffineProperty.affineAnd_iff _ RingHom.finite_respectsIso
    RingHom.finite_localizationPreserves.away RingHom.finite_ofLocalizationSpan]
  simp [isFinite_iff]

set_option backward.isDefEq.respectTransparency.types false in
instance : IsStableUnderComposition Scheme.isFinite :=
  HasAffineProperty.affineAnd_isStableUnderComposition inferInstance
    RingHom.finite_stableUnderComposition

set_option backward.isDefEq.respectTransparency.types false in
instance : IsStableUnderBaseChange Scheme.isFinite :=
  HasAffineProperty.affineAnd_isStableUnderBaseChange inferInstance
    RingHom.finite_respectsIso RingHom.finite_isStableUnderBaseChange

set_option backward.isDefEq.respectTransparency.types false in
instance : ContainsIdentities Scheme.isFinite :=
  HasAffineProperty.affineAnd_containsIdentities inferInstance
    RingHom.finite_respectsIso RingHom.finite_containsIdentities

instance : IsMultiplicative Scheme.isFinite where

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma SpecMap_iff {R S : CommRingCat.{u}} (f : R ⟶ S) :
    IsFinite (Spec.map f) ↔ f.hom.Finite := by
  rw [← Scheme.isFinite_apply, HasAffineProperty.iff_of_isAffine (P := Scheme.isFinite),
    and_iff_right (by infer_instance),
    RingHom.finite_respectsIso.arrow_mk_iso_iff (arrowIsoΓSpecOfIsAffine f)]

variable {X Y Z : Scheme.{u}} (f : X ⟶ Y)

instance (priority := 900) [IsIso f] : IsFinite f := of_isIso Scheme.isFinite f

instance {Z : Scheme.{u}} (g : Y ⟶ Z) [IsFinite f] [IsFinite g] : IsFinite (f ≫ g) :=
  IsStableUnderComposition.comp_mem f g ‹IsFinite f› ‹IsFinite g›

instance (f : X ⟶ Z) (g : Y ⟶ Z) [IsFinite g] : IsFinite (Limits.pullback.fst f g) :=
  Scheme.isFinite.pullback_fst _ _ inferInstance

instance (f : X ⟶ Z) (g : Y ⟶ Z) [IsFinite f] : IsFinite (Limits.pullback.snd f g) :=
  Scheme.isFinite.pullback_snd _ _ inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance (f : X ⟶ Y) (V : Y.Opens) [IsFinite f] : IsFinite (f ∣_ V) :=
  IsZariskiLocalAtTarget.restrict ‹_› V

set_option backward.isDefEq.respectTransparency.types false in
lemma iff_isIntegralHom_and_locallyOfFiniteType :
    IsFinite f ↔ IsIntegralHom f ∧ LocallyOfFiniteType f := by
  wlog hY : IsAffine Y
  · rw [← Scheme.isFinite_apply,
      IsZariskiLocalAtTarget.iff_of_openCover (P := Scheme.isFinite) Y.affineCover,
      ← Scheme.isIntegralHom_apply,
      IsZariskiLocalAtTarget.iff_of_openCover (P := Scheme.isIntegralHom) Y.affineCover,
      ← Scheme.locallyOfFiniteType_apply,
      IsZariskiLocalAtTarget.iff_of_openCover (P := Scheme.locallyOfFiniteType) Y.affineCover]
    simp_rw [this, forall_and]
  rw [← Scheme.isFinite_apply, HasAffineProperty.iff_of_isAffine (P := Scheme.isFinite),
    ← Scheme.isIntegralHom_apply, HasAffineProperty.iff_of_isAffine (P := Scheme.isIntegralHom),
    RingHom.finite_iff_isIntegral_and_finiteType, ← and_assoc]
  refine and_congr_right fun ⟨_, _⟩ ↦
    (HasRingHomProperty.iff_of_isAffine (P := Scheme.locallyOfFiniteType)).symm

lemma eq_inf :
    Scheme.isFinite = Scheme.isIntegralHom ⊓ Scheme.locallyOfFiniteType := by
  ext; exact IsFinite.iff_isIntegralHom_and_locallyOfFiniteType _

instance (priority := 900) [IsFinite f] : IsIntegralHom f :=
  ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mp ‹_›).1

instance (priority := 900) [IsFinite f] : LocallyOfFiniteType f :=
  ((IsFinite.iff_isIntegralHom_and_locallyOfFiniteType f).mp ‹_›).2

set_option backward.isDefEq.respectTransparency false in
lemma _root_.AlgebraicGeometry.IsClosedImmersion.iff_isFinite_and_mono :
    IsClosedImmersion f ↔ IsFinite f ∧ Mono f := by
  wlog hY : IsAffine Y
  · rw [← monomorphisms.iff, ← Scheme.isFinite_apply,
      IsZariskiLocalAtTarget.iff_of_openCover (P := Scheme.isFinite) Y.affineCover,
      ← Scheme.isClosedImmersion_apply,
      IsZariskiLocalAtTarget.iff_of_openCover (P := Scheme.isClosedImmersion) Y.affineCover,
      IsZariskiLocalAtTarget.iff_of_openCover (P := monomorphisms _) Y.affineCover]
    simp_rw [this, forall_and]
  rw [← Scheme.isClosedImmersion_apply,
    HasAffineProperty.iff_of_isAffine (P := Scheme.isClosedImmersion),
    ← Scheme.isFinite_apply, HasAffineProperty.iff_of_isAffine (P := Scheme.isFinite),
    RingHom.surjective_iff_epi_and_finite, @and_comm (Epi _), ← and_assoc]
  refine and_congr_right fun ⟨_, _⟩ ↦
    Iff.trans ?_ (arrow_mk_iso_iff (monomorphisms _) (arrowIsoSpecΓOfIsAffine f).symm)
  trans Mono (f.app ⊤).op
  · exact ⟨fun h ↦ inferInstance, fun h ↦ show Epi (f.app ⊤).op.unop by infer_instance⟩
  exact (Functor.mono_map_iff_mono Scheme.Spec _).symm

lemma _root_.AlgebraicGeometry.IsClosedImmersion.eq_isFinite_inf_mono :
    Scheme.isClosedImmersion = (Scheme.isFinite ⊓ monomorphisms Scheme : MorphismProperty _) := by
  ext; exact IsClosedImmersion.iff_isFinite_and_mono _

instance (priority := 900) (f : X ⟶ Y) [IsClosedImmersion f] : IsFinite f :=
  ((IsClosedImmersion.iff_isFinite_and_mono f).mp ‹_›).1

instance : MorphismProperty.HasOfPostcompProperty Scheme.isFinite Scheme.isSeparated :=
  MorphismProperty.hasOfPostcompProperty_iff_le_diagonal.mpr
    fun _ _ _ _ ↦ inferInstanceAs (IsFinite _)

lemma of_comp (f : X ⟶ Y) (g : Y ⟶ Z) [IsFinite (f ≫ g)] [IsSeparated g] :
    IsFinite f := MorphismProperty.of_postcomp _ _ g ‹_› ‹_›

lemma comp_iff {f : X ⟶ Y} {g : Y ⟶ Z} [IsFinite g] :
    IsFinite (f ≫ g) ↔ IsFinite f :=
  ⟨fun _ ↦ .of_comp f g, fun _ ↦ inferInstance⟩

set_option backward.isDefEq.respectTransparency.types false in
instance {U V X : Scheme.{u}} (f : U ⟶ X) (g : V ⟶ X) [IsFinite f] [IsFinite g] :
    IsFinite (Limits.coprod.desc f g) := by
  refine HasAffineProperty.coprodDesc_affineAnd inferInstance RingHom.finite_respectsIso
    ?_ _ _ ‹_› ‹_›
  intros R S T _ _ _ f g _ _
  algebraize [f, g]
  refine RingHom.finite_algebraMap.mpr inferInstance

end IsFinite

set_option backward.isDefEq.respectTransparency.types false in
lemma Scheme.Hom.finite_appTop {X Y : Scheme.{u}} (f : X ⟶ Y) [IsAffine Y] [IsFinite f] :
    f.appTop.hom.Finite :=
  (HasAffineProperty.iff_of_isAffine (P := Scheme.isFinite).mp inferInstance).2

set_option backward.isDefEq.respectTransparency.types false in
/-- If `X` is a Jacobson scheme and `k` is a field,
`Spec(k) ⟶ X` is finite iff it is (locally) of finite type.
(The statement is more general to allow the empty scheme as well) -/
lemma isFinite_iff_locallyOfFiniteType_of_jacobsonSpace
    {X Y : Scheme.{u}} {f : X ⟶ Y} [Subsingleton X] [IsReduced X] [JacobsonSpace Y] :
    IsFinite f ↔ LocallyOfFiniteType f := by
  wlog hY : ∃ S, Y = Spec S generalizing X Y
  · rw [← Scheme.isFinite_apply,
      IsZariskiLocalAtTarget.iff_of_openCover (P := Scheme.isFinite) Y.affineCover,
      ← Scheme.locallyOfFiniteType_apply,
      IsZariskiLocalAtTarget.iff_of_openCover (P := Scheme.locallyOfFiniteType) Y.affineCover]
    have inst (i) := ((Y.affineCover.pullback₁ f).f i).isOpenEmbedding.injective.subsingleton
    have inst (i) := isReduced_of_isOpenImmersion ((Y.affineCover.pullback₁ f).f i)
    have inst (i) := JacobsonSpace.of_isOpenEmbedding (Y.affineCover.f i).isOpenEmbedding
    exact forall_congr' fun i ↦ this ⟨_, rfl⟩
  obtain ⟨S, rfl⟩ := hY
  wlog hX : ∃ R, X = Spec R generalizing X
  · rw [← Scheme.isFinite_apply,
      ← MorphismProperty.cancel_left_of_respectsIso (P := Scheme.isFinite) X.isoSpec.inv,
      ← Scheme.locallyOfFiniteType_apply,
      ← MorphismProperty.cancel_left_of_respectsIso (P := Scheme.locallyOfFiniteType) X.isoSpec.inv]
    have inst := X.isoSpec.inv.isOpenEmbedding.injective.subsingleton
    refine this ⟨_, rfl⟩
  cases isEmpty_or_nonempty X
  · exact ⟨inferInstance, inferInstance⟩
  have : IrreducibleSpace X := ⟨‹_›⟩
  obtain ⟨R, rfl⟩ := hX
  have : IsDomain R := (affine_isIntegral_iff R).mp (isIntegral_of_irreducibleSpace_of_isReduced _)
  obtain ⟨φ, rfl⟩ := Spec.map_surjective f
  rw [IsFinite.SpecMap_iff, ← Scheme.locallyOfFiniteType_apply,
    HasRingHomProperty.Spec_iff (P := Scheme.locallyOfFiniteType)]
  have := (PrimeSpectrum.t1Space_iff_isField (R := R)).mp (show T1Space (Spec R) by infer_instance)
  let := this.toField
  let := φ.hom.toAlgebra
  have := PrimeSpectrum.isJacobsonRing_iff_jacobsonSpace.mpr ‹_›
  change Module.Finite _ _ ↔ Algebra.FiniteType _ _
  exact ⟨fun _ ↦ inferInstance, fun _ ↦ finite_of_finite_type_of_isJacobsonRing _ _⟩

@[stacks 01TB "(1) => (3)"]
lemma Scheme.Hom.closedPoints_subset_preimage_closedPoints
    {X Y : Scheme.{u}} (f : X ⟶ Y) [JacobsonSpace Y] [LocallyOfFiniteType f] :
    closedPoints X ⊆ f ⁻¹' closedPoints Y := by
  intro x hx
  have := isClosed_singleton_iff_isClosedImmersion.mp hx
  have := (isFinite_iff_locallyOfFiniteType_of_jacobsonSpace
    (f := X.fromSpecResidueField x ≫ f)).mpr inferInstance
  simpa [Set.range_comp, Scheme.range_fromSpecResidueField] using
    (X.fromSpecResidueField x ≫ f).isClosedMap.isClosed_range

@[deprecated (since := "2026-09-17")]
alias Scheme.Hom.closePoints_subset_preimage_closedPoints :=
  Scheme.Hom.closedPoints_subset_preimage_closedPoints

set_option backward.isDefEq.respectTransparency.types false in
@[stacks 01TB "(1) => (2)"]
lemma isClosed_singleton_iff_locallyOfFiniteType {X : Scheme.{u}} [JacobsonSpace X] {x : X} :
    IsClosed {x} ↔ LocallyOfFiniteType (X.fromSpecResidueField x) := by
  constructor
  · exact fun H ↦ have := isClosed_singleton_iff_isClosedImmersion.mp H; inferInstance
  · intro H
    simpa using (X.fromSpecResidueField x).closedPoints_subset_preimage_closedPoints
      (IsLocalRing.isClosed_singleton_closedPoint _)

end AlgebraicGeometry
