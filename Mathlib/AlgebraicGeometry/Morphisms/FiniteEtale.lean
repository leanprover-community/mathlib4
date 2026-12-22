/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.Morphisms.Etale
public import Mathlib.AlgebraicGeometry.Morphisms.Finite
public import Mathlib.AlgebraicGeometry.Morphisms.FlatMono

/-!
# Finite étale morphisms

We define the morphism property of finite étale morphisms of schemes and the category of schemes
finite étale over a scheme `X`, and show their basic properties.
Statements about a single morphism `f` should assume `[IsFinite f] [Etale f]`.

## Main definitions and results

- `AlgebraicGeometry.finiteEtale`: The morphism property of finite étale morphisms.
- `AlgebraicGeometry.Scheme.FiniteEtale`: The category of schemes finite étale over a scheme `X`.
- `AlgebraicGeometry.mono_iff_isOpenImmersion_and_isClosedImmersion`: A finite étale morphism is a
  monomorphism if and only if it is an open and closed immersion.
-/

@[expose] public section

universe u

open CategoryTheory Limits MorphismProperty

namespace AlgebraicGeometry

variable {X Y : Scheme.{u}}

/-- The morphism property of finite étale morphisms of schemes. -/
abbrev finiteEtale : MorphismProperty Scheme.{u} := @IsFinite ⊓ @Etale

namespace finiteEtale

instance : HasAffineProperty finiteEtale (affineAnd fun f ↦ f.Finite ∧ f.Etale) :=
  HasAffineProperty.affineAnd_inf inferInstance

instance : finiteEtale.{u}.IsMultiplicative := .inf

instance : finiteEtale.{u}.IsStableUnderBaseChange := .inf

instance : finiteEtale.{u}.HasOfPostcompProperty finiteEtale where
  of_postcomp f g hg hfg := by
    obtain ⟨_, _⟩ := hg
    obtain ⟨_, _⟩ := hfg
    exact ⟨.of_comp f g, .of_comp f g⟩

end finiteEtale

/-- A finite étale morphism is a monomorphism if and only if it is the inclusion of an open and
closed subscheme. -/
lemma mono_iff_isOpenImmersion_and_isClosedImmersion (f : X ⟶ Y) [IsFinite f] [Etale f] :
    Mono f ↔ IsOpenImmersion f ∧ IsClosedImmersion f :=
  ⟨fun _ ↦ ⟨.of_flat_of_mono f, (IsClosedImmersion.iff_isFinite_and_mono f).mpr
    ⟨inferInstance, ‹_›⟩⟩, fun ⟨_, _⟩ ↦ inferInstance⟩

namespace Scheme

/-- The category `FiniteEtale X` is the category of schemes finite étale over `X`. -/
@[implicit_reducible]
protected def FiniteEtale (X : Scheme.{u}) : Type _ := MorphismProperty.Over finiteEtale ⊤ X
deriving Category, HasPullbacks, HasFiniteLimits

namespace FiniteEtale

variable (X : Scheme.{u})

instance (Y : X.FiniteEtale) : dsimp% IsFinite Y.hom := Y.prop.1

instance (Y : X.FiniteEtale) : dsimp% Etale Y.hom := Y.prop.2

variable {X} in
instance {Y Z : X.FiniteEtale} (f : Y ⟶ Z) : IsFinite f.left := by
  have : IsFinite (f.left ≫ Z.hom) := by rw [CategoryTheory.Over.w]; infer_instance
  exact .of_comp f.left Z.hom

variable {X} in
instance {Y Z : X.FiniteEtale} (f : Y ⟶ Z) : Etale f.left := by
  have : Etale (f.left ≫ Z.hom) := by rw [CategoryTheory.Over.w]; infer_instance
  exact .of_comp f.left Z.hom

/-- The forgetful functor from schemes finite étale over `X` to schemes over `X`. -/
@[implicit_reducible]
def forget : X.FiniteEtale ⥤ Over X :=
  MorphismProperty.Over.forget finiteEtale ⊤ X

/-- The forgetful functor from schemes finite étale over `X` to schemes over `X` is
fully faithful. -/
def forgetFullyFaithful : (forget X).FullyFaithful :=
  MorphismProperty.Comma.forgetFullyFaithful _ _ _

instance : (forget X).Full :=
  (forgetFullyFaithful X).full

instance : (forget X).Faithful :=
  (forgetFullyFaithful X).faithful

instance : PreservesFiniteLimits (forget X) :=
  inferInstanceAs (PreservesFiniteLimits (MorphismProperty.Over.forget _ ⊤ X))

@[simp]
lemma forget_obj_left (Y : X.FiniteEtale) : ((forget X).obj Y).left = Y.left := rfl

@[simp]
lemma forget_obj_hom (Y : X.FiniteEtale) : ((forget X).obj Y).hom = Y.hom := rfl

@[simp]
lemma forget_map_left {Y Z : X.FiniteEtale} (f : Y ⟶ Z) : ((forget X).map f).left = f.left := rfl

variable {X}

/-- Construct an object of `X.FiniteEtale` from a finite étale morphism `f : Y ⟶ X`. -/
abbrev mk {Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Etale f] : X.FiniteEtale :=
  MorphismProperty.Over.mk _ f ⟨inferInstance, inferInstance⟩

@[simp]
lemma forget_mk {Y : Scheme.{u}} (f : Y ⟶ X) [IsFinite f] [Etale f] :
    (forget X).obj (.mk f) = Over.mk f := rfl

lemma mono_iff {Y Z : X.FiniteEtale} (f : Y ⟶ Z) :
    Mono f ↔ IsOpenImmersion f.left ∧ IsClosedImmersion f.left := by
  rw [← mono_iff_isOpenImmersion_and_isClosedImmersion]
  exact ⟨fun _ ↦ inferInstanceAs <| Mono ((forget X ⋙ Over.forget X).map f),
    fun h ↦ (forget X ⋙ Over.forget X).mono_of_mono_map h⟩

/-- The base change functor along `f : X ⟶ Y` for finite étale schemes. -/
@[implicit_reducible]
noncomputable def pullback {Y : Scheme.{u}} (f : X ⟶ Y) : Y.FiniteEtale ⥤ X.FiniteEtale :=
  MorphismProperty.Over.pullback finiteEtale ⊤ f

@[simp]
lemma pullback_obj_left {Y : Scheme.{u}} (f : X ⟶ Y) (Z : Y.FiniteEtale) :
    ((pullback f).obj Z).left = Limits.pullback Z.hom f := rfl

@[simp]
lemma pullback_obj_hom {Y : Scheme.{u}} (f : X ⟶ Y) (Z : Y.FiniteEtale) :
    ((pullback f).obj Z).hom = pullback.snd Z.hom f := rfl

@[simp]
lemma pullback_map_left {Y : Scheme.{u}} (f : X ⟶ Y) {Z W : Y.FiniteEtale} (g : Z ⟶ W) :
    ((pullback f).map g).left = pullback.lift (pullback.fst Z.hom f ≫ g.left)
      (pullback.snd Z.hom f) (by simp [pullback.condition]) := rfl

end FiniteEtale

end Scheme

end AlgebraicGeometry
