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

We define the morphism property of finite étale morphisms of schemes and show its basic properties.
Statements about a single morphism `f` should assume `[IsFinite f] [Etale f]`.

## Main definitions and results

- `AlgebraicGeometry.finiteEtale`: The morphism property of finite étale morphisms.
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

set_option backward.isDefEq.respectTransparency.types false in
instance : HasAffineProperty finiteEtale (affineAnd fun f ↦ f.Finite ∧ f.Etale) := by
  rw [HasAffineProperty.iff]
  refine ⟨inferInstance, ?_⟩
  ext X Y f _
  change _ ↔ IsFinite f ∧ Etale f
  rw [affineAnd_apply, HasAffineProperty.iff_of_isAffine (P := @IsFinite), and_assoc]
  refine and_congr_right fun _ ↦ and_congr_right fun _ ↦ ?_
  rw [HasRingHomProperty.iff_of_isAffine (P := @Etale)]

set_option backward.isDefEq.respectTransparency.types false in
instance : finiteEtale.{u}.IsMultiplicative := inferInstance

set_option backward.isDefEq.respectTransparency.types false in
instance : finiteEtale.{u}.IsStableUnderBaseChange := inferInstance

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

end AlgebraicGeometry
