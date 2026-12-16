/-
Copyright (c) 2023 Jujian Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jujian Zhang
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Injective objects in the category of $R$-modules

In this file, we prove that the injective modules are the injective objects in the category of
modules.

## Main results

* `Module.injective_iff_injective_object`: a module is an injective module if and only if it is an
  injective object.
-/

public section

open CategoryTheory

universe u v
variable (R : Type u) (M : Type v) [Ring R] [AddCommGroup M] [Module R M]
namespace Module

theorem injective_object_of_injective_module [inj : Injective R M] :
    CategoryTheory.Injective (ModuleCat.of R M) where
  factors g f m :=
    have ⟨l, h⟩ := inj.out f.hom ((ModuleCat.mono_iff_injective f).mp m) g.hom
    ⟨ModuleCat.ofHom l, by ext x; simpa using h x⟩

theorem injective_module_of_injective_object
    [inj : CategoryTheory.Injective <| ModuleCat.of R M] :
    Module.Injective R M where
  out X Y _ _ _ _ f hf g := by
    have : CategoryTheory.Mono (ModuleCat.ofHom f) := (ModuleCat.mono_iff_injective _).mpr hf
    obtain ⟨l, h⟩ := inj.factors (ModuleCat.ofHom g) (ModuleCat.ofHom f)
    obtain rfl := ModuleCat.hom_ext_iff.mp h
    exact ⟨l.hom, fun _ => rfl⟩

theorem injective_iff_injective_object :
    Module.Injective R M ↔
    CategoryTheory.Injective (ModuleCat.of R M) :=
  ⟨fun _ => injective_object_of_injective_module R M,
   fun _ => injective_module_of_injective_object R M⟩

end Module

namespace ModuleCat

instance injective_of_isDivisibleBy [IsPrincipalIdealRing R] [IsDivisibleBy M R] :
    Injective (C := ModuleCat R) (ModuleCat.of R M) :=
  Module.injective_object_of_injective_module (inj := Module.Baer.of_isDivisibleBy.injective)

theorem injective_iff_isDivisibleBy {R : Type u} [CommRing R] [NoZeroDivisors R]
    [IsPrincipalIdealRing R] {M : Type v} [AddCommGroup M] [Module R M] [Small.{v, u} R] :
    Injective (C := ModuleCat R) (ModuleCat.of R M) ↔ IsDivisibleBy M R := by
  rw [← Module.injective_iff_isDivisibleBy, Module.injective_iff_injective_object]

instance ulift_injective_of_injective.{v'} [Small.{v} R]
    [CategoryTheory.Injective <| ModuleCat.of R M] :
    CategoryTheory.Injective <| ModuleCat.of R (ULift.{v'} M) :=
  Module.injective_object_of_injective_module
    (inj := Module.ulift_injective_of_injective
      (inj := Module.injective_module_of_injective_object _ _))

end ModuleCat
