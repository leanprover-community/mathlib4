/-
Copyright (c) 2023 Jujian Zhang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jujian Zhang
-/
module

public import Mathlib.Algebra.Category.ModuleCat.EpiMono
public import Mathlib.Algebra.Module.Injective
public import Mathlib.CategoryTheory.Preadditive.Injective.Basic
public import Mathlib.GroupTheory.Divisible
public import Mathlib.RingTheory.PrincipalIdealDomain

import Mathlib.RingTheory.Ideal.Basis

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Injective objects in the category of $R$-modules

In this file, we prove that the injective modules are the injective objects in the category of
modules.  Additionally, we show that over a `IsPrincipalIdealRing` a module is divisible if and only
if it satisfies Baer's criterion (equivalently, is injective).

## Main results

* `Module.injective_iff_injective_object` : a module is an injective module if and only if it is an
  injective object.
* `Module.injective_iff_isDivisibleBy` : a module is injective if and only if it is divisible.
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

-- TODO: This is true even when R is a `IsDedekindDomain`.
theorem Baer.of_isDivisibleBy [IsPrincipalIdealRing R] [IsDivisibleBy M R] :
    Module.Baer R M := fun I g ↦ by
  rcases IsPrincipalIdealRing.principal I with ⟨m, rfl⟩
  obtain rfl | h0 := eq_or_ne m 0
  · refine ⟨0, fun n hn ↦ ?_⟩
    rw [Submodule.span_zero_singleton] at hn
    subst hn
    exact (map_zero g).symm
  obtain ⟨d, hd⟩ := IsDivisibleBy.exists_div (g ⟨m, Submodule.subset_span (Set.mem_singleton _)⟩) h0
  refine ⟨LinearMap.toSpanSingleton R M d, fun n hn ↦ ?_⟩
  rcases Submodule.mem_span_singleton.mp hn with ⟨n, rfl⟩
  rw [map_smul, LinearMap.toSpanSingleton_apply, hd, ← map_smul g, SetLike.mk_smul_mk]

variable {R : Type u} {M : Type v} [CommRing R] [NoZeroDivisors R] [AddCommGroup M] [Module R M]

theorem Baer.isDivisibleBy (h : Module.Baer R M) : IsDivisibleBy M R where
  exists_div m r hr := by
    have hd : IsDomain R := (isDomain_iff_noZeroDivisors_and_nontrivial R).mpr
        ⟨inferInstance, ({ out := hr } : NeZero r).nontrivial⟩
    obtain ⟨g, hg⟩ := h (Ideal.span {r}) <| (Ideal.basisSpanSingleton
      (Module.Basis.singleton ({r} : Set R) R) hr).constr R (fun (_ : ({r} : Set R)) ↦ m)
    specialize hg r (Submodule.mem_span_singleton_self _)
    use g 1
    rw [← map_smul, smul_eq_mul, mul_one, hg]
    simp

theorem Baer.iff_isDivisibleBy [IsPrincipalIdealRing R] : Module.Baer R M ↔ IsDivisibleBy M R :=
  ⟨Baer.isDivisibleBy, fun _ ↦ Baer.of_isDivisibleBy _ _⟩

theorem injective_iff_isDivisibleBy [IsPrincipalIdealRing R] [Small.{v} R] :
    Injective R M ↔ IsDivisibleBy M R := by
  rw [← Module.Baer.iff_injective, Module.Baer.iff_isDivisibleBy]

end Module

namespace ModuleCat

instance injective_of_isDivisibleBy [IsPrincipalIdealRing R] [IsDivisibleBy M R] :
    Injective (C := ModuleCat R) (ModuleCat.of R M) :=
  Module.injective_object_of_injective_module (inj := (Module.Baer.of_isDivisibleBy R M).injective)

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
