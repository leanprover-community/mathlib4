/-
Copyright (c) 2024 Jz Pan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Jz Pan
-/
module

public import Mathlib.RingTheory.Finiteness.Cardinality

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Orzech property of rings

In this file we define the following property of rings:

* `OrzechProperty R` is a type class stating that `R` satisfies the following property:
  for any finitely generated `R`-module `M`, any surjective homomorphism `f : N → M`
  from a submodule `N` of `M` to `M` is injective.
  It was introduced in papers by Orzech
  ({cite "orzech1971"}[_Onto endomorphisms are isomorphisms_]), Djoković
  ({cite "djokovic1973"}[_Epimorphisms of modules which must be isomorphisms_]) and Ribenboim
  ({cite "ribenboim1971"}[_Épimorphismes de modules qui sont nécessairement des isomorphismes_]),
  under the names `Π`-ring or `Π₁`-ring. It implies the strong rank condition (that is, the
  existence of an injective linear map `(Fin n → R) →ₗ[R] (Fin m → R)` implies `n ≤ m`)
  if the ring is nontrivial (see `Mathlib/LinearAlgebra/InvariantBasisNumber.lean`).

It's proved in the above papers that

* a left-Noetherian ring (not necessarily commutative) satisfies the `OrzechProperty`,
  which in particular includes the division ring case
  (see `Mathlib/RingTheory/Noetherian/Orzech.lean`);
* a commutative ring satisfies the `OrzechProperty`
  (see `Mathlib/RingTheory/FiniteType.lean`).

## References

* {cite "orzech1971"}[Orzech, Morris. _Onto endomorphisms are isomorphisms_]
* {cite "djokovic1973"}[Djoković, D. Ž. _Epimorphisms of modules which must be isomorphisms_]
* {cite "ribenboim1971"}[Ribenboim, Paulo.
  _Épimorphismes de modules qui sont nécessairement des isomorphismes_]

## Tags

free module, rank, Orzech property, (strong) rank condition, invariant basis number, IBN
-/

public section

universe u v w

open Function

variable (R : Type u) [Semiring R]

/--
A ring `R` satisfies the Orzech property, if for any finitely generated `R`-module `M`,
any surjective homomorphism `f : N → M` from a submodule `N` of `M` to `M` is injective.

NOTE: In the definition we need to assume that `M` has the same universe level as `R`, but it
in fact implies the universe polymorphic versions
`OrzechProperty.injective_of_surjective_of_injective`
and `OrzechProperty.injective_of_surjective_of_submodule`.
-/
@[mk_iff]
class OrzechProperty : Prop where
  injective_of_surjective_of_submodule' : ∀ {M : Type u} [AddCommMonoid M] [Module R M]
    [Module.Finite R M] {N : Submodule R M} (f : N →ₗ[R] M), Surjective f → Injective f

namespace OrzechProperty

instance [Finite R] : OrzechProperty R where
  injective_of_surjective_of_submodule' {M} _ _ _ {N} _f hf :=
    have : Finite M := Module.finite_of_finite R
    have ⟨_g, hg⟩ := N.subtype_injective.hasLeftInverse
    .of_comp (hg.surjective.comp hf).bijective_of_finite.1

variable {R}

variable [OrzechProperty R] {M : Type v} [AddCommMonoid M] [Module R M] [Module.Finite R M]

theorem injective_of_surjective_of_injective
    {N : Type w} [AddCommMonoid N] [Module R N]
    (i f : N →ₗ[R] M) (hi : Injective i) (hf : Surjective f) : Injective f := by
  obtain ⟨n, g, hg⟩ := Module.Finite.exists_fin' R M
  have := small_of_surjective hg
  let j : Shrink.{u} M ≃ₗ[R] M := (Shrink.addEquiv (α := M)).linearEquiv R
  let i' := j.symm.toLinearMap ∘ₗ i
  replace hi : Injective i' := by simpa [i'] using hi
  let f' := j.symm.toLinearMap ∘ₗ f ∘ₗ (LinearEquiv.ofInjective i' hi).symm.toLinearMap
  replace hf : Surjective f' := by simpa [f'] using hf
  simpa [f'] using injective_of_surjective_of_submodule' f' hf

theorem bijective_of_surjective_of_injective
    {N : Type w} [AddCommMonoid N] [Module R N]
    (i f : N →ₗ[R] M) (hi : Function.Injective i)
    (hf : Function.Surjective f) : Function.Bijective f :=
  ⟨OrzechProperty.injective_of_surjective_of_injective _ _ hi hf, hf⟩

theorem injective_of_surjective_of_submodule
    {N : Submodule R M} (f : N →ₗ[R] M) (hf : Surjective f) : Injective f :=
  injective_of_surjective_of_injective N.subtype f N.injective_subtype hf

theorem injective_of_surjective_endomorphism
    (f : M →ₗ[R] M) (hf : Surjective f) : Injective f :=
  injective_of_surjective_of_injective _ f (LinearEquiv.refl _ _).injective hf

theorem bijective_of_surjective_endomorphism
    (f : M →ₗ[R] M) (hf : Surjective f) : Bijective f :=
  ⟨injective_of_surjective_endomorphism f hf, hf⟩

end OrzechProperty
