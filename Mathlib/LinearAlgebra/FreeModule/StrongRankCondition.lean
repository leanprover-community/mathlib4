/-
Copyright (c) 2021 Riccardo Brasca. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca
-/
module

public import Mathlib.LinearAlgebra.InvariantBasisNumber
public import Mathlib.RingTheory.FiniteType

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Strong rank condition for commutative rings

We provide a shortcut instance for the fact that any nontrivial commutative ring satisfies
`StrongRankCondition`, meaning that if there is an injective linear map
`(Fin n → R) →ₗ[R] Fin m → R`, then `n ≤ m`. This implies that any commutative ring satisfies
`InvariantBasisNumber`: the rank of a finitely generated free module is well defined.

## Main result

* `commRing_strongRankCondition R` : `R` has the `StrongRankCondition`.

The `commRing_strongRankCondition` comes from `CommRing.orzechProperty`, proved in
`Mathlib/RingTheory/FiniteType.lean`, which states that any commutative ring satisfies
the `OrzechProperty`, that is, for any finitely generated
`R`-module `M`, any surjective homomorphism `f : N → M` from a submodule `N` of `M` to `M`
is injective.

## References

* {cite "orzech1971"}[Orzech, Morris. _Onto endomorphisms are isomorphisms_]
* {cite "djokovic1973"}[Djoković, D. Ž. _Epimorphisms of modules which must be isomorphisms_]
* {cite "ribenboim1971"}[Ribenboim, Paulo. _Épimorphismes de modules qui sont nécessairement
  des isomorphismes_]
-/

/-- Shortcut instance for the fact that any nontrivial commutative ring satisfies
the strong rank condition. -/
public instance (priority := 200) commRing_strongRankCondition
    (R : Type*) [CommRing R] [Nontrivial R] : StrongRankCondition R := inferInstance
