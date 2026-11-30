/-
Copyright (c) 2025 Yaël Dillies, Michał Mrugała, Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Michał Mrugała, Andrew Yang
-/
module

public import Mathlib.Algebra.Category.CommBialgCat
public import Mathlib.RingTheory.Bialgebra.MonoidAlgebra

/-!
# The monoid algebra functor

We show that, for a nontrivial ring `R`, `M ↦ R[M]` forms a faithful functor from commutative
monoids to commutative `R`-bialgebras.
-/

@[expose] public section

open CategoryTheory
open scoped MonoidAlgebra

variable {R : Type*} [CommRing R]

variable (R) in
/-- The functor of commutative monoid algebras. -/
@[simps obj map, implicit_reducible]
noncomputable def commMonAlg : CommMonCat ⥤ CommBialgCat R where
  obj M := ↧R[M]
  map f := CommBialgCat.ofHom <| MonoidAlgebra.mapDomainBialgHom R f.hom

set_option backward.isDefEq.respectTransparency false in
instance commMonAlg.instFaithful [Nontrivial R] : (commMonAlg R).Faithful where
  map_injective {G H} f g hfg := by
    ext a; simpa [MonoidAlgebra.single_left_inj one_ne_zero] using congr($hfg <| .single a 1)
