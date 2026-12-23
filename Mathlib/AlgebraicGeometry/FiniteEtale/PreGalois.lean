/-
Copyright (c) 2025 Christian Merten. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Christian Merten
-/
module

public import Mathlib.AlgebraicGeometry.AffineAndOver
public import Mathlib.AlgebraicGeometry.Morphisms.FiniteEtale
public import Mathlib.CategoryTheory.Galois.Basic

import Mathlib.RingTheory.Etale.Equalizer

/-!
-/

@[expose] public section

universe u

open CategoryTheory Limits

namespace AlgebraicGeometry.Scheme.FiniteEtale

variable {X Y : Scheme.{u}}

instance instHasFiniteColimits : HasFiniteColimits X.FiniteEtale :=
  AffineAnd.hasFiniteColimits finiteEtale
    (RingHom.finite_respectsIso.and RingHom.Etale.respectsIso)
    (RingHom.finite_hasFiniteProducts.and RingHom.Etale.hasFiniteProducts)
    RingHom.hasEqualizers_finite_and_etale X

instance (f : X ⟶ Y) : PreservesFiniteColimits (pullback f) :=
  AffineAnd.preservesFiniteColimits_pullback finiteEtale
    (RingHom.finite_respectsIso.and RingHom.Etale.respectsIso)
    (RingHom.finite_hasFiniteProducts.and RingHom.Etale.hasFiniteProducts)
    RingHom.hasEqualizers_finite_and_etale RingHom.hasStableEqualizers_finite_and_etale f

instance (f : X ⟶ Y) : PreservesFiniteLimits (pullback f) :=
  inferInstanceAs <| PreservesFiniteLimits (MorphismProperty.Over.pullback finiteEtale ⊤ f)

variable (X) in
instance instPreGaloisCategory : PreGaloisCategory X.FiniteEtale where
  hasQuotientsByFiniteGroups G _ _ := by
    obtain ⟨G', _, _, ⟨e⟩⟩ := Finite.exists_type_univ_nonempty_mulEquiv.{_, 0} G
    exact hasColimitsOfShape_of_equivalence e.toSingleObjEquiv.symm
  monoInducesIsoOnDirectSummand {Y Z} i hi := by
    obtain ⟨_, _⟩ := (mono_iff i).mp hi
    let U : Z.left.Opens :=
      ⟨(Set.range i.left)ᶜ, i.left.isClosedEmbedding.isClosed_range.isOpen_compl⟩
    have : IsClosedImmersion U.ι := by
      refine .of_isPreimmersion _ ?_
      simpa [U] using i.left.isOpenEmbedding.isOpen_range
    refine ⟨.mk (U.ι ≫ Z.hom), MorphismProperty.Over.homMk U.ι, ⟨?_⟩⟩
    apply isColimitOfReflects (forget X ⋙ Over.forget X)
    apply (isColimitMapCoconeBinaryCofanEquiv _ _ _).invFun
    refine (nonempty_isColimit_binaryCofanMk_of_isCompl i.left U.ι ?_).some
    refine ⟨disjoint_iff.mpr ?_, codisjoint_iff.mpr ?_⟩ <;> ext : 1 <;> simp [U]

end AlgebraicGeometry.Scheme.FiniteEtale
