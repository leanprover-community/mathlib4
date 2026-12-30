/-
Copyright (c) 2026 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash
-/
module

public import Mathlib.Algebra.Lie.Semisimple.Defs
public import Mathlib.LinearAlgebra.RootSystem.Classification
public import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basic

import Mathlib.Algebra.Lie.CartanExists
import Mathlib.LinearAlgebra.RootSystem.GeckConstruction.Basis

/-!
# Classification of finite-dimensional, simple Lie algebras

We define the Lie algebras of types `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂` over a field of
characteristic zero, and prove that a Lie algebra over an algebraically closed field of
characteristic zero is finite-dimensional and simple if and only if it is isomorphic to one of them.

## Main definitions / results

* `DynkinType.lieAlgebra`: the Lie algebra of a Dynkin type, defined by applying Geck's
  construction `RootPairing.GeckConstruction.lieAlgebra` to the corresponding root system.
* `LieAlgebra.HasDynkinType`: a Lie algebra is isomorphic to the Lie algebra of a Dynkin type.
* `LieAlgebra.hasDynkinType_iff`: the classification.
-/

public noncomputable section

variable (k : Type*) [Field k] [CharZero k]

/-- The Lie algebra of a Dynkin type. -/
abbrev DynkinType.lieAlgebra (t : DynkinType) :=
  RootPairing.GeckConstruction.lieAlgebra <| t.rootSystemBase k

namespace LieAlgebra

variable (L : Type*) [LieRing L] [LieAlgebra k L]

/-- `L` is isomorphic to one of the Lie algebras `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
abbrev HasDynkinType : Prop :=
  ∃ t : DynkinType, Nonempty (L ≃ₗ⁅k⁆ t.lieAlgebra k)

/-- **Classification of simple Lie algebras.** A Lie algebra over an algebraically closed field of
characteristic zero is finite-dimensional and simple if and only if it is isomorphic to one of
`Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
theorem hasDynkinType_iff [IsAlgClosed k] :
    HasDynkinType k L ↔ FiniteDimensional k L ∧ IsSimple k L := by
  refine ⟨fun ⟨t, ⟨e⟩⟩ ↦ ⟨.equiv e.symm.toLinearEquiv, e.symm.isSimple⟩, fun ⟨_, _⟩ ↦ ?_⟩
  obtain ⟨x, hx⟩ := exists_isCartanSubalgebra_engel k L
  obtain ⟨t, ⟨e⟩⟩ : (IsKilling.rootSystem <| .engel k x).HasDynkinType :=
    RootPairing.hasDynkinType_iff.mpr
      ⟨inferInstance, inferInstance, inferInstance, inferInstance, inferInstance⟩
  exact ⟨t, ⟨equivOfRootSystemEquiv <| .comp
    (RootPairing.GeckConstruction.equivRootSystem <| t.rootSystemBase k) e⟩⟩

end LieAlgebra
