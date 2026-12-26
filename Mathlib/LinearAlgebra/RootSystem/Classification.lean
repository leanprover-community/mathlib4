/-
Copyright (c) 2026 Oliver Nash. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Oliver Nash
-/
module

public import Mathlib.LinearAlgebra.Matrix.Cartan.DynkinType
public import Mathlib.LinearAlgebra.Matrix.Cartan.Realisation

import Mathlib.LinearAlgebra.Matrix.Cartan.Classification
import Mathlib.LinearAlgebra.RootSystem.BaseExists

/-!
# Classification of root systems

We define the root systems of types `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂` over a field of
characteristic zero, and prove that a root pairing is a finite, reduced, irreducible,
crystallographic root system if and only if it is equivalent to one of them.

## Main definitions / results

* `DynkinType.rootSystem`: the root system of a Dynkin type.
* `DynkinType.rootSystemBase`: the corresponding base.
* `RootPairing.HasDynkinType`: a root pairing is equivalent to the root system of a Dynkin type.
* `RootPairing.hasDynkinType_iff`: the classification.
-/

public section

namespace DynkinType

variable (t : DynkinType) (k : Type*) [Field k] [CharZero k]

/-- The root system of a Dynkin type. -/
noncomputable abbrev rootSystem := t.isFiniteCartan_cartanMatrix.toRootPairing k

/-- The standard base of the root system of a Dynkin type. -/
noncomputable abbrev rootSystemBase : (t.rootSystem k).Base :=
  t.isFiniteCartan_cartanMatrix.rootPairingBase k

instance : (t.rootSystem k).IsIrreducible :=
  t.isFiniteCartan_cartanMatrix.isIrreducible_toRootPairing k t.isIndecomposable_cartanMatrix

end DynkinType

namespace RootPairing

variable {ι k M N : Type*} [Field k] [CharZero k]
  [AddCommGroup M] [Module k M] [AddCommGroup N] [Module k N] {P : RootPairing ι k M N}

variable (P) in
/-- `P` is equivalent to one of the root systems `Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
abbrev HasDynkinType : Prop :=
  ∃ t : DynkinType, Nonempty (P.Equiv <| t.rootSystem k)

/-- **Classification of root systems.** A root pairing over a field of characteristic zero is a
finite, reduced, irreducible, crystallographic root system if and only if it is equivalent to one of
`Aₙ, Bₙ, Cₙ, Dₙ, E₆, E₇, E₈, F₄, G₂`. -/
theorem hasDynkinType_iff :
    P.HasDynkinType ↔
      Finite ι ∧ P.IsReduced ∧ P.IsCrystallographic ∧ P.IsRootSystem ∧ P.IsIrreducible := by
  refine ⟨fun ⟨t, ⟨e⟩⟩ ↦ ⟨.of_equiv _ e.indexEquiv.symm, e.symm.isReduced, e.symm.isValuedIn ℤ,
    e.symm.isRootSystem, e.symm.isIrreducible⟩, fun ⟨_, _, _, _, _⟩ ↦ ?_⟩
  classical
  obtain ⟨b⟩ := P.nonempty_base
  have : Nontrivial M := IsIrreducible.nontrivial P
  have : Nonempty b.support := b.toWeightBasis.index_nonempty
  obtain ⟨t, f, h⟩ := b.cartanMatrix_isFiniteCartan.hasDynkinType b.cartanMatrix_isIndecomposable
  have ht : t.cartanMatrix.IsFiniteCartan := t.isFiniteCartan_cartanMatrix
  refine ⟨t, ⟨b.equivOfCartanMatrixEq (t.rootSystemBase k)
    (f.trans (ht.rootPairingBaseEquiv k)) fun i j ↦ ?_⟩⟩
  simpa [h] using congr_fun₂ (ht.rootPairingBase_cartanMatrix_eq k) (f i) (f j)

end RootPairing
