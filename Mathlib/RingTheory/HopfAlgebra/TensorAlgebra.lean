/-
Copyright (c) 2025 Nikolas Tapia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nikolas Tapia, Robert Hawkins
-/
module

public import Mathlib.RingTheory.Bialgebra.TensorAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Primitive

/-!
# Hopf algebra structure on `TensorAlgebra R M`

The generators `ι R m` of the tensor algebra are primitive, so `HopfAlgebra.ofPrimitives`
upgrades the bialgebra structure with the antipode extending `m ↦ -ι R m` anti-multiplicatively.
-/

public section

namespace TensorAlgebra

open MulOpposite

variable {R M : Type*} [CommRing R] [AddCommMonoid M] [Module R M]

noncomputable instance instHopfAlgebra : HopfAlgebra R (TensorAlgebra R M) :=
  .ofPrimitives (lift R (-(opLinearEquiv R).toLinearMap ∘ₗ ι R)) adjoin_range_ι
    (Set.forall_mem_range.2 isPrimitiveElem_ι) (by simp)

@[simp]
lemma antipode_ι (m : M) : HopfAlgebra.antipode R (ι R m) = -ι R m :=
  (isPrimitiveElem_ι m).antipode_eq_neg

end TensorAlgebra
