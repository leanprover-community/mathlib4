/-
Copyright (c) 2026 Robert Hawkins. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robert Hawkins
-/
module

public import Mathlib.RingTheory.Bialgebra.FreeAlgebra
public import Mathlib.RingTheory.HopfAlgebra.Primitive

/-!
# Hopf algebra structure on `FreeAlgebra R X`

The generators `ι R x` of the free algebra are primitive, so `HopfAlgebra.ofPrimitives`
upgrades the bialgebra structure with the antipode extending `x ↦ -ι R x` anti-multiplicatively.
-/

public section

namespace FreeAlgebra

open MulOpposite

variable {R X : Type*} [CommRing R]

noncomputable instance instHopfAlgebra : HopfAlgebra R (FreeAlgebra R X) :=
  .ofPrimitives (lift R fun x ↦ op (-ι R x)) (adjoin_range_ι R X)
    (Set.forall_mem_range.2 isPrimitiveElem_ι) (by simp)

@[simp]
lemma antipode_ι (x : X) : HopfAlgebra.antipode R (ι R x) = -ι R x :=
  (isPrimitiveElem_ι x).antipode_eq_neg

end FreeAlgebra
