/-
Copyright (c) 2019 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Nicolò Cavalleri
-/
module

public import Mathlib.Topology.ContinuousMap.Algebra
public import Mathlib.Topology.ContinuousMap.Ordered

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Continuous maps as a lattice ordered group
-/

public section

/-!
We now provide formulas for `f ⊓ g` and `f ⊔ g`, where `f g : C(X, β)`,
in terms of `ContinuousMap.abs`.
-/

namespace ContinuousMap

variable {X : Type*} [TopologicalSpace X]
variable {β : Type*} [TopologicalSpace β]

section Lattice

/-! `C(X, β)` is a lattice ordered group. -/

@[to_additive]
instance [PartialOrder β] [CommMonoid β] [IsOrderedMonoid β] [ContinuousMul β] :
    IsOrderedMonoid C(X, β) where
  mul_le_mul_left _ _ hfg c x := mul_le_mul_left (hfg x) (c x)

variable [Group β] [IsTopologicalGroup β] [Lattice β] [TopologicalLattice β]

@[to_additive (attr := simp, norm_cast)]
lemma coe_mabs (f : C(X, β)) : ⇑|f|ₘ = |⇑f|ₘ := rfl

@[to_additive (attr := simp)]
lemma mabs_apply (f : C(X, β)) (x : X) : |f|ₘ x = |f x|ₘ := rfl

end Lattice

end ContinuousMap
