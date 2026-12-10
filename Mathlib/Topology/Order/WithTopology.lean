/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Order.Atoms
public import Mathlib.Order.Interval.Finset.Defs
public import Mathlib.Order.SuccPred.Archimedean
public import Mathlib.Topology.WithTopology

/-!
# More order instances on `WithTopology`

In this file we transfer a few order structures that need heavier imports
(successor/predecessor orders, locally finite orders, atoms)
from `X` to `WithTopology X t`.

As in `Mathlib/Topology/WithTopology.lean`, the data fields are defined by hand
in terms of `WithTopology.ofTopology` and `WithTopology.toTopology`,
while the proofs are transferred along `WithTopology.orderIso`.
-/

@[expose] public section

variable {X : Type*} (t : TopologicalSpace X)

namespace WithTopology

/-! ### Successor and predecessor orders -/

@[to_dual]
instance [Preorder X] [SuccOrder X] : SuccOrder (WithTopology X t) where
  __ := SuccOrder.ofOrderIso (orderIso X t).symm
  succ a := toTopology t (Order.succ a.ofTopology)

variable {t} in
@[to_dual (attr := simp)]
lemma ofTopology_succ [Preorder X] [SuccOrder X] (a : WithTopology X t) :
    (Order.succ a).ofTopology = Order.succ a.ofTopology :=
  rfl

variable {t} in
@[to_dual (attr := simp)]
lemma toTopology_succ [Preorder X] [SuccOrder X] (a : X) :
    toTopology t (Order.succ a) = Order.succ (toTopology t a) :=
  rfl

@[to_dual]
instance [PartialOrder X] [SuccOrder X] [IsSuccArchimedean X] :
    IsSuccArchimedean (WithTopology X t) :=
  .of_orderIso (orderIso X t).symm

/-! ### Locally finite orders -/

instance [Preorder X] [LocallyFiniteOrder X] : LocallyFiniteOrder (WithTopology X t) where
  __ := LocallyFiniteOrder.ofOrderIsoClass (orderIso X t)
  finsetIcc a b := (Finset.Icc a.ofTopology b.ofTopology).map ⟨_, toTopology_injective t⟩
  finsetIco a b := (Finset.Ico a.ofTopology b.ofTopology).map ⟨_, toTopology_injective t⟩
  finsetIoc a b := (Finset.Ioc a.ofTopology b.ofTopology).map ⟨_, toTopology_injective t⟩
  finsetIoo a b := (Finset.Ioo a.ofTopology b.ofTopology).map ⟨_, toTopology_injective t⟩

instance [Preorder X] [LocallyFiniteOrderTop X] : LocallyFiniteOrderTop (WithTopology X t) where
  finsetIci a := (Finset.Ici a.ofTopology).map ⟨_, toTopology_injective t⟩
  finsetIoi a := (Finset.Ioi a.ofTopology).map ⟨_, toTopology_injective t⟩
  finset_mem_Ici a x := by cases a; cases x; simp
  finset_mem_Ioi a x := by cases a; cases x; simp

instance [Preorder X] [LocallyFiniteOrderBot X] : LocallyFiniteOrderBot (WithTopology X t) where
  finsetIic a := (Finset.Iic a.ofTopology).map ⟨_, toTopology_injective t⟩
  finsetIio a := (Finset.Iio a.ofTopology).map ⟨_, toTopology_injective t⟩
  finset_mem_Iic a x := by cases a; cases x; simp
  finset_mem_Iio a x := by cases a; cases x; simp

/-! ### Atoms and coatoms -/

@[to_dual]
instance [PartialOrder X] [OrderBot X] [IsAtomic X] : IsAtomic (WithTopology X t) :=
  (orderIso X t).isAtomic_iff.2 ‹_›

instance [PartialOrder X] [BoundedOrder X] [IsSimpleOrder X] :
    IsSimpleOrder (WithTopology X t) :=
  (orderIso X t).isSimpleOrder

end WithTopology
