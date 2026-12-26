/-
Copyright (c) 2026 dringsim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: dringsim
-/
module

public import Mathlib.Order.Antichain
public import Mathlib.Order.DeMorgan.Heyting

/-!
# Extra lemmas about De Morgan algebras

## Tags

De Morgan, algebra, negation
-/

@[expose] public section

open Function

variable {α : Type*}

section DeMorganAlgebra

variable [DeMorganAlgebra α] {x y z : α}

theorem isAntichain_isFixedPt_dmnot : IsAntichain (· ≤ ·) {x : α | IsFixedPt dmnot x} :=
  fun x hx y hy hxy ↦ by
    simp_all only [IsFixedPt, Set.mem_ofPred_eq, ne_eq, Pi.compl_apply, compl_iff_not]
    intro hle
    have := dmnot_le_dmnot_iff_le.2 hle
    rw [hx, hy] at this
    exact hxy <| hle.antisymm this

end DeMorganAlgebra
