/-
Copyright (c) 2025 Michael Rothgang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Rothgang
-/
module

public import Mathlib.Topology.Homeomorph.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Transfer topological structure across `Equiv`s

We show how to transport a topological space structure across an `Equiv` and prove that this
make the equivalence a homeomorphism between the original space and the transported topology.
-/

@[expose] public section

variable {α X : Type*}

namespace Equiv

-- See note [instance transfer via equivalence]
/-- Transfer a `TopologicalSpace` across an `Equiv` -/
protected abbrev topologicalSpace [TopologicalSpace X] (e : α ≃ X) :
    TopologicalSpace α :=
  .induced e.toFun ‹_›

/-- An equivalence `e : α ≃ X` gives a homeomorphism `α ≃ₜ X` where the topological space structure
on `α` is the one obtained by transporting the topological space structure on `X` back along `e`. -/
def homeomorph [TopologicalSpace X] (e : α ≃ X) :
    letI := e.topologicalSpace
    α ≃ₜ X :=
  letI := e.topologicalSpace
  { e with
    continuous_toFun := continuous_induced_dom
    continuous_invFun := by
      simp only [Equiv.invFun_as_coe]
      convert continuous_coinduced_rng
      rw [e.coinduced_symm]
      rfl }

end Equiv
