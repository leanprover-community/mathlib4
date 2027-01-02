/-
Copyright (c) 2026 Scott Carnahan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Carnahan
-/
module

public import Mathlib.Order.CompleteLattice.Basic
public import Mathlib.RingTheory.FilteredAlgebra.Basic

/-!
# Filtrations valued in a complete lattice

When a filtration takes values in a complete lattice, such as the lattice of `R`-submodules of an
`R`-module, `F_lt i` is determined by `F`: it is `⨆ j < i, F j`.

-/

public section

section
variable {ι σ : Type*} [Preorder ι] [CompleteLattice σ] {F : ι → σ}

lemma IsFiltration.right_eq_iSup_left (F_lt : outParam <| ι → σ) [IsFiltration F F_lt] (i : ι) :
    F_lt i = ⨆ j < i, F j :=
  le_antisymm (is_sup _ i fun j hj ↦ le_iSup₂_of_le j hj le_rfl) (iSup₂_le fun _ ↦ is_le)

/-- In a complete lattice, a monotone family is a filtration, with `F_lt i = ⨆ j < i, F j`. -/
lemma IsFiltration.of_monotone (hF : Monotone F) (F_lt : outParam <| ι → σ)
    (hF_lt : ∀ i, F_lt i = ⨆ j < i, F j) :
    IsFiltration F F_lt where
  mono := hF
  is_le h := hF_lt _ ▸ (le_iSup₂_of_le _ h le_rfl)
  is_sup _ _ h := hF_lt _ ▸ iSup₂_le h

end
