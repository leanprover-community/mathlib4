/-
Copyright (c) 2026 Scott Carnahan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Scott Carnahan
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Module.Submodule.Lattice
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.RingTheory.FilteredAlgebra.Lattice

import Mathlib.Algebra.Algebra.Operations

/-!
# Relations between graded rings and filtered rings

In this file, we show that a grading by an ordered additive commutative monoid gives a ring
filtration, with `F_lt i = ⨆ j < i, F j`.

## TODO

* Define Rees algebra `⨁ i, F i` of a filtered ring (possibly generalizing away from rings)
* Define associated graded

-/

public section

universe u v w

variable {ι : Type v} {R : Type w} {A : Type u}

section

variable [AddCommMonoid ι] [PartialOrder ι] [CommSemiring R]
  [Semiring A] [Algebra R A] (F : ι → Submodule R A) [SetLike.GradedMonoid F]

lemma IsRingFiltration.iSup_of_graded [AddLeftMono ι] :
    IsRingFiltration (fun i ↦ ⨆ j ≤ i, F j) (fun i ↦ ⨆ j < i, F j) :=
  { __ := IsFiltration.of_monotone (F := fun i ↦ ⨆ j ≤ i, F j)
      (fun _ _ h ↦ biSup_mono fun _ hi ↦ hi.trans h) (fun i ↦ ⨆ j < i, F j)
      (fun _ ↦ le_antisymm (iSup₂_mono fun j _ ↦ le_iSup₂_of_le j le_rfl le_rfl)
        (iSup₂_le_iff.mpr fun _ hj ↦ biSup_mono fun _ hk ↦ lt_of_le_of_lt hk hj))
    one_mem := le_iSup₂ (f := fun j (_ : j ≤ 0) ↦ F j) 0 le_rfl (SetLike.one_mem_graded F)
    mul_mem {i j} _ _ hx hy := by
      suffices (⨆ k ≤ i, F k) * (⨆ l ≤ j, F l) ≤ ⨆ m ≤ i + j, F m from
        this (Submodule.mul_mem_mul hx hy)
      simp_rw [Submodule.iSup_mul, Submodule.mul_iSup, iSup_le_iff]
      exact fun k hk l hl ↦ le_iSup₂_of_le (k + l) (add_le_add hk hl)
        (Submodule.mul_le.mpr fun _ ha _ hb ↦ SetLike.mul_mem_graded ha hb) }

end
