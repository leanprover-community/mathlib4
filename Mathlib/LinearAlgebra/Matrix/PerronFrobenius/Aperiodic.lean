/-
Copyright (c) 2025 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Matteo Cipollina, Michail Karatarakis
-/
module

public import Mathlib.Combinatorics.Quiver.Cyclic
public import Mathlib.LinearAlgebra.Matrix.Irreducible.Defs

import Mathlib.Order.Filter.Finite

/-!
# Aperiodic matrices

The _index of imprimitivity_ of a nonnegative matrix `A` is that of its quiver `Matrix.toQuiver A`,
i.e. the greatest common divisor of the lengths of the cycles in that quiver. An irreducible matrix
is _aperiodic_ if its index of imprimitivity is `1`. We show that this is equivalent to being
primitive.

## Main definitions

* `Matrix.imprimitivityIndex`: the index of imprimitivity of a matrix.
* `Matrix.IsAperiodic`: predicate for a matrix to be irreducible with index of imprimitivity `1`.

## Main statements

* `Matrix.isAperiodic_iff_isPrimitive`: a matrix is aperiodic if and only if it is primitive.

## References

* {cite "seneta2006"}[E. Seneta, _Non-negative Matrices and Markov Chains_]

## Tags

aperiodic matrix, primitive matrix, index of imprimitivity, Perron–Frobenius theorem
-/

@[expose] public section

open Filter Quiver

namespace Matrix

variable {n R : Type*} [Nonempty n] [Ring R] [LinearOrder R] {A : Matrix n n R}

/-- The index of imprimitivity of a matrix: the common period of the vertices of its quiver.

This is only meaningful for irreducible matrices, see `Quiver.imprimitivityIndex`. -/
noncomputable def imprimitivityIndex (A : Matrix n n R) : ℕ :=
  letI := toQuiver A
  Quiver.imprimitivityIndex n

/-- A matrix is aperiodic if it is irreducible and its index of imprimitivity is `1`. -/
@[mk_iff] structure IsAperiodic (A : Matrix n n R) : Prop where
  isIrreducible : IsIrreducible A
  imprimitivityIndex_eq_one : imprimitivityIndex A = 1

variable [Fintype n] [DecidableEq n] [IsOrderedRing R] [PosMulStrictMono R]

theorem IsPrimitive.isAperiodic (hA : IsPrimitive A) : IsAperiodic A := by
  let : Quiver n := toQuiver A
  have hirr := hA.isIrreducible
  obtain ⟨k, -, hk⟩ := hA.exists_pos_pow
  let i := Classical.arbitrary n
  obtain ⟨j, hj⟩ := hirr.exists_pos i
  have : Nontrivial R := nontrivial_of_lt _ _ hj
  obtain ⟨⟨p, hp⟩⟩ := (pow_apply_pos_iff_nonempty_path hA.nonneg k i i).1 (hk i i)
  obtain ⟨⟨q, hq⟩⟩ := (pow_apply_pos_iff_nonempty_path hA.nonneg k j i).1 (hk j i)
  have hk : period i ∣ k := period_dvd_of_mem_cycleLengths ⟨p, hp⟩
  have hk' : period i ∣ k + 1 :=
    period_dvd_of_mem_cycleLengths ⟨(Hom.toPath (PLift.up hj)).comp q, by simp [hq, add_comm]⟩
  exact ⟨hirr, Nat.dvd_one.1 ((Nat.dvd_add_right hk).1 hk')⟩

theorem IsAperiodic.isPrimitive (hA : IsAperiodic A) : IsPrimitive A := by
  let : Quiver n := toQuiver A
  have hirr := hA.isIrreducible
  obtain ⟨_, hpos⟩ := hirr.exists_pos (Classical.arbitrary n)
  have : Nontrivial R := nontrivial_of_lt _ _ hpos
  have h (i j : n) : ∀ᶠ k in atTop, 0 < (A ^ k) i j := by
    obtain ⟨p, -⟩ := hirr.connected i j
    have hi : period i = 1 :=
      (period_congr hirr.connected i _).trans hA.imprimitivityIndex_eq_one
    filter_upwards [(tendsto_sub_atTop_nat p.length).eventually (eventually_mem_cycleLengths.2 hi),
      eventually_ge_atTop p.length] with k ⟨c, hc⟩ hk
    exact (pow_apply_pos_iff_nonempty_path hirr.nonneg k i j).2 ⟨c.comp p, by simp; lia⟩
  obtain ⟨k, hk, hk0⟩ := ((eventually_all.2 fun i ↦ eventually_all.2 (h i)).and
    (eventually_gt_atTop 0)).exists
  exact ⟨hirr.nonneg, k, hk0, hk⟩

theorem isAperiodic_iff_isPrimitive : IsAperiodic A ↔ IsPrimitive A :=
  ⟨IsAperiodic.isPrimitive, IsPrimitive.isAperiodic⟩

end Matrix
