/-
Copyright (c) 2026 Zikang Yu. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zikang Yu
-/
module

public import Mathlib.SetTheory.Ordinal.FixedPointApproximants
public import Mathlib.Topology.DerivedSet
public meta import Mathlib.Tactic.ToAdditive

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Cantor-Bendixson derivatives and perfect kernel

This file defines the transfinite iteration of the relative derived-set operator
and the associated perfect kernel.

For closed sets, the relative derived set agrees with `derivedSet`, so this recovers the usual
Cantor-Bendixson derivative sequence of a closed set.

## Main definitions

* `CantorBendixson.iteratedDerivedSet s a`: the `a`-th transfinite iterate of `relDerivedSet`
  starting from `s`.
* `CantorBendixson.perfectKernel s`: the largest perfect subset of `s`, defined as the
  intersection of all iterated derived sets of `s`.

## Main statements

* `CantorBendixson.iteratedDerivedSet_constant_iff_preperfect`: a set is preperfect if and only
  if every iterated derived set is equal to the original set.
* `CantorBendixson.iteratedDerivedSet_stay`: the iterated derived-set sequence eventually
  stabilizes.
* `CantorBendixson.perfect_perfectKernel`: the perfect kernel of a closed set is perfect.
* `CantorBendixson.subset_perfectKernel_of_perfect`: the perfect kernel is the largest perfect
  subset.

## Notation

* `sᵈ[a]`: the `a`-th iterated relative derived set of `s`.

## Implementation notes

* We define `iteratedDerivedSet` using `OrdinalApprox.gfpApprox` applied to `relDerivedSet`.
  This keeps the transfinite sequence antitone for arbitrary sets.
* If `s` is closed, then `relDerivedSet s = derivedSet s`, so successor stages agree with the
  ambient derived-set operator.

## TODO

* Pointwise and setwise Cantor-Bendixson ranks.
* A generalized Cantor-Bendixson decomposition theorem for arbitrary topological spaces and
  arbitrary cardinalities of topological bases.
-/

@[expose] public section

open Set Cardinal OrdinalApprox Function

universe u

variable {X : Type u} [TopologicalSpace X]

/-- The transfinite iteration of the relative derived-set operator on a set. -/
def iteratedDerivedSet (s : Set X) : Ordinal → Set X :=
  gfpApprox relDerivedSet s

@[deprecated (since := "2026-11-11")]
protected alias CantorBendixson.iteratedDerivedSet :=
  iteratedDerivedSet

@[inherit_doc iteratedDerivedSet]
scoped[CantorBendixson] notation:max s "ᵈ[" a "]" => iteratedDerivedSet s a

open scoped CantorBendixson

variable {s t : Set X} {a b : Ordinal}

@[simp]
theorem iteratedDerivedSet_zero : sᵈ[0] = s := by
  simp [iteratedDerivedSet, gfpApprox_zero]

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.iteratedDerivedSet_zero :=
  iteratedDerivedSet_zero

@[simp]
theorem iteratedDerivedSet_succ : sᵈ[a + 1] = relDerivedSet sᵈ[a] := by
  simpa [iteratedDerivedSet] using
    gfpApprox_add_one relDerivedSet relDerivedSet_subset a

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.iteratedDerivedSet_succ :=
  iteratedDerivedSet_succ

theorem iteratedDerivedSet_limit (ha : Order.IsSuccLimit a) : sᵈ[a] = ⋂ b < a, sᵈ[b] := by
  simpa [iteratedDerivedSet] using gfpApprox_of_isSuccLimit relDerivedSet ha

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.iteratedDerivedSet_limit :=
  iteratedDerivedSet_limit

/-- A set is preperfect if and only if every stage of its iterated relative derived-set sequence
is equal to the original set. -/
theorem iteratedDerivedSet_constant_iff_preperfect : Preperfect s ↔ ∀ a, sᵈ[a] = s := by
  rw [preperfect_iff_eq_relDerivedSet, eq_comm,
    ← (gfpApprox_eq_all_of_fixedPoint relDerivedSet (relDerivedSet_subset))]
  simp [iteratedDerivedSet]

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.iteratedDerivedSet_constant_iff_preperfect :=
  iteratedDerivedSet_constant_iff_preperfect

theorem isClosed_iteratedDerivedSet (hs : IsClosed s) : ∀ a, IsClosed sᵈ[a] := by
  intro a
  induction a using Ordinal.limitRecOn with
  | zero => simpa only [iteratedDerivedSet_zero]
  | add_one a ha =>
    simp_all [ha.relDerivedSet_eq, isClosed_iff_derivedSet_subset, derivedSet_mono]
  | limit a ha ih =>
    simpa [iteratedDerivedSet_limit ha] using
      isClosed_iInter fun i => isClosed_iInter fun hi => ih i hi

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.isClosed_iteratedDerivedSet := isClosed_iteratedDerivedSet

theorem iteratedDerivedSet_antitone (s : Set X) :
    Antitone (iteratedDerivedSet s) := gfpApprox_anti_right relDerivedSet

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.iteratedDerivedSet_antitone := iteratedDerivedSet_antitone

theorem iteratedDerivedSet_mono :
    Monotone (fun s : Set X => iteratedDerivedSet s) :=
  gfpApprox_mono_mid _

@[deprecated (since := "2026-11-11")] alias CantorBendixson.iteratedDerivedSet_mono :=
  iteratedDerivedSet_mono

/-- If the iterated derived set stops changing at a successor stage, then `sᵈ[a]` is a fixed
point of `relDerivSet`. -/
theorem mem_fixedPoints_of_iteratedDerivedSet_succ_eq (ha : sᵈ[a + 1] = sᵈ[a]) :
    sᵈ[a] ∈ fixedPoints relDerivedSet := by
  rw [Function.mem_fixedPoints_iff]
  simpa [iteratedDerivedSet_succ] using ha.symm

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.mem_fixedPoints_of_iteratedDerivedSet_succ_eq :=
  mem_fixedPoints_of_iteratedDerivedSet_succ_eq

theorem iteratedDerivedSet_mem_fixedPoints (s : Set X) : ∃ a, sᵈ[a] ∈ fixedPoints relDerivedSet :=
  ⟨_, gfpApprox_ord_mem_fixedPoint relDerivedSet relDerivedSet_subset⟩

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.iteratedDerivedSet_mem_fixedPoints :=
  iteratedDerivedSet_mem_fixedPoints

/-- The perfect kernel of a set, defined as the intersection of all iterated derived sets. It is
the largest perfect subset of the original set. -/
def perfectKernel (s : Set X) : Set X :=
  ⋂ a, sᵈ[a]

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfectKernel := perfectKernel

theorem perfectKernel_subset_iteratedDerivedSet (s : Set X) (a : Ordinal) :
    perfectKernel s ⊆ sᵈ[a] :=
  Set.iInter_subset _ a

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfectKernel_subset_iteratedDerivedSet :=
  perfectKernel_subset_iteratedDerivedSet

theorem perfectKernel_subset (s : Set X) : perfectKernel s ⊆ s := by
  simpa [iteratedDerivedSet_zero] using perfectKernel_subset_iteratedDerivedSet s 0

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfectKernel_subset :=
  perfectKernel_subset

theorem perfectKernel_mono (hst : s ⊆ t) : perfectKernel s ⊆ perfectKernel t := by
  simpa [perfectKernel] using Set.iInter_mono'' (iteratedDerivedSet_mono hst)

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfectKernel_mono :=
  perfectKernel_mono

theorem isClosed_perfectKernel (hs : IsClosed s) : IsClosed (perfectKernel s) :=
  isClosed_iInter (isClosed_iteratedDerivedSet hs)

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.isClosed_perfectKernel := isClosed_perfectKernel

@[simp]
theorem perfectKernel_empty : perfectKernel (∅ : Set X) = ∅ := by
  simpa using perfectKernel_subset ∅

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfectKernel_empty := perfectKernel_empty

/-- Once `sᵈ[a]` is a fixed point of `relDerivSet`, the perfect kernel equals `sᵈ[a]`. -/
theorem perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints
    (ha : sᵈ[a] ∈ fixedPoints relDerivedSet) :
    perfectKernel s = sᵈ[a] := by
  refine le_antisymm (perfectKernel_subset_iteratedDerivedSet s a) ?_
  refine Set.subset_iInter fun i => ?_
  rcases lt_or_ge i a with hi | hi
  · exact iteratedDerivedSet_antitone s hi.le
  · exact (gfpApprox_eq_of_mem_fixedPoints relDerivedSet hi ha).ge

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints :=
  perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints

/-- Every perfect subset of a set is contained in its perfect kernel. -/
theorem _root_.Perfect.subset_perfectKernel {P : Set X} (hP : Perfect P) (hPs : P ⊆ s) :
    P ⊆ perfectKernel s := by
  refine Set.subset_iInter fun i => ?_
  simpa [iteratedDerivedSet_constant_iff_preperfect.mp hP.preperfect i] using
    iteratedDerivedSet_mono hPs i

/-- The perfect kernel of a closed set is perfect. -/
theorem perfect_perfectKernel (hs : IsClosed s) : Perfect (perfectKernel s) := by
  obtain ⟨a, ha⟩ := iteratedDerivedSet_mem_fixedPoints s
  rw [perfectKernel_eq_iteratedDerivedSet_of_mem_fixedPoints ha]
  refine perfect_iff_eq_derivedSet.mpr ?_
  simpa [(isClosed_iteratedDerivedSet hs a).relDerivedSet_eq] using
    (Function.mem_fixedPoints_iff.mp ha).symm

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfect_perfectKernel :=
  perfect_perfectKernel

/-- Taking the perfect kernel of a closed set is idempotent. -/
theorem perfectKernel_idem (hs : IsClosed s) : perfectKernel (perfectKernel s) = perfectKernel s :=
  subset_antisymm (perfectKernel_subset _) <|
    (perfect_perfectKernel hs).subset_perfectKernel Subset.rfl

@[deprecated (since := "2026-11-11")]
alias CantorBendixson.perfectKernel_idem :=
  perfectKernel_idem
