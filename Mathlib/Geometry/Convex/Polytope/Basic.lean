/-
Copyright (c) 2026 Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Winter
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
public import Mathlib.Geometry.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

/-!
# Convex polytopes

This file introduces convex polytopes as V-polytopes and proves basic facts about them.

## Main declarations

* `IsPolytope`: states that a set is the convex hull of finitely many points.

## Implementation notes

* The term "polytope" usually refers to the object defined via the V-representation (convex hull
  of finitely many points), whereas the object defined via the H-representation (intersection of
  finitely many halfspaces) is referred to as "polyhedron".
* We decided to not implement bundled polytopes until a clear use case comes up.

## TODO

Future PRs will define polyhedra (using H-representations) and prove that, in vector spaces,
polytopes are polyhedra. The converse holds for bounded polyhedra. Both implications do not
hold in more general modules.

Future PRs will define extreme points for convex sets and prove that, in vector spaces, a
polytope is the convex hull of its extreme points. Once implemented, one should prefer using
the new theorems over `exists_finset_convexHull`.

## References

* [G. M. Ziegler, *Lectures on Polytopes*][ziegler1995]
-/

public section

namespace Convexity

variable {R X Y V A : Type*}

open ConvexSpace

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]

variable (R) in
/-- A set is a *polytope* if it is the convex hull of finitely many points. This is the
V-definition of a convex polytope. -/
def IsPolytope (P : Set X) : Prop := ∃ t : Finset X, convexHull R t = P

end Semiring

namespace IsPolytope

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]
variable {P P₁ P₂ : Set X}

theorem exists_finset_convexHull (hP : IsPolytope R P) :
    ∃ t : Finset X, convexHull R t = P := hP

theorem exists_finite_convexHull (hP : IsPolytope R P) :
    ∃ t : Set X, Set.Finite t ∧ convexHull R t = P := by
  let ⟨t, h⟩ := hP.exists_finset_convexHull
  exact ⟨t, by simp [h]⟩

lemma isConvexSet (hP : IsPolytope R P) : IsConvexSet R P := by
  obtain ⟨_, rfl⟩ := hP.exists_finset_convexHull
  exact .convexHull

@[simp] protected lemma empty : IsPolytope R (∅ : Set X) := by
  use ∅; simp

@[simp] protected lemma singleton (x : X) : IsPolytope R {x} := by
  use {x}; simp

lemma of_subsingleton (hP : P.Subsingleton) : IsPolytope R P := by
  obtain rfl | ⟨x, rfl⟩ := hP.eq_empty_or_singleton <;> simp

lemma convexHull_of_finite {v : Set X} (hv : v.Finite) :
    IsPolytope R (convexHull R v) := ⟨hv.toFinset, by simp⟩

lemma convexHull_union (h₁ : IsPolytope R P₁) (h₂ : IsPolytope R P₂) :
    IsPolytope R (convexHull R (P₁ ∪ P₂)) := by classical
  obtain ⟨v₁, rfl⟩ := h₁.exists_finset_convexHull
  obtain ⟨v₂, rfl⟩ := h₂.exists_finset_convexHull
  use v₁ ∪ v₂
  simp [convexHull_union_convexHull, convexHull_convexHull_union]

lemma convexHull_sUnion_of_finite {p : Set (Set X)} (hp : p.Finite)
    (h : ∀ P ∈ p, IsPolytope R P) : IsPolytope R (convexHull R (⋃₀ p)) := by
  induction p, hp using Set.Finite.induction_on with
  | empty => simp
  | insert _ _ h' =>
    rw [Set.sUnion_insert, ← convexHull_union_convexHull]
    simp only [Set.mem_insert_iff, forall_eq_or_imp] at h
    exact convexHull_union h.1 (h' h.2)

lemma convexHull_iUnion_of_finite {ι : Type*} [Finite ι] (P : ι → Set X)
    (h : ∀ i, IsPolytope R (P i)) : IsPolytope R (convexHull R (⋃ i, P i)) := by
  rw [← Set.sUnion_range]
  apply convexHull_sUnion_of_finite (Set.finite_range P)
  rintro _ ⟨i, rfl⟩
  exact h i

variable [ConvexSpace R Y] {f : X → Y}

protected lemma image (hf : IsAffineMap R f) (hP : IsPolytope R P) :
    IsPolytope R (f '' P) := by classical
  obtain ⟨v, rfl⟩ := hP.exists_finset_convexHull
  use v.image f
  simpa [Eq.comm] using hf.image_convexHull v

end Semiring

end IsPolytope

end Convexity
