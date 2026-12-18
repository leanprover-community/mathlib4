/-
Copyright (c) 2026 Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Winter
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
public import Mathlib.Geometry.Convex.Hull
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Convex polytopes

This file introduces convex polytopes as finitely generated convex sets, or equivalently, as
V-polytopes. It proves basic facts about them.

## Main declarations

* `IsPolytope`: states that a set is the convex hull of finitely many points.
* `IsPolytope.exists_finset_convexHull`: gives access to the finitely many points whose convex hull
  is the polytope.
* `IsPolytope.image`: the image of a polytope under an affine map is a polytope

## Implementation notes

In the mathematical literature, there are two common representations for polytopes, known as V-
and the H-representation. The V-representation describes a polytope as the convex hull of finitely
many points (which need not be in convex position, i.e. the set of generators needs not be minimal).
The H-representation describes a polytope as the bounded intersection of finitely many closed
halfspaces. Without boundedness assumption sets that can be represented via such an intersection
are more commonly referred to as "polyhedra".

In vector spaces over linearly ordered fields the _Minkowski-Weyl theorem_ states that a polytope
has both a V- and an H-representation. Our setting is more general, working in any convex space
over a strictly ordered semiring. Here, an H-representation might not exist. This generality
permits working with polytopes over ℤ (lattice polytopes) or the tropical semiring (tropical
polytopes).

In vector spaces over linearly ordered fields the _Krein-Milman theorem_ states that a polytope
can be written as the convex hull of its vertices (or extreme points). Note that the generators in
the definition of `IsPolytope` are not necessarily the vertices, but may have convex dependencies.

The implementation is provided in `ConvexSpace` as these encode the least structure necessary
to state the definition. Polytopes appear naturally in this setting as the finitely generated
sub-objects. This generality will later ease the formalizations of abstract convex spaces and
anti-matroids.

We decided not to implement bundled polytopes until a clear use case comes up.

## TODO

* Implement polyhedra (H-representation) and prove the Minkowski-Weyl theorem.
* Implement extreme points (vertices) and prove that every polytope is the convex hull of its
  finitely many extreme points (Krein-Milman theorem). Once implemented, one should prefer using
  with vertices as opposed to the generators provided by `exists_finset_convexHull`.

## References

* {cite "ziegler1995"}[G. M. Ziegler, _Lectures on Polytopes_]
-/

public section

namespace Convexity

variable {R X Y V A : Type*}

open ConvexSpace

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]

variable (R) in
/-- A set is a _polytope_ if it is the convex hull of finitely many points. This is the
V-definition of a convex polytope. -/
def IsPolytope (P : Set X) : Prop := ∃ t : Finset X, convexHull R t = P

end Semiring

namespace IsPolytope

section Semiring

variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R]
variable [ConvexSpace R X]
variable {P P₁ P₂ : Set X}

/-- A polytope is the convex hull of finitely many points. Note that this set of generators may not
be minimal. -/
theorem exists_finset_convexHull (hP : IsPolytope R P) :
    ∃ t : Finset X, convexHull R t = P := hP

/-- A polytope is the convex hull of finitely many points. Note that this set of generators may not
be minimal. -/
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
