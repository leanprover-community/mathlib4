/-
Copyright (c) 2026 Martin Winter. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Martin Winter
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Nonnegative cones of linear forms

`LinearMap.nonneg f` is the pointed cone of points on which the linear form `f` is nonnegative.
-/

@[expose] public section

namespace LinearMap

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- The cone of points at which the linear form `f` is nonnegative. -/
def nonneg (f : M →ₗ[R] R) : PointedCone R M := (PointedCone.positive R R).comap f

@[simp] lemma mem_nonneg {f : M →ₗ[R] R} {x : M} :
    x ∈ f.nonneg ↔ 0 ≤ f x := .rfl

@[simp] lemma nonneg_zero : nonneg (0 : M →ₗ[R] R) = ⊤ := by ext x; simp

lemma ker_le_nonneg {f : M →ₗ[R] R} : f.ker ≤ f.nonneg := fun _ hx ↦ by
  simp [mem_ker.mp hx]

lemma le_nonneg_add {C : PointedCone R M} {f g : M →ₗ[R] R}
    (hCf : C ≤ f.nonneg) (hCg : C ≤ g.nonneg) : C ≤ (f + g).nonneg :=
  fun _ hx ↦ add_nonneg (hCf hx) (hCg hx)

/-- The cone hull of a subset of a nonnegative level set of `f` is contained in the nonnegative
cone of `f`. -/
lemma hull_le_nonneg_of_subset_preimage_singleton {f : M →ₗ[R] R} {s : Set M} {c : R}
    (hc : 0 ≤ c) (hs : s ⊆ f ⁻¹' {c}) : PointedCone.hull R s ≤ f.nonneg :=
  Submodule.span_le.mpr fun x hx ↦ mem_nonneg.mpr <| (hs hx : f x = c) ▸ hc

end LinearMap
