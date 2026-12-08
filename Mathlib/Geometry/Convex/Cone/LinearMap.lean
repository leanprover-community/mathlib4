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

section Semiring

variable {R : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable {M : Type*} [AddCommMonoid M] [Module R M]

/-- The cone of points at which the linear form `f` is nonnegative. -/
def nonneg (f : M →ₗ[R] R) : PointedCone R M := (PointedCone.positive R R).comap f

@[simp] lemma mem_nonneg {f : M →ₗ[R] R} {x : M} :
    x ∈ f.nonneg ↔ 0 ≤ f x := .rfl

@[simp] lemma subset_nonneg {f : M →ₗ[R] R} {s : Set M} :
    s ⊆ f.nonneg ↔ ∀ x ∈ s, 0 ≤ f x := .rfl

@[simp] lemma nonneg_zero : nonneg (0 : M →ₗ[R] R) = ⊤ := by ext x; simp

lemma ker_le_nonneg {f : M →ₗ[R] R} : f.ker ≤ f.nonneg := fun _ hx ↦ by
  simp [mem_ker.mp hx]

lemma le_nonneg_add {C : PointedCone R M} {f g : M →ₗ[R] R}
    (hCf : C ≤ f.nonneg) (hCg : C ≤ g.nonneg) : C ≤ (f + g).nonneg :=
  fun _ hx ↦ add_nonneg (hCf hx) (hCg hx)

@[simp] lemma hull_le_nonneg_iff {f : M →ₗ[R] R} {s : Set M} :
    PointedCone.hull R s ≤ f.nonneg ↔ ∀ x ∈ s, 0 ≤ f x :=
  Submodule.span_le

end Semiring

section Ring

variable {R : Type*} [Ring R] [LinearOrder R] [IsOrderedRing R]
variable {M : Type*} [AddCommGroup M] [Module R M]

/-- The lineality space of the nonnegative cone of `f` is the kernel of `f`. -/
@[simp] lemma lineal_nonneg (f : M →ₗ[R] R) : f.nonneg.lineal = f.ker := by
  ext x
  simp [le_antisymm_iff, and_comm]

end Ring

end LinearMap
