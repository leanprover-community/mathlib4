/-
Copyright (c) 2025 Bjørn Solheim. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bjørn Solheim
-/
module

public import Mathlib.Geometry.Convex.Cone.Pointed

/-!
# Simplicial cones

A *simplicial cone* is a pointed convex cone that equals the conic hull of a finite linearly
independent set of vectors. We do not require that the generators span the ambient module.
However, when the cone is also generating, its generators linearly span the module.

## Main definitions

* `PointedCone.IsSimplicial`: A pointed cone is simplicial if it equals the conic hull of a finite
  linearly independent set.

## Results

* `PointedCone.IsSimplicial.hull`: The conic hull of a linearly independent finite set is
  simplicial.
* `PointedCone.IsSimplicial.map`: The image of a simplicial cone under an injective linear map is
  simplicial.

## References

* {cite "aubrunEntangleabilityCones2021"}[G. Aubrun, L. Lami, C. Palazuelos, M. Plávala,
  _Entangleability of cones_]
-/

@[expose] public section

variable {R M : Type*}
variable [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable [AddCommMonoid M] [Module R M]
variable (C : PointedCone R M)

namespace PointedCone

/-- A pointed cone is simplicial if it equals the conic hull of a finite set that is linearly
independent over `R`. -/
def IsSimplicial : Prop :=
  ∃ s : Set M, s.Finite ∧ LinearIndepOn R id s ∧ hull R s = C

namespace IsSimplicial

/-- The conic hull of a finite linearly independent set is simplicial. -/
protected theorem hull {s : Set M} (hs : s.Finite) (hli : LinearIndepOn R id s) :
    (PointedCone.hull R s).IsSimplicial := ⟨s, hs, hli, rfl⟩

variable {C} in
/-- The image of a simplicial cone under an injective linear map is simplicial. -/
protected theorem map {N : Type*} [AddCommMonoid N] [Module R N] (hC : C.IsSimplicial)
    {f : M →ₗ[R] N} (hf : Function.Injective f) : (C.map f).IsSimplicial := by
  obtain ⟨s, hs, hli, rfl⟩ := hC
  exact ⟨f '' s, hs.image f, hli.id_imageₛ hf.injOn,
    (Submodule.map_span (f.restrictScalars (Nonneg R)) s).symm⟩

end IsSimplicial

end PointedCone
