/-
Copyright (c) 2022 Apurva Nakade. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Apurva Nakade, Yaël Dillies
-/
module

public import Mathlib.Algebra.Order.Positive.Ring
public import Mathlib.Analysis.Convex.Cone.Closure
public import Mathlib.Topology.Algebra.Module.ClosedSubmodule
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.RestrictScalars
public import Mathlib.Topology.Algebra.Order.Module
public import Mathlib.Topology.Order.DenselyOrdered

/-!
# Proper cones

We define a _proper cone_ as a closed, pointed cone. Proper cones are used in defining conic
programs which generalize linear programs. A linear program is a conic program for the nonnegative
cone. We then prove Farkas' lemma for conic programs following the proof in the reference below.
Farkas' lemma is equivalent to strong duality. So, once we have the definitions of conic and
linear programs, the results from this file can be used to prove duality theorems.

One can turn `C : PointedCone R E` + `hC : IsClosed C` into `C : ProperCone R E` in a tactic block
by doing `lift C to ProperCone R E using hC`.

## TODO

The next steps are:

* Add `ConvexConeClass` that extends `SetLike` and replace the below instance
* Define primal and dual cone programs and prove weak duality.
* Prove regular and strong duality for cone programs using Farkas' lemma (see reference).
* Define linear programs and prove LP duality as a special case of cone duality.
* Find a better reference (textbook instead of lecture notes).

## References

* {cite "gartnerMatousek"}[B. Gartner and J. Matousek, Cone Programming]
-/

@[expose] public section

open ContinuousLinearMap Function Set

variable {𝕜 R E F G : Type*} [Semiring R] [PartialOrder R] [IsOrderedRing R]
variable [AddCommMonoid E] [TopologicalSpace E] [Module R E]
variable [AddCommMonoid F] [TopologicalSpace F] [Module R F]
variable [AddCommMonoid G] [TopologicalSpace G] [Module R G]

local notation "R≥0" => Nonneg R

variable (R E) in
/-- A proper cone is a pointed cone `C` that is closed. Proper cones have the nice property that
they are equal to their double dual, see `ProperCone.dual_dual`.
This makes them useful for defining cone programs and proving duality theorems. -/
abbrev ProperCone := ClosedSubmodule R≥0 E

namespace ProperCone
section Module
variable {C C₁ C₂ : ProperCone R E} {r : R} {x : E}

/--
Any proper cone can be seen as a pointed cone.

This is an alias of `ClosedSubmodule.toSubmodule` for convenience and discoverability.
-/
@[coe] abbrev toPointedCone (C : ProperCone R E) : PointedCone R E := C.toSubmodule

instance : Coe (ProperCone R E) (PointedCone R E) := ⟨toPointedCone⟩

lemma toPointedCone_injective : Injective ((↑) : ProperCone R E → PointedCone R E) :=
  ClosedSubmodule.toSubmodule_injective

-- Not `@[simp]` since `simp` can prove it via `ClosedSubmodule.toSubmodule_inj`.
@[norm_cast]
lemma toPointedCone_inj : C₁.toPointedCone = C₂.toPointedCone ↔ C₁ = C₂ :=
  toPointedCone_injective.eq_iff

-- TODO: add `ConvexConeClass` that extends `SetLike` and replace the below instance
instance : SetLike (ProperCone R E) E where
  coe C := C.carrier
  coe_injective _ _ h := ProperCone.toPointedCone_injective <| SetLike.coe_injective h

instance : PartialOrder (ProperCone R E) := .ofSetLike (ProperCone R E)

@[ext] lemma ext (h : ∀ x, x ∈ C₁ ↔ x ∈ C₂) : C₁ = C₂ := SetLike.ext h

lemma mem_toPointedCone : x ∈ C.toPointedCone ↔ x ∈ C := .rfl

@[deprecated "use `ProperCone.toPointedCone`" (since := "2026-12-07")]
lemma pointed_toConvexCone (C : ProperCone R E) : (C : ConvexCone R E).Pointed :=
  C.toPointedCone.pointed_toConvexCone

protected lemma nonempty (C : ProperCone R E) : (C : Set E).Nonempty := C.toSubmodule.nonempty
protected lemma isClosed (C : ProperCone R E) : IsClosed (C : Set E) := C.isClosed'
protected lemma convex (C : ProperCone R E) : Convex R (C : Set E) := C.toPointedCone.convex

protected nonrec lemma smul_mem (C : ProperCone R E) (hx : x ∈ C) (hr : 0 ≤ r) : r • x ∈ C :=
  C.smul_mem ⟨r, hr⟩ hx

section T1Space
variable [T1Space E]

lemma mem_bot : x ∈ (⊥ : ProperCone R E) ↔ x = 0 := .rfl

lemma coe_bot : (⊥ : ProperCone R E) = ({0} : Set E) := rfl
lemma toPointedCone_bot : (⊥ : ProperCone R E).toPointedCone = ⊥ := rfl

-- Not `@[simp]` since `simp` can prove it via `ClosedSubmodule.toSubmodule_eq_bot`.
lemma toPointedCone_eq_bot : C.toPointedCone = ⊥ ↔ C = ⊥ :=
  toPointedCone_injective.eq_iff' toPointedCone_bot

end T1Space

/-- The closure of image of a proper cone under an `R`-linear map is a proper cone. We
use continuous maps here so that the comap of f is also a map between proper cones. -/
abbrev comap (f : E →L[R] F) (C : ProperCone R F) : ProperCone R E :=
  ClosedSubmodule.comap (f.restrictScalars R≥0) C

@[simp] lemma comap_id (C : ProperCone R F) : C.comap (.id _ _) = C := rfl

@[simp] lemma coe_comap (f : E →L[R] F) (C : ProperCone R F) : (C.comap f : Set E) = f ⁻¹' C := rfl

lemma comap_comap (g : F →L[R] G) (f : E →L[R] F) (C : ProperCone R G) :
    (C.comap g).comap f = C.comap (g.comp f) := rfl

lemma mem_comap {C : ProperCone R F} {f : E →L[R] F} : x ∈ C.comap f ↔ f x ∈ C := .rfl

variable [ContinuousAdd F] [ContinuousConstSMul R F]

/--
The closure of image of a proper cone under a linear map is a proper cone.

We use continuous maps here to match `ProperCone.comap`.
-/
abbrev map (f : E →L[R] F) (C : ProperCone R E) : ProperCone R F :=
  ClosedSubmodule.map (f.restrictScalars R≥0) C

@[simp] lemma map_id (C : ProperCone R F) : C.map (.id _ _) = C := ClosedSubmodule.map_id _

@[simp, norm_cast]
lemma coe_map (f : E →L[R] F) (C : ProperCone R E) :
    C.map f = (C.toPointedCone.map (f : E →ₗ[R] F)).closure := rfl

@[simp]
lemma mem_map {f : E →L[R] F} {C : ProperCone R E} {y : F} :
    y ∈ C.map f ↔ y ∈ (C.toPointedCone.map (f : E →ₗ[R] F)).closure := .rfl

end Module

section Nonneg
variable [PartialOrder E] [IsOrderedAddMonoid E] [PosSMulMono R E] [OrderClosedTopology E] {x : E}

variable (R E) in
/-- The proper cone of nonnegative elements in an ordered module. This is also known as *positive
cone* in the literature, but we use `nonneg` for consistency with `PointedCone.nonneg` and other
cone types. -/
@[simps!]
def nonneg : ProperCone R E where
  toSubmodule := PointedCone.nonneg R E
  isClosed' := isClosed_Ici

@[deprecated (since := "2026-12-08")]
alias positive := nonneg

@[deprecated (since := "2026-12-08")]
alias coe_positive := coe_nonneg

@[simp] lemma mem_nonneg : x ∈ nonneg R E ↔ 0 ≤ x := .rfl

@[deprecated (since := "2026-12-08")]
alias mem_positive := mem_nonneg

@[simp] lemma toPointedCone_nonneg : (nonneg R E).toPointedCone = .nonneg R E := rfl

@[deprecated (since := "2026-12-08")]
alias toPointedCone_positive := toPointedCone_nonneg

end Nonneg
end ProperCone

theorem zero_mem_of_nonempty_of_isClosed {R M S : Type*} [Semiring R] [LinearOrder R]
    [AddCommMonoid M] [Module R M] [TopologicalSpace R] [TopologicalSpace M] [OrderTopology R]
    [DenselyOrdered R] [NoMaxOrder R] [ContinuousSMul R M]
    [SetLike S M] [SMulMemClass S { x : R // 0 < x } M] (C : S)
    (hne : (C : Set M).Nonempty) (hcl : IsClosed (C : Set M)) : 0 ∈ C := by
  obtain ⟨x, hx⟩ := hne
  have hfS : closure ((· • x : R → M) '' Set.Ioi 0) ⊆ C := by
    rw [hcl.closure_subset_iff]
    rintro _ ⟨_, h, rfl⟩
    simpa using SMulMemClass.smul_mem ⟨_, h⟩ hx
  exact hfS <| by simpa using
    ContinuousWithinAt.mem_closure_image (f := (· • x : R → M)) (x := 0) (by fun_prop) (by simp)

@[deprecated "type changed" (since := "2026-12-23")]
alias ConvexCone.Pointed.of_nonempty_of_isClosed := zero_mem_of_nonempty_of_isClosed

@[deprecated "type changed" (since := "2026-12-07")]
alias ConvexCone.canLift := ClosedSubmodule.instCanLiftSubmoduleToSubmoduleIsClosedCoe
