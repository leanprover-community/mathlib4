/-
Copyright (c) 2026 Tjeerd Jan Heeringa. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Tjeerd Jan Heeringa
-/
module

public import Mathlib.GroupTheory.NoncommCoprod
public import Mathlib.Topology.Bornology.BoundedOperation
public import Mathlib.Topology.Bornology.Hom

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Monoid homomorphisms with bounded range

A monoid homomorphism `ρ : M →* A` into a monoid with a bornology has *bounded range* if
`Set.range ρ` is a bounded set. When `M` is a group and `A` is an algebra of operators, this is
the notion of a uniformly bounded representation.

## Main definitions

* `MonoidHom.IsRangeBounded ρ`: the range of `ρ` is bounded.

## Main statements

* `MonoidHom.IsRangeBounded.comp`: bounded range is preserved by precomposition.
* `MonoidHom.isRangeBounded_comp_iff`: precomposition with a surjective homomorphism does not change
  boundedness of the range.
* `MonoidHom.IsRangeBounded.map`: bounded range is preserved by postcomposition with a locally
  bounded homomorphism.
* `MonoidHom.IsRangeBounded.noncommCoprod`: if multiplication is bounded, the coproduct of two
  homomorphisms with bounded and commuting ranges has bounded range.
* `MonoidHom.IsRangeBounded.mul`: if multiplication is bounded, the pointwise product of two
  homomorphisms with bounded range has bounded range.
* `MonoidHom.IsRangeBounded.coprod`: if multiplication is bounded, the coproduct of two
  homomorphisms with bounded range has bounded range.
-/

@[expose] public section

open Bornology Set

namespace MonoidHom

section Monoid

variable {M N A B : Type*} [Monoid M] [Monoid N] [Monoid A] [Bornology A] [Monoid B] [Bornology B]
  {ρ : M →* A}

/-- A monoid homomorphism into a monoid with a bornology has bounded range if its range is a
bounded set. -/
def IsRangeBounded (ρ : M →* A) : Prop := IsBounded (Set.range ρ)

theorem isRangeBounded_iff : ρ.IsRangeBounded ↔ IsBounded (Set.range ρ) := .rfl

/-- Precomposition with a surjective homomorphism does not change boundedness of the range. -/
theorem isRangeBounded_comp_iff {φ : N →* M} (hφ : Function.Surjective φ) :
    (ρ.comp φ).IsRangeBounded ↔ ρ.IsRangeBounded := by
  rw [isRangeBounded_iff, isRangeBounded_iff, coe_comp, hφ.range_comp]

namespace IsRangeBounded

@[simp]
protected theorem one : (1 : M →* A).IsRangeBounded :=
  isBounded_singleton.subset <| Set.range_subset_iff.2 fun _ ↦ rfl

theorem of_boundedSpace [BoundedSpace A] : ρ.IsRangeBounded :=
  IsBounded.all _

theorem of_finite [Finite M] : ρ.IsRangeBounded :=
  (Set.finite_range ρ).isBounded

/-- Bounded range is preserved by precomposition. -/
protected theorem comp (hρ : ρ.IsRangeBounded) (φ : N →* M) : (ρ.comp φ).IsRangeBounded :=
  IsBounded.subset hρ <| Set.range_comp_subset_range φ ρ

/-- Bounded range is preserved by postcomposition with a locally bounded homomorphism. -/
theorem map {F : Type*} [FunLike F A B] [MonoidHomClass F A B] [LocallyBoundedMapClass F A B]
    (hρ : ρ.IsRangeBounded) (f : F) : ((f : A →* B).comp ρ).IsRangeBounded := by
  rw [isRangeBounded_iff, coe_comp, Set.range_comp]
  exact hρ.image f

/-- If multiplication is bounded, the coproduct of two homomorphisms with bounded and commuting
ranges has bounded range. -/
protected theorem noncommCoprod [BoundedMul A] {σ : N →* A} (hρ : ρ.IsRangeBounded)
    (hσ : σ.IsRangeBounded) (comm : ∀ m n, Commute (ρ m) (σ n)) :
    (ρ.noncommCoprod σ comm).IsRangeBounded :=
  (isBounded_mul hρ hσ).subset <| Set.range_subset_iff.2 fun p ↦
    Set.mul_mem_mul (Set.mem_range_self p.1) (Set.mem_range_self p.2)

end IsRangeBounded

end Monoid

section CommMonoid

variable {M N A : Type*} [Monoid M] [Monoid N] [CommMonoid A] [Bornology A] [BoundedMul A]
  {ρ σ : M →* A}

/-- If multiplication is bounded, the coproduct of two homomorphisms with bounded range has bounded
range. -/
protected theorem IsRangeBounded.coprod {τ : N →* A} (hρ : ρ.IsRangeBounded)
    (hτ : τ.IsRangeBounded) : (ρ.coprod τ).IsRangeBounded :=
  hρ.noncommCoprod hτ fun _ _ ↦ .all _ _

/-- If multiplication is bounded, the pointwise product of two homomorphisms with bounded range has
bounded range. -/
protected theorem IsRangeBounded.mul (hρ : ρ.IsRangeBounded) (hσ : σ.IsRangeBounded) :
    (ρ * σ).IsRangeBounded :=
  (hρ.coprod hσ).comp ((MonoidHom.id M).prod (MonoidHom.id M))

end CommMonoid

end MonoidHom
