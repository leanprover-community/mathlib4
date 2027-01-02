/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Order.Hom.Lattice
public import Mathlib.Order.ModularLattice

/-!
# Elements opposed modulo `B` in `T`

Two elements `X` and `Y` of a lattice are *opposed modulo `B` in `T`* if their images become
complementary in the interval `[B, T]`, i.e. if `X ⊔ B` and `Y ⊔ B` are complements in
`Set.Icc B T` (see `IsOppModulo.iff_isCompl`). The definition is stated without subtypes:

* `X ⊔ Y ⊔ B = T`, and
* `(X ⊔ B) ⊓ (Y ⊔ B) = B`.

This is the lattice-theoretic form of the opposition condition for filtrations on a graded piece
$W_n / W_{n-1}$ in Deligne's definition of mixed Hodge structures: there $F^p \cap W_n$ and
$F''^{n+1-p} \cap W_n$ are opposed modulo $W_{n-1}$ in $W_n$.

## Main definitions

* `IsOppModulo B T X Y` : `X` and `Y` are opposed modulo `B` in `T`.

## Main statements

* `IsOppModulo.iff_isCompl` : the relation with `IsCompl` in `Set.Icc B T`.
* `IsOppModulo.map` : opposition is preserved by lattice homomorphisms.
* `IsOppModulo.map_anti` : a map exchanging `⊔` and `⊓` (such as the dual annihilator of
  subspaces) sends an opposition of `X ⊓ T` and `Y ⊓ T` modulo `B` in `T` to an opposition of
  `φ (X ⊔ B)` and `φ (Y ⊔ B)` modulo `φ T` in `φ B`.

For submodules, the relation with complements in the quotient `T ⧸ B` is
`Submodule.isOppModulo_iff_isCompl_map_mkQ`.

## References

* [P. Deligne, *Théorie de Hodge II*, §1.2][deligne_hodge2]
-/

public section

variable {α : Type*} [Lattice α]

/-- `X` and `Y` are **opposed modulo `B` in `T`**: `X ⊔ B` and `Y ⊔ B` are complements in the
interval `[B, T]` (see `IsOppModulo.iff_isCompl`), stated without subtypes as
`X ⊔ Y ⊔ B = T` and `(X ⊔ B) ⊓ (Y ⊔ B) = B`. -/
def IsOppModulo (B T X Y : α) : Prop :=
  X ⊔ Y ⊔ B = T ∧ (X ⊔ B) ⊓ (Y ⊔ B) = B

namespace IsOppModulo

variable {B T X Y : α}

theorem sup_sup_eq (h : IsOppModulo B T X Y) : X ⊔ Y ⊔ B = T := h.1

theorem sup_inf_sup_eq (h : IsOppModulo B T X Y) : (X ⊔ B) ⊓ (Y ⊔ B) = B := h.2

theorem _root_.isOppModulo_iff :
    IsOppModulo B T X Y ↔ X ⊔ Y ⊔ B = T ∧ (X ⊔ B) ⊓ (Y ⊔ B) = B := .rfl

theorem le (h : IsOppModulo B T X Y) : B ≤ T :=
  h.sup_sup_eq ▸ le_sup_right

theorem left_le (h : IsOppModulo B T X Y) : X ≤ T :=
  h.sup_sup_eq ▸ le_sup_left.trans le_sup_left

theorem right_le (h : IsOppModulo B T X Y) : Y ≤ T :=
  h.sup_sup_eq ▸ le_sup_right.trans le_sup_left

theorem symm (h : IsOppModulo B T X Y) : IsOppModulo B T Y X :=
  ⟨sup_comm Y X ▸ h.sup_sup_eq, inf_comm (X ⊔ B) _ ▸ h.sup_inf_sup_eq⟩

theorem comm : IsOppModulo B T X Y ↔ IsOppModulo B T Y X := ⟨symm, symm⟩

theorem inf_le (h : IsOppModulo B T X Y) : X ⊓ Y ≤ B :=
  h.sup_inf_sup_eq ▸ inf_le_inf le_sup_left le_sup_left

theorem le_sup (h : IsOppModulo B T X Y) (hB : B ≤ X ⊔ Y) : T ≤ X ⊔ Y :=
  h.sup_sup_eq ▸ sup_le le_rfl hB

/-- If `X` is opposed to `T` itself modulo `B` in `T`, then `X ≤ B`. -/
theorem le_of_right_top (h : IsOppModulo B T X T) : X ≤ B :=
  h.sup_inf_sup_eq ▸ le_inf le_sup_left (le_sup_of_le_left h.left_le)

/-- Constructor for `B ≤ X`, `B ≤ Y`, `X ⊔ Y = T` and `X ⊓ Y = B`. -/
theorem of_sup_inf_eq (hX : B ≤ X) (hY : B ≤ Y) (hsup : X ⊔ Y = T) (hinf : X ⊓ Y = B) :
    IsOppModulo B T X Y :=
  ⟨by rw [hsup, sup_eq_left.mpr (hX.trans (le_sup_left.trans hsup.le))],
   by rw [sup_eq_left.mpr hX, sup_eq_left.mpr hY, hinf]⟩

/-- `X` and `Y` are opposed modulo `B` in `T` if and only if `X ⊔ B` and `Y ⊔ B` are
complements in the interval `[B, T]`. -/
theorem iff_isCompl [Fact (B ≤ T)] (hX : X ≤ T) (hY : Y ≤ T) :
    IsOppModulo B T X Y ↔ IsCompl (⟨X ⊔ B, le_sup_right, sup_le hX Fact.out⟩ : Set.Icc B T)
      ⟨Y ⊔ B, le_sup_right, sup_le hY Fact.out⟩ := by
  rw [Set.Icc.isCompl_iff, ← sup_sup_distrib_right, isOppModulo_iff, and_comm]

/-- Opposition is preserved by a lattice homomorphism. -/
theorem map {β F : Type*} [Lattice β] [FunLike F α β] [LatticeHomClass F α β] (φ : F)
    (h : IsOppModulo B T X Y) : IsOppModulo (φ B) (φ T) (φ X) (φ Y) :=
  ⟨by rw [← map_sup, ← map_sup, h.sup_sup_eq],
   by rw [← map_sup, ← map_sup, ← map_inf, h.sup_inf_sup_eq]⟩

/-- A lattice anti-homomorphism `φ` (a map sending `⊔` to `⊓` and `⊓` to `⊔`, such as the dual
annihilator of subspaces) sends an opposition of `X ⊓ T` and `Y ⊓ T` modulo `B` in `T` to an
opposition of `φ (X ⊔ B)` and `φ (Y ⊔ B)` modulo `φ T` in `φ B`: the roles of `B` and `T` are
exchanged. -/
theorem map_anti {β : Type*} [Lattice β] [IsModularLattice α] {φ : α → β}
    (map_sup : ∀ a b, φ (a ⊔ b) = φ a ⊓ φ b) (map_inf : ∀ a b, φ (a ⊓ b) = φ a ⊔ φ b)
    (hBT : B ≤ T) (h : IsOppModulo B T (X ⊓ T) (Y ⊓ T)) :
    IsOppModulo (φ T) (φ B) (φ (X ⊔ B)) (φ (Y ⊔ B)) := by
  have key (Z : α) : φ (Z ⊔ B) ⊔ φ T = φ (Z ⊓ T ⊔ B) := by
    rw [← map_inf, sup_comm Z B, sup_inf_assoc_of_le Z hBT, sup_comm]
  constructor
  · rw [sup_sup_distrib_right, key, key, ← map_inf, h.sup_inf_sup_eq]
  · rw [key, key, ← map_sup, ← sup_sup_distrib_right, h.sup_sup_eq]

end IsOppModulo

end
