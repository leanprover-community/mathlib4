/-
Copyright (c) 2026 Johan Commelin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johan Commelin
-/
module

public import Mathlib.Order.ModularLattice

/-!
# Opposed modulo B in T

## Main definition

* `IsOppModulo B T X Y` : `X` and `Y` become complementary in the interval `[B, T]`, stated
  purely in a lattice without quotient types:
  - **Spanning**: `X ⊔ Y ⊔ B = T`
  - **Separation**: `(X ⊔ B) ⊓ (Y ⊔ B) = B`

The name records that the two conditions are exactly Griffiths' **opposition** condition for
Hodge–Deligne filtrations on a graded piece: `F^p` and `F''^{n+1-p}` are opposed modulo
`W_{n-1}` in `W_n`.

## Basic API

* `IsOppModulo.symm` : symmetric in `X` and `Y`
* `IsOppModulo.B_le_T` : `B ≤ T`
* `IsOppModulo.X_inf_Y_le_B` : `X ⊓ Y ≤ B`
* `IsOppModulo.T_le_X_sup_Y` : `T ≤ X ⊔ Y` when `B ≤ X ⊔ Y`
* `IsOppModulo.of_sup_inf_eq` : simpler constructor when `B ≤ X ≤ T` and `B ≤ Y ≤ T`

The connection to `IsCompl` via quotient maps (`Submodule.mkQ`) is established in later files.
-/

@[expose] public section

variable {α : Type*} [Lattice α]

/-- `X` and `Y` are **opposed modulo `B` in `T`**: in the lattice interval `[B, T]`
their images are complementary.  Stated without quotient types:
- **Spanning**: `X ⊔ Y ⊔ B = T`
- **Separation**: `(X ⊔ B) ⊓ (Y ⊔ B) = B`
-/
def IsOppModulo (B T X Y : α) : Prop :=
  X ⊔ Y ⊔ B = T ∧ (X ⊔ B) ⊓ (Y ⊔ B) = B

namespace IsOppModulo

variable {B T X Y : α}

/-- The spanning condition. -/
theorem span (h : IsOppModulo B T X Y) : X ⊔ Y ⊔ B = T := h.1

/-- The separation condition. -/
theorem sep (h : IsOppModulo B T X Y) : (X ⊔ B) ⊓ (Y ⊔ B) = B := h.2

/-- `B ≤ T` follows from the spanning condition. -/
theorem B_le_T (h : IsOppModulo B T X Y) : B ≤ T :=
  h.span ▸ le_sup_right

/-- Opposition is symmetric in `X` and `Y`. -/
theorem symm (h : IsOppModulo B T X Y) : IsOppModulo B T Y X :=
  ⟨by rw [sup_comm Y X]; exact h.span,
   by rw [inf_comm]; exact h.sep⟩

theorem comm : IsOppModulo B T X Y ↔ IsOppModulo B T Y X := ⟨symm, symm⟩

/-- The meet `X ⊓ Y` is at most `B` (the interval-separation half of the separation condition). -/
theorem X_inf_Y_le_B (h : IsOppModulo B T X Y) : X ⊓ Y ≤ B := by
  have key : (X ⊓ Y) ⊔ B ≤ (X ⊔ B) ⊓ (Y ⊔ B) :=
    le_inf (sup_le_sup_right inf_le_left _) (sup_le_sup_right inf_le_right _)
  exact (sup_le_iff.mp (key.trans h.sep.le)).1

/-- When `B ≤ X ⊔ Y`, the spanning condition gives `T ≤ X ⊔ Y`. -/
theorem T_le_X_sup_Y (h : IsOppModulo B T X Y) (hB : B ≤ X ⊔ Y) : T ≤ X ⊔ Y :=
  h.span ▸ sup_le le_rfl hB

/-- `IsOppModulo` for the case `B ≤ X`, `B ≤ Y`, `X ⊔ Y = T`, `X ⊓ Y = B`. -/
theorem of_sup_inf_eq (hXB : B ≤ X) (hYB : B ≤ Y)
    (hspan : X ⊔ Y = T) (hsep : X ⊓ Y = B) : IsOppModulo B T X Y :=
  ⟨by rw [hspan]; exact sup_eq_left.mpr (hXB.trans (le_sup_left.trans hspan.le)),
   by rw [sup_eq_left.mpr hXB, sup_eq_left.mpr hYB, hsep]⟩

/-- When the opposing element is `T` itself, `X ≤ T` implies `X ≤ B`.
(The separation condition `(X ⊔ B) ⊓ T = B` forces `X ⊔ B = B` when `X ≤ T`.) -/
theorem X_le_B_of_Y_eq_T (h : IsOppModulo B T X T) (hXT : X ≤ T) : X ≤ B := by
  have hBT := h.B_le_T
  -- sep : (X ⊔ B) ⊓ (T ⊔ B) = B
  have sep := h.sep
  rw [sup_eq_left.mpr hBT] at sep
  -- sep : (X ⊔ B) ⊓ T = B
  have hXBT : X ⊔ B ≤ T := sup_le hXT hBT
  rw [inf_eq_left.mpr hXBT] at sep
  -- sep : X ⊔ B = B, i.e., X ≤ B
  exact sup_eq_right.mp sep

/-- Opposition is preserved by a map that sends `⊔` to `⊓` and `⊓` to `⊔`, such as the
annihilator of subspaces.  The roles of `B` and `T` are swapped. -/
theorem of_antiLatticeHom {β : Type*} [Lattice β] [IsModularLattice α] {φ : α → β}
    (map_sup : ∀ a b, φ (a ⊔ b) = φ a ⊓ φ b) (map_inf : ∀ a b, φ (a ⊓ b) = φ a ⊔ φ b)
    (hBT : B ≤ T) (h : IsOppModulo B T (X ⊓ T) (Y ⊓ T)) :
    IsOppModulo (φ T) (φ B) (φ (X ⊔ B)) (φ (Y ⊔ B)) := by
  have key (Z : α) : φ (Z ⊔ B) ⊔ φ T = φ (Z ⊓ T ⊔ B) := by
    rw [← map_inf, sup_comm Z B, sup_inf_assoc_of_le Z hBT, sup_comm]
  constructor
  · rw [sup_sup_distrib_right, key, key, ← map_inf, h.sep]
  · rw [key, key, ← map_sup, ← sup_sup_distrib_right, h.span]

/-- Opposition is preserved by a lattice homomorphism. -/
theorem map {β : Type*} [Lattice β] {φ : α → β}
    (map_sup : ∀ a b, φ (a ⊔ b) = φ a ⊔ φ b) (map_inf : ∀ a b, φ (a ⊓ b) = φ a ⊓ φ b)
    (h : IsOppModulo B T X Y) : IsOppModulo (φ B) (φ T) (φ X) (φ Y) :=
  ⟨by rw [← map_sup, ← map_sup, h.span], by rw [← map_sup, ← map_sup, ← map_inf, h.sep]⟩

end IsOppModulo

end
