/-
Copyright (c) 2024 Lean FRO LLC. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.CategoryTheory.Monoidal.Comon_

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The convolution monoid.

When `M : Comon C` and `N : Mon C`, the morphisms `M.X ⟶ N.X` form a monoid (in Type).
-/

@[expose] public section

universe v₁ u₁
namespace CategoryTheory
open MonoidalCategory
open MonObj ComonObj
variable {C : Type u₁} [Category.{v₁} C] [MonoidalCategory C]

/-- A morphism equipped with the convolution operations when its source is a comonoid and its
target is a monoid. -/
@[ext]
structure Conv (M N : C) : Type v₁ where
  /-- The underlying morphism. -/
  hom : M ⟶ N

namespace Conv

variable {M : C} {N : C} [ComonObj M] [MonObj N]

instance : One (Conv M N) where
  one := ⟨ε[M] ≫ η[N]⟩

@[simp]
theorem hom_one : (1 : Conv M N).hom = ε[M] ≫ η[N] := rfl

instance : Mul (Conv M N) where
  mul f g := ⟨Δ[M] ≫ f.hom ▷ M ≫ N ◁ g.hom ≫ μ[N]⟩

@[simp]
theorem hom_mul (f g : Conv M N) :
    (f * g).hom = Δ[M] ≫ f.hom ▷ M ≫ N ◁ g.hom ≫ μ[N] := rfl

@[deprecated (since := "2026-12-06")] alias one_eq := hom_one

@[deprecated (since := "2026-12-06")] alias mul_eq := hom_mul

instance : Monoid (Conv M N) where
  one_mul f := by
    ext
    simp [← whisker_exchange_assoc]
  mul_one f := by
    ext
    simp [← whisker_exchange_assoc]
  mul_assoc f g h := by
    ext
    simp only [hom_mul]
    simp only [comp_whiskerRight, whisker_assoc, Category.assoc,
      MonoidalCategory.whiskerLeft_comp]
    slice_lhs 7 8 =>
      rw [← whisker_exchange]
    slice_rhs 2 3 =>
      rw [← whisker_exchange]
    simp

end Conv

end CategoryTheory
