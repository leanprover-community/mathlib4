/-
Copyright (c) 2025 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison, Jack McKoen
-/
module

public import Mathlib.CategoryTheory.Monoidal.Opposite
public import Mathlib.CategoryTheory.Monoidal.Rigid.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Dual Functors for Rigid Categories

This file defines the left and right dual functors from a rigid monoidal category
to `(Cᵒᵖ)ᴹᵒᵖ` (the monoidal opposite of the opposite category). It also defines the double right
dual endofunctor for a right rigid monoidal category.

## Main definitions

* `leftDualFunctor C`: For a left rigid category, the functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` sending
  `X` to `ᘁX` and `f` to `ᘁf`.
* `rightDualFunctor C`: For a right rigid category, the functor `C ⥤ (Cᵒᵖ)ᴹᵒᵖ` sending
  `X` to `Xᘁ` and `f` to `fᘁ`.
* `doubleRightDualFunctor C`: The functor `C ⥤ C` on a right rigid category sending
  `X` to `Xᘁᘁ` and `f` to `fᘁᘁ`.

## TODO

* Show that in a `RigidCategory`, these functors are monoidal equivalences.
-/

namespace CategoryTheory

open Category MonoidalCategory MonoidalOpposite Opposite

universe v u

variable (C : Type u) [Category.{v} C] [MonoidalCategory C]

section LeftRigid

variable [LeftRigidCategory C]

/-- The left dual functor from `C` to `(Cᵒᵖ)ᴹᵒᵖ`. -/
@[simps obj map, expose]
public def leftDualFunctor : C ⥤ (Cᵒᵖ)ᴹᵒᵖ where
  obj X := mop (op (ᘁX))
  map f := (ᘁf).op.mop
  map_id X := by simp [leftAdjointMate_id]
  map_comp f g := by simp [comp_leftAdjointMate]

end LeftRigid

section RightRigid

variable [RightRigidCategory C]

/-- The right dual functor from `C` to `(Cᵒᵖ)ᴹᵒᵖ`. -/
@[simps obj map, expose]
public def rightDualFunctor : C ⥤ (Cᵒᵖ)ᴹᵒᵖ where
  obj X := mop (op (Xᘁ))
  map f := (fᘁ).op.mop
  map_id X := by simp [rightAdjointMate_id]
  map_comp f g := by simp [comp_rightAdjointMate]

/-- The monoidal structure on the right dual functor -/
public instance rightDualFunctorMonoidal : (rightDualFunctor C).Monoidal :=
  Functor.CoreMonoidal.toMonoidal <| {
    εIso := (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact exactPairingUnit).op.mop
    μIso X Y := (rightDualTensorIso X Y).op.mop
    μIso_hom_natural_left f Z := by
      refine MonoidalOpposite.hom_ext (Quiver.Hom.unop_inj ?_)
      simpa [rightDualFunctor] using (rightDualTensorIso_hom_naturality f (𝟙 Z)).symm
    μIso_hom_natural_right Z f := by
      refine MonoidalOpposite.hom_ext (Quiver.Hom.unop_inj ?_)
      simpa [rightDualFunctor] using (rightDualTensorIso_hom_naturality (𝟙 Z) f).symm
    associativity X Y Z := by
      refine MonoidalOpposite.hom_ext (Quiver.Hom.unop_inj ?_)
      dsimp [rightDualFunctor, Iso.mop, Iso.op, Functor.mapIso, mopFunctor, rightDualTensorIso]
      rw [← id_tensorHom, ← Iso.refl_hom, ← rightDualIso_id, ← rightDualIso_tensor, assoc,
        rightDualIso_hom_trans, rightDualIso_hom_naturality, ← tensorHom_id, ← Iso.refl_hom,
        ← rightDualIso_id, ← rightDualIso_tensor, rightDualIso_hom_trans, Iso.cancel_iso_hom_left]
      exact ExactPairing.rightMate_associator _ _ _
    left_unitality X := by
      refine MonoidalOpposite.hom_ext (Quiver.Hom.unop_inj ?_)
      dsimp [rightDualFunctor, Iso.mop, Iso.op, Functor.mapIso, mopFunctor, rightDualTensorIso]
      rw [← id_tensorHom, ← Iso.refl_hom, ← rightDualIso_id, ← rightDualIso_tensor, assoc,
        rightDualIso_hom_trans, rightDualIso_hom_naturality, rightDualIso_id, Iso.refl_hom, id_comp]
      exact (ExactPairing.rightMate_leftUnitor
        (RightRigidCategory.rightDual X).exact).symm
    right_unitality X := by
      refine MonoidalOpposite.hom_ext (Quiver.Hom.unop_inj ?_)
      dsimp [rightDualFunctor, Iso.mop, Iso.op, Functor.mapIso, mopFunctor, rightDualTensorIso]
      rw [← tensorHom_id, ← Iso.refl_hom, ← rightDualIso_id, ← rightDualIso_tensor, assoc,
        rightDualIso_hom_trans, rightDualIso_hom_naturality, rightDualIso_id, Iso.refl_hom, id_comp]
      exact (ExactPairing.rightMate_rightUnitor
        (RightRigidCategory.rightDual X).exact).symm }

@[reassoc (attr := simp)]
public lemma rightDualFunctor_ε :
    Functor.LaxMonoidal.ε (rightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
        exactPairingUnit).hom.op.mop := rfl

@[reassoc (attr := simp)]
public lemma rightDualFunctor_η :
    Functor.OplaxMonoidal.η (rightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
        exactPairingUnit).inv.op.mop := rfl

@[reassoc (attr := simp)]
public lemma rightDualFunctor_μ (X Y : C) :
    Functor.LaxMonoidal.μ (rightDualFunctor C) X Y =
      (rightDualTensorIso X Y).hom.op.mop := rfl

@[reassoc (attr := simp)]
public lemma rightDualFunctor_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (rightDualFunctor C) X Y =
      (rightDualTensorIso X Y).inv.op.mop := rfl

/-- The double (right) dual endofunctor `X ↦ Xᘁᘁ`. -/
@[implicit_reducible, simps!, expose]
public def doubleRightDualFunctor : C ⥤ C :=
  rightDualFunctor C ⋙ (rightDualFunctor C).opMop
  deriving Functor.Monoidal

@[reassoc]
public lemma doubleRightDualFunctor_ε :
    Functor.LaxMonoidal.ε (doubleRightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
        exactPairingUnit).inv ≫
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
        exactPairingUnit).homᘁ := rfl

@[reassoc]
public lemma doubleRightDualFunctor_η :
    Functor.OplaxMonoidal.η (doubleRightDualFunctor C) =
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
        exactPairingUnit).invᘁ ≫
      (rightDualIso (RightRigidCategory.rightDual (𝟙_ C)).exact
        exactPairingUnit).hom := rfl

@[reassoc]
public lemma doubleRightDualFunctor_μ (X Y : C) :
    Functor.LaxMonoidal.μ (doubleRightDualFunctor C) X Y =
      (rightDualTensorIso Yᘁ Xᘁ).inv ≫ (rightDualTensorIso X Y).homᘁ := rfl

@[reassoc]
public lemma doubleRightDualFunctor_δ (X Y : C) :
    Functor.OplaxMonoidal.δ (doubleRightDualFunctor C) X Y =
      (rightDualTensorIso X Y).invᘁ ≫ (rightDualTensorIso Yᘁ Xᘁ).hom := rfl

end RightRigid

end CategoryTheory
