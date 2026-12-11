/-
Copyright (c) 2025 Bryan Wang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Bryan Wang
-/
module

public import Mathlib.Algebra.Group.Action.End
<<<<<<< HEAD
public import Mathlib.GroupTheory.GroupAction.Quotient
=======
public import Mathlib.Algebra.Ring.Action.Submonoid
>>>>>>> master
public import Mathlib.GroupTheory.GroupAction.SubMulAction
public import Mathlib.GroupTheory.QuotientGroup.Defs

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# MulAction, DistribMulAction and MulDistribMulAction of quotient group on fixed points

Given a `MulAction`/`DistribMulAction`/`MulDistribMulAction` of a group `G` on `A` and a normal
subgroup `H` of `G`, there is a `MulAction`/`DistribMulAction`/`MulDistribMulAction` of the
quotient group `G ⧸ H` on `fixedPoints H A`.
-/

public section

variable {G A : Type*} [Group G] {H : Subgroup G} [H.Normal]

namespace MulAction

variable [MulAction G A]

instance : MulAction (G ⧸ H) (fixedPoints H A) :=
  ofEndHom <|
    QuotientGroup.lift H (toEndHom : G →* Function.End (fixedPoints H A))
    (fun g hg ↦ by funext a; ext; exact a.property ⟨g, hg⟩)

@[simp]
lemma coe_quotient_smul_fixedPoints (g : G) (a : fixedPoints H A) :
    (g : G ⧸ H) • a = g • a := rfl

@[simp]
lemma quotient_out_smul_fixedPoints (g : G ⧸ H) (a : fixedPoints H A) :
    g.out • a = g • a := by
  conv_rhs => rw [← g.out_eq]
  rfl

instance : IsScalarTower G (G ⧸ H) (fixedPoints H A) where
  smul_assoc x y z := by rw [QuotientGroup.smul_eq_mul, mul_smul, coe_quotient_smul_fixedPoints]

end MulAction

namespace DistribMulAction

variable [AddMonoid A] [DistribMulAction G A]

instance : DistribMulAction (G ⧸ H) (FixedPoints.addSubmonoid H A) where
  __ := (inferInstance : MulAction (G ⧸ H) (MulAction.fixedPoints H A))
  smul_zero g := g.induction_on fun g ↦ Subtype.ext (smul_zero g)
  smul_add g a b := g.induction_on fun g ↦ Subtype.ext (smul_add g a.val b.val)

instance {α : Type*} [AddGroup α] [DistribMulAction G α] :
    DistribMulAction (G ⧸ H) (FixedPoints.addSubgroup H α) :=
  inferInstanceAs <| DistribMulAction (G ⧸ H) (FixedPoints.addSubmonoid H α)

end DistribMulAction

namespace MulDistribMulAction

open MulAction

variable [Monoid A] [MulDistribMulAction G A]

instance : MulDistribMulAction (G ⧸ H) (FixedPoints.submonoid H A) where
  __ := (inferInstance : MulAction (G ⧸ H) (fixedPoints H A))
  smul_mul g a b := g.induction_on fun g ↦ Subtype.ext (smul_mul g a.val b.val)
  smul_one g := g.induction_on fun g ↦ Subtype.ext (smul_one g)

open scoped FixedPoints

variable {α : Type*} [Group α] [MulDistribMulAction G α]

instance : MulDistribMulAction (G ⧸ H) (FixedPoints.subgroup H α) :=
  inferInstanceAs <| MulDistribMulAction (G ⧸ H) (FixedPoints.submonoid H α)

end MulDistribMulAction
