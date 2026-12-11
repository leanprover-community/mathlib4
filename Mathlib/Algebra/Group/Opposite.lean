/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/
module

public import Mathlib.Algebra.Group.InjSurj
public import Mathlib.Algebra.Group.PPow.Defs
public import Mathlib.Algebra.Group.Torsion
public import Mathlib.Algebra.Opposites

import Mathlib.Algebra.Group.Commute.Defs
import Mathlib.Tactic.Conv

/-!
# Group structures on the multiplicative and additive opposites
-/

public section

assert_not_exists MonoidWithZero DenselyOrdered Units

variable {α : Type*}

namespace MulOpposite

/-!
### Additive structures on `αᵐᵒᵖ`
-/

instance instAddSemigroup [AddSemigroup α] : AddSemigroup αᵐᵒᵖ :=
  unop_injective.addSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

instance instAddLeftCancelSemigroup [AddLeftCancelSemigroup α] : AddLeftCancelSemigroup αᵐᵒᵖ :=
  unop_injective.addLeftCancelSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

instance instAddRightCancelSemigroup [AddRightCancelSemigroup α] : AddRightCancelSemigroup αᵐᵒᵖ :=
  unop_injective.addRightCancelSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

instance instAddCommMagma [AddCommMagma α] : AddCommMagma αᵐᵒᵖ :=
  unop_injective.addCommMagma _ fun _ _ => rfl

instance instAddCommSemigroup [AddCommSemigroup α] : AddCommSemigroup αᵐᵒᵖ :=
  unop_injective.addCommSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

instance instAddZero [AddZero α] : AddZero αᵐᵒᵖ where

instance instAddZeroClass [AddZeroClass α] : AddZeroClass αᵐᵒᵖ :=
  unop_injective.addZeroClass _ (by exact rfl) fun _ _ => rfl

instance instAddMonoid [AddMonoid α] : AddMonoid αᵐᵒᵖ :=
  unop_injective.addMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instAddLeftCancelMonoid [AddLeftCancelMonoid α] : AddLeftCancelMonoid αᵐᵒᵖ :=
  unop_injective.addLeftCancelMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

instance instAddRightCancelMonoid [AddRightCancelMonoid α] : AddRightCancelMonoid αᵐᵒᵖ :=
  unop_injective.addRightCancelMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

instance instAddCancelMonoid [AddCancelMonoid α] : AddCancelMonoid αᵐᵒᵖ :=
  unop_injective.addCancelMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instAddCommMonoid [AddCommMonoid α] : AddCommMonoid αᵐᵒᵖ :=
  unop_injective.addCommMonoid _ rfl (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instAddCancelCommMonoid [AddCancelCommMonoid α] : AddCancelCommMonoid αᵐᵒᵖ :=
  unop_injective.addCancelCommMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl)
    fun _ _ => rfl

instance instNegZeroClass [NegZeroClass α] : NegZeroClass αᵐᵒᵖ :=
  unop_injective.negZeroClass _ (by exact rfl) fun _ => rfl

instance instSubNegMonoid [SubNegMonoid α] : SubNegMonoid αᵐᵒᵖ :=
  unop_injective.subNegMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instSubNegZeroMonoid [SubNegZeroMonoid α] : SubNegZeroMonoid αᵐᵒᵖ :=
  unop_injective.subNegZeroMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instSubtractionMonoid [SubtractionMonoid α] : SubtractionMonoid αᵐᵒᵖ :=
  unop_injective.subtractionMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instSubtractionCommMonoid [SubtractionCommMonoid α] : SubtractionCommMonoid αᵐᵒᵖ :=
  unop_injective.subtractionCommMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instAddGroup [AddGroup α] : AddGroup αᵐᵒᵖ :=
  unop_injective.addGroup _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
  (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instAddCommGroup [AddCommGroup α] : AddCommGroup αᵐᵒᵖ :=
  unop_injective.addCommGroup _ rfl (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance [AddMonoid α] [IsAddTorsionFree α] : IsAddTorsionFree αᵐᵒᵖ where
  eq_of_nsmul_eq_nsmul_of_addCommute n hn a b h hab :=
    unop_injective <| eq_of_nsmul_eq_nsmul_of_addCommute hn
      (by simpa [addCommute_iff_eq] using congrArg unop h) (by simpa using congrArg unop hab)

instance [AddMonoid α] [HasUniqueDiv α] : HasUniqueDiv αᵐᵒᵖ :=
  ⟨fun _ h ↦ op_injective.comp <| (nsmul_right_injective h).comp unop_injective⟩

protected theorem isDedekindFiniteAddMonoid_iff [AddZero α] :
    IsDedekindFiniteAddMonoid αᵐᵒᵖ ↔ IsDedekindFiniteAddMonoid α := by
  simp_rw [isDedekindFiniteAddMonoid_iff, ← opEquiv.forall_congr_right]
  simp [← op_zero, ← op_add]

instance [AddZero α] [IsDedekindFiniteAddMonoid α] : IsDedekindFiniteAddMonoid αᵐᵒᵖ :=
  MulOpposite.isDedekindFiniteAddMonoid_iff.mpr ‹_›

@[simp]
theorem isAddCommutative_op_iff [Add α] : IsAddCommutative αᵐᵒᵖ ↔ IsAddCommutative α := by
  simp [isAddCommutative_iff, ← op_add]

instance [Add α] [IsAddCommutative α] : IsAddCommutative αᵐᵒᵖ :=
  isAddCommutative_op_iff.mpr ‹_›

/-!
### Multiplicative structures on `αᵐᵒᵖ`

We also generate additive structures on `αᵃᵒᵖ` using `to_additive`
-/

@[to_additive]
instance instIsRightCancelMul [Mul α] [IsLeftCancelMul α] : IsRightCancelMul αᵐᵒᵖ where
  mul_right_cancel _ _ _ h := unop_injective <| mul_left_cancel <| op_injective h

@[to_additive]
instance instIsLeftCancelMul [Mul α] [IsRightCancelMul α] : IsLeftCancelMul αᵐᵒᵖ where
  mul_left_cancel _ _ _ h := unop_injective <| mul_right_cancel <| op_injective h

@[to_additive] instance instIsCancelMul [Mul α] [IsCancelMul α] : IsCancelMul αᵐᵒᵖ where

@[to_additive]
instance instSemigroup [Semigroup α] : Semigroup αᵐᵒᵖ where
  mul_assoc x y z := unop_injective <| Eq.symm <| mul_assoc (unop z) (unop y) (unop x)
  ppow n a := op <| a.unop ^ n
  ppow_one _ := unop_injective <| Semigroup.ppow_one _
  ppow_succ _ _ := unop_injective <| ppow_succ' _ _

@[to_additive]
instance instLeftCancelSemigroup [RightCancelSemigroup α] : LeftCancelSemigroup αᵐᵒᵖ where
  mul_left_cancel _ _ _ := mul_left_cancel

@[to_additive]
instance instRightCancelSemigroup [LeftCancelSemigroup α] : RightCancelSemigroup αᵐᵒᵖ where
  mul_right_cancel _ _ _ := mul_right_cancel

@[to_additive]
instance instCommMagma [CommMagma α] : CommMagma αᵐᵒᵖ where
  mul_comm x y := unop_injective <| mul_comm (unop y) (unop x)

@[to_additive]
instance instCommSemigroup [CommSemigroup α] : CommSemigroup αᵐᵒᵖ where
  toSemigroup := instSemigroup
  __ := instCommMagma

@[to_additive] instance instMulOne [MulOne α] : MulOne αᵐᵒᵖ where

@[to_additive]
instance instMulOneClass [MulOneClass α] : MulOneClass αᵐᵒᵖ where
  one_mul _ := unop_injective <| mul_one _
  mul_one _ := unop_injective <| one_mul _

@[to_additive]
instance instMonoid [Monoid α] : Monoid αᵐᵒᵖ where
  toSemigroup := instSemigroup
  __ := instMulOneClass
  npow n a := op <| a.unop ^ n
  npow_zero _ := unop_injective <| pow_zero _
  npow_succ _ _ := unop_injective <| pow_succ' _ _

@[to_additive]
instance instLeftCancelMonoid [RightCancelMonoid α] : LeftCancelMonoid αᵐᵒᵖ where
  toMonoid := instMonoid
  __ := instLeftCancelSemigroup

@[to_additive]
instance instRightCancelMonoid [LeftCancelMonoid α] : RightCancelMonoid αᵐᵒᵖ where
  toMonoid := instMonoid
  __ := instRightCancelSemigroup

@[to_additive]
instance instCancelMonoid [CancelMonoid α] : CancelMonoid αᵐᵒᵖ where
  toLeftCancelMonoid := instLeftCancelMonoid
  __ := instRightCancelMonoid

@[to_additive]
instance instCommMonoid [CommMonoid α] : CommMonoid αᵐᵒᵖ where
  toMonoid := instMonoid
  __ := instCommSemigroup

@[to_additive]
instance instCancelCommMonoid [CancelCommMonoid α] : CancelCommMonoid αᵐᵒᵖ where
  toCommMonoid := instCommMonoid
  __ := instLeftCancelMonoid

@[to_additive]
instance instInvOneClass [InvOneClass α] : InvOneClass αᵐᵒᵖ where
  inv_one := unop_injective inv_one

@[to_additive]
instance instDivInvMonoid [DivInvMonoid α] : DivInvMonoid αᵐᵒᵖ where
  toMonoid := instMonoid
  toInv := instInv
  zpow n a := op <| a.unop ^ n
  zpow_zero' _ := unop_injective <| zpow_zero _
  zpow_succ' _ _ := unop_injective <| by
    simp_rw [HPow.hPow, Pow.pow]
    rw [unop_op, zpow_natCast, pow_succ', unop_mul, unop_op, zpow_natCast]
  zpow_neg' _ _ := unop_injective <| DivInvMonoid.zpow_neg' _ _

@[to_additive]
instance instDivInvOneMonoid [DivInvOneMonoid α] : DivInvOneMonoid αᵐᵒᵖ where
  toDivInvMonoid := instDivInvMonoid
  __ := instInvOneClass

@[to_additive]
instance instDivisionMonoid [DivisionMonoid α] : DivisionMonoid αᵐᵒᵖ where
  toDivInvMonoid := instDivInvMonoid
  __ := instInvolutiveInv
  mul_inv_rev _ _ := unop_injective <| mul_inv_rev _ _
  inv_eq_of_mul _ _ h := unop_injective <| inv_eq_of_mul_eq_one_left <| congr_arg unop h

@[to_additive AddOpposite.instSubtractionCommMonoid]
instance instDivisionCommMonoid [DivisionCommMonoid α] : DivisionCommMonoid αᵐᵒᵖ where
  toDivisionMonoid := instDivisionMonoid
  __ := instCommSemigroup

@[to_additive]
instance instGroup [Group α] : Group αᵐᵒᵖ where
  toDivInvMonoid := instDivInvMonoid
  inv_mul_cancel _ := unop_injective <| mul_inv_cancel _

@[to_additive]
instance instCommGroup [CommGroup α] : CommGroup αᵐᵒᵖ where
  toGroup := instGroup
  __ := instCommSemigroup

section Semigroup
variable [Semigroup α]

@[to_additive (attr := simp)] lemma op_ppow (x : α) (n : ℕ+) : op (x ^ n) = op x ^ n := rfl

@[to_additive (attr := simp)] lemma unop_ppow (x : αᵐᵒᵖ) (n : ℕ+) : unop (x ^ n) = unop x ^ n := rfl

end Semigroup

section Monoid
variable [Monoid α]

@[to_additive (attr := simp)] lemma op_pow (x : α) (n : ℕ) : op (x ^ n) = op x ^ n := rfl

@[to_additive (attr := simp)] lemma unop_pow (x : αᵐᵒᵖ) (n : ℕ) : unop (x ^ n) = unop x ^ n := rfl

@[to_additive]
instance [IsMulTorsionFree α] : IsMulTorsionFree αᵐᵒᵖ where
  eq_of_pow_eq_pow_of_commute n hn a b h hab :=
    unop_injective <| eq_of_pow_eq_pow_of_commute hn
      (by simpa [commute_iff_eq] using congrArg unop h.symm) (by simpa using congrArg unop hab)

@[to_additive]
instance [HasUniqueRoots α] : HasUniqueRoots αᵐᵒᵖ :=
  ⟨fun _ h ↦ op_injective.comp <| (pow_left_injective h).comp unop_injective⟩

end Monoid

section DivInvMonoid
variable [DivInvMonoid α]

@[to_additive (attr := simp)] lemma op_zpow (x : α) (z : ℤ) : op (x ^ z) = op x ^ z := rfl

@[to_additive (attr := simp)] lemma unop_zpow (x : αᵐᵒᵖ) (z : ℤ) : unop (x ^ z) = unop x ^ z := rfl

end DivInvMonoid

@[to_additive (attr := simp)]
theorem unop_div [DivInvMonoid α] (x y : αᵐᵒᵖ) : unop (x / y) = (unop y)⁻¹ * unop x :=
  rfl

@[to_additive (attr := simp)]
theorem op_div [DivInvMonoid α] (x y : α) : op (x / y) = (op y)⁻¹ * op x := by simp [div_eq_mul_inv]

@[to_additive (attr := simp)]
theorem semiconjBy_op [Mul α] {a x y : α} : SemiconjBy (op a) (op y) (op x) ↔ SemiconjBy a x y := by
  simp only [SemiconjBy, ← op_mul, op_inj, eq_comm]

@[to_additive (attr := simp, nolint simpComm)]
theorem semiconjBy_unop [Mul α] {a x y : αᵐᵒᵖ} :
    SemiconjBy (unop a) (unop y) (unop x) ↔ SemiconjBy a x y := by
  conv_rhs => rw [← op_unop a, ← op_unop x, ← op_unop y, semiconjBy_op]

attribute [nolint simpComm] AddOpposite.addSemiconjBy_unop

@[to_additive]
theorem _root_.SemiconjBy.op [Mul α] {a x y : α} (h : SemiconjBy a x y) :
    SemiconjBy (op a) (op y) (op x) :=
  semiconjBy_op.2 h

@[to_additive]
theorem _root_.SemiconjBy.unop [Mul α] {a x y : αᵐᵒᵖ} (h : SemiconjBy a x y) :
    SemiconjBy (unop a) (unop y) (unop x) :=
  semiconjBy_unop.2 h

@[to_additive]
theorem _root_.Commute.op [Mul α] {x y : α} (h : Commute x y) : Commute (op x) (op y) :=
  SemiconjBy.op h

@[to_additive]
nonrec theorem _root_.Commute.unop [Mul α] {x y : αᵐᵒᵖ} (h : Commute x y) :
    Commute (unop x) (unop y) :=
  h.unop

@[to_additive (attr := simp)]
theorem commute_op [Mul α] {x y : α} : Commute (op x) (op y) ↔ Commute x y :=
  semiconjBy_op

@[to_additive (attr := simp, nolint simpComm)]
theorem commute_unop [Mul α] {x y : αᵐᵒᵖ} : Commute (unop x) (unop y) ↔ Commute x y :=
  semiconjBy_unop

attribute [nolint simpComm] AddOpposite.addCommute_unop

@[to_additive] protected theorem isDedekindFiniteMonoid_iff [MulOne α] :
    IsDedekindFiniteMonoid αᵐᵒᵖ ↔ IsDedekindFiniteMonoid α := by
  simp_rw [isDedekindFiniteMonoid_iff, ← opEquiv.forall_congr_right]
  simpa [← op_one, ← op_mul] using forall_comm

@[to_additive] instance [MulOne α] [IsDedekindFiniteMonoid α] : IsDedekindFiniteMonoid αᵐᵒᵖ :=
  MulOpposite.isDedekindFiniteMonoid_iff.mpr ‹_›

@[to_additive (attr := simp)]
theorem isMulCommutative_op_iff [Mul α] : IsMulCommutative αᵐᵒᵖ ↔ IsMulCommutative α := by
  simp [isMulCommutative_iff, ← commute_iff_eq]

@[to_additive]
instance [Mul α] [IsMulCommutative α] : IsMulCommutative αᵐᵒᵖ :=
  isMulCommutative_op_iff.mpr ‹_›

end MulOpposite

/-!
### Multiplicative structures on `αᵃᵒᵖ`
-/

namespace AddOpposite

instance pow {β} [Pow α β] : Pow αᵃᵒᵖ β where pow a b := op (unop a ^ b)

@[simp]
theorem op_pow {β} [Pow α β] (a : α) (b : β) : op (a ^ b) = op a ^ b :=
  rfl

@[simp]
theorem unop_pow {β} [Pow α β] (a : αᵃᵒᵖ) (b : β) : unop (a ^ b) = unop a ^ b :=
  rfl

instance instSemigroup [Semigroup α] : Semigroup αᵃᵒᵖ :=
  unop_injective.semigroup _ (fun _ _ => rfl) fun _ _ ↦ rfl

instance instLeftCancelSemigroup [LeftCancelSemigroup α] : LeftCancelSemigroup αᵃᵒᵖ :=
  unop_injective.leftCancelSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

instance instRightCancelSemigroup [RightCancelSemigroup α] : RightCancelSemigroup αᵃᵒᵖ :=
  unop_injective.rightCancelSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

instance instCommMagma [CommMagma α] : CommMagma αᵃᵒᵖ :=
  unop_injective.commMagma _ fun _ _ => rfl

instance instCommSemigroup [CommSemigroup α] : CommSemigroup αᵃᵒᵖ :=
  unop_injective.commSemigroup _ (fun _ _ => rfl) fun _ _ => rfl

instance instMulOne [MulOne α] : MulOne αᵃᵒᵖ where

instance instMulOneClass [MulOneClass α] : MulOneClass αᵃᵒᵖ :=
  unop_injective.mulOneClass _ (by exact rfl) fun _ _ => rfl

instance instMonoid [Monoid α] : Monoid αᵃᵒᵖ :=
  unop_injective.monoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instLeftCancelMonoid [LeftCancelMonoid α] : LeftCancelMonoid αᵃᵒᵖ :=
  unop_injective.leftCancelMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instRightCancelMonoid [RightCancelMonoid α] : RightCancelMonoid αᵃᵒᵖ :=
  unop_injective.rightCancelMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instCancelMonoid [CancelMonoid α] : CancelMonoid αᵃᵒᵖ :=
  unop_injective.cancelMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instCommMonoid [CommMonoid α] : CommMonoid αᵃᵒᵖ :=
  unop_injective.commMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instCancelCommMonoid [CancelCommMonoid α] : CancelCommMonoid αᵃᵒᵖ :=
  unop_injective.cancelCommMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instInvOneClass [InvOneClass α] : InvOneClass αᵃᵒᵖ :=
  unop_injective.invOneClass _ (by exact rfl) fun _ => rfl

instance instDivInvMonoid [DivInvMonoid α] : DivInvMonoid αᵃᵒᵖ :=
  unop_injective.divInvMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instDivInvOneMonoid [DivInvOneMonoid α] : DivInvOneMonoid αᵃᵒᵖ :=
  unop_injective.divInvOneMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instDivisionMonoid [DivisionMonoid α] : DivisionMonoid αᵃᵒᵖ :=
  unop_injective.divisionMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instDivisionCommMonoid [DivisionCommMonoid α] : DivisionCommMonoid αᵃᵒᵖ :=
  unop_injective.divisionCommMonoid _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instGroup [Group α] : Group αᵃᵒᵖ :=
  unop_injective.group _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance instCommGroup [CommGroup α] : CommGroup αᵃᵒᵖ :=
  unop_injective.commGroup _ (by exact rfl) (fun _ _ => rfl) (fun _ => rfl) (fun _ _ => rfl)
    (fun _ _ => rfl) (fun _ _ => rfl) fun _ _ => rfl

instance [Monoid α] [IsMulTorsionFree α] : IsMulTorsionFree αᵃᵒᵖ where
  eq_of_pow_eq_pow_of_commute n hn a b h hab :=
    unop_injective <| eq_of_pow_eq_pow_of_commute hn
      (by simpa [commute_iff_eq] using congrArg unop h) (by simpa using congrArg unop hab)

instance [Monoid α] [HasUniqueRoots α] : HasUniqueRoots αᵃᵒᵖ :=
  ⟨fun _ h ↦ op_injective.comp <| (pow_left_injective h).comp unop_injective⟩

protected theorem isDedekindFiniteMonoid_iff [MulOne α] :
    IsDedekindFiniteMonoid αᵃᵒᵖ ↔ IsDedekindFiniteMonoid α := by
  simp_rw [isDedekindFiniteMonoid_iff, ← opEquiv.forall_congr_right]
  simp [← op_one, ← op_mul]

instance [MulOne α] [IsDedekindFiniteMonoid α] : IsDedekindFiniteMonoid αᵃᵒᵖ :=
  AddOpposite.isDedekindFiniteMonoid_iff.mpr ‹_›

@[simp]
theorem isMulCommutative_op_iff [Mul α] : IsMulCommutative αᵃᵒᵖ ↔ IsMulCommutative α := by
  simp [isMulCommutative_iff, ← op_mul]

instance [Mul α] [IsMulCommutative α] : IsMulCommutative αᵃᵒᵖ :=
  isMulCommutative_op_iff.mpr ‹_›

end AddOpposite
