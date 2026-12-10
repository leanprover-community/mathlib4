/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Topology.WithTopology

/-!
# Algebraic instances on `WithTopology`

In this file we transfer algebraic structures (groups, rings, fields, actions, modules, algebras)
from `X` to the type synonym `WithTopology X t`.

We also define a `DFunLike` instance on `WithTopology X t` in two cases:

- if `X` has a `DFunLike` instance, then so does `WithTopology X t`;
- if `X = (y : Y) → Z y` is a (dependent) function type, then `WithTopology X t` coerces to `X`.

In both cases, we provide the `Is*Apply` instances (e.g., `IsMulApply`)
so that the generic lemmas like `mul_apply` apply to `WithTopology X t`.

## Implementation notes

We manually define the data-carrying instances (`One`, `Mul`, `SMul`, `NatCast` etc)
so that they unfold to the corresponding operation on `X` applied to `ofTopology`,
then use `Function.Injective.monoid` etc. with `ofTopology_injective`
to define the `Prop`-valued fields.

We avoid using `Equiv.monoid` etc. with `WithTopology.equiv`,
because it would require Lean to unfold `WithTopology.equiv` to `ofTopology`
during typeclass search and unification.
-/

@[expose] public section

open Function

variable {M R X : Type*} (t : TopologicalSpace X)

namespace WithTopology

/-! ### Notation typeclasses -/

@[to_additive]
instance instOne [One X] : One (WithTopology X t) where
  one := toTopology t 1

@[to_additive]
instance instMul [Mul X] : Mul (WithTopology X t) where
  mul x y := toTopology t (x.ofTopology * y.ofTopology)

@[to_additive]
instance instInv [Inv X] : Inv (WithTopology X t) where
  inv x := toTopology t x.ofTopology⁻¹

@[to_additive]
instance instDiv [Div X] : Div (WithTopology X t) where
  div x y := toTopology t (x.ofTopology / y.ofTopology)

@[to_additive (attr := to_additive) instSMul]
instance instPow [Pow X M] : Pow (WithTopology X t) M where
  pow x n := toTopology t (x.ofTopology ^ n)

instance instNatCast [NatCast X] : NatCast (WithTopology X t) where
  natCast n := toTopology t n

instance instIntCast [IntCast X] : IntCast (WithTopology X t) where
  intCast n := toTopology t n

instance instNNRatCast [NNRatCast X] : NNRatCast (WithTopology X t) where
  nnratCast q := toTopology t q

instance instRatCast [RatCast X] : RatCast (WithTopology X t) where
  ratCast q := toTopology t q

variable {t}

section Lemmas

@[to_additive (attr := simp)]
lemma ofTopology_one [One X] : (1 : WithTopology X t).ofTopology = 1 := rfl

@[to_additive (attr := simp)]
lemma toTopology_one [One X] : toTopology t (1 : X) = 1 := rfl

@[to_additive (attr := simp)]
lemma ofTopology_mul [Mul X] (x y : WithTopology X t) :
    (x * y).ofTopology = x.ofTopology * y.ofTopology :=
  rfl

@[to_additive (attr := simp)]
lemma toTopology_mul [Mul X] (x y : X) :
    toTopology t (x * y) = toTopology t x * toTopology t y :=
  rfl

@[to_additive (attr := simp)]
lemma ofTopology_inv [Inv X] (x : WithTopology X t) : x⁻¹.ofTopology = x.ofTopology⁻¹ := rfl

@[to_additive (attr := simp)]
lemma toTopology_inv [Inv X] (x : X) : toTopology t x⁻¹ = (toTopology t x)⁻¹ := rfl

@[to_additive (attr := simp)]
lemma ofTopology_div [Div X] (x y : WithTopology X t) :
    (x / y).ofTopology = x.ofTopology / y.ofTopology :=
  rfl

@[to_additive (attr := simp)]
lemma toTopology_div [Div X] (x y : X) :
    toTopology t (x / y) = toTopology t x / toTopology t y :=
  rfl

@[to_additive (attr := simp, to_additive) (reorder := 5 6) ofTopology_smul]
lemma ofTopology_pow [Pow X M] (x : WithTopology X t) (n : M) :
    (x ^ n).ofTopology = x.ofTopology ^ n :=
  rfl

@[to_additive (attr := simp, to_additive) (reorder := 5 6) toTopology_smul]
lemma toTopology_pow [Pow X M] (x : X) (n : M) :
    toTopology t (x ^ n) = toTopology t x ^ n :=
  rfl

@[simp, norm_cast]
lemma ofTopology_natCast [NatCast X] (n : ℕ) : (n : WithTopology X t).ofTopology = n := rfl

@[simp]
lemma toTopology_natCast [NatCast X] (n : ℕ) : toTopology t (n : X) = n := rfl

@[simp]
lemma ofTopology_ofNat [NatCast X] (n : ℕ) [n.AtLeastTwo] :
    (ofNat(n) : WithTopology X t).ofTopology = ofNat(n) :=
  rfl

@[simp]
lemma toTopology_ofNat [NatCast X] (n : ℕ) [n.AtLeastTwo] :
    toTopology t (ofNat(n) : X) = ofNat(n) :=
  rfl

@[simp, norm_cast]
lemma ofTopology_intCast [IntCast X] (n : ℤ) : (n : WithTopology X t).ofTopology = n := rfl

@[simp]
lemma toTopology_intCast [IntCast X] (n : ℤ) : toTopology t (n : X) = n := rfl

@[simp, norm_cast]
lemma ofTopology_nnratCast [NNRatCast X] (q : ℚ≥0) : (q : WithTopology X t).ofTopology = q := rfl

@[simp]
lemma toTopology_nnratCast [NNRatCast X] (q : ℚ≥0) : toTopology t (q : X) = q := rfl

@[simp, norm_cast]
lemma ofTopology_ratCast [RatCast X] (q : ℚ) : (q : WithTopology X t).ofTopology = q := rfl

@[simp]
lemma toTopology_ratCast [RatCast X] (q : ℚ) : toTopology t (q : X) = q := rfl

end Lemmas

variable (t)

/-! ### Multiplicative structures -/

@[to_additive]
instance [Semigroup X] : Semigroup (WithTopology X t) :=
  ofTopology_injective t |>.semigroup _ fun _ _ ↦ rfl

@[to_additive]
instance [CommMagma X] : CommMagma (WithTopology X t) :=
  ofTopology_injective t |>.commMagma _ fun _ _ ↦ rfl

@[to_additive]
instance [CommSemigroup X] : CommSemigroup (WithTopology X t) :=
  ofTopology_injective t |>.commSemigroup _ fun _ _ ↦ rfl

@[to_additive]
instance [Mul X] [IsLeftCancelMul X] : IsLeftCancelMul (WithTopology X t) :=
  ofTopology_injective t |>.isLeftCancelMul _ fun _ _ ↦ rfl

@[to_additive]
instance [Mul X] [IsRightCancelMul X] : IsRightCancelMul (WithTopology X t) :=
  ofTopology_injective t |>.isRightCancelMul _ fun _ _ ↦ rfl

@[to_additive]
instance [Mul X] [IsCancelMul X] : IsCancelMul (WithTopology X t) where

@[to_additive]
instance [LeftCancelSemigroup X] : LeftCancelSemigroup (WithTopology X t) :=
  ofTopology_injective t |>.leftCancelSemigroup _ fun _ _ ↦ rfl

@[to_additive]
instance [RightCancelSemigroup X] : RightCancelSemigroup (WithTopology X t) :=
  ofTopology_injective t |>.rightCancelSemigroup _ fun _ _ ↦ rfl

@[to_additive]
instance [MulOneClass X] : MulOneClass (WithTopology X t) :=
  ofTopology_injective t |>.mulOneClass _ rfl fun _ _ ↦ rfl

@[to_additive]
instance [Monoid X] : Monoid (WithTopology X t) :=
  ofTopology_injective t |>.monoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [LeftCancelMonoid X] : LeftCancelMonoid (WithTopology X t) :=
  ofTopology_injective t |>.leftCancelMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [RightCancelMonoid X] : RightCancelMonoid (WithTopology X t) :=
  ofTopology_injective t |>.rightCancelMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [CancelMonoid X] : CancelMonoid (WithTopology X t) :=
  ofTopology_injective t |>.cancelMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [CommMonoid X] : CommMonoid (WithTopology X t) :=
  ofTopology_injective t |>.commMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [CancelCommMonoid X] : CancelCommMonoid (WithTopology X t) :=
  ofTopology_injective t |>.cancelCommMonoid _ rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [InvolutiveInv X] : InvolutiveInv (WithTopology X t) :=
  ofTopology_injective t |>.involutiveInv _ fun _ ↦ rfl

@[to_additive]
instance [InvOneClass X] : InvOneClass (WithTopology X t) :=
  ofTopology_injective t |>.invOneClass _ rfl fun _ ↦ rfl

@[to_additive]
instance [DivInvMonoid X] : DivInvMonoid (WithTopology X t) :=
  ofTopology_injective t |>.divInvMonoid _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [DivInvOneMonoid X] : DivInvOneMonoid (WithTopology X t) :=
  ofTopology_injective t |>.divInvOneMonoid _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [DivisionMonoid X] : DivisionMonoid (WithTopology X t) :=
  ofTopology_injective t |>.divisionMonoid _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [DivisionCommMonoid X] : DivisionCommMonoid (WithTopology X t) :=
  ofTopology_injective t |>.divisionCommMonoid _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [Group X] : Group (WithTopology X t) :=
  ofTopology_injective t |>.group _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [CommGroup X] : CommGroup (WithTopology X t) :=
  ofTopology_injective t |>.commGroup _ rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-! ### Structures with zero -/

instance [Nontrivial X] : Nontrivial (WithTopology X t) :=
  (WithTopology.equiv X t).nontrivial

instance [MulZeroClass X] : MulZeroClass (WithTopology X t) :=
  ofTopology_injective t |>.mulZeroClass _ rfl fun _ _ ↦ rfl

instance [Mul X] [Zero X] [NoZeroDivisors X] : NoZeroDivisors (WithTopology X t) :=
  ofTopology_injective t |>.noZeroDivisors _ rfl fun _ _ ↦ rfl

instance [MulZeroOneClass X] : MulZeroOneClass (WithTopology X t) :=
  ofTopology_injective t |>.mulZeroOneClass _ rfl rfl fun _ _ ↦ rfl

instance [SemigroupWithZero X] : SemigroupWithZero (WithTopology X t) :=
  ofTopology_injective t |>.semigroupWithZero _ rfl fun _ _ ↦ rfl

instance [MonoidWithZero X] : MonoidWithZero (WithTopology X t) :=
  ofTopology_injective t |>.monoidWithZero _ rfl rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [CommMonoidWithZero X] : CommMonoidWithZero (WithTopology X t) :=
  ofTopology_injective t |>.commMonoidWithZero _ rfl rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [GroupWithZero X] : GroupWithZero (WithTopology X t) :=
  ofTopology_injective t |>.groupWithZero _ rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [CommGroupWithZero X] : CommGroupWithZero (WithTopology X t) :=
  ofTopology_injective t |>.commGroupWithZero _ rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

/-! ### Rings and fields -/

instance [AddMonoidWithOne X] : AddMonoidWithOne (WithTopology X t) :=
  ofTopology_injective t |>.addMonoidWithOne _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ ↦ rfl

instance [AddCommMonoidWithOne X] : AddCommMonoidWithOne (WithTopology X t) :=
  ofTopology_injective t |>.addCommMonoidWithOne _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ ↦ rfl

instance [AddGroupWithOne X] : AddGroupWithOne (WithTopology X t) :=
  ofTopology_injective t |>.addGroupWithOne _ rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

instance [AddCommGroupWithOne X] : AddCommGroupWithOne (WithTopology X t) :=
  ofTopology_injective t |>.addCommGroupWithOne _ rfl rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

instance [Mul X] [Add X] [LeftDistribClass X] : LeftDistribClass (WithTopology X t) :=
  ofTopology_injective t |>.leftDistribClass _ (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [Mul X] [Add X] [RightDistribClass X] : RightDistribClass (WithTopology X t) :=
  ofTopology_injective t |>.rightDistribClass _ (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [Distrib X] : Distrib (WithTopology X t) :=
  ofTopology_injective t |>.distrib _ (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [Mul X] [HasDistribNeg X] : HasDistribNeg (WithTopology X t) :=
  ofTopology_injective t |>.hasDistribNeg _ (fun _ ↦ rfl) fun _ _ ↦ rfl

instance [NonUnitalNonAssocSemiring X] : NonUnitalNonAssocSemiring (WithTopology X t) :=
  ofTopology_injective t |>.nonUnitalNonAssocSemiring _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl

instance [NonUnitalSemiring X] : NonUnitalSemiring (WithTopology X t) :=
  ofTopology_injective t |>.nonUnitalSemiring _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl

instance [NonAssocSemiring X] : NonAssocSemiring (WithTopology X t) :=
  ofTopology_injective t |>.nonAssocSemiring _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ ↦ rfl

instance [Semiring X] : Semiring (WithTopology X t) :=
  ofTopology_injective t |>.semiring _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) fun _ ↦ rfl

instance [NonUnitalCommSemiring X] : NonUnitalCommSemiring (WithTopology X t) :=
  ofTopology_injective t |>.nonUnitalCommSemiring _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    fun _ _ ↦ rfl

instance [CommSemiring X] : CommSemiring (WithTopology X t) :=
  ofTopology_injective t |>.commSemiring _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ ↦ rfl

instance [NonUnitalNonAssocRing X] : NonUnitalNonAssocRing (WithTopology X t) :=
  ofTopology_injective t |>.nonUnitalNonAssocRing _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [NonUnitalRing X] : NonUnitalRing (WithTopology X t) :=
  ofTopology_injective t |>.nonUnitalRing _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [NonAssocRing X] : NonAssocRing (WithTopology X t) :=
  ofTopology_injective t |>.nonAssocRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

instance [Ring X] : Ring (WithTopology X t) :=
  ofTopology_injective t |>.ring _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

instance [NonUnitalCommRing X] : NonUnitalCommRing (WithTopology X t) :=
  ofTopology_injective t |>.nonUnitalCommRing _ rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance [CommRing X] : CommRing (WithTopology X t) :=
  ofTopology_injective t |>.commRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

instance [DivisionSemiring X] : DivisionSemiring (WithTopology X t) :=
  ofTopology_injective t |>.divisionSemiring _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

instance [DivisionRing X] : DivisionRing (WithTopology X t) :=
  ofTopology_injective t |>.divisionRing _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ ↦ rfl

instance [Semifield X] : Semifield (WithTopology X t) :=
  ofTopology_injective t |>.semifield _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) fun _ ↦ rfl

instance [Field X] : Field (WithTopology X t) :=
  ofTopology_injective t |>.field _ rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ ↦ rfl)
    (fun _ ↦ rfl) fun _ ↦ rfl

/-! ### Equivalences -/

variable (X) in
/-- `WithTopology.ofTopology` as a multiplicative equivalence. -/
@[to_additive (attr := simps! -fullyApplied)
  /-- `WithTopology.ofTopology` as an additive equivalence. -/]
def mulEquiv [Mul X] : WithTopology X t ≃* X where
  toEquiv := WithTopology.equiv X t
  map_mul' _ _ := rfl

variable (X) in
/-- `WithTopology.ofTopology` as a ring equivalence. -/
@[simps! -fullyApplied]
def ringEquiv [Mul X] [Add X] : WithTopology X t ≃+* X where
  toEquiv := WithTopology.equiv X t
  map_mul' _ _ := rfl
  map_add' _ _ := rfl

/-! ### Actions -/

@[to_additive]
instance [Monoid M] [MulAction M X] : MulAction M (WithTopology X t) :=
  ofTopology_injective t |>.mulAction _ fun _ _ ↦ rfl

@[to_additive]
instance [SMul M X] [SMul R X] [SMulCommClass M R X] : SMulCommClass M R (WithTopology X t) :=
  ofTopology_injective t |>.smulCommClass (fun _ _ ↦ rfl) fun _ _ ↦ rfl

@[to_additive]
instance [SMul M R] [SMul M X] [SMul R X] [IsScalarTower M R X] :
    IsScalarTower M R (WithTopology X t) where
  smul_assoc _ _ _ := congrArg (toTopology t) (smul_assoc _ _ _)

@[to_additive]
instance [SMul M X] [SMul Mᵐᵒᵖ X] [IsCentralScalar M X] : IsCentralScalar M (WithTopology X t) where
  op_smul_eq_smul _ _ := congrArg (toTopology t) (op_smul_eq_smul _ _)

instance [Zero X] [SMulZeroClass M X] : SMulZeroClass M (WithTopology X t) :=
  ofTopology_injective t |>.smulZeroClass ⟨_, rfl⟩ fun _ _ ↦ rfl

instance [AddZeroClass X] [DistribSMul M X] : DistribSMul M (WithTopology X t) :=
  ofTopology_injective t |>.distribSMul (addEquiv X t).toAddMonoidHom fun _ _ ↦ rfl

instance [Monoid M] [AddMonoid X] [DistribMulAction M X] :
    DistribMulAction M (WithTopology X t) :=
  ofTopology_injective t |>.distribMulAction (addEquiv X t).toAddMonoidHom fun _ _ ↦ rfl

instance [Semiring R] [AddCommMonoid X] [Module R X] : Module R (WithTopology X t) :=
  ofTopology_injective t |>.module _ (addEquiv X t).toAddMonoidHom fun _ _ ↦ rfl

instance [CommSemiring R] [Semiring X] [Algebra R X] : Algebra R (WithTopology X t) where
  algebraMap := (ringEquiv X t).symm.toRingHom.comp (algebraMap R X)
  commutes' _ _ := congrArg (toTopology t) (Algebra.commutes _ _)
  smul_def' _ _ := congrArg (toTopology t) (Algebra.smul_def _ _)

@[simp]
lemma ofTopology_algebraMap [CommSemiring R] [Semiring X] [Algebra R X] (r : R) :
    (algebraMap R (WithTopology X t) r).ofTopology = algebraMap R X r :=
  rfl

@[simp]
lemma toTopology_algebraMap [CommSemiring R] [Semiring X] [Algebra R X] (r : R) :
    toTopology t (algebraMap R X r) = algebraMap R (WithTopology X t) r :=
  rfl

variable (R X) in
/-- `WithTopology.ofTopology` as a linear equivalence. -/
@[simps! -fullyApplied]
def linearEquiv [Semiring R] [AddCommMonoid X] [Module R X] : WithTopology X t ≃ₗ[R] X where
  toAddEquiv := addEquiv X t
  map_smul' _ _ := rfl

/-! ### Function-like structures -/

section DFunLike

variable {α : Type*} {β : α → Type*}

/-- If `X` has a coercion to functions, then so does `WithTopology X t`. -/
instance instDFunLike [DFunLike X α β] : DFunLike (WithTopology X t) α β where
  coe f := f.ofTopology
  coe_injective := DFunLike.coe_injective.comp (ofTopology_injective t)

variable {t}

@[simp]
lemma coe_toTopology [DFunLike X α β] (f : X) : ⇑(toTopology t f) = f := rfl

@[simp]
lemma coe_ofTopology [DFunLike X α β] (f : WithTopology X t) : ⇑f.ofTopology = f := rfl

variable (t)

@[to_additive]
instance [DFunLike X α β] [∀ a, One (β a)] [One X] [IsOneApply X] :
    IsOneApply (WithTopology X t) where
  one_apply := one_apply (F := X)

@[to_additive]
instance [DFunLike X α β] [∀ a, Mul (β a)] [Mul X] [IsMulApply X] :
    IsMulApply (WithTopology X t) where
  mul_apply f g := mul_apply f.ofTopology g.ofTopology

@[to_additive]
instance [DFunLike X α β] [∀ a, Inv (β a)] [Inv X] [IsInvApply X] :
    IsInvApply (WithTopology X t) where
  inv_apply f := inv_apply f.ofTopology

@[to_additive]
instance [DFunLike X α β] [∀ a, Div (β a)] [Div X] [IsDivApply X] :
    IsDivApply (WithTopology X t) where
  div_apply f g := div_apply f.ofTopology g.ofTopology

@[to_additive]
instance [DFunLike X α β] [∀ a, SMul M (β a)] [SMul M X] [IsSMulApply M X] :
    IsSMulApply M (WithTopology X t) where
  smul_apply f := smul_apply f.ofTopology

instance [DFunLike X α β] [∀ a, Pow (β a) M] [Pow X M] [IsPowApply M X] :
    IsPowApply M (WithTopology X t) where
  pow_apply f := pow_apply f.ofTopology

instance [DFunLike X α β] [∀ a, NatCast (β a)] [NatCast X] [IsNatCastApply X] :
    IsNatCastApply (WithTopology X t) where
  natCast_apply_eq_const := natCast_apply_eq_const (F := X)

instance [DFunLike X α β] [∀ a, IntCast (β a)] [IntCast X] [IsIntCastApply X] :
    IsIntCastApply (WithTopology X t) where
  intCast_apply_eq_const := intCast_apply_eq_const (F := X)

instance [FunLike X α α] [One X] [IsOneApplyEqSelf X] : IsOneApplyEqSelf (WithTopology X t) where
  one_apply_eq_self := one_apply_eq_self (F := X)

instance [FunLike X α α] [Mul X] [IsMulApplyEqComp X] : IsMulApplyEqComp (WithTopology X t) where
  mul_apply_eq_comp f g := mul_apply_eq_comp f.ofTopology g.ofTopology

instance [FunLike X α α] [NatCast X] [SMul ℕ α] [IsNatCastApplyEqSMul X] :
    IsNatCastApplyEqSMul (WithTopology X t) where
  natCast_apply_eq_smul := natCast_apply_eq_smul (F := X)

instance [FunLike X α α] [IntCast X] [SMul ℤ α] [IsIntCastApplyEqSMul X] :
    IsIntCastApplyEqSMul (WithTopology X t) where
  intCast_apply_eq_smul := intCast_apply_eq_smul (F := X)

@[simp]
protected lemma ofNat_apply [DFunLike X α β] [∀ a, NatCast (β a)] [NatCast X] [IsNatCastApply X]
    (n : ℕ) [n.AtLeastTwo] (a : α) : (ofNat(n) : WithTopology X t) a = ofNat(n) :=
  natCast_apply_eq_const (F := X) n a

end DFunLike

section Pi

variable {Y : Type*} {Z : Y → Type*} (t : TopologicalSpace ((y : Y) → Z y))

/-- `WithTopology ((y : Y) → Z y) t` coerces to functions `(y : Y) → Z y`. -/
instance instDFunLikePi : DFunLike (WithTopology ((y : Y) → Z y) t) Y Z where
  coe := ofTopology
  coe_injective := ofTopology_injective t

variable {t}

@[simp]
lemma coe_toTopology_pi (f : (y : Y) → Z y) : ⇑(toTopology t f) = f := rfl

@[simp]
lemma ofTopology_eq_coe_pi (f : WithTopology ((y : Y) → Z y) t) : f.ofTopology = ⇑f := rfl

variable (t)

@[to_additive]
instance [∀ y, One (Z y)] : IsOneApply (WithTopology ((y : Y) → Z y) t) where

@[to_additive]
instance [∀ y, Mul (Z y)] : IsMulApply (WithTopology ((y : Y) → Z y) t) where

@[to_additive]
instance [∀ y, Inv (Z y)] : IsInvApply (WithTopology ((y : Y) → Z y) t) where

@[to_additive]
instance [∀ y, Div (Z y)] : IsDivApply (WithTopology ((y : Y) → Z y) t) where

@[to_additive]
instance [∀ y, SMul M (Z y)] : IsSMulApply M (WithTopology ((y : Y) → Z y) t) where

instance [∀ y, Pow (Z y) M] : IsPowApply M (WithTopology ((y : Y) → Z y) t) where

instance [∀ y, NatCast (Z y)] : IsNatCastApply (WithTopology ((y : Y) → Z y) t) where

instance [∀ y, IntCast (Z y)] : IsIntCastApply (WithTopology ((y : Y) → Z y) t) where

@[simp]
lemma ofNat_apply_pi [∀ y, NatCast (Z y)] (n : ℕ) [n.AtLeastTwo] (y : Y) :
    (ofNat(n) : WithTopology ((y : Y) → Z y) t) y = ofNat(n) :=
  rfl

end Pi

end WithTopology
