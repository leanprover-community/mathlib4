/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.CharZero.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.Group.Action.Faithful
public import Mathlib.Algebra.Group.IsApply
public import Mathlib.Algebra.Module.Equiv.Defs
public import Mathlib.Algebra.Order.Archimedean.Defs
public import Mathlib.Algebra.Order.Floor.Defs
public import Mathlib.Algebra.Order.GroupWithZero.Canonical
public import Mathlib.Algebra.Order.Module.Defs
public import Mathlib.Algebra.Order.Monoid.Basic
public import Mathlib.Algebra.Order.Monoid.Canonical.Defs
public import Mathlib.Algebra.Order.Ring.InjSurj
public import Mathlib.Algebra.Order.Sub.Defs
public import Mathlib.Topology.WithTopology

/-!
# Algebraic instances on `WithTopology`

In this file we transfer algebraic structures (groups, rings, fields, actions, modules, algebras)
and ordered algebraic structures (ordered monoids, rings, and modules, floor rings, etc.)
from `X` to the type synonym `WithTopology X t`.

For actions, `WithTopology` may appear on either side:
an action of `M` on `X` induces actions of `M` on `WithTopology X t`
and of `WithTopology M u` on `X`.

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

instance [Mul X] [Zero X] [IsLeftCancelMulZero X] : IsLeftCancelMulZero (WithTopology X t) where
  mul_left_cancel_of_ne_zero ha _ _ h := ofTopology_injective t <|
    IsLeftCancelMulZero.mul_left_cancel_of_ne_zero (M₀ := X)
      (fun h₀ ↦ ha (congrArg (toTopology t) h₀)) (congrArg ofTopology h)

instance [Mul X] [Zero X] [IsRightCancelMulZero X] : IsRightCancelMulZero (WithTopology X t) where
  mul_right_cancel_of_ne_zero ha _ _ h := ofTopology_injective t <|
    IsRightCancelMulZero.mul_right_cancel_of_ne_zero (M₀ := X)
      (fun h₀ ↦ ha (congrArg (toTopology t) h₀)) (congrArg ofTopology h)

instance [Mul X] [Zero X] [IsCancelMulZero X] : IsCancelMulZero (WithTopology X t) where

instance [Semiring X] [IsDomain X] : IsDomain (WithTopology X t) where

instance [AddMonoidWithOne X] [CharZero X] : CharZero (WithTopology X t) where
  cast_injective _ _ h := Nat.cast_injective (R := X) (congrArg ofTopology h)

/-! ### Ordered algebraic structures -/

section Order

@[to_additive]
instance [Mul X] [LE X] [MulLeftMono X] : MulLeftMono (WithTopology X t) :=
  ⟨fun a _ _ h ↦ ‹MulLeftMono X›.elim a.ofTopology h⟩

@[to_additive]
instance [Mul X] [LE X] [MulRightMono X] : MulRightMono (WithTopology X t) :=
  ⟨fun a _ _ h ↦ ‹MulRightMono X›.elim a.ofTopology h⟩

@[to_additive]
instance [Mul X] [LT X] [MulLeftStrictMono X] : MulLeftStrictMono (WithTopology X t) :=
  ⟨fun a _ _ h ↦ ‹MulLeftStrictMono X›.elim a.ofTopology h⟩

@[to_additive]
instance [Mul X] [LT X] [MulRightStrictMono X] : MulRightStrictMono (WithTopology X t) :=
  ⟨fun a _ _ h ↦ ‹MulRightStrictMono X›.elim a.ofTopology h⟩

instance [Mul X] [LE X] [MulLeftReflectLE X] : MulLeftReflectLE (WithTopology X t) :=
  ⟨fun h ↦ MulLeftReflectLE.le_of_mul_le_mul_left' (M := X) h⟩

instance [Add X] [LE X] [AddLeftReflectLE X] : AddLeftReflectLE (WithTopology X t) :=
  ⟨fun h ↦ AddLeftReflectLE.le_of_add_le_add_left (M := X) h⟩

instance [Mul X] [LE X] [MulRightReflectLE X] : MulRightReflectLE (WithTopology X t) :=
  ⟨fun h ↦ MulRightReflectLE.le_of_mul_le_mul_right' (M := X) h⟩

instance [Add X] [LE X] [AddRightReflectLE X] : AddRightReflectLE (WithTopology X t) :=
  ⟨fun h ↦ AddRightReflectLE.le_of_add_le_add_right (M := X) h⟩

@[to_additive]
instance [Mul X] [LT X] [MulLeftReflectLT X] : MulLeftReflectLT (WithTopology X t) :=
  ⟨fun a _ _ h ↦ ‹MulLeftReflectLT X›.elim a.ofTopology h⟩

@[to_additive]
instance [Mul X] [LT X] [MulRightReflectLT X] : MulRightReflectLT (WithTopology X t) :=
  ⟨fun a _ _ h ↦ ‹MulRightReflectLT X›.elim a.ofTopology h⟩

@[to_additive]
instance [CommMonoid X] [Preorder X] [IsOrderedMonoid X] : IsOrderedMonoid (WithTopology X t) :=
  Function.Injective.isOrderedMonoid ofTopology (fun _ _ ↦ rfl) .rfl

@[to_additive]
instance [CommMonoid X] [Preorder X] [IsOrderedCancelMonoid X] :
    IsOrderedCancelMonoid (WithTopology X t) :=
  Function.Injective.isOrderedCancelMonoid ofTopology (fun _ _ ↦ rfl) .rfl

@[to_additive]
instance [Mul X] [LE X] [ExistsMulOfLE X] : ExistsMulOfLE (WithTopology X t) where
  exists_mul_of_le h :=
    let ⟨c, hc⟩ := exists_mul_of_le (α := X) h
    ⟨toTopology t c, congrArg (toTopology t) hc⟩

@[to_additive]
instance [Mul X] [LE X] [CanonicallyOrderedMul X] : CanonicallyOrderedMul (WithTopology X t) where
  le_mul_self a b := CanonicallyOrderedMul.le_mul_self a.ofTopology b.ofTopology
  le_self_mul a b := CanonicallyOrderedMul.le_self_mul a.ofTopology b.ofTopology

instance [LE X] [Add X] [Sub X] [OrderedSub X] : OrderedSub (WithTopology X t) where
  tsub_le_iff_right a b c := OrderedSub.tsub_le_iff_right a.ofTopology b.ofTopology c.ofTopology

instance [AddCommMonoid X] [PartialOrder X] [Archimedean X] : Archimedean (WithTopology X t) where
  arch x _ hy := Archimedean.arch x.ofTopology hy

instance [CommMonoid X] [PartialOrder X] [MulArchimedean X] :
    MulArchimedean (WithTopology X t) where
  arch x _ hy := MulArchimedean.arch x.ofTopology hy

instance [Mul X] [Zero X] [Preorder X] [PosMulMono X] :
    PosMulMono (WithTopology X t) :=
  Function.Injective.posMulMono ofTopology rfl (fun _ _ ↦ rfl) .rfl

instance [Mul X] [Zero X] [Preorder X] [MulPosMono X] :
    MulPosMono (WithTopology X t) :=
  Function.Injective.mulPosMono ofTopology rfl (fun _ _ ↦ rfl) .rfl

instance [Mul X] [Zero X] [Preorder X] [PosMulStrictMono X] :
    PosMulStrictMono (WithTopology X t) :=
  Function.Injective.posMulStrictMono ofTopology rfl (fun _ _ ↦ rfl) .rfl

instance [Mul X] [Zero X] [Preorder X] [MulPosStrictMono X] :
    MulPosStrictMono (WithTopology X t) :=
  Function.Injective.mulPosStrictMono ofTopology rfl (fun _ _ ↦ rfl) .rfl

instance [Mul X] [Zero X] [Preorder X] [PosMulReflectLT X] :
    PosMulReflectLT (WithTopology X t) where
  elim a _ _ h := lt_of_mul_lt_mul_left (α := X) h a.property

instance [Mul X] [Zero X] [Preorder X] [MulPosReflectLT X] :
    MulPosReflectLT (WithTopology X t) where
  elim a _ _ h := lt_of_mul_lt_mul_right (α := X) h a.property

instance [Mul X] [Zero X] [Preorder X] [PosMulReflectLE X] :
    PosMulReflectLE (WithTopology X t) where
  elim a _ _ h := le_of_mul_le_mul_left (α := X) h a.property

instance [Mul X] [Zero X] [Preorder X] [MulPosReflectLE X] :
    MulPosReflectLE (WithTopology X t) where
  elim a _ _ h := le_of_mul_le_mul_right (α := X) h a.property

instance [Semiring X] [PartialOrder X] [IsOrderedRing X] : IsOrderedRing (WithTopology X t) :=
  Function.Injective.isOrderedRing ofTopology rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) .rfl

instance [Semiring X] [PartialOrder X] [IsStrictOrderedRing X] :
    IsStrictOrderedRing (WithTopology X t) :=
  Function.Injective.isStrictOrderedRing ofTopology rfl rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) .rfl
    .rfl

instance [Semiring X] [PartialOrder X] [FloorSemiring X] : FloorSemiring (WithTopology X t) where
  floor a := FloorSemiring.floor a.ofTopology
  ceil a := FloorSemiring.ceil a.ofTopology
  floor_of_neg h := FloorSemiring.floor_of_neg (α := X) h
  gc_floor h := FloorSemiring.gc_floor (α := X) h
  gc_ceil a n := FloorSemiring.gc_ceil a.ofTopology n

instance [Ring X] [LinearOrder X] [FloorRing X] : FloorRing (WithTopology X t) where
  floor a := FloorRing.floor a.ofTopology
  ceil a := FloorRing.ceil a.ofTopology
  gc_coe_floor z a := FloorRing.gc_coe_floor z a.ofTopology
  gc_ceil_coe a z := FloorRing.gc_ceil_coe a.ofTopology z

instance [LinearOrderedCommMonoidWithZero X] :
    LinearOrderedCommMonoidWithZero (WithTopology X t) :=
  ofTopology_injective t |>.linearOrderedCommMonoidWithZero _ rfl rfl (fun _ _ ↦ rfl)
    (fun _ _ ↦ rfl) .rfl .rfl (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) rfl fun _ _ ↦ rfl

instance [LinearOrderedCommGroupWithZero X] :
    LinearOrderedCommGroupWithZero (WithTopology X t) where
  __ := (inferInstance : LinearOrderedCommMonoidWithZero (WithTopology X t))
  __ := (inferInstance : CommGroupWithZero (WithTopology X t))

end Order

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

/- We define `algebraMap` as a structure literal (instead of composing with `ringEquiv`)
so that the diamond with `Algebra.id` and `instAlgebraLeft` is defeq at instance transparency. -/
instance instAlgebra [CommSemiring R] [Semiring X] [Algebra R X] :
    Algebra R (WithTopology X t) where
  algebraMap.toFun r := toTopology t (algebraMap R X r)
  algebraMap.map_one' := congrArg (toTopology t) (map_one _)
  algebraMap.map_mul' _ _ := congrArg (toTopology t) (map_mul _ _ _)
  algebraMap.map_zero' := congrArg (toTopology t) (map_zero _)
  algebraMap.map_add' _ _ := congrArg (toTopology t) (map_add _ _ _)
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

instance [Monoid M] [Monoid X] [MulDistribMulAction M X] :
    MulDistribMulAction M (WithTopology X t) :=
  ofTopology_injective t |>.mulDistribMulAction (mulEquiv X t).toMonoidHom fun _ _ ↦ rfl

@[to_additive]
instance [SMul M X] [FaithfulSMul M X] : FaithfulSMul M (WithTopology X t) where
  eq_of_smul_eq_smul h := eq_of_smul_eq_smul fun x ↦ congrArg ofTopology (h (toTopology t x))

section OrderedSMul

variable [SMul M X] [Preorder M] [Preorder X]

instance [Zero M] [PosSMulMono M X] : PosSMulMono M (WithTopology X t) where
  smul_le_smul_of_nonneg_left _ ha _ _ hb :=
    PosSMulMono.smul_le_smul_of_nonneg_left (β := X) ha hb

instance [Zero M] [PosSMulStrictMono M X] : PosSMulStrictMono M (WithTopology X t) where
  smul_lt_smul_of_pos_left _ ha _ _ hb :=
    PosSMulStrictMono.smul_lt_smul_of_pos_left (β := X) ha hb

instance [Zero M] [PosSMulReflectLT M X] : PosSMulReflectLT M (WithTopology X t) where
  lt_of_smul_lt_smul_left _ ha _ _ hb :=
    PosSMulReflectLT.lt_of_smul_lt_smul_left (β := X) ha hb

instance [Zero M] [PosSMulReflectLE M X] : PosSMulReflectLE M (WithTopology X t) where
  le_of_smul_le_smul_left _ ha _ _ hb :=
    PosSMulReflectLE.le_of_smul_le_smul_left (β := X) ha hb

instance [Zero X] [SMulPosMono M X] : SMulPosMono M (WithTopology X t) where
  smul_le_smul_of_nonneg_right _ hb _ _ ha :=
    SMulPosMono.smul_le_smul_of_nonneg_right (β := X) hb ha

instance [Zero X] [SMulPosStrictMono M X] : SMulPosStrictMono M (WithTopology X t) where
  smul_lt_smul_of_pos_right _ hb _ _ ha :=
    SMulPosStrictMono.smul_lt_smul_of_pos_right (β := X) hb ha

instance [Zero X] [SMulPosReflectLT M X] : SMulPosReflectLT M (WithTopology X t) where
  lt_of_smul_lt_smul_right _ hb _ _ ha :=
    SMulPosReflectLT.lt_of_smul_lt_smul_right (β := X) hb ha

instance [Zero X] [SMulPosReflectLE M X] : SMulPosReflectLE M (WithTopology X t) where
  le_of_smul_le_smul_right _ hb _ _ ha :=
    SMulPosReflectLE.le_of_smul_le_smul_right (β := X) hb ha

instance [Zero M] [Zero X] [IsOrderedModule M X] : IsOrderedModule M (WithTopology X t) where

instance [Zero M] [Zero X] [IsStrictOrderedModule M X] :
    IsStrictOrderedModule M (WithTopology X t) where

end OrderedSMul

/-! ### Actions by `WithTopology M u`

In this section we let `WithTopology M u` act on `X` via the action of `M` on `X`. -/

section ScalarLeft

variable {N : Type*} (u : TopologicalSpace M)

@[to_additive]
instance instSMulLeft [SMul M X] : SMul (WithTopology M u) X where
  smul c x := c.ofTopology • x

variable {u} in
@[to_additive (attr := simp)]
lemma toTopology_smul_left [SMul M X] (c : M) (x : X) : toTopology u c • x = c • x := rfl

variable {u} in
@[to_additive (attr := simp)]
lemma ofTopology_smul_left [SMul M X] (c : WithTopology M u) (x : X) : c.ofTopology • x = c • x :=
  rfl

@[to_additive]
instance [Monoid M] [MulAction M X] : MulAction (WithTopology M u) X where
  one_smul := one_smul M
  mul_smul _ _ := mul_smul _ _

@[to_additive]
instance [SMul M X] [SMul N X] [SMulCommClass M N X] : SMulCommClass (WithTopology M u) N X where
  smul_comm c := smul_comm c.ofTopology

@[to_additive]
instance [SMul M X] [SMul N X] [SMulCommClass N M X] : SMulCommClass N (WithTopology M u) X where
  smul_comm n c := smul_comm n c.ofTopology

@[to_additive]
instance [SMul M N] [SMul M X] [SMul N X] [IsScalarTower M N X] :
    IsScalarTower (WithTopology M u) N X where
  smul_assoc c := smul_assoc c.ofTopology

@[to_additive]
instance [SMul N M] [SMul N X] [SMul M X] [IsScalarTower N M X] :
    IsScalarTower N (WithTopology M u) X where
  smul_assoc n c := smul_assoc n c.ofTopology

@[to_additive]
instance [SMul M X] [FaithfulSMul M X] : FaithfulSMul (WithTopology M u) X where
  eq_of_smul_eq_smul h := ofTopology_injective u (eq_of_smul_eq_smul h)

instance [Zero X] [SMulZeroClass M X] : SMulZeroClass (WithTopology M u) X where
  smul_zero c := smul_zero c.ofTopology

instance [AddZeroClass X] [DistribSMul M X] : DistribSMul (WithTopology M u) X where
  smul_add c := smul_add c.ofTopology

instance [Monoid M] [AddMonoid X] [DistribMulAction M X] :
    DistribMulAction (WithTopology M u) X where
  smul_zero c := smul_zero c.ofTopology
  smul_add c := smul_add c.ofTopology

instance [Monoid M] [Monoid X] [MulDistribMulAction M X] :
    MulDistribMulAction (WithTopology M u) X where
  smul_one c := smul_one c.ofTopology
  smul_mul c := smul_mul' c.ofTopology

instance [Semiring M] [AddCommMonoid X] [Module M X] : Module (WithTopology M u) X where
  add_smul _ _ := add_smul _ _
  zero_smul := zero_smul M

instance instAlgebraLeft [CommSemiring M] [Semiring X] [Algebra M X] :
    Algebra (WithTopology M u) X where
  algebraMap.toFun c := algebraMap M X c.ofTopology
  algebraMap.map_one' := map_one _
  algebraMap.map_mul' _ _ := map_mul _ _ _
  algebraMap.map_zero' := map_zero _
  algebraMap.map_add' _ _ := map_add _ _ _
  commutes' c := Algebra.commutes c.ofTopology
  smul_def' c := Algebra.smul_def c.ofTopology

lemma algebraMap_left_apply [CommSemiring M] [Semiring X] [Algebra M X] (c : WithTopology M u) :
    algebraMap (WithTopology M u) X c = algebraMap M X c.ofTopology :=
  rfl

section OrderedSMul

variable [SMul M X] [Preorder M] [Preorder X]

instance [Zero M] [PosSMulMono M X] : PosSMulMono (WithTopology M u) X where
  smul_le_smul_of_nonneg_left _ ha _ _ hb :=
    PosSMulMono.smul_le_smul_of_nonneg_left (α := M) ha hb

instance [Zero M] [PosSMulStrictMono M X] : PosSMulStrictMono (WithTopology M u) X where
  smul_lt_smul_of_pos_left _ ha _ _ hb :=
    PosSMulStrictMono.smul_lt_smul_of_pos_left (α := M) ha hb

instance [Zero M] [PosSMulReflectLT M X] : PosSMulReflectLT (WithTopology M u) X where
  lt_of_smul_lt_smul_left _ ha _ _ hb :=
    PosSMulReflectLT.lt_of_smul_lt_smul_left (α := M) ha hb

instance [Zero M] [PosSMulReflectLE M X] : PosSMulReflectLE (WithTopology M u) X where
  le_of_smul_le_smul_left _ ha _ _ hb :=
    PosSMulReflectLE.le_of_smul_le_smul_left (α := M) ha hb

instance [Zero X] [SMulPosMono M X] : SMulPosMono (WithTopology M u) X where
  smul_le_smul_of_nonneg_right _ hb _ _ ha :=
    SMulPosMono.smul_le_smul_of_nonneg_right (α := M) hb ha

instance [Zero X] [SMulPosStrictMono M X] : SMulPosStrictMono (WithTopology M u) X where
  smul_lt_smul_of_pos_right _ hb _ _ ha :=
    SMulPosStrictMono.smul_lt_smul_of_pos_right (α := M) hb ha

instance [Zero X] [SMulPosReflectLT M X] : SMulPosReflectLT (WithTopology M u) X where
  lt_of_smul_lt_smul_right _ hb _ _ ha :=
    SMulPosReflectLT.lt_of_smul_lt_smul_right (α := M) hb ha

instance [Zero X] [SMulPosReflectLE M X] : SMulPosReflectLE (WithTopology M u) X where
  le_of_smul_le_smul_right _ hb _ _ ha :=
    SMulPosReflectLE.le_of_smul_le_smul_right (α := M) hb ha

instance [Zero M] [Zero X] [IsOrderedModule M X] : IsOrderedModule (WithTopology M u) X where

instance [Zero M] [Zero X] [IsStrictOrderedModule M X] :
    IsStrictOrderedModule (WithTopology M u) X where

end OrderedSMul

end ScalarLeft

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
