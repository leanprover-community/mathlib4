/-
Copyright (c) 2026 Moritz Doll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Moritz Doll
-/
module

public import Mathlib.Algebra.Notation.Pi.Defs
public import Mathlib.Basic.FunLike.Basic
public import Mathlib.Data.Int.Cast.Pi
public import Mathlib.Data.Nat.Cast.Pi
public import Mathlib.Logic.Function.Iterate

set_option doc.verso true
set_option doc.verso.suggestions false
set_option doc.verso.libraryNote.warnOnMissing false

/-! # Typeclasses for `FunLike` and algebraic operations
In this file we provide typeclasses for the compatibility of algebraic structures and `FunLike`
instances.

These instances encode the property that algebraic operations such as addition, subtraction, and
negation are given by the pointwise operations, and moreover we provide classes for `1` acting as
the identity and multiplication acting as composition.

The algebraic `FunLike` typeclasses provide a `simp` lemma of the form `add_apply` and a `norm_cast`
lemma `coe_add`. See {library_note}`IsApply classes` for how these classes are intended to be used.

The following pointwise `Is*Apply` typeclasses are available:

* `IsZeroApply`, `IsOneApply`: `0 x = 0` and `1 x = 1`, respectively
* `IsAddApply`, `IsMulApply`: `(f + g) x = f x + g x` and `(f * g) x = f x * g x`, respectively
* `IsSubApply`, `IsDivApply`: `(f - g) x = f x - g x` and `(f / g) x = f x / g x`, respectively
* `IsNegApply`, `IsInvApply`: `(-f) x = -(f x)` and `(f⁻¹) x = (f x)⁻¹`, respectively
* `IsVAddApply`, `IsSMulApply` `IsPowApply`: `(n +ᵥ f) x = n +ᵥ f x`, `(n • f) x = n • f x`, and
  `(f ^ n) x = (f x) ^ n`, respectively
* `IsNatCastApply`, `IsIntCastApply`: `(n : F) x = n` for `n : ℕ` and `n : ℤ`, respectively

We allow the above even for dependent function-like types `DFunLike F α β`.

But for endomorphism-like objects, we allow only `FunLike F α α`, and we have the addition classes:

* `IsOneApplyEqSelf`: `1 x = x`
* `IsMulApplyEqComp`: `(f * g) x = f (g x)`
* `IsNatCastApplyEqSMul`, `IsIntCastApplyEqSMul`: `(n : F) x = n • x` for `n : ℕ` and `n : ℤ`,
  respectively

For every type that declares a `FunLike` instance and an `Add` instance, there should be generally
an `IsAddApply` instance with the proof usually being solved automatically using `rfl`.
So for instance for the continuous linear maps equipped with the uniform convergence topology,
we have the instance
```code lean
instance instIsAddApply [TopologicalSpace F] [IsTopologicalAddGroup F] (𝔖 : Set (Set E)) :
    IsAddApply (E →SLᵤ[σ, 𝔖] F) where
```

There are a few lemmas that apply to any function space as long as they have an `IsAddApply`
instance. Then it is now possible to define generic lemmas as follows:

```code lean
section FunLike

variable {F α β : Type*} [CommMonoid β] [CommMonoid F]
  [FunLike F α β] [IsOneApply F] [IsMulApply F]

open Classical in
@[to_additive (attr := simp)]
theorem prod_apply {ι : Type*} (s : Finset ι) (f : ι → F) (x : α) :
    (∏ i ∈ s, f i) x = ∏ i ∈ s, f i x := by
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his h => simp [his, h]

end FunLike
```
-/

set_option doc.verso.libraryNote.warnOnMissing true

public section

assert_not_exists Monoid

library_note «IsApply classes»
/--
The `Is*Apply` classes are used to register that a type of bundled morphisms has a specified
behavior of the corresponding algebraic operation on the underlying functions. These come in two
flavors: the pointwise operations (`IsZeroApply`, `IsAddApply`, `IsSMulApply`, `IsPowApply`,
`IsNatCastApply`, etc.) and the endomorphism-like operations (`IsOneApplyEqSelf`,
`IsMulApplyEqComp`, `IsNatCastApplyEqSMul` and `IsIntCastApplyEqSMul`) where `1` is the identity
and `*` is composition. For example, `ContinuousMap` is equipped with instances of all the pointwise
variants, while `LinearMap` is equipped with pointwise operations for addition and subtraction,
but with endomorphism-like operations for multiplication.

These instances give access to generic lemmas for morphisms applied to elements of the domain,
such as `add_apply`, `smul_apply`, `pow_apply` (tagged with `simp`, `grind =`), as well as their
unapplied variants `FunLike.coe_add`, `FunLike.coe_smul`, etc. (tagged with `simp`, `norm_cast`).
This obviates the need for type-specific lemmas like `ContinuousMap.add_apply` or
`LinearMap.coe_add`. Pre-existing type-specific lemmas should be deprecated (and `protected`) in
favor of the generic ones.

In addition to generic `simp` lemmas, the `Is*Apply` classes also provide means to transfer
algebraic structures from bare functions to bundled morphisms via the coercion to functions.
These are simply applications of `Function.Injective.addCommMonoid` (or similar) to the coercion
to function `DFunLike.coe` (using `DFunLike.coe_injective`). These are registered in the `FunLike`
namespace as `FunLike.addCommMonoid`.

Finally, various bundlings of `DFunLike.coe` into bundled morphisms are provided for classes
possessing the relevant `Is*Apply` instances, such as `FunLike.coeAddMonoidHom`. These are
type-agnostic, and can be used generically.
-/

section Def

section Zero

/-- `IsZeroApply F` states for all `x : α`, `(0 : F) x = 0`. -/
class IsZeroApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Zero (β a)] [Zero F] where
  zero_apply (x : α) : (0 : F) x = 0 := by intros; rfl

/-- `IsOneApply F` states for all `x : α`, `(1 : F) x = 1`. -/
@[to_additive]
class IsOneApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, One (β a)] [One F] where
  one_apply (x : α) : (1 : F) x = 1 := by intros; rfl

@[to_additive (attr := simp, grind =)] alias one_apply := IsOneApply.one_apply

/-- `IsOneApplyEqSelf F` states for all `x : α`, `(1 : F) x = x`. -/
class IsOneApplyEqSelf (F : Type*) {α : outParam Type*} [FunLike F α α] [One F] where
  one_apply_eq_self (x : α) : (1 : F) x = x := by intros; rfl

@[simp, grind =]
alias one_apply_eq_self := IsOneApplyEqSelf.one_apply_eq_self

end Zero

section Add

/-- `IsAddApply F` states for all `f g : F` and `x : α`, `(f + g) x = f x + g x`. -/
class IsAddApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Add (β a)] [Add F] where
  add_apply (f g : F) (x : α) : (f + g) x = f x + g x := by intros; rfl

/-- `IsMulApply F` states for all `f g : F` and `x : α`, `(f * g) x = f x * g x`. -/
@[to_additive]
class IsMulApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Mul (β a)] [Mul F] where
  mul_apply (f g : F) (x : α) : (f * g) x = f x * g x := by intros; rfl

@[to_additive (attr := simp, grind =)] alias mul_apply := IsMulApply.mul_apply

/-- `IsMulApplyEqComp F` states for all `x : α`, `(f * g) x = f (g x)`. -/
class IsMulApplyEqComp (F : Type*) {α : outParam Type*} [FunLike F α α] [Mul F] where
  mul_apply_eq_comp (f g : F) (x : α) : (f * g) x = f (g x) := by intros; rfl

@[simp, grind =]
alias mul_apply_eq_comp := IsMulApplyEqComp.mul_apply_eq_comp

end Add

section Sub

/-- `IsSubApply F` states for all `f g : F` and `x : α`, `(f - g) x = f x - g x`. -/
class IsSubApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Sub (β a)] [Sub F] where
  sub_apply (f g : F) (x : α) : (f - g) x = f x - g x := by intros; rfl

/-- `IsDivApply F` states for all `f g : F` and `x : α`, `(f / g) x = f x / g x`. -/
@[to_additive]
class IsDivApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Div (β a)] [Div F] where
  div_apply (f g : F) (x : α) : (f / g) x = f x / g x := by intros; rfl

@[to_additive (attr := simp, grind =)] alias div_apply := IsDivApply.div_apply

end Sub

section Neg

/-- `IsNegApply F` states for all `f : F` and `x : α`, `(-f) x = -f x`. -/
class IsNegApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Neg (β a)] [Neg F] where
  neg_apply (f : F) (x : α) : (-f) x = -f x := by intros; rfl

/-- `IsInvApply F` states for all `f : F` and `x : α`, `f⁻¹ x = (f x)⁻¹`. -/
@[to_additive]
class IsInvApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Inv (β a)] [Inv F] where
  inv_apply (f : F) (x : α) : f⁻¹ x = (f x)⁻¹ := by intros; rfl

@[to_additive (attr := simp, grind =)] alias inv_apply := IsInvApply.inv_apply

end Neg

section SMul

/-- `IsVAddApply M F` states for all `f : F`, `n : M` and `x : α`, `(n +ᵥ f) x = n +ᵥ f x`. -/
class IsVAddApply (M F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, VAdd M (β a)] [VAdd M F] where
  vadd_apply (f : F) (n : M) (x : α) : (n +ᵥ f) x = n +ᵥ f x := by intros; rfl

/-- `IsSMulApply M F` states for all `f : F`, `n : M` and `x : α`, `(n • f) x = n • f x`. -/
@[to_additive]
class IsSMulApply (M F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, SMul M (β a)] [SMul M F] where
  smul_apply (f : F) (r : M) (x : α) : (r • f) x = r • f x := by intros; rfl

/-- `IsPowApply M F` states for all `f : F`, `n : M` and `x : α`, `(f ^ n) x = (f x) ^ n`. -/
@[to_additive IsSMulApply]
class IsPowApply (M F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [∀ a, Pow (β a) M] [Pow F M] where
  pow_apply (f : F) (n : M) (x : α) : (f ^ n) x = (f x) ^ n := by intros; rfl

@[to_additive (attr := simp, grind =, to_additive) smul_apply]
alias pow_apply := IsPowApply.pow_apply

end SMul

section Cast

/-- `IsNatCastApply F` states for all `n : ℕ` and `x : α`, `(n : F) x = n`. -/
class IsNatCastApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [NatCast F] [∀ a, NatCast (β a)] where
  natCast_apply_eq_const (n : Nat) (x : α) : (n : F) x = n := by intros; rfl

@[simp, grind =]
alias natCast_apply_eq_const := IsNatCastApply.natCast_apply_eq_const

/-- `IsIntCastApply F` states for all `n : ℤ` and `x : α`, `(n : F) x = n`. -/
class IsIntCastApply (F : Type*) {α : outParam Type*} {β : outParam (α → Type*)}
    [DFunLike F α β] [IntCast F] [∀ a, IntCast (β a)] where
  intCast_apply_eq_const (n : Int) (x : α) : (n : F) x = n := by intros; rfl

@[simp, grind =]
alias intCast_apply_eq_const := IsIntCastApply.intCast_apply_eq_const

/-- `IsNatCastApplyEqSMul F` states for all `n : ℕ` and `x : α`, `(n : F) x = n • x`. -/
class IsNatCastApplyEqSMul (F : Type*) {α : outParam Type*} [FunLike F α α] [NatCast F]
    [SMul Nat α] where
  natCast_apply_eq_smul (n : Nat) (x : α) : (n : F) x = n • x := by intros; rfl

@[simp, grind =]
alias natCast_apply_eq_smul := IsNatCastApplyEqSMul.natCast_apply_eq_smul

/-- `IsIntCastApplyEqSMul F` states for all `n : ℤ` and `x : α`, `(n : F) x = n • x`. -/
class IsIntCastApplyEqSMul (F : Type*) {α : outParam Type*} [FunLike F α α] [IntCast F]
    [SMul Int α] where
  intCast_apply_eq_smul (n : Int) (x : α) : (n : F) x = n • x := by intros; rfl

@[simp, grind =]
alias intCast_apply_eq_smul := IsIntCastApplyEqSMul.intCast_apply_eq_smul

end Cast

end Def

namespace FunLike

variable {M F F' α : Type*} {β : α → Type*} [DFunLike F α β] [FunLike F' α α]

section Coercion

@[to_additive (attr := simp, norm_cast)]
theorem coe_one [One F] [∀ a, One (β a)] [IsOneApply F] : ⇑(1 : F) = 1 := by
  ext; simp

@[to_additive (attr := simp, norm_cast)]
theorem coe_one_iff [One F] [∀ a, One (β a)] [IsOneApply F] {f : F} :
    ⇑f = 1 ↔ f = 1 := by
  constructor
  · intro h
    simp [DFunLike.ext_iff, h]
  · intro h
    simp [h]

@[to_additive (attr := simp, norm_cast)]
theorem coe_mul [Mul F] [∀ a, Mul (β a)] [IsMulApply F] (f g : F) :
    ⇑(f * g) = ⇑f * g := by
  ext; simp

@[to_additive (attr := simp, norm_cast)]
theorem coe_div [Div F] [∀ a, Div (β a)] [IsDivApply F] (f g : F) :
    ⇑(f / g) = ⇑f / g := by
  ext; simp

@[to_additive (attr := simp, norm_cast)]
theorem coe_inv [Inv F] [∀ a, Inv (β a)] [IsInvApply F] (f : F) :
    ⇑(f⁻¹) = (⇑f)⁻¹ := by
  ext; simp

@[to_additive (attr := simp, norm_cast, to_additive) (reorder := f n) coe_smul]
theorem coe_pow [Pow F M] [∀ a, Pow (β a) M] [IsPowApply M F] (f : F) (n : M) :
    ⇑(f ^ n) = ⇑f ^ n := by
  ext; simp

@[deprecated (since := "2026-07-23")] alias coe_smul' := coe_smul

@[simp, norm_cast]
theorem coe_one_eq_id [One F'] [IsOneApplyEqSelf F'] : ↑(1 : F') = id := by
  ext; simp

@[simp, norm_cast]
theorem coe_one_eq_id_iff [One F'] [IsOneApplyEqSelf F'] (f : F') : (f : α → α) = id ↔ f = 1 := by
  constructor
  · intro h
    simp [DFunLike.ext_iff, h]
  · intro h
    simp [h]

@[simp, norm_cast]
theorem coe_mul_eq_comp [Mul F'] [IsMulApplyEqComp F'] (f g : F') : ↑(f * g) = f ∘ g := by
  ext; simp

-- this lemma cannot be `simp` since this creates loops
@[norm_cast]
theorem coe_natCast [NatCast F] [∀ a, NatCast (β a)] [IsNatCastApply F] (n : Nat) :
  ⇑(n : F) = n := by
  funext x; simp

@[norm_cast]
theorem coe_intCast [IntCast F] [∀ a, IntCast (β a)] [IsIntCastApply F] (n : Int) :
  ⇑(n : F) = n := by
  funext x; simp

@[norm_cast]
theorem natCast_eq_nsmul_one [NatCast F'] [One F'] [SMul Nat α] [SMul Nat F']
    [IsSMulApply Nat F'] [IsNatCastApplyEqSMul F'] [IsOneApplyEqSelf F'] (n : Nat) :
  (n : F') = n • (1 : F') := by
  apply DFunLike.ext
  simp

-- this lemma cannot be `simp` since this creates loops
@[norm_cast]
theorem intCast_eq_zsmul_one [IntCast F'] [One F'] [SMul Int α] [SMul Int F']
    [IsSMulApply Int F'] [IsIntCastApplyEqSMul F'] [IsOneApplyEqSelf F'] (n : Int) :
  (n : F') = n • (1 : F') := by
  apply DFunLike.ext
  simp

end Coercion

end FunLike
