/-
Copyright (c) 2020 Kim Morrison. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kim Morrison
-/
module

public import Mathlib.Algebra.Group.Action.Opposite
public import Mathlib.Algebra.Group.Action.Units
public import Mathlib.Algebra.Group.Invertible.Defs
public import Mathlib.Algebra.Ring.Aut
public import Mathlib.Algebra.Ring.CompTypeclasses
public import Mathlib.Algebra.Ring.Opposite
public import Mathlib.Basic.SetLike.Basic
public import Mathlib.Data.Int.Cast.Lemmas

import Mathlib.Algebra.GroupWithZero.Units.Lemmas

/-!
# Star monoids, rings, and modules

We introduce the basic algebraic notions of star monoids, star rings, and star modules.
A star algebra is simply a star ring that is also a star module.

These are implemented as "mixin" typeclasses, so to summon a star ring (for example)
one needs to write `(R : Type*) [Ring R] [Star R] [StarRing R]`.
This avoids difficulties with diamond inheritance.

For now we simply do not introduce notations,
as different users are expected to feel strongly about the relative merits of
`r^*`, `r†`, `rᘁ`, and so on.

Our star rings are actually star non-unital, non-associative, semirings, but of course we can prove
`star_neg : star (-r) = - star r` when the underlying semiring is a ring.
-/

@[expose] public section

assert_not_exists Finset Subgroup Rat.instField

open scoped Ring

universe u v w

open MulOpposite

variable {R : Type u}

/-- `StarMemClass S G` states `S` is a type of subsets `s ⊆ G` closed under star. -/
class StarMemClass (S R : Type*) [Star R] [SetLike S R] : Prop where
  /-- Closure under star. -/
  star_mem : ∀ {s : S} {r : R}, r ∈ s → star r ∈ s

export StarMemClass (star_mem)

attribute [aesop 90% (rule_sets := [SetLike]), membership .] star_mem

namespace StarMemClass

variable {S : Type w} [Star R] [SetLike S R] [hS : StarMemClass S R] (s : S)

instance instStar : Star s where
  star r := ⟨star (r : R), star_mem r.prop⟩

@[simp] lemma coe_star (x : s) : star x = star (x : R) := rfl

end StarMemClass

/-- Typeclass for a star operation with is involutive.
-/
class InvolutiveStar (R : Type u) [Star R] : Prop where
  /-- Involutive condition. -/
  star_involutive : Function.Involutive (star : R → R)

export InvolutiveStar (star_involutive)

@[simp]
theorem star_dite [Star R] (P : Prop) [Decidable P] (a : P → R) (b : ¬P → R) :
    star (if h : P then a h else b h) = if h : P then star (a h) else star (b h) :=
  apply_dite star P a b

@[simp]
theorem star_ite [Star R] (P : Prop) [Decidable P] (a b : R) :
    star (if P then a else b) = if P then star a else star b :=
  apply_ite star P a b

@[simp]
theorem star_star [Star R] [InvolutiveStar R] (r : R) : star (star r) = r :=
  star_involutive _

lemma star_mem_iff {S : Type*} [SetLike S R] [Star R] [InvolutiveStar R] [StarMemClass S R] {s : S}
    {x : R} : star x ∈ s ↔ x ∈ s :=
  ⟨fun h => star_star x ▸ star_mem h, fun h => star_mem h⟩

theorem star_injective [Star R] [InvolutiveStar R] : Function.Injective (star : R → R) :=
  Function.Involutive.injective star_involutive

@[aesop 5% (rule_sets := [SetLike!])]
theorem mem_of_star_mem {S R : Type*} [Star R] [InvolutiveStar R] [SetLike S R] [StarMemClass S R]
    {s : S} {r : R} (hr : star r ∈ s) : r ∈ s := by rw [← star_star r]; exact star_mem hr

@[simp]
theorem star_inj [Star R] [InvolutiveStar R] {x y : R} : star x = star y ↔ x = y :=
  star_injective.eq_iff

/-- `star` as an equivalence when it is involutive. -/
@[simps! apply]
protected def Equiv.Perm.star [Star R] [InvolutiveStar R] : Equiv.Perm R where
  toFun := star
  invFun := star
  __ : Equiv.Perm R := star_involutive.toPerm _

@[simp]
theorem Equiv.Perm.symm_star [Star R] [InvolutiveStar R] :
    (Equiv.Perm.star : R ≃ R).symm = Equiv.Perm.star :=
  rfl

theorem eq_star_of_eq_star [Star R] [InvolutiveStar R] {r s : R} (h : r = star s) : s = star r := by
  simp [h]

theorem eq_star_iff_eq_star [Star R] [InvolutiveStar R] {r s : R} : r = star s ↔ s = star r :=
  ⟨eq_star_of_eq_star, eq_star_of_eq_star⟩

theorem star_eq_iff_star_eq [Star R] [InvolutiveStar R] {r s : R} : star r = s ↔ star s = r :=
  eq_comm.trans <| eq_star_iff_eq_star.trans eq_comm

/-- Typeclass for a trivial star operation. This is mostly meant for `ℝ`.
-/
class TrivialStar (R : Type u) [Star R] : Prop where
  /-- Condition that star is trivial -/
  star_trivial : ∀ r : R, star r = r

export TrivialStar (star_trivial)

attribute [simp] star_trivial

/-- `StarMul R` states that `star (r * s) = star s * star r` for all `r s : R`.
A \*-magma is a magma `R` satisfying `StarMul R` and `InvolutiveStar R`.
-/
class StarMul (R : Type u) [Mul R] [Star R] : Prop where
  /-- `star` skew-distributes over multiplication. -/
  star_mul : ∀ r s : R, star (r * s) = star s * star r

export StarMul (star_mul)

attribute [simp 900] star_mul

section StarMul

variable [Mul R] [Star R] [InvolutiveStar R] [StarMul R]

theorem star_star_mul (x y : R) : star (star x * y) = star y * x := by rw [star_mul, star_star]

theorem star_mul_star (x y : R) : star (x * star y) = y * star x := by rw [star_mul, star_star]

@[simp]
theorem semiconjBy_star_star_star {x y z : R} :
    SemiconjBy (star x) (star z) (star y) ↔ SemiconjBy x y z := by
  simp_rw [SemiconjBy, ← star_mul, star_inj, eq_comm]

alias ⟨_, SemiconjBy.star_star_star⟩ := semiconjBy_star_star_star

@[simp]
theorem commute_star_star {x y : R} : Commute (star x) (star y) ↔ Commute x y :=
  semiconjBy_star_star_star

alias ⟨_, Commute.star_star⟩ := commute_star_star

theorem commute_star_comm {x y : R} : Commute (star x) y ↔ Commute x (star y) := by
  rw [← commute_star_star, star_star]

alias ⟨Commute.star_right, Commute.star_left⟩ := commute_star_comm

end StarMul

/-- In a commutative ring, make `simp` prefer leaving the order unchanged. -/
@[simp]
theorem star_mul' [CommMagma R] [Star R] [StarMul R] (x y : R) :
    star (x * y) = star x * star y :=
  (star_mul x y).trans (mul_comm _ _)

/-- `star` as a `MulEquiv` from `R` to `Rᵐᵒᵖ` -/
@[simps apply]
def starMulEquiv [Mul R] [Star R] [InvolutiveStar R] [StarMul R] : R ≃* Rᵐᵒᵖ :=
  { (star_involutive.toPerm star).trans opEquiv with
    toFun := fun x => MulOpposite.op (star x)
    map_mul' := fun x y => by simp }

/-- `star` as a `MulAut` for commutative `R`. -/
@[simps apply]
def starMulAut [CommSemigroup R] [Star R] [InvolutiveStar R] [StarMul R] : MulAut R :=
  { star_involutive.toPerm star with
    toFun := star
    map_mul' := star_mul' }

variable (R) in
@[simp, grind =]
theorem star_one [MulOneClass R] [Star R] [InvolutiveStar R] [StarMul R] : star (1 : R) = 1 :=
  op_injective <| (starMulEquiv : R ≃* Rᵐᵒᵖ).map_one.trans op_one.symm

@[simp]
lemma Pi.star_mulSingle {ι : Type*} {R : ι → Type*} [DecidableEq ι] [∀ i, MulOneClass (R i)]
    [∀ i, Star (R i)] [∀ i, InvolutiveStar (R i)] [∀ i, StarMul (R i)] (i : ι) (r : R i) :
    star (mulSingle i r) = mulSingle i (star r) := by
  ext; exact apply_mulSingle (fun _ ↦ star) (fun _ ↦ star_one _) ..

@[simp]
theorem star_pow [Monoid R] [Star R] [InvolutiveStar R] [StarMul R] (x : R) (n : ℕ) :
    star (x ^ n) = star x ^ n :=
  op_injective <|
    ((starMulEquiv : R ≃* Rᵐᵒᵖ).toMonoidHom.map_pow x n).trans (op_pow (star x) n).symm

@[simp]
theorem star_inv [Group R] [Star R] [InvolutiveStar R] [StarMul R] (x : R) :
    star x⁻¹ = (star x)⁻¹ :=
  op_injective <| ((starMulEquiv : R ≃* Rᵐᵒᵖ).toMonoidHom.map_inv x).trans (op_inv (star x)).symm

@[simp]
theorem star_zpow [Group R] [Star R] [InvolutiveStar R] [StarMul R] (x : R) (z : ℤ) :
    star (x ^ z) = star x ^ z :=
  op_injective <|
    ((starMulEquiv : R ≃* Rᵐᵒᵖ).toMonoidHom.map_zpow x z).trans (op_zpow (star x) z).symm

/-- When multiplication is commutative, `star` preserves division. -/
@[simp]
theorem star_div [CommGroup R] [Star R] [InvolutiveStar R] [StarMul R] (x y : R) :
    star (x / y) = star x / star y :=
  map_div (starMulAut : R ≃* R) _ _

/-- Any type admits the trivial star operation. -/
abbrev trivialStar {R : Type*} : Star R where
  star x := x

/-- Any commutative monoid admits the trivial \*-structure. -/
lemma starMul_trivialStar_of_comm {R : Type*} [CommMagma R] :
    letI : Star R := trivialStar; StarMul R :=
  letI : Star R := trivialStar
  ⟨mul_comm⟩

@[deprecated (since := "2026-12-31")] alias starMulOfComm := starMul_trivialStar_of_comm

section

attribute [local instance] trivialStar

/-- Note that since `trivialStar` is reducible, `simp` can already prove this. -/
theorem star_id_of_trivial {R : Type*} {x : R} : star x = x :=
  rfl

@[deprecated (since := "2026-12-31")] alias star_id_of_comm := star_id_of_trivial

end

/-- A \*-additive monoid `R` is an additive monoid with an involutive `star` operation which
preserves addition. -/
class StarAddMonoid (R : Type u) [AddMonoid R] [Star R] : Prop extends InvolutiveStar R where
  /-- `star` commutes with addition -/
  star_add : ∀ r s : R, star (r + s) = star r + star s

export StarAddMonoid (star_add)

attribute [simp] star_add

/-- `star` as an `AddEquiv` -/
@[simps! apply]
def starAddEquiv [AddMonoid R] [Star R] [StarAddMonoid R] : R ≃+ R where
  toEquiv := Equiv.Perm.star
  map_add' := star_add

@[simp]
theorem toEquiv_starAddEquiv [AddMonoid R] [Star R] [StarAddMonoid R] :
    (starAddEquiv : R ≃+ R) = (Equiv.Perm.star : R ≃ R) :=
  rfl

@[simp]
theorem symm_starAddEquiv [AddMonoid R] [Star R] [StarAddMonoid R] :
    (starAddEquiv : R ≃+ R).symm = starAddEquiv :=
  rfl

variable (R) in
@[simp, grind =]
theorem star_zero [AddMonoid R] [Star R] [StarAddMonoid R] : star (0 : R) = 0 :=
  (starAddEquiv : R ≃+ R).map_zero

@[simp]
lemma Pi.star_single {ι : Type*} {R : ι → Type*} [DecidableEq ι] [∀ i, AddMonoid (R i)]
    [∀ i, Star (R i)] [∀ i, StarAddMonoid (R i)] (i : ι) (r : R i) :
    star (single i r) = single i (star r) := by
  ext; exact apply_single (fun _ ↦ star) (fun _ ↦ star_zero _) ..

@[simp]
theorem star_eq_zero [AddMonoid R] [Star R] [StarAddMonoid R] {x : R} : star x = 0 ↔ x = 0 :=
  starAddEquiv.map_eq_zero_iff (M := R)

theorem star_ne_zero [AddMonoid R] [Star R] [StarAddMonoid R] {x : R} : star x ≠ 0 ↔ x ≠ 0 := by
  simp

@[simp]
theorem star_neg [AddGroup R] [Star R] [StarAddMonoid R] (r : R) : star (-r) = -star r :=
  (starAddEquiv : R ≃+ R).map_neg _

@[simp]
theorem star_sub [AddGroup R] [Star R] [StarAddMonoid R] (r s : R) :
    star (r - s) = star r - star s :=
  (starAddEquiv : R ≃+ R).map_sub _ _

theorem star_nsmul [AddMonoid R] [Star R] [StarAddMonoid R] (n : ℕ) (x : R) :
    star (n • x) = n • star x :=
  (starAddEquiv : R ≃+ R).toAddMonoidHom.map_nsmul _ _

theorem star_zsmul [AddGroup R] [Star R] [StarAddMonoid R] (n : ℤ) (x : R) :
    star (n • x) = n • star x :=
  (starAddEquiv : R ≃+ R).toAddMonoidHom.map_zsmul _ _

/-- A \*-ring `R` is a non-unital, non-associative (semi)ring with an involutive `star` operation
which is additive which makes `R` with its multiplicative structure into a \*-multiplication
(i.e. `star (r * s) = star s * star r`). -/
class StarRing (R : Type u) [NonUnitalNonAssocSemiring R] [Star R] : Prop extends
    StarMul R, StarAddMonoid R

attribute [grind =] star_add

attribute [instance 100] StarRing.toStarAddMonoid

/-- `star` as a `RingEquiv` from `R` to `Rᵐᵒᵖ` -/
@[simps apply]
def starRingEquiv [NonUnitalNonAssocSemiring R] [Star R] [StarRing R] : R ≃+* Rᵐᵒᵖ :=
  { starAddEquiv.trans (MulOpposite.opAddEquiv : R ≃+ Rᵐᵒᵖ), starMulEquiv with
    toFun := fun x => MulOpposite.op (star x) }

@[simp, norm_cast]
theorem star_natCast [NonAssocSemiring R] [Star R] [StarRing R] (n : ℕ) : star (n : R) = n :=
  congr(unop $(map_natCast (starRingEquiv : R ≃+* Rᵐᵒᵖ) n)).trans (unop_natCast _)

@[simp]
theorem star_ofNat [NonAssocSemiring R] [Star R] [StarRing R] (n : ℕ) [n.AtLeastTwo] :
    star (ofNat(n) : R) = ofNat(n) :=
  star_natCast _

section

@[simp, norm_cast]
theorem star_intCast [NonAssocRing R] [Star R] [StarRing R] (z : ℤ) : star (z : R) = z :=
  congr(unop $(map_intCast (starRingEquiv : R ≃+* Rᵐᵒᵖ) z)).trans (unop_intCast _)

end

section CommSemiring

variable [CommSemiring R] [Star R] [StarRing R]

/-- `star` as a ring automorphism, for commutative `R`. -/
@[simps apply]
def starRingAut : RingAut R :=
  { starAddEquiv, starMulAut (R := R) with toFun := star, invFun := star }

variable (R) in
/--
`star` as a ring endomorphism, for commutative `R`. This is used to denote complex
conjugation, and is available under the notation `conj` in the scope `ComplexConjugate`.

Note that this is the preferred form (over `starRingAut`, available under the same hypotheses)
because the notation `E →ₗ⋆[R] F` for an `R`-conjugate-linear map (short for
`E →ₛₗ[starRingEnd R] F`) does not pretty-print if there is a coercion involved, as would be the
case for `(↑starRingAut : R →* R)`.
-/
@[implicit_reducible]
def starRingEnd : R →+* R where
  toFun := star
  __ := (@starRingAut R _ _).toRingHom

@[inherit_doc]
scoped[ComplexConjugate] notation "conj" => starRingEnd _

/-- This is not a simp lemma, since we usually want simp to keep `starRingEnd` bundled.
For example, for complex conjugation, we don't want simp to turn `conj x`
into the bare function `star x` automatically since most lemmas are about `conj x`. -/
theorem starRingEnd_apply (x : R) : starRingEnd R x = star x := rfl

-- Not `@[simp]` because `simp` can already prove it.
theorem starRingEnd_self_apply (x : R) : starRingEnd R (starRingEnd R x) = x := star_star x

instance RingHom.instStar {S : Type*} [NonAssocSemiring S] : Star (S →+* R) where
  star f := RingHom.comp (starRingEnd R) f

instance RingHom.involutiveStar {S : Type*} [NonAssocSemiring S] : InvolutiveStar (S →+* R) where
  star_involutive _ := RingHom.ext fun _ ↦ starRingEnd_self_apply _

theorem RingHom.star_def {S : Type*} [NonAssocSemiring S] (f : S →+* R) :
    star f = RingHom.comp (starRingEnd R) f := rfl

theorem RingHom.star_apply {S : Type*} [NonAssocSemiring S] (f : S →+* R) (s : S) :
    star f s = star (f s) := rfl

-- A more convenient name for complex conjugation
alias Complex.conj_conj := starRingEnd_self_apply

alias RCLike.conj_conj := starRingEnd_self_apply

open scoped ComplexConjugate

@[simp] lemma conj_trivial [TrivialStar R] (a : R) : conj a = a := star_trivial _

end CommSemiring

@[simp]
theorem star_inv₀ [GroupWithZero R] [Star R] [InvolutiveStar R] [StarMul R] (x : R) :
    star x⁻¹ = (star x)⁻¹ :=
  op_injective <| (map_inv₀ (starMulEquiv : R ≃* Rᵐᵒᵖ) x).trans (op_inv (star x)).symm

@[simp]
theorem star_zpow₀ [GroupWithZero R] [Star R] [InvolutiveStar R] [StarMul R] (x : R) (z : ℤ) :
    star (x ^ z) = star x ^ z :=
  op_injective <| (map_zpow₀ (starMulEquiv : R ≃* Rᵐᵒᵖ) x z).trans (op_zpow (star x) z).symm

/-- When multiplication is commutative, `star` preserves division. -/
@[simp]
theorem star_div₀ [CommGroupWithZero R] [Star R] [InvolutiveStar R] [StarMul R] (x y : R) :
    star (x / y) = star x / star y := by
  apply op_injective
  rw [division_def, op_div, mul_comm, star_mul, star_inv₀, op_mul, op_inv]

/-- Any commutative semiring admits the trivial \*-structure. -/
lemma starRing_trivialStar_of_comm {R : Type*} [CommSemiring R] :
    letI : Star R := trivialStar; StarRing R :=
  letI : Star R := trivialStar
  { star_mul := mul_comm
    star_involutive := fun _ ↦ rfl
    star_add := fun _ _ => rfl }

@[deprecated (since := "2026-12-31")] alias starRingOfComm := starRing_trivialStar_of_comm

instance Nat.instStar : Star ℕ := trivialStar
instance Int.instStar : Star ℤ := trivialStar
instance Nat.instStarRing : StarRing ℕ := starRing_trivialStar_of_comm
instance Int.instStarRing : StarRing ℤ := starRing_trivialStar_of_comm
instance Nat.instTrivialStar : TrivialStar ℕ := ⟨fun _ ↦ rfl⟩
instance Int.instTrivialStar : TrivialStar ℤ := ⟨fun _ ↦ rfl⟩

/--
A star module `A` over a star ring `R` is a module which is a star additive monoid,
and the two star structures are compatible in the sense
`star (r • a) = star r • star a`.

Note that it is up to the user of this typeclass to enforce
`[Semiring R] [Star R] [StarRing R] [AddCommMonoid A] [Star A] [StarAddMonoid A] [Module R A]`,
and that the statement only requires `[Star R] [Star A] [SMul R A]`.

If used as `[CommRing R] [Star R] [StarRing R] [Semiring A] [Star A] [StarRing A] [Algebra R A]`,
this represents a star algebra.
-/
class StarModule (R : Type u) (A : Type v) [Star R] [Star A] [SMul R A] : Prop where
  /-- `star` commutes with scalar multiplication -/
  star_smul : ∀ (r : R) (a : A), star (r • a) = star r • star a

export StarModule (star_smul)

attribute [simp, grind =] star_smul

/-- A commutative star monoid is a star module over itself via `Monoid.toMulAction`. -/
instance StarMul.toStarModule [CommMonoid R] [Star R] [StarMul R] :
    StarModule R R :=
  ⟨star_mul'⟩

instance StarAddMonoid.toStarModuleNat {α} [AddMonoid α] [Star α] [StarAddMonoid α] :
    StarModule ℕ α where
  star_smul := star_nsmul

instance StarAddMonoid.toStarModuleInt {α} [AddGroup α] [Star α] [StarAddMonoid α] :
    StarModule ℤ α where
  star_smul := star_zsmul

namespace RingHomInvPair

/-- Instance needed to define star-linear maps over a commutative star ring
(ex: conjugate-linear maps when R = ℂ). -/
instance [CommSemiring R] [Star R] [StarRing R] : RingHomInvPair (starRingEnd R) (starRingEnd R) :=
  ⟨RingHom.ext star_star, RingHom.ext star_star⟩

end RingHomInvPair

section

/-- `StarHomClass F R S` states that `F` is a type of `star`-preserving maps from `R` to `S`. -/
class StarHomClass (F : Type*) (R S : outParam Type*) [Star R] [Star S] [FunLike F R S] : Prop where
  /-- the maps preserve star -/
  map_star : ∀ (f : F) (r : R), f (star r) = star (f r)

export StarHomClass (map_star)

end

/-! ## Instances -/

namespace Units

variable [Monoid R] [Star R] [InvolutiveStar R] [StarMul R]

instance : Star Rˣ where
  star u :=
    { val := star u
      inv := star ↑u⁻¹
      val_inv := (star_mul _ _).symm.trans <| congr(star $u.inv_val).trans <| star_one _
      inv_val := (star_mul _ _).symm.trans <| congr(star $u.val_inv).trans <| star_one _ }

instance : InvolutiveStar Rˣ where
  star_involutive _ := Units.ext (star_involutive _)

instance : StarMul Rˣ where
  star_mul _ _ := Units.ext (star_mul _ _)

@[simp]
theorem coe_star (u : Rˣ) : ↑(star u) = (star ↑u : R) :=
  rfl

@[simp]
theorem coe_star_inv (u : Rˣ) : ↑(star u)⁻¹ = (star ↑u⁻¹ : R) :=
  rfl

instance {A : Type*} [Star A] [SMul R A] [StarModule R A] : StarModule Rˣ A :=
  ⟨fun u a => star_smul (u : R) a⟩

end Units

@[aesop safe apply]
protected theorem IsUnit.star [Monoid R] [Star R] [InvolutiveStar R] [StarMul R] {a : R} :
    IsUnit a → IsUnit (star a)
  | ⟨u, hu⟩ => ⟨Star.star u, hu ▸ rfl⟩

@[simp, grind =]
theorem isUnit_star [Monoid R] [Star R] [InvolutiveStar R] [StarMul R] {a : R} :
    IsUnit (star a) ↔ IsUnit a :=
  ⟨fun h => star_star a ▸ h.star, IsUnit.star⟩

@[grind _=_]
theorem Ring.inverse_star [Semiring R] [Star R] [StarRing R] (a : R) :
    (star a)⁻¹ʳ = star (a⁻¹ʳ) := by
  by_cases ha : IsUnit a
  · obtain ⟨u, rfl⟩ := ha
    rw [Ring.inverse_unit, ← Units.coe_star, Ring.inverse_unit, ← Units.coe_star_inv]
  rw [Ring.inverse_non_unit _ ha, Ring.inverse_non_unit _ (mt isUnit_star.mp ha), star_zero]

protected instance Invertible.star {R : Type*} [MulOneClass R] [Star R] [InvolutiveStar R]
    [StarMul R] (r : R) [Invertible r] : Invertible (star r) where
  invOf := Star.star (⅟r)
  invOf_mul_self := by rw [← star_mul, mul_invOf_self, star_one]
  mul_invOf_self := by rw [← star_mul, invOf_mul_self, star_one]

theorem star_invOf {R : Type*} [Monoid R] [Star R] [InvolutiveStar R] [StarMul R] (r : R)
    [Invertible r] [Invertible (star r)] : star (⅟r) = ⅟(star r) := by
  rw [← mul_one (star (⅟r)), ← mul_invOf_self (star r), ← mul_assoc, ← star_mul]
  simp

section Regular

protected theorem IsLeftRegular.star [Mul R] [Star R] [InvolutiveStar R] [StarMul R] {x : R}
    (hx : IsLeftRegular x) : IsRightRegular (star x) :=
  fun a b h => star_injective <| hx <| by simpa using congr(star $h)

protected theorem IsRightRegular.star [Mul R] [Star R] [InvolutiveStar R] [StarMul R] {x : R}
    (hx : IsRightRegular x) : IsLeftRegular (star x) :=
  fun a b h => star_injective <| hx <| by simpa using congr(star $h)

protected theorem IsRegular.star [Mul R] [Star R] [InvolutiveStar R] [StarMul R] {x : R}
    (hx : IsRegular x) : IsRegular (star x) :=
  ⟨hx.right.star, hx.left.star⟩

@[simp]
theorem isRightRegular_star_iff [Mul R] [Star R] [InvolutiveStar R] [StarMul R] {x : R} :
    IsRightRegular (star x) ↔ IsLeftRegular x :=
  ⟨fun h => star_star x ▸ h.star, (·.star)⟩

@[simp]
theorem isLeftRegular_star_iff [Mul R] [Star R] [InvolutiveStar R] [StarMul R] {x : R} :
    IsLeftRegular (star x) ↔ IsRightRegular x :=
  ⟨fun h => star_star x ▸ h.star, (·.star)⟩

@[simp]
theorem isRegular_star_iff [Mul R] [Star R] [InvolutiveStar R] [StarMul R] {x : R} :
    IsRegular (star x) ↔ IsRegular x := by
  rw [isRegular_iff, isRegular_iff, isRightRegular_star_iff, isLeftRegular_star_iff, and_comm]

end Regular

namespace Function.Injective

variable {S : Type v} (f : R → S)

/-- Given a type endowed with `star`, that `star` is involutive if it admits an injective map that
preserves `star` to a type with whose `star` is involutive. -/
protected lemma involutiveStar [Star R] [Star S] [InvolutiveStar S] (hf : Injective f)
    (star : ∀ x, f (star x) = star (f x)) : InvolutiveStar R where
  star_involutive r := hf <| by rw [star, star, star_star]

/-- A type endowed with `star` and `*` is a star magma if it admits an injective map that
preserves `star` and `*` to star magma. -/
protected lemma starMul [Star R] [Mul R] [Mul S] [Star S] [StarMul S] (hf : Injective f)
    (star : ∀ x, f (star x) = star (f x)) (mul : ∀ x y, f (x * y) = f x * f y) :
    StarMul R where
  star_mul x y := hf <| by rw [star, mul, star_mul, mul, star, star]

/-- A additive monoid endowed with `star` is an additive star monoid if it admits an injective map
that preserves `star` and `+` to an additive star monoid. -/
protected lemma starAddMonoid [Star R] [AddMonoid R] [AddMonoid S] [Star S] [StarAddMonoid S]
    (hf : Injective f) (star : ∀ x, f (star x) = star (f x)) (add : ∀ x y, f (x + y) = f x + f y) :
    StarAddMonoid R where
  toInvolutiveStar := hf.involutiveStar f star
  star_add x y := hf <| by rw [star, add, star_add, add, star, star]

/-- A non-unital non-associative ring endowed with `star` is a star ring if it admits an injective
map that preserves `star`, `*` and `+` to a star ring. -/
protected lemma starRing [Star R] [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S]
    [Star S] [StarRing S] (hf : Injective f) (star : ∀ x, f (star x) = star (f x))
    (add : ∀ x y, f (x + y) = f x + f y) (mul : ∀ x y, f (x * y) = f x * f y) :
    StarRing R :=
  { hf.starMul f star mul, hf.starAddMonoid f star add with }

/-- A type endowed with `star` is a star module over some other type with `star` if it admits an
injective map that preserves `star` and `•` to a star module.
See {library_note}`reducible non-instances`. -/
protected lemma starModule (𝕜 : Type*) [Star 𝕜] [SMul 𝕜 R]
    [Star R] [SMul 𝕜 S] [Star S] [StarModule 𝕜 S] (hf : Injective f)
    (star : ∀ x, f (star x) = star (f x)) (smul : ∀ (r : 𝕜) x, f (r • x) = r • f x) :
    StarModule 𝕜 R where
  star_smul r x := hf <| by rw [star, smul, star_smul, smul, star]

end Function.Injective

namespace MulOpposite

/-- The opposite type carries the same star operation. -/
instance [Star R] : Star Rᵐᵒᵖ where star r := op (star r.unop)

@[simp]
theorem unop_star [Star R] (r : Rᵐᵒᵖ) : unop (star r) = star (unop r) :=
  rfl

@[simp]
theorem op_star [Star R] (r : R) : op (star r) = star (op r) :=
  rfl

instance [Star R] [InvolutiveStar R] : InvolutiveStar Rᵐᵒᵖ where
  star_involutive r := unop_injective (star_star r.unop)

instance [Star R] [TrivialStar R] : TrivialStar Rᵐᵒᵖ where
  star_trivial r := unop_injective (star_trivial r.unop)

instance [Mul R] [Star R] [StarMul R] : StarMul Rᵐᵒᵖ where
  star_mul x y := unop_injective (star_mul y.unop x.unop)

instance [AddMonoid R] [Star R] [StarAddMonoid R] : StarAddMonoid Rᵐᵒᵖ where
  star_add x y := unop_injective (star_add x.unop y.unop)

instance [NonUnitalNonAssocSemiring R] [Star R] [StarRing R] : StarRing Rᵐᵒᵖ where
  star_add x y := unop_injective (star_add x.unop y.unop)

instance {M : Type*} [Star R] [Star M] [SMul R M] [StarModule R M] :
    StarModule R Mᵐᵒᵖ where
  star_smul r x := unop_injective (star_smul r x.unop)

end MulOpposite

/-- A commutative star magma is a star module over its opposite via
`Mul.toOppositeSMul`. -/
instance StarMul.toOppositeStarModule [CommMagma R] [Star R] [StarMul R] :
    StarModule Rᵐᵒᵖ R :=
  ⟨fun r s => star_mul' s r.unop⟩

variable (R) in
/-- A _proper star_ is when `star x * x = 0` implies `x = 0`. -/
class IsProperStar [Mul R] [Zero R] [Star R] : Prop where
  eq_zero_of_star_mul_self_eq_zero {x : R} : star x * x = 0 → x = 0

@[simp] lemma star_mul_self_eq_zero [MulZeroClass R] [Star R] [IsProperStar R] {x : R} :
    star x * x = 0 ↔ x = 0 :=
  ⟨IsProperStar.eq_zero_of_star_mul_self_eq_zero, fun h ↦ by simp [h]⟩

lemma star_mul_self_ne_zero [MulZeroClass R] [Star R] [IsProperStar R] {x : R} :
    star x * x ≠ 0 ↔ x ≠ 0 := by simp

@[simp] lemma mul_star_self_eq_zero [NonUnitalNonAssocSemiring R] [Star R] [StarAddMonoid R]
    [IsProperStar R] {x : R} : x * star x = 0 ↔ x = 0 := by
  simpa using star_mul_self_eq_zero (x := star x)

lemma mul_star_self_ne_zero [NonUnitalNonAssocSemiring R] [Star R] [StarAddMonoid R]
    [IsProperStar R] {x : R} : x * star x ≠ 0 ↔ x ≠ 0 := by simp

instance (priority := low) [NonUnitalNonAssocSemiring R] [NoZeroDivisors R] [Star R] [StarRing R] :
    IsProperStar R where eq_zero_of_star_mul_self_eq_zero := by simp

instance {S : Type*} [MulZeroClass R] [Star R] [IsProperStar R]
    [MulZeroClass S] [Star S] [IsProperStar S] : IsProperStar (R × S) where
  eq_zero_of_star_mul_self_eq_zero := by simp [Prod.ext_iff]

instance {ι : Type*} {S : ι → Type*} [Π i, MulZeroClass (S i)] [Π i, Star (S i)]
    [∀ i, IsProperStar (S i)] : IsProperStar (Π i, S i) where
  eq_zero_of_star_mul_self_eq_zero := by simp [funext_iff]

instance [NonUnitalNonAssocSemiring R] [Star R] [StarAddMonoid R] [IsProperStar R] :
    IsProperStar Rᵐᵒᵖ where
  eq_zero_of_star_mul_self_eq_zero := by simp [← MulOpposite.op_star, ← MulOpposite.op_mul]

section IsStarOrtho

/-- Two elements `p` and `q` in a ⋆-ring are _star-orthogonal_ if `p * star q = 0`
and `star q * p = 0`. If `p` and `q` are both self-adjoint, this reduces to `p * q = 0`
(see `IsSelfAdjoint.isStarOrtho_iff_mul_eq_zero`).

This is denoted `p ⋆⟂ q` with the notation available in the `StarRing` namespace. -/
@[mk_iff]
structure IsStarOrtho [NonUnitalSemiring R] [Star R] [StarRing R] (p q : R) : Prop where
  mul_star_eq_zero : p * star q = 0
  star_mul_eq_zero : star q * p = 0

@[inherit_doc]
scoped[StarRing] infix:50 " ⋆⟂ " => IsStarOrtho

open scoped StarRing

variable [NonUnitalSemiring R] [Star R] [StarRing R] {p q : R}

lemma isStarOrtho_comm : p ⋆⟂ q ↔ q ⋆⟂ p := by
  simp_rw [isStarOrtho_iff, ← star_eq_zero (x := p * star q), ← star_eq_zero (x := star q * p),
    star_mul, star_star]

protected alias ⟨IsStarOrtho.symm, _⟩ := isStarOrtho_comm

instance : Std.Symm (· ⋆⟂ · : R → R → Prop) where
  symm _ _ := .symm

/-- A variant of `isStarOrtho_iff` which retains the ordering of the factors in the product, but
instead moves the `star`. -/
lemma isStarOrtho_iff' : p ⋆⟂ q ↔ p * star q = 0 ∧ star p * q = 0 := by
  rw [isStarOrtho_iff, ← star_eq_zero (x := star p * q), star_mul, star_star]

end IsStarOrtho
