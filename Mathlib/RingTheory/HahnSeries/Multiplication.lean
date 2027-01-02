/-
Copyright (c) 2021 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson, Scott Carnahan
-/
module

public import Mathlib.Algebra.Algebra.Subalgebra.Lattice
public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Data.Finset.MulAntidiagonal
public import Mathlib.Data.Finset.SMulAntidiagonal
public import Mathlib.GroupTheory.GroupAction.Ring
public import Mathlib.RingTheory.HahnSeries.Addition

/-!
# Multiplicative properties of Hahn series

If `Γ` is ordered and `R` has zero, then `R⟦Γ⟧` consists of formal series over `Γ` with
coefficients in `R`, whose supports are partially well-ordered. This module introduces
multiplication and scalar multiplication on Hahn series. If `Γ` is an ordered cancellative
commutative additive monoid and `R` is a semiring, then we get a semiring structure on
`R⟦Γ⟧`. If `Γ` has an ordered vector-addition on `Γ'` and `R` has a scalar multiplication
on `V`, we define `HahnModule Γ' R V` as a type alias for `V⟦Γ'⟧` that admits a scalar
multiplication from `R⟦Γ⟧`. The scalar action of `R` on `R⟦Γ⟧` is compatible
with the action of `R⟦Γ⟧` on `HahnModule Γ' R V`.

## Main Definitions

* `HahnModule` is a type alias for `HahnSeries`, which we use for defining scalar multiplication
  of `R⟦Γ⟧` on `HahnModule Γ' R V` for an `R`-module `V`, where `Γ'` admits an ordered
  cancellative vector addition operation from `Γ`. The type alias allows us to avoid a potential
  instance diamond.
* `HahnModule.of` is the isomorphism from `V⟦Γ⟧` to `HahnModule Γ R V`.
* `HahnSeries.C` is the `constant term` ring homomorphism `R →+* R⟦Γ⟧`.
* `HahnSeries.embDomainRingHom` is the ring homomorphism `R⟦Γ⟧ →+* R⟦Γ'⟧`
  induced by an order embedding `Γ ↪o Γ'`.
* `HahnSeries.orderTopSubOnePos` is the group of invertible Hahn series close to 1, i.e., those
  series such that subtracting one yields a series with strictly positive `orderTop`.

## Main results

* If `R` is a (commutative) (semi-)ring, then so is `R⟦Γ⟧`.
* If `V` is an `R`-module, then `HahnModule Γ' R V` is a `R⟦Γ⟧`-module.

## TODO

The following may be useful for composing vertex operators, but they seem to take time.

* rightTensorMap: `HahnModule Γ' R U ⊗[R] V →ₗ[R] HahnModule Γ' R (U ⊗[R] V)`
* leftTensorMap: `U ⊗[R] HahnModule Γ' R V →ₗ[R] HahnModule Γ' R (U ⊗[R] V)`

## References

* {cite "van_der_hoeven"}[J. van der Hoeven, _Operators on Generalized Power Series_]
-/

@[expose] public section

open Finset HahnSeries
open scoped Pointwise

noncomputable section

variable {Γ Γ' R S V : Type*}

namespace HahnSeries

variable [Zero Γ] [PartialOrder Γ]

instance [Zero R] [One R] : One R⟦Γ⟧ where one := single 0 1
instance [Zero R] [NatCast R] : NatCast R⟦Γ⟧ where natCast n := single 0 n
instance [Zero R] [IntCast R] : IntCast R⟦Γ⟧ where intCast z := single 0 z
instance [Zero R] [NNRatCast R] : NNRatCast R⟦Γ⟧ where nnratCast q := single 0 q
instance [Zero R] [RatCast R] : RatCast R⟦Γ⟧ where ratCast q := single 0 q

open scoped Classical in
@[simp]
theorem coeff_one [Zero R] [One R] {a : Γ} : (1 : R⟦Γ⟧).coeff a = if a = 0 then 1 else 0 :=
  coeff_single

@[simp] theorem single_zero_one [Zero R] [One R] : single (0 : Γ) (1 : R) = 1 := rfl
theorem single_zero_natCast [Zero R] [NatCast R] (n : ℕ) : single (0 : Γ) (n : R) = n := rfl
theorem single_zero_intCast [Zero R] [IntCast R] (z : ℤ) : single (0 : Γ) (z : R) = z := rfl
theorem single_zero_nnratCast [Zero R] [NNRatCast R] (q : ℚ≥0) : single (0 : Γ) (q : R) = q := rfl
theorem single_zero_ratCast [Zero R] [RatCast R] (q : ℚ) : single (0 : Γ) (q : R) = q := rfl

theorem single_zero_ofNat [Zero R] [NatCast R] (n : ℕ) [n.AtLeastTwo] :
    single (0 : Γ) (ofNat(n) : R) = ofNat(n) := rfl

@[simp]
theorem support_one [MulZeroOneClass R] [Nontrivial R] : support (1 : R⟦Γ⟧) = {0} :=
  support_single_of_ne one_ne_zero

@[simp]
theorem orderTop_one [Zero R] [One R] [NeZero (1 : R)] : orderTop (1 : R⟦Γ⟧) = 0 := by
  rw [← single_zero_one, orderTop_single one_ne_zero, WithTop.coe_eq_zero]

@[simp]
theorem order_one [MulZeroOneClass R] : order (1 : R⟦Γ⟧) = 0 := by
  cases subsingleton_or_nontrivial R
  · rw [Subsingleton.elim (1 : R⟦Γ⟧) 0, order_zero]
  · exact order_single one_ne_zero

@[simp]
theorem leadingCoeff_one [MulZeroOneClass R] : (1 : R⟦Γ⟧).leadingCoeff = 1 := by
  simp [leadingCoeff_eq]

@[simp]
protected lemma map_one [MonoidWithZero R] [MonoidWithZero S] (f : R →*₀ S) :
    (1 : R⟦Γ⟧).map f = (1 : S⟦Γ⟧) :=
  HahnSeries.map_single (a := (0 : Γ)) f.toZeroHom |>.trans <| congrArg _ f.map_one

instance [AddCommMonoidWithOne R] : AddCommMonoidWithOne R⟦Γ⟧ where
  natCast_zero := by simp [← single_zero_natCast]
  natCast_succ n := by simp [← single_zero_natCast]

instance [AddCommGroupWithOne R] : AddCommGroupWithOne R⟦Γ⟧ where
  intCast_ofNat n := by simp [← single_zero_natCast, ← single_zero_intCast]
  intCast_negSucc n := by simp [← single_zero_natCast, ← single_zero_intCast]

end HahnSeries

/-- We introduce a type synonym for Hahn series in order to work with scalar multiplication by Hahn
series. If we had a `SMul R⟦Γ⟧ V⟦Γ⟧` instance, then when `V = R⟦Γ⟧`, we would have two different
actions of `R⟦Γ⟧` on `V⟦Γ⟧`.
See `Mathlib/Algebra/Polynomial/Module/Basic.lean` for more discussion on this problem. -/
@[nolint unusedArguments]
structure HahnModule (Γ R V : Type*) [PartialOrder Γ] [Zero V] [SMul R V] where
  /-- Converts an element of `V⟦Γ⟧` to an element of `HahnModule Γ R V`. -/
  ofHahnSeries (R) ::
  /-- The underlying Hahn series. -/
  toHahnSeries (R) : V⟦Γ⟧

section Notation

open Lean.PrettyPrinter.Delaborator

/-- This prevents `ofHahnSeries R x` being printed as `{ ofHahnSeries := x }` by
`delabStructureInstance`. -/
@[app_delab HahnModule.ofHahnSeries]
meta def HahnModule.delabToLp : Delab := delabApp

end Notation

namespace HahnModule

section

/-- `HahnModule.toHahnSeries` and `HahnModule.ofHahnSeries` as an equivalence. -/
@[simps apply]
protected def equiv (Γ R V : Type*) [PartialOrder Γ] [Zero V] [SMul R V] :
    HahnModule Γ R V ≃ V⟦Γ⟧ where
  toFun := toHahnSeries R
  invFun := ofHahnSeries R
  left_inv _ := rfl
  right_inv _ := rfl

@[deprecated (since := "2026-12-25")] alias of := ofHahnSeries

@[simp]
lemma equiv_symm_apply (Γ R V : Type*) [PartialOrder Γ] [Zero V] [SMul R V] :
    ⇑(HahnModule.equiv Γ R V).symm = ofHahnSeries R := rfl

variable [PartialOrder Γ] [Zero V] [SMul R V]

@[simp] lemma ofHahnSeries_toHahnSeries (x : HahnModule Γ R V) :
    ofHahnSeries R x.toHahnSeries = x := rfl
@[simp] lemma toHahnSeries_ofHahnSeries (x : HahnSeries Γ V) :
    (ofHahnSeries R x).toHahnSeries = x := rfl

lemma ext_iff {x y : HahnModule Γ R V} : x = y ↔ x.toHahnSeries = y.toHahnSeries :=
  (HahnModule.equiv Γ R V).injective.eq_iff.symm

@[ext]
theorem ext (x y : HahnModule Γ R V) (h : x.toHahnSeries.coeff = y.toHahnSeries.coeff) : x = y :=
  ext_iff.mpr <| HahnSeries.ext h

end

section BaseStructure

variable [PartialOrder Γ]

section SMul

variable [SMul R V]

instance [Zero V] : Zero (HahnModule Γ R V) where zero := ofHahnSeries R (0 : V⟦Γ⟧)
instance [AddMonoid V] : Add (HahnModule Γ R V) where
  add x y := ofHahnSeries R (x.toHahnSeries + y.toHahnSeries)
instance [NegZeroClass V] : Neg (HahnModule Γ R V) where
  neg x := ofHahnSeries R (-(x.toHahnSeries))
instance [AddGroup V] : Sub (HahnModule Γ R V) where
  sub x y := ofHahnSeries R (x.toHahnSeries - y.toHahnSeries)

@[simp] theorem ofHahnSeries_zero [Zero V] : ofHahnSeries R (0 : V⟦Γ⟧) = 0 := rfl
@[simp] theorem ofHahnSeries_add [AddCommMonoid V] (x y : V⟦Γ⟧) :
    ofHahnSeries R (x + y) = ofHahnSeries R x + ofHahnSeries R y := rfl
@[simp] theorem ofHahnSeries_neg [NegZeroClass V] (x : V⟦Γ⟧) :
    ofHahnSeries R (-x) = - ofHahnSeries R x := rfl
@[simp] theorem ofHahnSeries_sub [AddCommGroup V] (x y : V⟦Γ⟧) :
    ofHahnSeries R (x - y) = ofHahnSeries R x - ofHahnSeries R y := rfl

@[deprecated (since := "2026-12-25")] alias of_zero := ofHahnSeries_zero
@[deprecated (since := "2026-12-25")] alias of_add := ofHahnSeries_add
@[deprecated (since := "2026-12-25")] alias of_sub := ofHahnSeries_sub

@[simp] theorem toHahnSeries_zero [Zero V] : (0 : HahnModule Γ R V).toHahnSeries = 0 := rfl
@[simp] theorem toHahnSeries_add [AddCommMonoid V] (x y : HahnModule Γ R V) :
    (x + y).toHahnSeries = x.toHahnSeries + y.toHahnSeries := rfl
@[simp] theorem toHahnSeries_neg [NegZeroClass V] (x : HahnModule Γ R V) :
    (- x).toHahnSeries = -(x.toHahnSeries) := rfl
@[simp] theorem toHahnSeries_sub [AddCommGroup V] (x y : HahnModule Γ R V) :
    (x - y).toHahnSeries = x.toHahnSeries - y.toHahnSeries := rfl

@[deprecated (since := "2026-12-25")] alias of_symm_zero := toHahnSeries_zero
@[deprecated (since := "2026-12-25")] alias of_symm_add := toHahnSeries_add
@[deprecated (since := "2026-12-25")] alias of_symm_sub := toHahnSeries_sub

@[simp]
theorem toHahnSeries_eq_zero [Zero V] {x : HahnModule Γ R V} : x.toHahnSeries = 0 ↔ x = 0 :=
  ⟨fun h ↦ by ext; simp [h], fun h ↦ h ▸ rfl⟩

instance [AddCommMonoid V] : AddCommMonoid (HahnModule Γ R V) where
  add_assoc _ _ _ := by ext; simp [add_assoc]
  zero_add _ := by ext; simp
  add_zero _ := by ext; simp
  nsmul n x := ofHahnSeries R (n • x.toHahnSeries)
  add_comm _ _ := by ext; simp [add_comm]
  nsmul_zero a := by
    simp only [(· • ·), SMul.smul]
    simp
  nsmul_succ n x := by
    simp only [(· • ·), SMul.smul]
    simp only [nsmul_eq_smul]
    rw [add_smul, ofHahnSeries_add]
    simp

instance [AddCommGroup V] : AddCommGroup (HahnModule Γ R V) where
  neg x := ofHahnSeries R (-x.toHahnSeries)
  zsmul z x := ofHahnSeries R (z • x.toHahnSeries)
  neg_add_cancel x := by ext; simp
  sub_eq_add_neg x y := by ext; simp [sub_eq_add_neg]
  zsmul_zero' x := by
    simp only [(· • ·), SMul.smul]
    simp [← ofHahnSeries_zero]
  zsmul_succ' z x := by
    simp only [(· • ·), SMul.smul]
    rw [Int.natCast_add_one, zsmul_eq_smul, add_smul, ofHahnSeries_add]
    simp
  zsmul_neg' n x := by
    simp only [(· • ·), SMul.smul]
    rw [ofHahnSeries_neg, ofHahnSeries_toHahnSeries, ofHahnSeries_toHahnSeries, Int.natCast_add_one,
      zsmul_eq_smul, negSucc_zsmul, zsmul_eq_smul, ofHahnSeries_neg, ← Int.natCast_add_one,
      natCast_zsmul]

@[simp] theorem ofHahnSeries_nsmul [AddCommMonoid V] (n : ℕ) (x : HahnSeries Γ V) :
    ofHahnSeries R (n • x) = n • ofHahnSeries R x := rfl
@[simp] theorem toHahnSeries_nsmul [AddCommMonoid V] (n : ℕ) (x : HahnModule Γ R V) :
    (n • x).toHahnSeries = n • x.toHahnSeries := rfl
@[simp] theorem ofHahnSeries_zsmul [AddCommGroup V] (z : ℤ) (x : HahnSeries Γ V) :
    ofHahnSeries R (z • x) = z • ofHahnSeries R x := rfl
@[simp] theorem toHahnSeries_zsmul [AddCommGroup V] (n : ℤ) (x : HahnModule Γ R V) :
    (n • x).toHahnSeries = n • x.toHahnSeries := rfl

end SMul

section SMulZeroClass

variable [Zero V] [SMulZeroClass R V]

instance instBaseSMul : SMul R (HahnModule Γ R V) where
  smul r x := ofHahnSeries R (r • x.toHahnSeries)

@[simp] lemma ofHahnSeries_smul (r : R) (x : V⟦Γ⟧) :
    ofHahnSeries R (r • x) = r • ofHahnSeries R x := rfl
@[simp] theorem toHahnSeries_smul (r : R) (x : HahnModule Γ R V) :
    (r • x).toHahnSeries = r • x.toHahnSeries := rfl

@[deprecated (since := "2026-12-25")] alias of_smul := ofHahnSeries_smul
@[deprecated (since := "2026-12-25")] alias of_symm_smul := toHahnSeries_smul

instance : SMulZeroClass R (HahnModule Γ R V) where smul_zero x := by ext; simp

end SMulZeroClass

section Module

variable [Semiring R] [AddCommMonoid V] [Module R V]

instance instBaseModule : Module R (HahnModule Γ R V) where
  mul_smul _ _ x := by ext; simp [mul_smul]
  one_smul x := by ext; simp
  smul_zero x := by simp
  smul_add a x y := by ext; simp
  add_smul a b x := by ext; simp [add_smul]
  zero_smul x := by ext; simp

end Module

end BaseStructure

section HahnSMul

variable [PartialOrder Γ] [PartialOrder Γ'] [VAdd Γ Γ'] [IsOrderedCancelVAdd Γ Γ'] [AddCommMonoid V]

instance [Zero R] [SMul R V] : SMul R⟦Γ⟧ (HahnModule Γ' R V) where
  smul x y := ofHahnSeries R {
    coeff := fun a =>
      ∑ ij ∈ VAddAntidiagonal a
        (Set.VAddAntidiagonal.finite_of_isPWO x.isPWO_support y.toHahnSeries.isPWO_support a),
        x.coeff ij.fst • y.toHahnSeries.coeff ij.snd
    isPWO_support' :=
        have h : { a : Γ' | (∑ ij ∈ VAddAntidiagonal a
            (Set.VAddAntidiagonal.finite_of_isPWO x.isPWO_support y.toHahnSeries.isPWO_support a),
              x.coeff ij.fst • y.toHahnSeries.coeff ij.snd) ≠ 0 } ⊆
            { a : Γ' | (VAddAntidiagonal a (Set.VAddAntidiagonal.finite_of_isPWO x.isPWO_support
              y.toHahnSeries.isPWO_support a)).Nonempty } := by
          intro a ha
          simp only [Set.mem_ofPred_eq]
          contrapose! ha
          simp [ha]
        (isPWO_support_vaddAntidiagonal x.isPWO_support y.toHahnSeries.isPWO_support).mono h }

theorem coeff_smul [Zero R] [SMul R V] (x : R⟦Γ⟧) (y : HahnModule Γ' R V) (a : Γ') :
    (x • y).toHahnSeries.coeff a =
      ∑ ij ∈ VAddAntidiagonal a
        (Set.VAddAntidiagonal.finite_of_isPWO x.isPWO_support y.toHahnSeries.isPWO_support a),
        x.coeff ij.fst • y.toHahnSeries.coeff ij.snd :=
  rfl

variable [Zero R]

instance [SMulZeroClass R V] : SMulZeroClass R⟦Γ⟧ (HahnModule Γ' R V) where
  smul_zero x := by ext; simp [coeff_smul]

theorem coeff_smul_right [SMulZeroClass R V] {x : R⟦Γ⟧} {y : HahnModule Γ' R V} {a : Γ'}
    {s : Set Γ'} (hs : s.IsPWO) (hys : y.toHahnSeries.support ⊆ s) :
    (x • y).toHahnSeries.coeff a =
      ∑ ij ∈ VAddAntidiagonal a (Set.VAddAntidiagonal.finite_of_isPWO x.isPWO_support hs a),
        x.coeff ij.fst • y.toHahnSeries.coeff ij.snd := by
  classical
  rw [coeff_smul]
  apply sum_subset_zero_on_sdiff (vaddAntidiagonal_mono_right _ _ _ hys) _ fun _ _ => rfl
  intro b hb
  simp only [not_and, mem_sdiff, mem_vaddAntidiagonal, HahnSeries.mem_support, not_imp_not] at hb
  rw [hb.2 hb.1.1 hb.1.2.2, smul_zero]

theorem coeff_smul_left [SMulWithZero R V] {x : R⟦Γ⟧}
    {y : HahnModule Γ' R V} {a : Γ'} {s : Set Γ}
    (hs : s.IsPWO) (hxs : x.support ⊆ s) :
    (x • y).toHahnSeries.coeff a =
      ∑ ij ∈ VAddAntidiagonal a
      (Set.VAddAntidiagonal.finite_of_isPWO hs y.toHahnSeries.isPWO_support a),
      x.coeff ij.fst • y.toHahnSeries.coeff ij.snd := by
  classical
  rw [coeff_smul]
  apply sum_subset_zero_on_sdiff (vaddAntidiagonal_mono_left _ hxs _ _) _ fun _ _ => rfl
  intro b hb
  simp only [not_and', mem_sdiff, mem_vaddAntidiagonal, HahnSeries.mem_support, not_ne_iff] at hb
  rw [hb.2 ⟨hb.1.2.1, hb.1.2.2⟩, zero_smul]

end HahnSMul

section DistribSMul

variable [PartialOrder Γ] [PartialOrder Γ'] [VAdd Γ Γ'] [IsOrderedCancelVAdd Γ Γ'] [AddCommMonoid V]

theorem smul_add [Zero R] [DistribSMul R V] (x : R⟦Γ⟧) (y z : HahnModule Γ' R V) :
    x • (y + z) = x • y + x • z := by
  ext k
  have hwf := y.toHahnSeries.isPWO_support.union z.toHahnSeries.isPWO_support
  rw [coeff_smul_right hwf, toHahnSeries_add, toHahnSeries_add]
  · simp only [coeff_add', Pi.add_apply, _root_.smul_add]
    rw [coeff_smul_right hwf Set.subset_union_right, coeff_smul_right hwf Set.subset_union_left]
    simp [sum_add_distrib]
  · intro b
    simp only [toHahnSeries_add, HahnSeries.coeff_add', Pi.add_apply, ne_eq, Set.mem_union,
      HahnSeries.mem_support]
    contrapose!
    intro h
    rw [h.1, h.2, add_zero]

instance instDistribSMul [MonoidWithZero R] [DistribSMul R V] :
    DistribSMul R⟦Γ⟧ (HahnModule Γ' R V) where
  smul_add := smul_add

theorem add_smul [AddCommMonoid R] [SMulWithZero R V] {x y : R⟦Γ⟧}
    {z : HahnModule Γ' R V} (h : ∀ (r s : R) (u : V), (r + s) • u = r • u + s • u) :
    (x + y) • z = x • z + y • z := by
  ext a
  have hwf := x.isPWO_support.union y.isPWO_support
  rw [coeff_smul_left hwf, HahnSeries.coeff_add', toHahnSeries_add]
  · simp_all only [Pi.add_apply, HahnSeries.coeff_add']
    rw [coeff_smul_left hwf Set.subset_union_right, coeff_smul_left hwf Set.subset_union_left]
    simp [sum_add_distrib]
  · exact support_add_subset _ _

theorem coeff_single_smul_vadd [MulZeroClass R] [SMulWithZero R V] {r : R} {x : HahnModule Γ' R V}
    {a : Γ'} {b : Γ} :
    (HahnSeries.single b r • x).toHahnSeries.coeff (b +ᵥ a) = r • x.toHahnSeries.coeff a := by
  by_cases hr : r = 0
  · simp only [hr, map_zero, zero_smul, coeff_smul, HahnSeries.support_zero, HahnSeries.coeff_zero,
    sum_const_zero]
  simp only [hr, coeff_smul, coeff_smul, HahnSeries.support_single_of_ne, ne_eq, not_false_iff]
  by_cases hx : x.toHahnSeries.coeff a = 0
  · simp only [hx, smul_zero]
    rw [sum_congr _ fun _ _ => rfl, sum_empty]
    ext ⟨a1, a2⟩
    simp only [notMem_empty, not_and, Set.mem_singleton_iff, mem_vaddAntidiagonal, iff_false]
    rintro rfl h2 h1
    rw [IsCancelVAdd.left_cancel a1 a2 a h1] at h2
    exact h2 hx
  trans ∑ ij ∈ {(b, a)},
    (HahnSeries.single b r).coeff ij.fst • x.toHahnSeries.coeff ij.snd
  · apply sum_congr _ fun _ _ => rfl
    ext ⟨a1, a2⟩
    simp only [Set.mem_singleton_iff, Prod.mk_inj, mem_vaddAntidiagonal, mem_singleton]
    constructor
    · rintro ⟨rfl, -, h1⟩
      exact ⟨rfl, IsCancelVAdd.left_cancel a1 a2 a h1⟩
    · rintro ⟨rfl, rfl⟩
      exact ⟨rfl, by exact hx, rfl⟩
  · simp

theorem coeff_single_zero_smul {Γ} [AddCommMonoid Γ] [PartialOrder Γ] [AddAction Γ Γ']
    [IsOrderedCancelVAdd Γ Γ'] [MulZeroClass R] [SMulWithZero R V] {r : R}
    {x : HahnModule Γ' R V} {a : Γ'} :
    ((HahnSeries.single 0 r : R⟦Γ⟧) • x).toHahnSeries.coeff a = r • x.toHahnSeries.coeff a := by
  nth_rw 1 [← zero_vadd Γ a]
  exact coeff_single_smul_vadd

@[simp]
theorem single_zero_smul_eq_smul (Γ) [AddCommMonoid Γ] [PartialOrder Γ] [AddAction Γ Γ']
    [IsOrderedCancelVAdd Γ Γ'] [MulZeroClass R] [SMulWithZero R V] {r : R} {x : HahnModule Γ' R V} :
    (HahnSeries.single (0 : Γ) r) • x = r • x := by
  ext
  exact coeff_single_zero_smul

@[simp]
theorem zero_smul' [Zero R] [SMulWithZero R V] {x : HahnModule Γ' R V} : (0 : R⟦Γ⟧) • x = 0 := by
  ext
  simp [coeff_smul]

@[simp]
theorem one_smul' {Γ} [AddCommMonoid Γ] [PartialOrder Γ] [AddAction Γ Γ'] [IsOrderedCancelVAdd Γ Γ']
    [MonoidWithZero R] [MulActionWithZero R V] {x : HahnModule Γ' R V} : (1 : R⟦Γ⟧) • x = x := by
  ext g
  exact coeff_single_zero_smul.trans (one_smul R (x.toHahnSeries.coeff g))

theorem support_smul_subset_vadd_support' [Zero R] [SMulWithZero R V] {x : R⟦Γ⟧}
    {y : HahnModule Γ' R V} :
    (x • y).toHahnSeries.support ⊆ x.support +ᵥ y.toHahnSeries.support := by
  refine Set.Subset.trans (fun x hx => ?_) (support_vaddAntidiagonal_subset_vadd
    fun a ↦ Set.VAddAntidiagonal.finite_of_isPWO x.isPWO_support y.toHahnSeries.isPWO_support a)
  simp only [Set.mem_ofPred_eq]
  contrapose! hx
  simp [coeff_smul, hx]

theorem support_smul_subset_vadd_support [MulZeroClass R] [SMulWithZero R V] {x : R⟦Γ⟧}
    {y : HahnModule Γ' R V} :
    (x • y).toHahnSeries.support ⊆ x.support +ᵥ y.toHahnSeries.support := by
  exact support_smul_subset_vadd_support'

theorem orderTop_vAdd_le_orderTop_smul {Γ Γ'} [LinearOrder Γ] [LinearOrder Γ'] [VAdd Γ Γ']
    [IsOrderedCancelVAdd Γ Γ'] [MulZeroClass R] [SMulWithZero R V] {x : R⟦Γ⟧}
    [VAdd (WithTop Γ) (WithTop Γ')] {y : HahnModule Γ' R V}
    (h : ∀ (γ : Γ) (γ' : Γ'), γ +ᵥ γ' = (γ : WithTop Γ) +ᵥ (γ' : WithTop Γ')) :
    x.orderTop +ᵥ y.toHahnSeries.orderTop ≤ (x • y).toHahnSeries.orderTop := by
  by_cases hx : x = 0; · simp_all
  by_cases hy : y = 0; · simp_all
  rw [HahnSeries.orderTop_of_ne_zero hx, HahnSeries.orderTop_of_ne_zero (by simpa using hy), ← h,
    ← Set.IsWF.min_vadd]
  by_cases hxy : (x • y).toHahnSeries = 0
  · rw [hxy, HahnSeries.orderTop_zero]
    exact OrderTop.le_top (α := WithTop Γ') _
  · rw [HahnSeries.orderTop_of_ne_zero hxy, WithTop.coe_le_coe]
    exact Set.IsWF.min_le_min_of_subset support_smul_subset_vadd_support

theorem coeff_smul_order_add_order {Γ}
    [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [Zero R]
    [SMulWithZero R V] (x : R⟦Γ⟧) (y : HahnModule Γ R V) :
    (x • y).toHahnSeries.coeff (x.order + y.toHahnSeries.order) =
      x.leadingCoeff • y.toHahnSeries.leadingCoeff := by
  by_cases hx : x = (0 : R⟦Γ⟧); · simp [HahnSeries.coeff_zero, hx]
  by_cases hy : y.toHahnSeries = 0; · simp [hy, coeff_smul]
  rw [HahnSeries.order_of_ne hx, HahnSeries.order_of_ne hy, coeff_smul,
    HahnSeries.leadingCoeff_of_ne_zero hx, HahnSeries.leadingCoeff_of_ne_zero hy, ← vadd_eq_add,
    Finset.vaddAntidiagonal_min_vadd_min, Finset.sum_singleton]
  simp [HahnSeries.orderTop, hx, hy]

end DistribSMul

end HahnModule

namespace HahnSeries

section mul

variable [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

instance [NonUnitalNonAssocSemiring R] : Mul R⟦Γ⟧ where
  mul x y := (x • HahnModule.ofHahnSeries R y).toHahnSeries

theorem toHahnSeries_smul_ofHahnSeries_eq_mul [NonUnitalNonAssocSemiring R] {x y : R⟦Γ⟧} :
    (x • HahnModule.ofHahnSeries R y).toHahnSeries = x * y := rfl

@[deprecated (since := "2026-12-25")] alias of_symm_smul_of_eq_mul :=
  toHahnSeries_smul_ofHahnSeries_eq_mul

theorem coeff_mul [NonUnitalNonAssocSemiring R] {x y : R⟦Γ⟧} {a : Γ} :
    (x * y).coeff a =
      ∑ ij ∈ antidiagonal x.isPWO_support y.isPWO_support a, x.coeff ij.fst * y.coeff ij.snd :=
  rfl

protected lemma map_mul [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] (f : R →ₙ+* S)
    {x y : R⟦Γ⟧} : (x * y).map f = (x.map f : S⟦Γ⟧) * (y.map f) := by
  ext
  simp only [map_coeff, coeff_mul, map_sum, map_mul]
  refine Eq.symm (sum_subset (fun gh hgh => ?_) (fun gh hgh hz => ?_))
  · simp_all only [mem_antidiagonal, mem_support, map_coeff, ne_eq, and_true]
    exact ⟨fun h => hgh.1 (map_zero f ▸ congrArg f h), fun h => hgh.2.1 (map_zero f ▸ congrArg f h)⟩
  · simp_all only [mem_antidiagonal, mem_support, ne_eq, map_coeff, and_true,
      not_and, not_not]
    by_cases h : f (x.coeff gh.1) = 0
    · exact mul_eq_zero_of_left h (f (y.coeff gh.2))
    · exact mul_eq_zero_of_right (f (x.coeff gh.1)) (hz h)

theorem coeff_mul_left [NonUnitalNonAssocSemiring R] {x y : R⟦Γ⟧} {a : Γ} {s : Set Γ}
    (hs : s.IsPWO) (hxs : x.support ⊆ s) :
    (x * y).coeff a =
      ∑ ij ∈ antidiagonal hs y.isPWO_support a, x.coeff ij.fst * y.coeff ij.snd :=
  HahnModule.coeff_smul_left hs hxs

@[deprecated (since := "2026-11-23")] alias coeff_mul_left' := HahnSeries.coeff_mul_left

theorem coeff_mul_right [NonUnitalNonAssocSemiring R] {x y : R⟦Γ⟧} {a : Γ} {s : Set Γ}
    (hs : s.IsPWO) (hys : y.support ⊆ s) :
    (x * y).coeff a =
      ∑ ij ∈ antidiagonal x.isPWO_support hs a, x.coeff ij.fst * y.coeff ij.snd :=
  HahnModule.coeff_smul_right hs hys

@[deprecated (since := "2026-11-23")] alias coeff_mul_right' := HahnSeries.coeff_mul_right

instance [NonUnitalNonAssocSemiring R] : Distrib R⟦Γ⟧ where
  left_distrib _ _ _ := by simp [← toHahnSeries_smul_ofHahnSeries_eq_mul, HahnModule.smul_add]
  right_distrib x y _ := by
    ext
    rw [coeff_mul_left' (Set.IsPWO.union x.isPWO_support y.isPWO_support) (support_add_subset x y)]
    simp only [coeff_add, add_mul, sum_add_distrib]
    congr 1 <;> rw [coeff_mul_left' (Set.IsPWO.union x.isPWO_support y.isPWO_support) (by simp)]

instance [NonUnitalNonAssocSemiring R] : NonUnitalNonAssocSemiring R⟦Γ⟧ where
  zero_mul _ := by ext; simp [coeff_mul]
  mul_zero _ := by ext; simp [coeff_mul]

theorem coeff_single_mul_add [NonUnitalNonAssocSemiring R] {r : R} {x : R⟦Γ⟧} {a : Γ}
    {b : Γ} : (single b r * x).coeff (a + b) = r * x.coeff a := by
  rw [← toHahnSeries_smul_ofHahnSeries_eq_mul, add_comm, ← vadd_eq_add]
  exact HahnModule.coeff_single_smul_vadd

theorem coeff_mul_single_add [NonUnitalNonAssocSemiring R] {r : R} {x : R⟦Γ⟧} {a : Γ}
    {b : Γ} : (x * single b r).coeff (a + b) = x.coeff a * r := by
  by_cases hr : r = 0
  · simp [hr]
  simp only [hr, coeff_mul, support_single_of_ne, Ne, not_false_iff]
  by_cases hx : x.coeff a = 0
  · simp only [hx, zero_mul]
    rw [sum_congr _ fun _ _ => rfl, sum_empty]
    ext ⟨a1, a2⟩
    simp only [notMem_empty, not_and, Set.mem_singleton_iff,
      mem_antidiagonal, iff_false]
    rintro h2 rfl h1
    rw [← add_right_cancel h1] at hx
    exact h2 hx
  trans ∑ ij ∈ {(a, b)}, x.coeff ij.fst * (single b r).coeff ij.snd
  · apply sum_congr _ fun _ _ => rfl
    ext ⟨a1, a2⟩
    simp only [Set.mem_singleton_iff, Prod.mk_inj, mem_antidiagonal, mem_singleton]
    constructor
    · rintro ⟨-, rfl, h1⟩
      exact ⟨add_right_cancel h1, rfl⟩
    · rintro ⟨rfl, rfl⟩
      simp [hx]
  · simp

theorem coeff_single_mul [NonUnitalNonAssocSemiring R] [PartialOrder Γ'] [AddCommGroup Γ']
    [IsOrderedAddMonoid Γ'] {r : R} {x : R⟦Γ'⟧} {a b : Γ'} :
    (single b r * x).coeff a = r * x.coeff (a - b) := by
  simpa using coeff_single_mul_add (a := a - b) (b := b)

theorem coeff_mul_single [NonUnitalNonAssocSemiring R] [PartialOrder Γ'] [AddCommGroup Γ']
    [IsOrderedAddMonoid Γ'] {r : R} {x : R⟦Γ'⟧} {a b : Γ'} :
    (x * single b r).coeff a = x.coeff (a - b) * r := by
  simpa using coeff_mul_single_add (a := a - b) (b := b)

@[simp]
theorem coeff_mul_single_zero [NonUnitalNonAssocSemiring R] {r : R} {x : R⟦Γ⟧} {a : Γ} :
    (x * single 0 r).coeff a = x.coeff a * r := by rw [← add_zero a, coeff_mul_single_add, add_zero]

theorem coeff_single_zero_mul [NonUnitalNonAssocSemiring R] {r : R} {x : R⟦Γ⟧} {a : Γ} :
    ((single 0 r : R⟦Γ⟧) * x).coeff a = r * x.coeff a := by
  rw [← add_zero a, coeff_single_mul_add, add_zero]

@[simp]
theorem single_zero_mul_eq_smul [Semiring R] {r : R} {x : R⟦Γ⟧} : single 0 r * x = r • x := by
  ext
  exact coeff_single_zero_mul

theorem support_mul_subset [NonUnitalNonAssocSemiring R] {x y : R⟦Γ⟧} :
    support (x * y) ⊆ support x + support y := by
  rw [← toHahnSeries_smul_ofHahnSeries_eq_mul, ← vadd_eq_add]
  exact HahnModule.support_smul_subset_vadd_support

end mul

section orderLemmas

variable [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]
  [NonUnitalNonAssocSemiring R]

theorem coeff_mul_order_add_order (x y : R⟦Γ⟧) :
    (x * y).coeff (x.order + y.order) = x.leadingCoeff * y.leadingCoeff := by
  simp only [← toHahnSeries_smul_ofHahnSeries_eq_mul]
  exact HahnModule.coeff_smul_order_add_order x ((HahnModule.ofHahnSeries R) y)

theorem orderTop_mul_of_ne_zero {x y : R⟦Γ⟧} (h : x.leadingCoeff * y.leadingCoeff ≠ 0) :
    (x * y).orderTop = x.orderTop + y.orderTop := by
  by_cases hx : x = 0; · simp [hx]
  by_cases hy : y = 0; · simp [hy]
  have : (x * y).coeff (x.order + y.order) ≠ 0 := by rwa [coeff_mul_order_add_order x y]
  have hxy : x * y ≠ 0 := fun h ↦ (by simp [h] at this)
  rw [← order_eq_orderTop_of_ne_zero hx, ← order_eq_orderTop_of_ne_zero hy,
    ← order_eq_orderTop_of_ne_zero hxy, ← WithTop.coe_add, WithTop.coe_eq_coe]
  refine le_antisymm (order_le_of_coeff_ne_zero this) ?_
  rw [HahnSeries.order_of_ne hx, HahnSeries.order_of_ne hy, HahnSeries.order_of_ne hxy,
    ← Set.IsWF.min_add]
  exact Set.IsWF.min_le_min_of_subset support_mul_subset

@[simp]
theorem orderTop_mul (x y : R⟦Γ⟧) [NoZeroDivisors R] :
    (x * y).orderTop = x.orderTop + y.orderTop := by
  by_cases hx : x = 0; · simp [hx]
  by_cases hy : y = 0; · simp [hy]
  apply orderTop_mul_of_ne_zero
  simp_all

theorem orderTop_add_le_mul {x y : R⟦Γ⟧} : x.orderTop + y.orderTop ≤ (x * y).orderTop := by
  rw [← smul_eq_mul]
  exact HahnModule.orderTop_vAdd_le_orderTop_smul fun i j : Γ ↦ rfl

theorem order_mul_of_ne_zero {x y : R⟦Γ⟧}
    (h : x.leadingCoeff * y.leadingCoeff ≠ 0) : (x * y).order = x.order + y.order := by
  have hx : x.leadingCoeff ≠ 0 := by aesop
  have hy : y.leadingCoeff ≠ 0 := by aesop
  have hxy : (x * y).coeff (x.order + y.order) ≠ 0 :=
    ne_of_eq_of_ne (coeff_mul_order_add_order x y) h
  refine le_antisymm (order_le_of_coeff_ne_zero
    (Eq.mpr (congrArg (fun _a ↦ _a ≠ 0) (coeff_mul_order_add_order x y)) h)) ?_
  rw [order_of_ne <| leadingCoeff_ne_zero.mp hx, order_of_ne <| leadingCoeff_ne_zero.mp hy,
    order_of_ne <| ne_zero_of_coeff_ne_zero hxy, ← Set.IsWF.min_add]
  exact Set.IsWF.min_le_min_of_subset support_mul_subset

theorem leadingCoeff_mul_of_ne_zero {x y : R⟦Γ⟧} (h : x.leadingCoeff * y.leadingCoeff ≠ 0) :
    (x * y).leadingCoeff = x.leadingCoeff * y.leadingCoeff := by
  simp [leadingCoeff_eq, order_mul_of_ne_zero h, coeff_mul_order_add_order]

@[simp]
theorem leadingCoeff_mul (x y : R⟦Γ⟧) [NoZeroDivisors R] :
    (x * y).leadingCoeff = x.leadingCoeff * y.leadingCoeff := by
  by_cases hx : x = 0; · simp [hx]
  by_cases hy : y = 0; · simp [hy]
  apply leadingCoeff_mul_of_ne_zero
  simp_all

theorem order_single_mul_of_isRegular {g : Γ} {r : R} (hr : IsRegular r)
    {x : R⟦Γ⟧} (hx : x ≠ 0) : (((single g) r) * x).order = g + x.order := by
  obtain _ | _ := subsingleton_or_nontrivial R
  · exact (hx <| Subsingleton.eq_zero x).elim
  have hrx : ((single g) r).leadingCoeff * x.leadingCoeff ≠ 0 := by
    rwa [leadingCoeff_of_single, ne_eq, hr.left.mul_left_eq_zero_iff, leadingCoeff_eq_zero]
  rw [order_mul_of_ne_zero hrx, order_single <| IsRegular.ne_zero hr]

end orderLemmas

section Ring

variable [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

private theorem mul_assoc' [NonUnitalSemiring R] (x y z : R⟦Γ⟧) : x * y * z = x * (y * z) := by
  ext b
  rw [coeff_mul_left (x.isPWO_support.add y.isPWO_support) support_mul_subset,
    coeff_mul_right (y.isPWO_support.add z.isPWO_support) support_mul_subset]
  simp only [coeff_mul, sum_mul, mul_sum, sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l + j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;>
    aesop (add safe Set.add_mem_add) (add simp [add_assoc, mul_assoc])

instance [NonUnitalSemiring R] : NonUnitalSemiring R⟦Γ⟧ where
  mul_assoc := private mul_assoc'

instance [NonAssocSemiring R] : NonAssocSemiring R⟦Γ⟧ where
  one_mul x := by
    ext
    exact coeff_single_zero_mul.trans (one_mul _)
  mul_one x := by
    ext
    exact coeff_mul_single_zero.trans (mul_one _)

instance [Semiring R] : Semiring R⟦Γ⟧ where

instance [NonUnitalCommSemiring R] : NonUnitalCommSemiring R⟦Γ⟧ where
  __ : NonUnitalSemiring R⟦Γ⟧ := inferInstance
  mul_comm x y := by
    ext
    simp_rw [coeff_mul, mul_comm]
    exact Finset.sum_equiv (Equiv.prodComm _ _) (fun _ ↦ swap_mem_antidiagonal.symm) <| by simp

instance [CommSemiring R] : CommSemiring R⟦Γ⟧ where
instance [NonUnitalNonAssocRing R] : NonUnitalNonAssocRing R⟦Γ⟧ where
instance [NonUnitalRing R] : NonUnitalRing R⟦Γ⟧ where
instance [NonAssocRing R] : NonAssocRing R⟦Γ⟧ where
instance [Ring R] : Ring R⟦Γ⟧ where
instance [NonUnitalCommRing R] : NonUnitalCommRing R⟦Γ⟧ where
instance [CommRing R] : CommRing R⟦Γ⟧ where

end Ring

theorem orderTop_nsmul_le_orderTop_pow [AddCommMonoid Γ] [LinearOrder Γ]
    [IsOrderedCancelAddMonoid Γ] [Semiring R] {x : R⟦Γ⟧} {n : ℕ} :
    n • x.orderTop ≤ (x ^ n).orderTop := by
  induction n with
  | zero =>
    simp only [zero_smul, pow_zero]
    by_cases h : NeZero (1 : R)
    · simp
    · have : Subsingleton R := not_nontrivial_iff_subsingleton.mp fun _ ↦ h NeZero.one
      simp
  | succ n ih =>
    rw [add_nsmul, pow_add]
    calc
      n • x.orderTop + 1 • x.orderTop ≤ (x ^ n).orderTop + 1 • x.orderTop := by gcongr
      (x ^ n).orderTop + 1 • x.orderTop = (x ^ n).orderTop + x.orderTop := by rw [one_nsmul]
      (x ^ n).orderTop + x.orderTop ≤ (x ^ n * x).orderTop := orderTop_add_le_mul
      (x ^ n * x).orderTop ≤ (x ^ n * x ^ 1).orderTop := by rw [pow_one]

theorem orderTop_self_sub_one_pos_iff [LinearOrder Γ] [Zero Γ] [NonAssocRing R] [Nontrivial R]
    (x : R⟦Γ⟧) :
    0 < (x - 1).orderTop ↔ x.orderTop = 0 ∧ x.leadingCoeff = 1 := by
  constructor
  · intro hx
    constructor
    · rw [← sub_add_cancel x 1, add_comm, ← orderTop_one (R := R)]
      exact orderTop_add_eq_left (Γ := Γ) (R := R) (orderTop_one (R := R) (Γ := Γ) ▸ hx)
    · rw [← sub_add_cancel x 1, add_comm, ← leadingCoeff_one (Γ := Γ) (R := R)]
      exact leadingCoeff_add_eq_left (Γ := Γ) (R := R) (orderTop_one (R := R) (Γ := Γ) ▸ hx)
  · intro h
    refine lt_of_le_of_ne (le_of_eq_of_le (by simp_all)
      (min_orderTop_le_orderTop_sub (Γ := Γ) (R := R))) <| Ne.symm <|
      orderTop_sub_ne h.1 orderTop_one ?_
    rw [h.2, leadingCoeff_one]

theorem orderTop_sub_pos [PartialOrder Γ] [Zero Γ] [AddCommGroup R] [One R] {g : Γ} (hg : 0 < g)
    (r : R) :
    0 < ((1 + single g r) - 1).orderTop := by
  by_cases hr : r = 0 <;> simp [hr, hg]

/-- The group of invertible Hahn series close to 1, i.e., those series such that subtracting 1
  yields a series with strictly positive `orderTop`. -/
def orderTopSubOnePos (Γ R) [LinearOrder Γ] [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] : Subgroup R⟦Γ⟧ˣ where
  carrier := { x : R⟦Γ⟧ˣ | 0 < (x.val - 1).orderTop}
  mul_mem' := by
    intro x y hx hy
    obtain (_ | _) := subsingleton_or_nontrivial R
    · simp
    · simp_all only [Set.mem_ofPred_eq, orderTop_self_sub_one_pos_iff]
      have h1 : x.val.leadingCoeff * y.val.leadingCoeff = 1 := by rw [hx.2, hy.2, mul_one]
      constructor
      · rw [Units.val_mul, orderTop_mul_of_ne_zero (by simp [h1]), hx.1, hy.1, add_zero]
      · rw [Units.val_mul, leadingCoeff_mul_of_ne_zero (h1 ▸ one_ne_zero), h1]
  one_mem' := by simp
  inv_mem' {y} h := by
    suffices 0 < (y.inv - 1).orderTop by exact this
    obtain (_ | _) := subsingleton_or_nontrivial R
    · simp
    · have : 0 < (y.val - 1).orderTop := h
      rw [orderTop_self_sub_one_pos_iff] at this
      have nz : y.val.leadingCoeff * y.inv.leadingCoeff ≠ 0 := by
        rw [this.2, one_mul]
        exact leadingCoeff_ne_zero.mpr (by simp)
      refine y.inv.orderTop_self_sub_one_pos_iff.mpr ⟨?_, ?_⟩
      · simpa [this.1, y.val_inv] using (orderTop_mul_of_ne_zero nz).symm
      · simpa [this.2, y.val_inv] using (leadingCoeff_mul_of_ne_zero nz).symm

@[simp]
theorem mem_orderTopSubOnePos_iff [LinearOrder Γ] [AddCommMonoid Γ] [IsOrderedCancelAddMonoid Γ]
    [CommRing R] (x : R⟦Γ⟧ˣ) :
    x ∈ orderTopSubOnePos Γ R ↔ 0 < (x.val - 1).orderTop := .rfl

end HahnSeries

namespace HahnModule
variable [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]
variable [PartialOrder Γ'] [AddAction Γ Γ'] [IsOrderedCancelVAdd Γ Γ'] [AddCommMonoid V]

private theorem mul_smul' [Semiring R] [Module R V] (x y : R⟦Γ⟧)
    (z : HahnModule Γ' R V) : (x * y) • z = x • (y • z) := by
  ext b
  rw [coeff_smul_left (x.isPWO_support.add y.isPWO_support)
    HahnSeries.support_mul_subset, coeff_smul_right
    (y.isPWO_support.vadd z.toHahnSeries.isPWO_support) support_smul_subset_vadd_support]
  simp only [HahnSeries.coeff_mul, coeff_smul, sum_smul, smul_sum, sum_sigma']
  apply Finset.sum_nbij' (fun ⟨⟨_i, j⟩, ⟨k, l⟩⟩ ↦ ⟨(k, l +ᵥ j), (l, j)⟩)
    (fun ⟨⟨i, _j⟩, ⟨k, l⟩⟩ ↦ ⟨(i + k, l), (i, k)⟩) <;>
    aesop (add safe [Set.vadd_mem_vadd, Set.add_mem_add]) (add simp [add_vadd, mul_smul])

instance instModule [Semiring R] [Module R V] : Module R⟦Γ⟧
    (HahnModule Γ' R V) := {
  (inferInstance : DistribSMul R⟦Γ⟧ (HahnModule Γ' R V)) with
  mul_smul := private mul_smul'
  one_smul := fun _ => one_smul'
  add_smul := fun _ _ _ => add_smul Module.add_smul
  zero_smul := fun _ => zero_smul' }

instance [Zero R] {S : Type*} [Zero S] [SMul R S] [SMulWithZero R V] [SMulWithZero S V]
    [IsScalarTower R S V] : IsScalarTower R S V⟦Γ⟧ where
  smul_assoc r s a := by
    ext
    simp

instance [Semiring R] [Module R V] : IsScalarTower R R⟦Γ⟧ (HahnModule Γ' R V) where
  smul_assoc r x a := by
    rw [← HahnSeries.single_zero_mul_eq_smul, mul_smul', ← single_zero_smul_eq_smul Γ]

instance SMulCommClass [CommSemiring R] [Module R V] :
    SMulCommClass R R⟦Γ⟧ (HahnModule Γ' R V) where
  smul_comm r x y := by
    rw [← single_zero_smul_eq_smul Γ, ← mul_smul', mul_comm, mul_smul', single_zero_smul_eq_smul Γ]

instance instIsTorsionFree {Γ V : Type*} [Ring R] [IsDomain R] [AddCommGroup V] [AddCommMonoid Γ]
    [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ] [Module R V] [Module.IsTorsionFree R V] :
    Module.IsTorsionFree R⟦Γ⟧ (HahnModule Γ R V) :=
  .of_smul_eq_zero fun x y hxy ↦ by
    rw [HahnModule.ext_iff, HahnSeries.ext_iff] at hxy
    contrapose! hxy
    rw [ne_eq, funext_iff, not_forall]
    exact ⟨x.order + y.toHahnSeries.order, by simpa [coeff_smul_order_add_order]⟩

end HahnModule

namespace HahnSeries

section PartialOrder
variable [AddCommMonoid Γ] [PartialOrder Γ] [IsOrderedCancelAddMonoid Γ]

section NonUnitalNonAssocSemiring

variable [NonUnitalNonAssocSemiring R]

@[simp]
theorem single_mul_single {a b : Γ} {r s : R} :
    single a r * single b s = single (a + b) (r * s) := by
  ext x
  by_cases h : x = a + b
  · rw [h, coeff_mul_single_add]
    simp
  · rw [coeff_single_of_ne h, coeff_mul, sum_eq_zero]
    simp_rw [mem_antidiagonal]
    rintro ⟨y, z⟩ ⟨hy, hz, rfl⟩
    rw [eq_of_mem_support_single hy, eq_of_mem_support_single hz] at h
    exact (h rfl).elim

end NonUnitalNonAssocSemiring

section Semiring

variable [Semiring R]

@[simp]
theorem single_pow (a : Γ) (n : ℕ) (r : R) : single a r ^ n = single (n • a) (r ^ n) := by
  induction n with
  | zero => ext; simp
  | succ n IH => rw [pow_succ, pow_succ, IH, single_mul_single, succ_nsmul]

end Semiring

section NonAssocSemiring

variable [NonAssocSemiring R]

/-- `C a` is the constant Hahn Series `a`. `C` is provided as a ring homomorphism. -/
@[simps]
def C : R →+* R⟦Γ⟧ where
  toFun := single 0
  map_zero' := single_eq_zero
  map_one' := rfl
  map_add' x y := by
    ext a
    by_cases h : a = 0 <;> simp [h]
  map_mul' x y := by rw [single_mul_single, zero_add]

theorem C_zero : C (0 : R) = (0 : R⟦Γ⟧) :=
  C.map_zero

theorem C_one : C (1 : R) = (1 : R⟦Γ⟧) :=
  C.map_one

theorem map_C [NonAssocSemiring S] (a : R) (f : R →+* S) :
    ((C a).map f : S⟦Γ⟧) = C (f a) := by
  ext g
  by_cases h : g = 0 <;> simp [h]

theorem C_injective : Function.Injective (C : R → R⟦Γ⟧) := by
  intro r s rs
  rw [HahnSeries.ext_iff, funext_iff] at rs
  have h := rs 0
  rwa [C_apply, coeff_single_same, C_apply, coeff_single_same] at h

theorem C_ne_zero {r : R} (h : r ≠ 0) : (C r : R⟦Γ⟧) ≠ 0 :=
  C_injective.ne_iff' C_zero |>.mpr h

theorem order_C {r : R} : order (C r : R⟦Γ⟧) = 0 := by
  by_cases h : r = 0
  · rw [h, C_zero, order_zero]
  · exact order_single h

end NonAssocSemiring

section Semiring

variable [Semiring R]

theorem C_mul_eq_smul {r : R} {x : R⟦Γ⟧} : C r * x = r • x :=
  single_zero_mul_eq_smul

end Semiring

section Domain

variable {Γ' : Type*} [AddCommMonoid Γ'] [PartialOrder Γ'] [IsOrderedCancelAddMonoid Γ']

theorem embDomain_mul [NonUnitalNonAssocSemiring R] (f : Γ ↪o Γ')
    (hf : ∀ x y, f (x + y) = f x + f y) (x y : R⟦Γ⟧) :
    embDomain f (x * y) = embDomain f x * embDomain f y := by
  ext g
  by_cases hg : g ∈ Set.range f
  · obtain ⟨g, rfl⟩ := hg
    simp only [coeff_mul, embDomain_coeff]
    trans
      ∑ ij ∈
        (antidiagonal x.isPWO_support y.isPWO_support g).map
          (f.toEmbedding.prodMap f.toEmbedding),
        (embDomain f x).coeff ij.1 * (embDomain f y).coeff ij.2
    · simp
    apply sum_subset
    · rintro ⟨i, j⟩ hij
      simp only [mem_map, mem_antidiagonal,
        Function.Embedding.coe_prodMap, mem_support, Prod.exists] at hij
      obtain ⟨i, j, ⟨hx, hy, rfl⟩, rfl, rfl⟩ := hij
      simp [hx, hy, hf]
    · rintro ⟨_, _⟩ h1 h2
      contrapose! h2
      obtain ⟨i, -, rfl⟩ := support_embDomain_subset (ne_zero_and_ne_zero_of_mul h2).1
      obtain ⟨j, -, rfl⟩ := support_embDomain_subset (ne_zero_and_ne_zero_of_mul h2).2
      simp only [mem_map, mem_antidiagonal,
        Function.Embedding.coe_prodMap, mem_support, Prod.exists]
      simp only [mem_antidiagonal, embDomain_coeff, mem_support, ← hf,
        OrderEmbedding.eq_iff_eq] at h1
      exact ⟨i, j, h1, rfl⟩
  · rw [embDomain_of_notMem_range hg, eq_comm]
    contrapose! hg
    obtain ⟨_, hi, _, hj, rfl⟩ := support_mul_subset ((mem_support _ _).2 hg)
    obtain ⟨i, -, rfl⟩ := support_embDomain_subset hi
    obtain ⟨j, -, rfl⟩ := support_embDomain_subset hj
    exact ⟨i + j, hf i j⟩

omit [IsOrderedCancelAddMonoid Γ] [IsOrderedCancelAddMonoid Γ'] in
theorem embDomain_one [NonAssocSemiring R] (f : Γ ↪o Γ') (hf : f 0 = 0) :
    embDomain f (1 : R⟦Γ⟧) = (1 : R⟦Γ'⟧) :=
  embDomain_single.trans <| hf.symm ▸ rfl

/-- Extending the domain of Hahn series is a ring homomorphism. -/
@[simps]
def embDomainRingHom [NonAssocSemiring R] (f : Γ →+ Γ') (hfi : Function.Injective f)
    (hf : ∀ g g' : Γ, f g ≤ f g' ↔ g ≤ g') : R⟦Γ⟧ →+* R⟦Γ'⟧ where
  toFun := embDomain ⟨⟨f, hfi⟩, hf _ _⟩
  map_one' := embDomain_one _ f.map_zero
  map_mul' := embDomain_mul _ f.map_add
  map_zero' := embDomain_zero
  map_add' := embDomain_add _

theorem embDomainRingHom_C [NonAssocSemiring R] {f : Γ →+ Γ'} {hfi : Function.Injective f}
    {hf : ∀ g g' : Γ, f g ≤ f g' ↔ g ≤ g'} {r : R} : embDomainRingHom f hfi hf (C r) = C r :=
  embDomain_single.trans (by simp)

end Domain

section Algebra

variable [CommSemiring R] {A : Type*} [Semiring A] [Algebra R A]

instance : Algebra R A⟦Γ⟧ where
  algebraMap := C.comp (algebraMap R A)
  smul_def' r x := by
    ext
    simp
  commutes' r x := by
    ext
    simp only [coeff_smul, single_zero_mul_eq_smul, RingHom.coe_comp, C_apply,
      Function.comp_apply, algebraMap_smul, coeff_mul_single_zero]
    rw [← Algebra.commutes, Algebra.smul_def]

theorem C_eq_algebraMap : C = algebraMap R R⟦Γ⟧ :=
  rfl

theorem algebraMap_apply {r : R} : algebraMap R A⟦Γ⟧ r = C (algebraMap R A r) :=
  rfl

instance [Nontrivial Γ] [Nontrivial R] : Nontrivial (Subalgebra R R⟦Γ⟧) :=
  ⟨⟨⊥, ⊤, by
      rw [Ne, SetLike.ext_iff, not_forall]
      obtain ⟨a, ha⟩ := exists_ne (0 : Γ)
      refine ⟨single a 1, ?_⟩
      simp only [Algebra.mem_bot, not_exists, Set.mem_range, iff_true, Algebra.mem_top]
      intro x
      rw [HahnSeries.ext_iff, funext_iff, not_forall]
      refine ⟨a, ?_⟩
      rw [coeff_single_same, algebraMap_apply, C_apply, coeff_single_of_ne ha]
      exact zero_ne_one⟩⟩

section Domain

variable {Γ' : Type*} [AddCommMonoid Γ'] [PartialOrder Γ'] [IsOrderedCancelAddMonoid Γ']

/-- Extending the domain of Hahn series is an algebra homomorphism. -/
@[simps!]
def embDomainAlgHom (f : Γ →+ Γ') (hfi : Function.Injective f)
    (hf : ∀ g g' : Γ, f g ≤ f g' ↔ g ≤ g') : A⟦Γ⟧ →ₐ[R] A⟦Γ'⟧ :=
  { embDomainRingHom f hfi hf with commutes' := fun _ => embDomainRingHom_C (hf := hf) }

end Domain

end Algebra
end PartialOrder

variable [AddCommMonoid Γ] [LinearOrder Γ] [IsOrderedCancelAddMonoid Γ]

section NonUnitalNonAssocSemiring
variable [NonUnitalNonAssocSemiring R]

instance [IsCancelAdd R] [IsCancelMulZero R] : IsCancelMulZero R⟦Γ⟧ where
  -- TODO: This proof is painful because `coeff_mul` isn't stated in terms of `Finsupp.sum`.
  mul_left_cancel_of_ne_zero {x} hx y z hyz := by
    let : AddCancelCommMonoid R := ⟨⟩
    contrapose! hyz
    simp only [ne_eq, ← coeff_inj, funext_iff, not_forall] at ⊢ hyz
    have : Set.IsWF {a | y.coeff a ≠ z.coeff a} :=
      .mono (y.isWF_support.union z.isWF_support) (by intro; simp; grind)
    let a : Γ := this.min hyz
    have ha : y.coeff a ≠ z.coeff a := this.min_mem hyz
    refine ⟨x.order + a, ?_⟩
    rwa [coeff_mul, coeff_mul, sum_subset subset_union_left,
      sum_subset (s₁ := antidiagonal _ _ _) subset_union_right,
      sum_eq_sum_iff_single (i := (x.order, a)), mul_right_inj' (coeff_order_eq_zero.not.2 hx)]
    · simp [hx]
      grind
    · simp +contextual only [mem_union, mem_antidiagonal, mul_eq_mul_left_iff, Prod.mk.injEq,
        ne_eq, ← and_or_left, ← or_and_right, or_false, and_imp, Prod.forall, mem_support, not_and]
      rintro b c hxb - hbc hbc'
      contrapose! hbc'
      rwa [eq_comm, eq_comm (a := c), ← add_eq_add_iff_eq_and_eq (order_le_of_coeff_ne_zero hxb)
        (Set.IsWF.min_le this hyz hbc'), eq_comm]
    · simp +contextual [← and_or_left, ← or_and_right]
    · simp +contextual [← and_or_left, ← or_and_right]
  mul_right_cancel_of_ne_zero {x} hx y z hyz := by
    let : AddCancelCommMonoid R := ⟨⟩
    contrapose! hyz
    simp only [ne_eq, ← coeff_inj, funext_iff, not_forall] at ⊢ hyz
    have : Set.IsWF {a | y.coeff a ≠ z.coeff a} :=
      .mono (y.isWF_support.union z.isWF_support) (by intro; simp; grind)
    let a : Γ := this.min hyz
    have ha : y.coeff a ≠ z.coeff a := this.min_mem hyz
    refine ⟨a + x.order, ?_⟩
    rwa [coeff_mul, coeff_mul, sum_subset subset_union_left,
      sum_subset (s₁ := antidiagonal _ _ _) subset_union_right,
      sum_eq_sum_iff_single (i := (a, x.order)), mul_left_inj' (coeff_order_eq_zero.not.2 hx)]
    · simp [hx]
      grind
    · simp +contextual only [mem_union, mem_antidiagonal, mul_eq_mul_right_iff, Prod.mk.injEq,
        ne_eq, ← or_and_right, or_false, and_imp, Prod.forall, mem_support, not_and]
      rintro b c - hxb hbc hbc'
      contrapose! hbc'
      rwa [eq_comm, eq_comm (a := c), ← add_eq_add_iff_eq_and_eq
        (Set.IsWF.min_le this hyz ((Set.mem_ofPred (p := fun a => y.coeff a ≠ z.coeff a)).mpr hbc'))
        (order_le_of_coeff_ne_zero hxb), eq_comm]
    · simp +contextual [← or_and_right]
    · simp +contextual [← or_and_right]

variable [NoZeroDivisors R] {x y : R⟦Γ⟧}

instance : NoZeroDivisors R⟦Γ⟧ where
  eq_zero_or_eq_zero_of_mul_eq_zero {x y} hxy := by
    contrapose! hxy
    simp only [ne_eq, HahnSeries.ext_iff, funext_iff, not_forall]
    exact ⟨x.order + y.order, by simpa [coeff_mul_order_add_order]⟩

@[simp]
lemma order_mul (hx : x ≠ 0) (hy : y ≠ 0) : (x * y).order = x.order + y.order := by
  apply le_antisymm
  · apply order_le_of_coeff_ne_zero
    simp [coeff_mul_order_add_order x y, *]
  · rw [order_of_ne hx, order_of_ne hy, order_of_ne (mul_ne_zero hx hy), ← Set.IsWF.min_add]
    exact Set.IsWF.min_le_min_of_subset support_mul_subset

end NonUnitalNonAssocSemiring

section Semiring
variable [Semiring R]

@[simp] lemma order_pow [NoZeroDivisors R] (x : R⟦Γ⟧) : ∀ n, (x ^ n).order = n • x.order
  | 0 => by simp
  | n + 1 => by
    obtain rfl | hx := eq_or_ne x 0 <;> simp [pow_succ, succ_nsmul, order_pow, pow_ne_zero, *]

instance [IsCancelAdd R] [IsDomain R] : IsDomain R⟦Γ⟧ where

end Semiring
end HahnSeries
