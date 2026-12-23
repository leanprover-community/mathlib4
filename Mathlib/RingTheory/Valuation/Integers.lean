/-
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau
-/
module

public import Mathlib.RingTheory.Valuation.Basic

/-!
# Ring of integers under a given valuation

The elements with valuation less than or equal to 1.

`Valuation.IsIntegers v O` is the characteristic predicate of `v.integer`: it says that
`algebraMap O R` is injective with range `v.integer`.

-/

@[expose] public section

open Set

universe u v w

namespace Valuation

section Ring

variable {R : Type u} {Γ₀ : Type v} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation R Γ₀)

/-- The ring of integers under a given valuation is the subring of elements with valuation ≤ 1. -/
def integer : Subring R where
  carrier := { x | v x ≤ 1 }
  one_mem' := le_of_eq v.map_one
  mul_mem' {x y} hx hy := by simp only [Set.mem_ofPred_eq, map_mul, mul_le_one hx hy]
  zero_mem' := by simp
  add_mem' {x y} hx hy := le_trans (v.map_add x y) (max_le hx hy)
  neg_mem' {x} hx := by simp only [Set.mem_ofPred_eq] at hx; simpa only [Set.mem_ofPred_eq, map_neg]

lemma mem_integer_iff (r : R) : r ∈ v.integer ↔ v r ≤ 1 := by rfl

end Ring

section CommRing

variable {R : Type u} {Γ₀ : Type v} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation R Γ₀)
variable (O : Type w) [CommRing O] [Algebra O R]

/-- Given a valuation `v : R → Γ₀` and an `O`-algebra `R`, we say that `O` is the integers of `v`
if `algebraMap O R` is injective, and its range is exactly `v.integer`. -/
structure IsIntegers : Prop where
  hom_inj : Function.Injective (algebraMap O R)
  map_le_one : ∀ x, v (algebraMap O R x) ≤ 1
  exists_of_le_one : ∀ ⦃r⦄, v r ≤ 1 → ∃ x, algebraMap O R x = r

@[deprecated (since := "2026-12-17")]
alias Integers := IsIntegers

-- typeclass shortcut
instance : Algebra v.integer R :=
  inferInstance

theorem integer.isIntegers : v.IsIntegers v.integer :=
  { hom_inj := Subtype.coe_injective
    map_le_one := fun r => r.property
    exists_of_le_one := fun r hr => ⟨⟨r, hr⟩, rfl⟩ }

@[deprecated (since := "2026-12-17")]
alias integer.integers := integer.isIntegers

namespace IsIntegers

variable {v O}

@[deprecated IsIntegers.hom_inj +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.hom_inj (hv : Integers v O) :
    Function.Injective (algebraMap O R) :=
  IsIntegers.hom_inj hv

@[deprecated IsIntegers.map_le_one +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.map_le_one (hv : Integers v O) (x : O) :
    v (algebraMap O R x) ≤ 1 :=
  IsIntegers.map_le_one hv x

@[deprecated IsIntegers.exists_of_le_one +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.exists_of_le_one (hv : Integers v O) ⦃r : R⦄ (h : v r ≤ 1) :
    ∃ x, algebraMap O R x = r :=
  IsIntegers.exists_of_le_one hv h

theorem one_of_isUnit' {x : O} (hx : IsUnit x) (H : ∀ x, v (algebraMap O R x) ≤ 1) :
    v (algebraMap O R x) = 1 :=
  let ⟨u, hu⟩ := hx
  le_antisymm (H _) <| by
    grw [← v.map_one, ← (algebraMap O R).map_one, ← u.mul_inv, ← mul_one (v (algebraMap O R x)), hu,
      (algebraMap O R).map_mul, v.map_mul, H (u⁻¹ : Units O)]

@[deprecated (since := "2026-12-17")]
alias _root_.Valuation.Integers.one_of_isUnit' := one_of_isUnit'

theorem one_of_isUnit (hv : IsIntegers v O) {x : O} (hx : IsUnit x) : v (algebraMap O R x) = 1 :=
  one_of_isUnit' hx hv.map_le_one

@[deprecated IsIntegers.one_of_isUnit +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.one_of_isUnit (hv : Integers v O) {x : O} (hx : IsUnit x) :
    v (algebraMap O R x) = 1 :=
  IsIntegers.one_of_isUnit hv hx

/--
Let `O` be the integers of the valuation `v` on some commutative ring `R`. For every element `x` in
`O`, `x` is a unit in `O` if and only if the image of `x` in `R` is a unit and has valuation 1.
-/
theorem isUnit_of_one (hv : IsIntegers v O) {x : O} (hx : IsUnit (algebraMap O R x))
    (hvx : v (algebraMap O R x) = 1) : IsUnit x :=
  let ⟨u, hu⟩ := hx
  have h1 : v u ≤ 1 := hu.symm ▸ hv.map_le_one x
  have h2 : v (u⁻¹ : Rˣ) ≤ 1 := by
    rw [← one_mul (v _), ← hvx, ← v.map_mul, ← hu, u.mul_inv, hu, hvx, v.map_one]
  let ⟨r1, hr1⟩ := hv.exists_of_le_one h1
  let ⟨r2, hr2⟩ := hv.exists_of_le_one h2
  ⟨⟨r1, r2, hv.hom_inj <| by rw [map_mul, map_one, hr1, hr2, Units.mul_inv],
      hv.hom_inj <| by rw [map_mul, map_one, hr1, hr2, Units.inv_mul]⟩,
    hv.hom_inj <| hr1.trans hu⟩

@[deprecated IsIntegers.isUnit_of_one +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.isUnit_of_one (hv : Integers v O) {x : O}
    (hx : IsUnit (algebraMap O R x)) (hvx : v (algebraMap O R x) = 1) : IsUnit x :=
  IsIntegers.isUnit_of_one hv hx hvx

theorem smul_le (hv : IsIntegers v O) {x : O} {r : R} : v (x • r) ≤ v r := by
  rw [Algebra.smul_def, map_mul]
  exact mul_le_of_le_one_of_le (hv.map_le_one x) le_rfl

theorem le_of_dvd (hv : IsIntegers v O) {x y : O} (h : x ∣ y) :
    v (algebraMap O R y) ≤ v (algebraMap O R x) := by
  obtain ⟨z, rfl⟩ := h
  grw [← mul_one (v (algebraMap O R x)), map_mul, v.map_mul, hv.map_le_one z]

@[deprecated IsIntegers.le_of_dvd +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.le_of_dvd (hv : Integers v O) {x y : O} (h : x ∣ y) :
    v (algebraMap O R y) ≤ v (algebraMap O R x) :=
  IsIntegers.le_of_dvd hv h

lemma nontrivial_iff (hv : v.IsIntegers O) : Nontrivial O ↔ Nontrivial R := by
  constructor <;> intro h
  · exact hv.hom_inj.nontrivial
  · obtain ⟨o0, ho0⟩ := hv.exists_of_le_one (r := 0) (by simp)
    obtain ⟨o1, ho1⟩ := hv.exists_of_le_one (r := 1) (by simp)
    refine ⟨o0, o1, ?_⟩
    rintro rfl
    simp [ho1] at ho0

@[deprecated IsIntegers.nontrivial_iff +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.nontrivial_iff (hv : Integers v O) :
    Nontrivial O ↔ Nontrivial R :=
  IsIntegers.nontrivial_iff hv

end IsIntegers

theorem IsTrivialOn.of_le_one {k : Type*} [Field k] [Algebra k R] (v : Valuation R Γ₀)
    (hle : ∀ (x : k), v (algebraMap k R x) ≤ 1) : v.IsTrivialOn k where
  eq_one a ha := Valuation.IsIntegers.one_of_isUnit' (IsUnit.mk0 a ha) hle

lemma integers_nontrivial (v : Valuation R Γ₀) :
    Nontrivial v.integer ↔ Nontrivial R :=
  (Valuation.integer.isIntegers v).nontrivial_iff

end CommRing

section Field

variable {F : Type u} {Γ₀ : Type v} [Field F] [LinearOrderedCommGroupWithZero Γ₀]
variable {v : Valuation F Γ₀} {O : Type w} [CommRing O] [Algebra O F]

namespace IsIntegers

theorem dvd_of_le (hv : IsIntegers v O) {x y : O}
    (h : v (algebraMap O F x) ≤ v (algebraMap O F y)) : y ∣ x :=
  by_cases
    (fun hy : algebraMap O F y = 0 =>
      have hx : x = 0 :=
        hv.hom_inj <|
          (algebraMap O F).map_zero.symm ▸ (v.zero_iff.1 <| eq_zero_of_nonpos (v.map_zero ▸ hy ▸ h))
      hx.symm ▸ dvd_zero y)
    fun hy : algebraMap O F y ≠ 0 =>
    have : v ((algebraMap O F y)⁻¹ * algebraMap O F x) ≤ 1 := by
      grw [← v.map_one, ← inv_mul_cancel₀ hy, v.map_mul, v.map_mul, h]
    let ⟨z, hz⟩ := hv.exists_of_le_one this
    ⟨z, hv.hom_inj <|
      ((algebraMap O F).map_mul y z).symm ▸ hz.symm ▸ (mul_inv_cancel_left₀ hy _).symm⟩

@[deprecated IsIntegers.dvd_of_le +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.dvd_of_le (hv : Integers v O) {x y : O}
    (h : v (algebraMap O F x) ≤ v (algebraMap O F y)) : y ∣ x :=
  IsIntegers.dvd_of_le hv h

theorem dvd_iff_le (hv : IsIntegers v O) {x y : O} :
    x ∣ y ↔ v (algebraMap O F y) ≤ v (algebraMap O F x) :=
  ⟨hv.le_of_dvd, hv.dvd_of_le⟩

@[deprecated IsIntegers.dvd_iff_le +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.dvd_iff_le (hv : Integers v O) {x y : O} :
    x ∣ y ↔ v (algebraMap O F y) ≤ v (algebraMap O F x) :=
  IsIntegers.dvd_iff_le hv

theorem le_iff_dvd (hv : IsIntegers v O) {x y : O} :
    v (algebraMap O F x) ≤ v (algebraMap O F y) ↔ y ∣ x :=
  ⟨hv.dvd_of_le, hv.le_of_dvd⟩

@[deprecated IsIntegers.le_iff_dvd +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.le_iff_dvd (hv : Integers v O) {x y : O} :
    v (algebraMap O F x) ≤ v (algebraMap O F y) ↔ y ∣ x :=
  IsIntegers.le_iff_dvd hv

/--
This is the special case of `Valuation.IsIntegers.isUnit_of_one` when the valuation is defined
over a field. Let `v` be a valuation on some field `F` and `O` be its integers. For every element
`x` in `O`, `x` is a unit in `O` if and only if the image of `x` in `F` has valuation 1.
-/
theorem isUnit_of_one' (hv : IsIntegers v O) {x : O} (hvx : v (algebraMap O F x) = 1) :
    IsUnit x := by
  refine isUnit_of_one hv (IsUnit.mk0 _ ?_) hvx
  simp only [← v.ne_zero_iff, hvx, ne_eq, one_ne_zero, not_false_eq_true]

@[deprecated IsIntegers.isUnit_of_one' +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.isUnit_of_one' (hv : Integers v O) {x : O}
    (hvx : v (algebraMap O F x) = 1) : IsUnit x :=
  IsIntegers.isUnit_of_one' hv hvx

lemma isUnit_iff_valuation_eq_one (hv : IsIntegers v O) {x : O} :
    IsUnit x ↔ v (algebraMap O F x) = 1 :=
  ⟨hv.one_of_isUnit, hv.isUnit_of_one'⟩

@[deprecated IsIntegers.isUnit_iff_valuation_eq_one +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.isUnit_iff_valuation_eq_one (hv : Integers v O) {x : O} :
    IsUnit x ↔ v (algebraMap O F x) = 1 :=
  IsIntegers.isUnit_iff_valuation_eq_one hv

lemma valuation_irreducible_lt_one (hv : IsIntegers v O) {ϖ : O} (h : Irreducible ϖ) :
    v (algebraMap O F ϖ) < 1 :=
  lt_of_le_of_ne (hv.map_le_one ϖ) (mt hv.isUnit_iff_valuation_eq_one.mpr h.not_isUnit)

@[deprecated IsIntegers.valuation_irreducible_lt_one +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.valuation_irreducible_lt_one (hv : Integers v O) {ϖ : O}
    (h : Irreducible ϖ) : v (algebraMap O F ϖ) < 1 :=
  IsIntegers.valuation_irreducible_lt_one hv h

lemma valuation_unit (hv : IsIntegers v O) (x : Oˣ) :
    v (algebraMap O F x) = 1 := by
  simp [← hv.isUnit_iff_valuation_eq_one]

@[deprecated IsIntegers.valuation_unit +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.valuation_unit (hv : Integers v O) (x : Oˣ) :
    v (algebraMap O F x) = 1 :=
  IsIntegers.valuation_unit hv x

lemma valuation_pos_iff_ne_zero (hv : IsIntegers v O) {x : O} :
    0 < v (algebraMap O F x) ↔ x ≠ 0 := by
  rw [← not_le]
  refine not_congr ?_
  simp [map_eq_zero_iff _ hv.hom_inj]

@[deprecated IsIntegers.valuation_pos_iff_ne_zero +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.valuation_pos_iff_ne_zero (hv : Integers v O) {x : O} :
    0 < v (algebraMap O F x) ↔ x ≠ 0 :=
  IsIntegers.valuation_pos_iff_ne_zero hv

lemma valuation_irreducible_pos (hv : IsIntegers v O) {ϖ : O} (h : Irreducible ϖ) :
    0 < v (algebraMap O F ϖ) :=
  hv.valuation_pos_iff_ne_zero.mpr h.ne_zero

@[deprecated IsIntegers.valuation_irreducible_pos +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.valuation_irreducible_pos (hv : Integers v O) {ϖ : O}
    (h : Irreducible ϖ) : 0 < v (algebraMap O F ϖ) :=
  IsIntegers.valuation_irreducible_pos hv h

theorem dvdNotUnit_iff_lt (hv : IsIntegers v O) {x y : O} :
    DvdNotUnit x y ↔ v (algebraMap O F y) < v (algebraMap O F x) := by
  rw [lt_iff_le_not_ge, hv.le_iff_dvd, hv.le_iff_dvd]
  refine ⟨?_, And.elim dvdNotUnit_of_dvd_of_not_dvd⟩
  rintro ⟨hx0, d, hdu, rfl⟩
  refine ⟨⟨d, rfl⟩, ?_⟩
  rw [hv.isUnit_iff_valuation_eq_one, ← ne_eq, ne_iff_lt_iff_le.mpr (hv.map_le_one d)] at hdu
  rw [dvd_iff_le hv]
  simp only [map_mul, not_le]
  contrapose! hdu
  refine one_le_of_le_mul_left₀ ?_ hdu
  simp [hv.valuation_pos_iff_ne_zero, hx0]

@[deprecated IsIntegers.dvdNotUnit_iff_lt +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.dvdNotUnit_iff_lt (hv : Integers v O) {x y : O} :
    DvdNotUnit x y ↔ v (algebraMap O F y) < v (algebraMap O F x) :=
  IsIntegers.dvdNotUnit_iff_lt hv

theorem eq_algebraMap_or_inv_eq_algebraMap (hv : IsIntegers v O) (x : F) :
    ∃ a : O, x = algebraMap O F a ∨ x⁻¹ = algebraMap O F a := by
  rcases val_le_one_or_val_inv_le_one v x with h | h <;>
  obtain ⟨a, ha⟩ := exists_of_le_one hv h
  exacts [⟨a, Or.inl ha.symm⟩, ⟨a, Or.inr ha.symm⟩]

@[deprecated IsIntegers.eq_algebraMap_or_inv_eq_algebraMap +typeChanged (since := "2026-12-17")]
theorem _root_.Valuation.Integers.eq_algebraMap_or_inv_eq_algebraMap (hv : Integers v O)
    (x : F) : ∃ a : O, x = algebraMap O F a ∨ x⁻¹ = algebraMap O F a :=
  IsIntegers.eq_algebraMap_or_inv_eq_algebraMap hv x

lemma coe_span_singleton_eq_setOfPred_le_v_algebraMap (hv : IsIntegers v O) (x : O) :
    (Ideal.span {x} : Set O) = {y : O | v (algebraMap O F y) ≤ v (algebraMap O F x)} := by
  rcases eq_or_ne x 0 with rfl | hx
  · simp [Set.singleton_zero, map_eq_zero_iff _ hv.hom_inj]
  ext
  simp [SetLike.mem_coe, Ideal.mem_span_singleton, hv.dvd_iff_le]

@[deprecated IsIntegers.coe_span_singleton_eq_setOfPred_le_v_algebraMap +typeChanged
  (since := "2026-12-17")]
lemma _root_.Valuation.Integers.coe_span_singleton_eq_setOfPred_le_v_algebraMap
    (hv : Integers v O) (x : O) :
    (Ideal.span {x} : Set O) = {y : O | v (algebraMap O F y) ≤ v (algebraMap O F x)} :=
  IsIntegers.coe_span_singleton_eq_setOfPred_le_v_algebraMap hv x

@[deprecated IsIntegers.coe_span_singleton_eq_setOfPred_le_v_algebraMap +typeChanged
  (since := "2026-07-09")]
alias _root_.Valuation.Integers.coe_span_singleton_eq_setOf_le_v_algebraMap :=
  Integers.coe_span_singleton_eq_setOfPred_le_v_algebraMap

lemma bijective_algebraMap_of_subsingleton_units_mrange (hv : IsIntegers v O)
    [Subsingleton (MonoidHom.mrange v)ˣ] :
    Function.Bijective (algebraMap O F) := by
  refine ⟨hv.hom_inj, fun x ↦ hv.exists_of_le_one ?_⟩
  rcases eq_or_ne x 0 with rfl | hx
  · simp
  · exact congr($(Subsingleton.elim (α := (MonoidHom.mrange v)ˣ)
      ((isUnit_iff_ne_zero.mpr hx).unit.map v.toMonoidHom.mrangeRestrict) 1).val).le

@[deprecated IsIntegers.bijective_algebraMap_of_subsingleton_units_mrange +typeChanged
  (since := "2026-12-17")]
lemma _root_.Valuation.Integers.bijective_algebraMap_of_subsingleton_units_mrange
    (hv : Integers v O) [Subsingleton (MonoidHom.mrange v)ˣ] :
    Function.Bijective (algebraMap O F) :=
  IsIntegers.bijective_algebraMap_of_subsingleton_units_mrange hv

lemma isPrincipal_iff_exists_isGreatest (hv : IsIntegers v O) {I : Ideal O} :
    I.IsPrincipal ↔ ∃ x, IsGreatest (v ∘ algebraMap O F '' I) x := by
  constructor <;> rintro ⟨x, hx⟩
  · refine ⟨(v ∘ algebraMap O F) x, ?_, ?_⟩
    · refine Set.mem_image_of_mem _ ?_
      simp [hx]
    · intro y hy
      simp only [Function.comp_apply, hx, Ideal.submodule_span_eq, Set.mem_image,
        SetLike.mem_coe, Ideal.mem_span_singleton] at hy
      obtain ⟨y, hy, rfl⟩ := hy
      exact le_of_dvd hv hy
  · obtain ⟨a, ha, rfl⟩ : ∃ a ∈ I, (v ∘ algebraMap O F) a = x := by simpa using hx.left
    refine ⟨a, ?_⟩
    ext b
    simp only [Ideal.submodule_span_eq, Ideal.mem_span_singleton]
    exact ⟨fun hb ↦ dvd_of_le hv (hx.2 <| mem_image_of_mem _ hb), fun hb ↦ I.mem_of_dvd hb ha⟩

@[deprecated IsIntegers.isPrincipal_iff_exists_isGreatest +typeChanged (since := "2026-12-17")]
lemma _root_.Valuation.Integers.isPrincipal_iff_exists_isGreatest (hv : Integers v O)
    {I : Ideal O} : I.IsPrincipal ↔ ∃ x, IsGreatest (v ∘ algebraMap O F '' I) x :=
  IsIntegers.isPrincipal_iff_exists_isGreatest hv

lemma isPrincipal_iff_exists_eq_setOfPred_valuation_le (hv : IsIntegers v O) {I : Ideal O} :
    I.IsPrincipal ↔ ∃ x, (I : Set O) = {y | v (algebraMap O F y) ≤ v (algebraMap O F x)} := by
  rw [isPrincipal_iff_exists_isGreatest hv]
  constructor <;> rintro ⟨x, hx⟩
  · obtain ⟨a, ha, rfl⟩ : ∃ a ∈ I, (v ∘ algebraMap O F) a = x := by simpa using hx.left
    refine ⟨a, ?_⟩
    ext b
    simp only [SetLike.mem_coe, mem_ofPred_eq]
    constructor <;> intro h
    · exact hx.right (Set.mem_image_of_mem _ h)
    · rw [le_iff_dvd hv] at h
      exact Ideal.mem_of_dvd I h ha
  · refine ⟨v (algebraMap O F x), Set.mem_image_of_mem _ ?_, ?_⟩
    · simp [hx]
    · simp [hx, mem_upperBounds]

@[deprecated IsIntegers.isPrincipal_iff_exists_eq_setOfPred_valuation_le +typeChanged
  (since := "2026-12-17")]
lemma _root_.Valuation.Integers.isPrincipal_iff_exists_eq_setOfPred_valuation_le
    (hv : Integers v O) {I : Ideal O} :
    I.IsPrincipal ↔ ∃ x, (I : Set O) = {y | v (algebraMap O F y) ≤ v (algebraMap O F x)} :=
  IsIntegers.isPrincipal_iff_exists_eq_setOfPred_valuation_le hv

@[deprecated IsIntegers.isPrincipal_iff_exists_eq_setOfPred_valuation_le +typeChanged
  (since := "2026-07-09")]
alias _root_.Valuation.Integers.isPrincipal_iff_exists_eq_setOf_valuation_le :=
  Integers.isPrincipal_iff_exists_eq_setOfPred_valuation_le

lemma not_denselyOrdered_of_isPrincipalIdealRing [IsPrincipalIdealRing O] (hv : IsIntegers v O) :
    ¬ DenselyOrdered (range v) := by
  intro H
  -- nonunits as an ideal isn't defined here, nor shown to be equivalent to `v x < 1`
  set I : Ideal O := {
    carrier := v ∘ algebraMap O F ⁻¹' Iio (1 : Γ₀)
    add_mem' := fun {a b} ha hb ↦ by simpa using map_add_lt v ha hb
    zero_mem' := by simp
    smul_mem' := by
      intro c x
      simp only [mem_preimage, Function.comp_apply, mem_Iio, smul_eq_mul, map_mul]
      intro hx
      exact Right.mul_lt_one_of_le_of_lt (hv.map_le_one c) hx
  }
  obtain ⟨x, hx₁, hx⟩ :
    ∃ x, v (algebraMap O F x) < 1 ∧
      v (algebraMap O F x) ∈ upperBounds (Iio 1 ∩ range (v ∘ algebraMap O F)) := by
    simpa [I, IsGreatest, hv.isPrincipal_iff_exists_isGreatest, ← image_preimage_eq_inter_range]
      using IsPrincipalIdealRing.principal I
  obtain ⟨y, hy, hy₁⟩ : ∃ y, v (algebraMap O F x) < v y ∧ v y < 1 := by
    obtain ⟨y, hy1, ⟨⟨y, rfl⟩, hy2⟩⟩ := by
      simpa only [Subtype.exists, Subtype.mk_lt_mk, mem_range, exists_and_left] using
        H.dense ⟨v (algebraMap O F x), mem_range_self _⟩ ⟨1, 1, v.map_one⟩ hx₁
    use y, hy1
    rwa [← (Subtype.val_strictMono _).lt_iff_lt] at hy2
  obtain ⟨z, rfl⟩ := hv.exists_of_le_one hy₁.le
  exact hy.not_ge <| hx ⟨hy₁, mem_range_self _⟩

@[deprecated IsIntegers.not_denselyOrdered_of_isPrincipalIdealRing +typeChanged
  (since := "2026-12-17")]
lemma _root_.Valuation.Integers.not_denselyOrdered_of_isPrincipalIdealRing
    [IsPrincipalIdealRing O] (hv : Integers v O) : ¬ DenselyOrdered (range v) :=
  IsIntegers.not_denselyOrdered_of_isPrincipalIdealRing hv

end IsIntegers

open IsIntegers in
theorem Integer.not_isUnit_iff_valuation_lt_one {x : v.integer} : ¬IsUnit x ↔ v x < 1 := by
  rw [← not_le, not_iff_not, isUnit_iff_valuation_eq_one (F := F) (Γ₀ := Γ₀),
    le_antisymm_iff]
  exacts [and_iff_right x.property, integer.isIntegers v]

namespace integer

lemma v_irreducible_lt_one {ϖ : v.integer} (h : Irreducible ϖ) :
    v ϖ < 1 :=
  (Valuation.integer.isIntegers v).valuation_irreducible_lt_one h

lemma v_irreducible_pos {ϖ : v.integer} (h : Irreducible ϖ) : 0 < v ϖ :=
  (Valuation.integer.isIntegers v).valuation_irreducible_pos h

lemma coe_span_singleton_eq_setOfPred_le_v_coe (x : v.integer) :
    (Ideal.span {x} : Set v.integer) = {y : v.integer | v y ≤ v x} :=
  (Valuation.integer.isIntegers v).coe_span_singleton_eq_setOfPred_le_v_algebraMap x

@[deprecated (since := "2026-07-09")]
alias coe_span_singleton_eq_setOf_le_v_coe := coe_span_singleton_eq_setOfPred_le_v_coe

end integer

end Field

section SMul

variable {R O Γ₀ : Type*} [Ring R] [Semiring O] [Module O R] [LinearOrderedCommGroupWithZero Γ₀]
  (v : Valuation R Γ₀) (h : ∀ (o : O) (x : R), v (o • x) ≤ v x)

/-- The closed ball of radius `γ` around `0`, as an `O`-submodule of `R`, for any ring `O` acting
on `R` without increasing the valuation. -/
def leSubmoduleOfSMulLe (γ : Γ₀) : Submodule O R where
  __ := leAddSubgroup v γ
  smul_mem' o x hx := (h o x).trans hx

/-- The open ball of radius `γ` around `0`, as an `O`-submodule of `R`, for any ring `O` acting
on `R` without increasing the valuation. -/
def ltSubmoduleOfSMulLe (γ : Γ₀ˣ) : Submodule O R where
  __ := ltAddSubgroup v γ
  smul_mem' o x hx := (h o x).trans_lt hx

lemma leSubmoduleOfSMulLe_monotone : Monotone (leSubmoduleOfSMulLe v h) :=
  leAddSubgroup_monotone v

lemma ltSubmoduleOfSMulLe_monotone : Monotone (ltSubmoduleOfSMulLe v h) :=
  ltAddSubgroup_monotone v

lemma ltSubmoduleOfSMulLe_le_leSubmoduleOfSMulLe (γ : Γ₀ˣ) :
    ltSubmoduleOfSMulLe v h γ ≤ leSubmoduleOfSMulLe v h γ :=
  ltAddSubgroup_le_leAddSubgroup v γ

variable {v} in
@[simp]
lemma mem_leSubmoduleOfSMulLe_iff {γ : Γ₀} {x : R} :
    x ∈ leSubmoduleOfSMulLe v h γ ↔ v x ≤ γ :=
  Iff.rfl

variable {v} in
@[simp]
lemma mem_ltSubmoduleOfSMulLe_iff {γ : Γ₀ˣ} {x : R} :
    x ∈ ltSubmoduleOfSMulLe v h γ ↔ v x < γ :=
  Iff.rfl

/-- The integers of `v` act on `R` without increasing the valuation. -/
lemma valuation_integer_smul_le (o : v.integer) (x : R) : v (o • x) ≤ v x := by
  simpa [Subring.smul_def] using mul_le_of_le_one_of_le o.prop le_rfl

end SMul

section Ideal

variable {R : Type u} {Γ₀ : Type v} [Ring R] [LinearOrderedCommGroupWithZero Γ₀]
variable (v : Valuation R Γ₀)
local notation "𝓞" => v.integer

/-- The `v.integer`-submodule of `R` of elements whose valuation is less than or equal to a
certain value. -/
abbrev leSubmodule (γ : Γ₀) : Submodule 𝓞 R :=
  leSubmoduleOfSMulLe v (valuation_integer_smul_le v) γ

/-- The `v.integer`-submodule of `R` of elements whose valuation is less than a certain unit. -/
abbrev ltSubmodule (γ : Γ₀ˣ) : Submodule 𝓞 R :=
  ltSubmoduleOfSMulLe v (valuation_integer_smul_le v) γ

@[deprecated leSubmoduleOfSMulLe_monotone +typeChanged (since := "2026-12-22")]
lemma leSubmodule_monotone : Monotone (leSubmodule v) :=
  leAddSubgroup_monotone v

@[deprecated ltSubmoduleOfSMulLe_monotone +typeChanged (since := "2026-12-22")]
lemma ltSubmodule_monotone : Monotone (ltSubmodule v) :=
  ltAddSubgroup_monotone v

@[deprecated ltSubmoduleOfSMulLe_le_leSubmoduleOfSMulLe +typeChanged (since := "2026-12-22")]
lemma ltSubmodule_le_leSubmodule (γ : Γ₀ˣ) :
    ltSubmodule v γ ≤ leSubmodule v (γ : Γ₀) :=
  ltAddSubgroup_le_leAddSubgroup v γ

variable {v} in
@[deprecated mem_leSubmoduleOfSMulLe_iff +typeChanged (since := "2026-12-22")]
lemma mem_leSubmodule_iff {γ : Γ₀} {x : R} :
    x ∈ leSubmodule v γ ↔ v x ≤ γ :=
  Iff.rfl

variable {v} in
@[deprecated mem_ltSubmoduleOfSMulLe_iff +typeChanged (since := "2026-12-22")]
lemma mem_ltSubmodule_iff {γ : Γ₀ˣ} {x : R} :
    x ∈ ltSubmodule v γ ↔ v x < γ :=
  Iff.rfl

@[simp]
lemma leSubmodule_zero (K : Type*) [Field K] (v : Valuation K Γ₀) :
    leSubmodule v (0 : Γ₀) = ⊥ := by
  ext; simp

lemma leSubmodule_v_le_of_mem {K : Type*} [Field K] (v : Valuation K Γ₀)
    {S : Submodule v.integer K} {x : K} (hx : x ∈ S) :
    leSubmodule v (v x) ≤ S := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  intro y hy
  have : v ((y : K) / x) ≤ 1 := by simp [div_le_one_of_le₀ hy]
  simpa [Subring.smul_def, div_mul_cancel₀ _ hx0] using S.smul_mem ⟨_, this⟩ hx

lemma ltSubmodule_v_le_of_mem {K : Type*} [Field K] {v : Valuation K Γ₀}
    {S : Submodule v.integer K} {x : K} (hx : x ∈ S) (hxv : v x ≠ 0) :
    ltSubmodule v (Units.mk0 _ hxv) ≤ S :=
  (leSubmodule_v_le_of_mem v hx).trans' (ltSubmoduleOfSMulLe_le_leSubmoduleOfSMulLe _ _ _)

lemma comap_integer_smul_le (o x : 𝓞) :
    v.comap v.integer.subtype (o • x) ≤ v.comap v.integer.subtype x := by
  simpa [comap_apply] using mul_le_of_le_one_of_le o.prop le_rfl

/-- The ideal of elements of the valuation subring whose valuation is less than or equal to a
certain value. -/
abbrev leIdeal (γ : Γ₀) : Ideal 𝓞 :=
  leSubmoduleOfSMulLe (v.comap v.integer.subtype) (comap_integer_smul_le v) γ

/-- The ideal of elements of the valuation subring whose valuation is less than a certain unit. -/
abbrev ltIdeal (γ : Γ₀ˣ) : Ideal 𝓞 :=
  ltSubmoduleOfSMulLe (v.comap v.integer.subtype) (comap_integer_smul_le v) γ

-- Can't use `leAddSubgroup` because `addSubgroupOf` is a dependent function
lemma leIdeal_mono : Monotone (leIdeal v) :=
  fun _ _ h _ ↦ h.trans'

lemma ltIdeal_mono : Monotone (ltIdeal v) :=
  fun _ _ h _ ↦ (Units.val_le_val.mpr h).trans_lt'

lemma ltIdeal_le_leIdeal (γ : Γ₀ˣ) :
    ltIdeal v γ ≤ leIdeal v (γ : Γ₀) :=
  fun _ h ↦ h.le

variable {v} in
lemma mem_leIdeal_iff {γ : Γ₀} {x : 𝓞} :
    x ∈ leIdeal v γ ↔ v (x : R) ≤ γ :=
  Iff.rfl

variable {v} in
lemma mem_ltIdeal_iff {γ : Γ₀ˣ} {x : 𝓞} :
    x ∈ ltIdeal v γ ↔ v (x : R) < γ :=
  Iff.rfl

@[simp]
lemma leIdeal_zero (K : Type*) [Field K] (v : Valuation K Γ₀) :
    leIdeal v (0 : Γ₀) = ⊥ := by
  ext; simp

lemma leSubmodule_comap_algebraMap_eq_leIdeal {K : Type*} [Field K] (v : Valuation K Γ₀) (γ : Γ₀) :
    (leSubmodule v γ).comap (Algebra.linearMap _ _) = leIdeal v γ :=
  Submodule.ext fun _ ↦ Iff.rfl

lemma leIdeal_map_algebraMap_eq_leSubmodule_min {K : Type*} [Field K] (v : Valuation K Γ₀)
    (γ : Γ₀) :
    Submodule.map (Algebra.linearMap _ _) (leIdeal v γ) = leSubmodule v (min 1 γ) := by
  ext x
  simp only [Submodule.mem_map, Algebra.linearMap_apply, mem_leSubmoduleOfSMulLe_iff]
  constructor
  · rintro ⟨y, hy, rfl⟩
    rcases min_cases 1 γ with ⟨h, _⟩ | ⟨h, _⟩
    · rw [h]
      exact y.prop
    · rw [h]
      exact hy
  · intro hx
    rcases min_cases 1 γ with ⟨h, h'⟩ | ⟨h, h'⟩ <;> rw [h] at hx
    · exact ⟨⟨x, hx⟩, hx.trans h', rfl⟩
    · exact ⟨⟨x, hx.trans h'.le⟩, hx, rfl⟩

-- Ideally, this would follow from `leSubmodule_v_le_of_mem`
lemma leIdeal_v_le_of_mem {K : Type*} [Field K] (v : Valuation K Γ₀)
    {I : Ideal v.integer} {x : v.integer} (hx : x ∈ I) :
    leIdeal v (v (x : K)) ≤ I := by
  rcases eq_or_ne x 0 with rfl | hx0
  · simp
  intro y hy
  have : v ((y : K) / x) ≤ 1 := by simpa using div_le_one_of_le₀ hy zero_le
  convert I.smul_mem ⟨_, this⟩ hx using 1
  simp [Subtype.ext_iff, div_mul_cancel₀ _ (ZeroMemClass.coe_eq_zero.not.mpr hx0)]

lemma ltIdeal_v_le_of_mem {K : Type*} [Field K] {v : Valuation K Γ₀}
    {I : Ideal v.integer} {x : v.integer} (hx : x ∈ I) (hxv : v (x : K) ≠ 0) :
    ltIdeal v (Units.mk0 _ hxv) ≤ I :=
  (leIdeal_v_le_of_mem v hx).trans' (ltIdeal_le_leIdeal _ _)

end Ideal

end Valuation
