/-
Copyright (c) 2026 Re'em Melamed-Katz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Re'em Melamed-Katz
-/
module

public import Mathlib.Algebra.Divisibility.Basic
public import Mathlib.Algebra.Group.WithOne.Defs
public import Mathlib.Basic.Finite.Defs
public import Mathlib.Data.Set.Basic
public import Mathlib.Order.Antisymmetrization

import Mathlib.Data.Fintype.EquivFin

/-!
# Green's Relations: Definitions and Basic Properties

Green's relations (`L`, `R`, `H`, `D`, `J`), equivalence classes, quotients, partial orders,
and regularity.

## References

* [T. Colcombet, *On factorisation forests*][colcombet2007]
-/

public section

namespace GreensRelations

variable {S : Type*} [Semigroup S]

/-- `a` is a left multiple of `b`: `a = b` or `a = z * b`. -/
@[expose] def IsGreenLeftDvd (a b : S) : Prop := a = b ∨ b ∣ᵣ a

/-- `a` is a right multiple of `b`: `a = b` or `a = b * z`. -/
@[expose] def IsGreenRightDvd (a b : S) : Prop := a = b ∨ b ∣ a

/-- `a` is both a left and a right multiple of `b`. -/
@[expose] def IsGreenHDvd (a b : S) : Prop := IsGreenLeftDvd a b ∧ IsGreenRightDvd a b

/-- Two-sided divisibility in `S¹` (`WithOne S`): `a = u * b * v` for some `u, v : WithOne S`. -/
@[expose] def IsGreenJRel (a b : S) : Prop := ∃ u v : WithOne S, (a : WithOne S) = u * b * v

/-- Green's `L`-relation: `a` and `b` generate the same left ideal. -/
abbrev IsGreenL (a b : S) : Prop := AntisymmRel IsGreenLeftDvd a b

/-- Green's `R`-relation: `a` and `b` generate the same right ideal. -/
abbrev IsGreenR (a b : S) : Prop := AntisymmRel IsGreenRightDvd a b

/-- Green's `H`-relation: intersection of `L` and `R`. -/
@[expose] def IsGreenH (a b : S) : Prop := IsGreenL a b ∧ IsGreenR a b

/-- Green's `D`-relation: composition `L ∘ R`. -/
@[expose] def IsGreenD (a b : S) : Prop := ∃ z, IsGreenL a z ∧ IsGreenR z b

/-- Green's `J`-relation: `a` and `b` generate the same two-sided ideal. -/
abbrev IsGreenJ (a b : S) : Prop := AntisymmRel IsGreenJRel a b

section Duality

/-- Right divisibility equals left divisibility in `Sᵐᵒᵖ`. -/
lemma isGreenRightDvd_iff_isGreenLeftDvd_op {a b : S} :
    IsGreenRightDvd a b ↔ IsGreenLeftDvd (MulOpposite.op a) (MulOpposite.op b) :=
  or_congr MulOpposite.op_inj.symm op_rightDvd_op_iff.symm

/-- Left divisibility equals right divisibility in `Sᵐᵒᵖ`. -/
lemma isGreenLeftDvd_iff_isGreenRightDvd_op {a b : S} :
    IsGreenLeftDvd a b ↔ IsGreenRightDvd (MulOpposite.op a) (MulOpposite.op b) :=
  or_congr MulOpposite.op_inj.symm op_dvd_op_iff.symm

/-- Right divisibility equals divisibility in `WithOne S`. -/
lemma isGreenRightDvd_iff_coe_dvd {a b : S} :
    IsGreenRightDvd a b ↔ (b : WithOne S) ∣ (a : WithOne S) :=
  ⟨fun | .inl h => h ▸ dvd_refl _ | .inr ⟨c, h⟩ => ⟨c, by rw [h, WithOne.coe_mul]⟩,
   fun ⟨c, hc⟩ ↦ by
     induction c using WithOne.cases_on <;> simp_all [IsGreenRightDvd, ← WithOne.coe_mul]⟩

/-- Left divisibility equals right divisibility in `WithOne S`. -/
lemma isGreenLeftDvd_iff_coe_rightDvd {a b : S} :
    IsGreenLeftDvd a b ↔ (b : WithOne S) ∣ᵣ (a : WithOne S) :=
  ⟨fun | .inl h => h ▸ ⟨1, by simp⟩ | .inr ⟨c, h⟩ => ⟨c, by rw [h, WithOne.coe_mul]⟩,
   fun ⟨c, hc⟩ ↦ by
     induction c using WithOne.cases_on <;> simp_all [IsGreenLeftDvd, ← WithOne.coe_mul]⟩

/-- `R`-relation equals `L`-relation in `Sᵐᵒᵖ`. -/
lemma isGreenR_iff_isGreenL_op {a b : S} :
    IsGreenR a b ↔ IsGreenL (MulOpposite.op a) (MulOpposite.op b) :=
  and_congr isGreenRightDvd_iff_isGreenLeftDvd_op isGreenRightDvd_iff_isGreenLeftDvd_op

/-- `L`-relation equals `R`-relation in `Sᵐᵒᵖ`. -/
lemma isGreenL_iff_isGreenR_op {a b : S} :
    IsGreenL a b ↔ IsGreenR (MulOpposite.op a) (MulOpposite.op b) :=
  and_congr isGreenLeftDvd_iff_isGreenRightDvd_op isGreenLeftDvd_iff_isGreenRightDvd_op

end Duality

section Equivalences

namespace IsGreenLeftDvd

/-- Reflexivity of `IsGreenLeftDvd`. -/
@[refl] theorem refl (a : S) : IsGreenLeftDvd a a := Or.inl rfl

/-- Transitivity of `IsGreenLeftDvd`. -/
@[trans] theorem trans {a b c : S} : IsGreenLeftDvd a b → IsGreenLeftDvd b c → IsGreenLeftDvd a c
  | .inl rfl, hbc => hbc
  | hab, .inl rfl => hab
  | .inr ⟨x, hx⟩, .inr ⟨y, hy⟩ => .inr ⟨x * y, by rw [hx, hy, mul_assoc]⟩

instance : IsPreorder S IsGreenLeftDvd := { refl := refl, trans _ _ _ := trans }

/-- `IsGreenLeftDvd` is preserved by right multiplication. -/
theorem mul_right (c : S) {a b : S} : IsGreenLeftDvd a b → IsGreenLeftDvd (a * c) (b * c)
  | .inl rfl => .inl rfl
  | .inr ⟨z, hz⟩ => .inr ⟨z, by rw [hz, mul_assoc]⟩

/-- Right cancellation for `IsGreenLeftDvd`. -/
theorem cancellation {a x u v : S} (hx : IsGreenLeftDvd x a) (h_cancel : a * u * v = a) :
    x * u * v = x := by
  rcases hx with rfl | ⟨k, rfl⟩ <;> simp [mul_assoc, h_cancel]

end IsGreenLeftDvd

namespace IsGreenRightDvd

/-- Reflexivity of `IsGreenRightDvd`. -/
@[refl] theorem refl (a : S) : IsGreenRightDvd a a := Or.inl rfl

/-- Transitivity of `IsGreenRightDvd`. -/
@[trans] theorem trans {a b c : S} (hab : IsGreenRightDvd a b)
    (hbc : IsGreenRightDvd b c) : IsGreenRightDvd a c :=
  isGreenRightDvd_iff_isGreenLeftDvd_op.mpr
    (IsGreenLeftDvd.trans (isGreenRightDvd_iff_isGreenLeftDvd_op.mp hab)
      (isGreenRightDvd_iff_isGreenLeftDvd_op.mp hbc))

instance : IsPreorder S IsGreenRightDvd := { refl := refl, trans _ _ _ := trans }

/-- `IsGreenRightDvd` is preserved by left multiplication. -/
theorem mul_left (c : S) {a b : S} (h : IsGreenRightDvd a b) : IsGreenRightDvd (c * a) (c * b) :=
  isGreenRightDvd_iff_isGreenLeftDvd_op.mpr (IsGreenLeftDvd.mul_right (MulOpposite.op c)
    (isGreenRightDvd_iff_isGreenLeftDvd_op.mp h))

/-- Left cancellation for `IsGreenRightDvd`. -/
theorem cancellation {a x u v : S} (hx : IsGreenRightDvd x a) (h_cancel : v * u * a = a) :
    v * u * x = x := by
  rcases hx with rfl | ⟨k, rfl⟩ <;> simp [← mul_assoc, h_cancel]

end IsGreenRightDvd

namespace IsGreenHDvd

/-- Reflexivity of `IsGreenHDvd`. -/
@[refl] theorem refl (a : S) : IsGreenHDvd a a := ⟨.refl a, .refl a⟩

/-- Transitivity of `IsGreenHDvd`. -/
@[trans] theorem trans {a b c : S} (hab : IsGreenHDvd a b) (hbc : IsGreenHDvd b c) :
    IsGreenHDvd a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

instance : IsPreorder S IsGreenHDvd := { refl := refl, trans _ _ _ := trans }

end IsGreenHDvd

namespace IsGreenJRel

/-- `a = b` implies `IsGreenJRel a b`. -/
lemma of_eq {a b : S} (h : a = b) : IsGreenJRel a b := ⟨1, 1, by simp [h]⟩

/-- `a = u * b` implies `IsGreenJRel a b`. -/
lemma mul_left (u : S) {a b : S} (h : a = u * b) : IsGreenJRel a b :=
  ⟨u, 1, by simp [h, ← WithOne.coe_mul]⟩

/-- `a = b * v` implies `IsGreenJRel a b`. -/
lemma mul_right (v : S) {a b : S} (h : a = b * v) : IsGreenJRel a b :=
  ⟨1, v, by simp [h, ← WithOne.coe_mul]⟩

/-- `a = u * b * v` implies `IsGreenJRel a b`. -/
lemma mul_both (u v : S) {a b : S} (h : a = u * b * v) : IsGreenJRel a b :=
  ⟨u, v, by simp [h, ← WithOne.coe_mul]⟩

/-- Reflexivity of `IsGreenJRel`. -/
@[refl] theorem refl (a : S) : IsGreenJRel a a := of_eq rfl

/-- Transitivity of `IsGreenJRel`. -/
@[trans] theorem trans {a b c : S} : IsGreenJRel a b → IsGreenJRel b c → IsGreenJRel a c
  | ⟨u₁, v₁, h₁⟩, ⟨u₂, v₂, h₂⟩ => ⟨u₁ * u₂, v₂ * v₁, by simp only [h₁, h₂, mul_assoc]⟩

instance : IsPreorder S IsGreenJRel := { refl := refl, trans _ _ _ := trans }

/-- `IsGreenLeftDvd a b` implies `IsGreenJRel a b`. -/
lemma of_isGreenLeftDvd {a b : S} : IsGreenLeftDvd a b → IsGreenJRel a b
  | .inl h => of_eq h
  | .inr ⟨u, h⟩ => mul_left u h

/-- `IsGreenRightDvd a b` implies `IsGreenJRel a b`. -/
lemma of_isGreenRightDvd {a b : S} : IsGreenRightDvd a b → IsGreenJRel a b
  | .inl h => of_eq h
  | .inr ⟨v, h⟩ => mul_right v h

/-- `IsGreenJRel a b` iff `∃ c`, `IsGreenLeftDvd a c ∧ IsGreenRightDvd c b`. -/
lemma iff_exists_left_right {a b : S} :
    IsGreenJRel a b ↔ ∃ c, IsGreenLeftDvd a c ∧ IsGreenRightDvd c b := by
  constructor
  · rintro ⟨u, v, h⟩
    induction u using WithOne.cases_on <;> induction v using WithOne.cases_on <;>
      simp only [one_mul, mul_one, ← WithOne.coe_mul, WithOne.coe_inj] at h
    · exact ⟨b, .inl h, .inl rfl⟩
    · exact ⟨a, .inl rfl, .inr ⟨_, h⟩⟩
    · exact ⟨b, .inr ⟨_, h⟩, .inl rfl⟩
    · exact ⟨_, .inr ⟨_, h.trans (mul_assoc _ _ _)⟩, .inr ⟨_, rfl⟩⟩
  · rintro ⟨c, hL, hR⟩
    exact (of_isGreenLeftDvd hL).trans (of_isGreenRightDvd hR)

/-- `IsGreenJRel` is preserved under `MulOpposite`. -/
lemma op {a b : S} (h : IsGreenJRel a b) : IsGreenJRel (MulOpposite.op a) (MulOpposite.op b) :=
  let ⟨_, hL, hR⟩ := iff_exists_left_right.mp h
  (of_isGreenRightDvd (isGreenLeftDvd_iff_isGreenRightDvd_op.mp hL)).trans
    (of_isGreenLeftDvd (isGreenRightDvd_iff_isGreenLeftDvd_op.mp hR))

end IsGreenJRel

namespace IsGreenL

/-- Reflexivity of `IsGreenL`. -/
@[refl] theorem refl (a : S) : IsGreenL a a := AntisymmRel.refl _ a

/-- Symmetry of `IsGreenL`. -/
@[symm] theorem symm {a b : S} (h : IsGreenL a b) : IsGreenL b a := AntisymmRel.symm h

/-- Transitivity of `IsGreenL`. -/
@[trans] theorem trans {a b c : S} (hab : IsGreenL a b) (hbc : IsGreenL b c) : IsGreenL a c :=
  AntisymmRel.trans hab hbc

instance : IsEquiv S IsGreenL := { refl := refl, trans _ _ _ := trans, symm _ _ := symm }

/-- The `L`-class of `x` as a `Set S`. -/
abbrev eqvClass (x : S) : Set S := { y | IsGreenL y x }

/-- Setoid on `S` induced by `IsGreenL`. -/
protected abbrev setoid (S : Type*) [Semigroup S] : Setoid S :=
  AntisymmRel.setoid S IsGreenLeftDvd

/-- `IsGreenL` is preserved by right multiplication. -/
theorem mul_right (c : S) {a b : S} (h : IsGreenL a b) : IsGreenL (a * c) (b * c) :=
  ⟨IsGreenLeftDvd.mul_right c h.1, IsGreenLeftDvd.mul_right c h.2⟩

/-- Right cancellation for `IsGreenL`. -/
theorem cancellation {a x u v : S} (hx : IsGreenL x a) (h_cancel : a * u * v = a) :
    x * u * v = x :=
  hx.1.cancellation h_cancel

end IsGreenL

namespace IsGreenR

/-- Reflexivity of `IsGreenR`. -/
@[refl] theorem refl (a : S) : IsGreenR a a := AntisymmRel.refl _ a

/-- Symmetry of `IsGreenR`. -/
@[symm] theorem symm {a b : S} (h : IsGreenR a b) : IsGreenR b a := AntisymmRel.symm h

/-- Transitivity of `IsGreenR`. -/
@[trans] theorem trans {a b c : S} (hab : IsGreenR a b) (hbc : IsGreenR b c) : IsGreenR a c :=
  AntisymmRel.trans hab hbc

instance : IsEquiv S IsGreenR := { refl := refl, trans _ _ _ := trans, symm _ _ := symm }

/-- The `R`-class of `x` as a `Set S`. -/
abbrev eqvClass (x : S) : Set S := { y | IsGreenR y x }

/-- Setoid on `S` induced by `IsGreenR`. -/
protected abbrev setoid (S : Type*) [Semigroup S] : Setoid S :=
  AntisymmRel.setoid S IsGreenRightDvd

/-- `IsGreenR` is preserved by left multiplication. -/
theorem mul_left (c : S) {a b : S} (h : IsGreenR a b) : IsGreenR (c * a) (c * b) :=
  ⟨IsGreenRightDvd.mul_left c h.1, IsGreenRightDvd.mul_left c h.2⟩

/-- Left cancellation for `IsGreenR`. -/
theorem cancellation {a x u v : S} (hx : IsGreenR x a) (h_cancel : v * u * a = a) :
    v * u * x = x :=
  hx.1.cancellation h_cancel

end IsGreenR

namespace IsGreenH

/-- Reflexivity of `IsGreenH`. -/
@[refl] theorem refl (a : S) : IsGreenH a a := ⟨IsGreenL.refl a, IsGreenR.refl a⟩

/-- Symmetry of `IsGreenH`. -/
@[symm] theorem symm {a b : S} (hab : IsGreenH a b) : IsGreenH b a := ⟨hab.1.symm, hab.2.symm⟩

/-- Transitivity of `IsGreenH`. -/
@[trans] theorem trans {a b c : S} (hab : IsGreenH a b) (hbc : IsGreenH b c) : IsGreenH a c :=
  ⟨hab.1.trans hbc.1, hab.2.trans hbc.2⟩

instance : IsEquiv S IsGreenH := { refl := refl, trans _ _ _ := trans, symm _ _ := symm }

/-- The `H`-class of `x` as a `Set S`. -/
abbrev eqvClass (x : S) : Set S := { y | IsGreenH y x }

/-- The `H`-class of `x` equals `IsGreenL.eqvClass x ∩ IsGreenR.eqvClass x`. -/
lemma eqvClass_eq_inter (x : S) : eqvClass x = IsGreenL.eqvClass x ∩ IsGreenR.eqvClass x := rfl

/-- Setoid on `S` induced by `IsGreenH`. -/
protected abbrev setoid (S : Type*) [Semigroup S] : Setoid S := ⟨IsGreenH, refl, symm, trans⟩

/-- `IsGreenH` is self-dual in `Sᵐᵒᵖ`. -/
lemma isGreenH_iff_isGreenH_op {a b : S} :
    IsGreenH a b ↔ IsGreenH (MulOpposite.op a) (MulOpposite.op b) :=
  (and_congr isGreenL_iff_isGreenR_op isGreenR_iff_isGreenL_op).trans and_comm

/-- Bijection between the `H`-classes of `a` and `MulOpposite.op a`. -/
@[expose] def equivHClassOp (a : S) : eqvClass a ≃ eqvClass (MulOpposite.op a) :=
  MulOpposite.opEquiv.subtypeEquiv fun _ ↦ isGreenH_iff_isGreenH_op

end IsGreenH

/-- Green's `L` and `R` relations commute: `L ∘ R = R ∘ L`. -/
lemma isGreenL_commutes_isGreenR {a b z : S} (hL : IsGreenL a z) (hR : IsGreenR z b) :
    ∃ z', IsGreenR a z' ∧ IsGreenL z' b :=
  match hL, hR with
  | ⟨.inl rfl, _⟩, hR' | ⟨_, .inl rfl⟩, hR' => ⟨b, hR', IsGreenL.refl b⟩
  | hL', ⟨.inl rfl, _⟩ | hL', ⟨_, .inl rfl⟩ => ⟨a, IsGreenR.refl a, hL'⟩
  | ⟨.inr ⟨u, hu⟩, .inr ⟨v, hv⟩⟩, ⟨.inr ⟨x, hx⟩, .inr ⟨y, hy⟩⟩ =>
    ⟨a * y,
      ⟨.inr ⟨x, by simp [hu, ← hy, ← hx, mul_assoc]⟩, .inr ⟨y, rfl⟩⟩,
      ⟨.inr ⟨u, by simp [hu, ← hy, mul_assoc]⟩, .inr ⟨v, by simp [← hv, hy, ← mul_assoc]⟩⟩⟩

namespace IsGreenD

/-- Reflexivity of `IsGreenD`. -/
@[refl] theorem refl (a : S) : IsGreenD a a := ⟨a, IsGreenL.refl a, IsGreenR.refl a⟩

/-- Symmetry of `IsGreenD`. -/
@[symm] theorem symm {a b : S} : IsGreenD a b → IsGreenD b a
  | ⟨_, hL, hR⟩ =>
    let ⟨y, hyR, hyL⟩ := isGreenL_commutes_isGreenR hL hR
    ⟨y, hyL.symm, hyR.symm⟩

/-- Transitivity of `IsGreenD`. -/
@[trans] theorem trans {a b c : S} : IsGreenD a b → IsGreenD b c → IsGreenD a c
  | ⟨_, hL1, hR1⟩, ⟨_, hL2, hR2⟩ =>
    let ⟨z, hR3, hL3⟩ := isGreenL_commutes_isGreenR hL2.symm hR1.symm
    ⟨z, hL1.trans hL3.symm, hR3.symm.trans hR2⟩

instance : IsEquiv S IsGreenD := { refl := refl, trans _ _ _ := trans, symm _ _ := symm }

/-- The `D`-class of `x` as a `Set S`. -/
abbrev eqvClass (x : S) : Set S := { y | IsGreenD y x }

/-- Setoid on `S` induced by `IsGreenD`. -/
protected abbrev setoid (S : Type*) [Semigroup S] : Setoid S := ⟨IsGreenD, refl, symm, trans⟩

/-- `IsGreenD` is self-dual in `Sᵐᵒᵖ`. -/
lemma isGreenD_iff_isGreenD_op {a b : S} :
    IsGreenD a b ↔ IsGreenD (MulOpposite.op a) (MulOpposite.op b) :=
  ⟨fun ⟨_, hL, hR⟩ ↦
    let ⟨y, hyR, hyL⟩ := isGreenL_commutes_isGreenR hL hR
    ⟨MulOpposite.op y, isGreenR_iff_isGreenL_op.mp hyR, isGreenL_iff_isGreenR_op.mp hyL⟩,
   fun ⟨_, hL, hR⟩ ↦
    let ⟨y, hyR, hyL⟩ := isGreenL_commutes_isGreenR (isGreenL_iff_isGreenR_op.mpr hR).symm
      (isGreenR_iff_isGreenL_op.mpr hL).symm
    ⟨y, hyL.symm, hyR.symm⟩⟩

end IsGreenD

namespace IsGreenJ

/-- Reflexivity of `IsGreenJ`. -/
@[refl] theorem refl (a : S) : IsGreenJ a a := AntisymmRel.refl _ a

/-- Symmetry of `IsGreenJ`. -/
@[symm] theorem symm {a b : S} (h : IsGreenJ a b) : IsGreenJ b a := AntisymmRel.symm h

/-- Transitivity of `IsGreenJ`. -/
@[trans] theorem trans {a b c : S} (hab : IsGreenJ a b) (hbc : IsGreenJ b c) : IsGreenJ a c :=
  AntisymmRel.trans hab hbc

instance : IsEquiv S IsGreenJ := { refl := refl, trans _ _ _ := trans, symm _ _ := symm }

/-- The `J`-class of `x` as a `Set S`. -/
abbrev eqvClass (x : S) : Set S := { y | IsGreenJ y x }

/-- Setoid on `S` induced by `IsGreenJ`. -/
protected abbrev setoid (S : Type*) [Semigroup S] : Setoid S :=
  AntisymmRel.setoid S IsGreenJRel

end IsGreenJ

end Equivalences

section Regularity

/-- `a` is regular if `∃ s`, `a * s * a = a`. -/
@[expose] def IsGreenRegular (a : S) : Prop := ∃ s, a * s * a = a

/-- Every element of `D : Set S` is regular (vacuously `True` on `∅`; characterizes a
regular `D`-class when `D = IsGreenD.eqvClass x₀`). -/
@[expose] def IsRegularDClass (D : Set S) : Prop := ∀ x ∈ D, IsGreenRegular x

end Regularity

section QuotientAPI

/-- Partial order on `Antisymmetrization S r` induced by a preorder `r`. -/
@[expose, instance_reducible]
def partialOrderOfPreorder (r : S → S → Prop) [IsPreorder S r] :
    PartialOrder (Antisymmetrization S r) where
  le := Quotient.lift₂ r fun _ _ _ _ ha hb ↦
    propext ⟨fun h ↦ _root_.trans (r := r) ha.2 (_root_.trans (r := r) h hb.1),
      fun h ↦ _root_.trans (r := r) ha.1 (_root_.trans (r := r) h hb.2)⟩
  le_refl := Quot.ind (refl_of r)
  le_trans := Quot.ind fun _ ↦ Quot.ind fun _ ↦ Quot.ind fun _ ↦ _root_.trans (r := r)
  le_antisymm := Quot.ind fun _ ↦ Quot.ind fun _ hab hba ↦
    (toAntisymmetrization_eq r _ _).mpr ⟨hab, hba⟩

/-- Quotient of `S` by `IsGreenL`. -/
@[expose] def GreenLClass (S : Type*) [Semigroup S] := Antisymmetrization S IsGreenLeftDvd

namespace GreenLClass

/-- Projection of `x` to its `L`-class. -/
abbrev mk (x : S) : GreenLClass S := toAntisymmetrization IsGreenLeftDvd x

/-- Surjectivity of `GreenLClass.mk`. -/
lemma mk_surjective : Function.Surjective (mk : S → GreenLClass S) := Quotient.mk_surjective

/-- `mk a = mk b ↔ IsGreenL a b`. -/
lemma mk_eq_mk_iff {a b : S} : mk a = mk b ↔ IsGreenL a b := toAntisymmetrization_eq _ a b

instance [Inhabited S] : Inhabited (GreenLClass S) := ⟨mk default⟩

/-- Partial order on `L`-classes induced by `IsGreenLeftDvd`. -/
instance : PartialOrder (GreenLClass S) := partialOrderOfPreorder IsGreenLeftDvd

/-- `mk a ≤ mk b ↔ IsGreenLeftDvd a b`. -/
@[simp] lemma mk_le_mk_iff {a b : S} : mk a ≤ mk b ↔ IsGreenLeftDvd a b := Iff.rfl

/-- `GreenLClass S` is finite when `S` is finite. -/
instance [Finite S] : Finite (GreenLClass S) := Quotient.finite (IsGreenL.setoid S)

end GreenLClass

/-- Quotient of `S` by `IsGreenR`. -/
@[expose] def GreenRClass (S : Type*) [Semigroup S] := Antisymmetrization S IsGreenRightDvd

namespace GreenRClass

/-- Projection of `x` to its `R`-class. -/
abbrev mk (x : S) : GreenRClass S := toAntisymmetrization IsGreenRightDvd x

/-- Surjectivity of `GreenRClass.mk`. -/
lemma mk_surjective : Function.Surjective (mk : S → GreenRClass S) := Quotient.mk_surjective

/-- `mk a = mk b ↔ IsGreenR a b`. -/
lemma mk_eq_mk_iff {a b : S} : mk a = mk b ↔ IsGreenR a b := toAntisymmetrization_eq _ a b

instance [Inhabited S] : Inhabited (GreenRClass S) := ⟨mk default⟩

/-- Partial order on `R`-classes induced by `IsGreenRightDvd`. -/
instance : PartialOrder (GreenRClass S) := partialOrderOfPreorder IsGreenRightDvd

/-- `mk a ≤ mk b ↔ IsGreenRightDvd a b`. -/
@[simp] lemma mk_le_mk_iff {a b : S} : mk a ≤ mk b ↔ IsGreenRightDvd a b := Iff.rfl

/-- `GreenRClass S` is finite when `S` is finite. -/
instance [Finite S] : Finite (GreenRClass S) := Quotient.finite (IsGreenR.setoid S)

end GreenRClass

/-- Quotient of `S` by `IsGreenJ`. -/
@[expose] def GreenJClass (S : Type*) [Semigroup S] := Antisymmetrization S IsGreenJRel

namespace GreenJClass

/-- Projection of `x` to its `J`-class. -/
abbrev mk (x : S) : GreenJClass S := toAntisymmetrization IsGreenJRel x

/-- Surjectivity of `GreenJClass.mk`. -/
lemma mk_surjective : Function.Surjective (mk : S → GreenJClass S) := Quotient.mk_surjective

/-- `mk a = mk b ↔ IsGreenJ a b`. -/
lemma mk_eq_mk_iff {a b : S} : mk a = mk b ↔ IsGreenJ a b := toAntisymmetrization_eq _ a b

instance [Inhabited S] : Inhabited (GreenJClass S) := ⟨mk default⟩

/-- Partial order on `J`-classes induced by `IsGreenJRel`. -/
instance : PartialOrder (GreenJClass S) := partialOrderOfPreorder IsGreenJRel

/-- `mk a ≤ mk b ↔ IsGreenJRel a b`. -/
@[simp] lemma mk_le_mk_iff {a b : S} : mk a ≤ mk b ↔ IsGreenJRel a b := Iff.rfl

/-- `GreenJClass S` is finite when `S` is finite. -/
instance [Finite S] : Finite (GreenJClass S) := Quotient.finite (IsGreenJ.setoid S)

end GreenJClass

/-- Quotient of `S` by `IsGreenH`. -/
@[expose] def GreenHClass (S : Type*) [Semigroup S] := Quotient (IsGreenH.setoid S)

namespace GreenHClass

/-- Projection of `x` to its `H`-class. -/
abbrev mk (x : S) : GreenHClass S := Quotient.mk (IsGreenH.setoid S) x

/-- Surjectivity of `GreenHClass.mk`. -/
lemma mk_surjective : Function.Surjective (mk : S → GreenHClass S) := Quotient.mk_surjective

/-- `mk a = mk b ↔ IsGreenH a b`. -/
lemma mk_eq_mk_iff {a b : S} : mk a = mk b ↔ IsGreenH a b := Quotient.eq

instance [Inhabited S] : Inhabited (GreenHClass S) := ⟨mk default⟩

/-- `GreenHClass S` is finite when `S` is finite. -/
instance [Finite S] : Finite (GreenHClass S) := Quotient.finite (IsGreenH.setoid S)

end GreenHClass

/-- Quotient of `S` by `IsGreenD`. Has no global `PartialOrder` instance because
`IsGreenD ≠ IsGreenJ` in general (infinite) semigroups; when `[Finite S]`, `GreenDClass S`
acquires the `J`-order via `GreenDClass.equivGreenJClass`. -/
@[expose] def GreenDClass (S : Type*) [Semigroup S] := Quotient (IsGreenD.setoid S)

namespace GreenDClass

/-- Projection of `x` to its `D`-class. -/
abbrev mk (x : S) : GreenDClass S := Quotient.mk (IsGreenD.setoid S) x

/-- Surjectivity of `GreenDClass.mk`. -/
lemma mk_surjective : Function.Surjective (mk : S → GreenDClass S) := Quotient.mk_surjective

/-- `mk a = mk b ↔ IsGreenD a b`. -/
lemma mk_eq_mk_iff {a b : S} : mk a = mk b ↔ IsGreenD a b := Quotient.eq

instance [Inhabited S] : Inhabited (GreenDClass S) := ⟨mk default⟩

/-- `GreenDClass S` is finite when `S` is finite. -/
instance [Finite S] : Finite (GreenDClass S) := Quotient.finite (IsGreenD.setoid S)

end GreenDClass

end QuotientAPI

end GreensRelations

end
