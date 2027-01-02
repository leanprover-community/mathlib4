/-
Copyright (c) 2024 Florent Schaffhauser. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Florent Schaffhauser, Ari Iustus
-/
module

public import Mathlib.Algebra.Order.Ring.Ordering.Defs

import Mathlib.Algebra.Field.IsField
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring

/-!
# Ring orderings

We prove basic properties of (pre)orderings on rings.

## References

* {cite "lam_1984"}[T. Y. Lam, _An introduction to real algebra_]
-/

@[expose] public section

namespace Subsemiring.IsPreordering

section CommRing

variable {R : Type*} [CommRing R]
        {P : Subsemiring R}

@[gcongr]
theorem mono (hP : P.IsPreordering) {Q : Subsemiring R} (hPQ : P ≤ Q) (hQ : -1 ∉ Q) :
    Q.IsPreordering where

@[gcongr]
theorem mono (hP : P.IsPreordering) {Q : Subsemiring R} (hPQ : P ≤ Q) (hQ : -1 ∉ Q) :
    Q.IsPreordering where

theorem unitsInv_mem (hP : P.IsPreordering) {a : Rˣ} (ha : ↑a ∈ P) : ↑a⁻¹ ∈ P := by
  simpa using show (a * (a⁻¹ * a⁻¹) : R) ∈ P by membership

grind_pattern [membership] unitsInv_mem => P.IsPreordering, ↑a⁻¹ ∈ P

theorem one_notMem_support (hP : P.IsPreordering) : 1 ∉ P.support := fun h ↦ hP.neg_one_notMem h.2

theorem support_ne_top (hP : P.IsPreordering) : P.support ≠ ⊤ := fun h ↦
  one_notMem_support hP (by simp [h])

theorem isOrdering_iff (hP : P.IsPreordering) :
    P.IsOrdering ↔ ∀ a b : R, -(a * b) ∈ P → a ∈ P ∨ b ∈ P where
  mp hP a b _ := by
    by_contra
    have : a ∈ P.support ∨ b ∈ P.support := hP.isPrime_supportIdeal.mem_or_mem <| by
      grind [membership, mul_neg, neg_mul, neg_neg, isSpanning_def.mp hP.isSpanning,
        mem_supportIdeal, mem_support]
    grind [mem_support]
  mpr h := by
    refine ⟨?_, hP.support_ne_top, fun {x y} ↦ ?_⟩
    · grind [membership, mul_neg, neg_mul, neg_neg, isSpanning_def]
    · have := h (-x) y
      grind [membership, mul_neg, neg_mul, neg_neg, mem_support]

theorem mul_mem_support_of_right (hP : P.IsPreordering) (h : IsUnit (2 : R))
    (x : R) {a : R} (ha : a ∈ P.support) : x * a ∈ P.support := by
  rcases h.exists_right_inv with ⟨half, h2⟩
  rw [mem_support] at *
  suffices ((1 + x) * half) ^ 2 * a + ((1 - x) * half) ^ 2 * (- a) ∈ P ∧
           ((1 + x) * half) ^ 2 * (- a) + ((1 - x) * half) ^ 2 * a ∈ P by grind
  membership

theorem mul_mem_support_of_left (hP : P.IsPreordering) (h : IsUnit (2 : R))
    (x : R) {a : R} (ha : a ∈ P.support) : a * x ∈ P.support :=
  (mul_comm _ x) ▸ hP.mul_mem_support_of_right h _ ha

theorem sSup {S : Set (Subsemiring R)} (hSn : S.Nonempty) (hSd : DirectedOn (· ≤ ·) S)
    (hS : ∀ s ∈ S, s.IsPreordering) : (sSup S).IsPreordering where
  mem_of_isSquare | ⟨_, _⟩ => by grind [membership, mem_sSup_of_directedOn, hSn.some_mem]
  neg_one_notMem := by grind [membership, mem_sSup_of_directedOn]

theorem IsPreordering.of_sumSq_le_of_isPointed [Nontrivial R]
    (h : .sumSq R ≤ P) (hP : P.IsPointed) : P.IsPreordering :=
  .of_sumSq_le h <| by grind [membership, isPointed_def, one_ne_zero]

theorem IsPreordering.of_isPointed_of_isSpanning [Nontrivial R]
    (hP₁ : P.IsPointed) (hP₂ : P.IsSpanning) : P.IsPreordering :=
  .of_sumSq_le_of_isPointed hP₂.sumSq_le hP₁

theorem IsOrdering.of_isPointed_of_isSpanning [IsDomain R]
    (hP₁ : P.IsPointed) (hP₂ : P.IsSpanning) : P.IsOrdering where
  isSpanning := hP₂
  support_ne_top := by simp [hP₁]
  mem_support_or_mem_support := by simp [hP₁]

end CommRing

section Field

variable {F : Type*} [Field F] {P : Subsemiring F}

theorem inv_mem (hP : IsPreordering P) {a : F} (ha : a ∈ P) : a⁻¹ ∈ P := by
  suffices a * (a⁻¹ * a⁻¹) ∈ P by grind
  membership

grind_pattern [membership] inv_mem => P.IsPreordering, a⁻¹ ∈ P

theorem isPointed (hP : IsPreordering P) : P.IsPointed := by
  grind [membership, isPointed_def]

end Field

end Subsemiring.IsPreordering

/- Deprecated -/

variable {R : Type*} [CommRing R]

namespace RingPreordering

@[deprecated "no replacement" (since := "2026-10-28"), gcongr]
theorem toSubsemiring_le_toSubsemiring {P₁ P₂ : RingPreordering R} :
    P₁.toSubsemiring ≤ P₂.toSubsemiring ↔ P₁ ≤ P₂ := .rfl

@[deprecated "no replacement" (since := "2026-10-28"), gcongr]
theorem toSubsemiring_lt_toSubsemiring {P₁ P₂ : RingPreordering R} :
    P₁.toSubsemiring < P₂.toSubsemiring ↔ P₁ < P₂ := .rfl

@[deprecated "no replacement" (since := "2026-10-28"), mono]
theorem toSubsemiring_mono : Monotone (toSubsemiring : RingPreordering R → _) :=
  fun _ _ => id

@[deprecated "no replacement" (since := "2026-10-28"), mono]
theorem toSubsemiring_strictMono : StrictMono (toSubsemiring : RingPreordering R → _) :=
  fun _ _ => id

set_option linter.deprecated false in
@[deprecated Subsemiring.IsPreordering.unitsInv_mem +typeChanged (since := "2026-10-28"),
  aesop unsafe 90% apply (rule_sets := [SetLike])]
theorem unitsInv_mem {P : RingPreordering R} {a : Rˣ} (ha : ↑a ∈ P) : ↑a⁻¹ ∈ P := by
  have : (a * (a⁻¹ * a⁻¹) : R) ∈ P := by aesop (config := { enableSimp := false })
  simp_all

set_option linter.deprecated false in
@[deprecated Subsemiring.IsPreordering.inv_mem +typeChanged (since := "2026-10-28"),
  aesop unsafe 90% apply (rule_sets := [SetLike])]
theorem inv_mem {F : Type*} [Field F] {P : RingPreordering F} {a : F} (ha : a ∈ P) :
    a⁻¹ ∈ P := by
  have mem : a * (a⁻¹ * a⁻¹) ∈ P := by aesop
  field_simp at mem
  simp_all

set_option linter.deprecated false in
@[deprecated Subsemiring.IsPreordering.mem_of_isSumSq +typeChanged (since := "2026-10-28"),
  aesop unsafe 80% apply (rule_sets := [SetLike])]
theorem mem_of_isSumSq {P : RingPreordering R} {x : R} (hx : IsSumSq x) : x ∈ P := by
  induction hx using IsSumSq.rec' <;> aesop

section mk'

variable {R : Type*} [CommRing R] {P : Set R} {add} {mul} {sq} {neg_one}

/-- Construct a preordering from a minimal set of axioms. -/
@[deprecated "no replacement" (since := "2026-10-28")]
def mk' {R : Type*} [CommRing R] (P : Set R)
    (add : ∀ {x y : R}, x ∈ P → y ∈ P → x + y ∈ P)
    (mul : ∀ {x y : R}, x ∈ P → y ∈ P → x * y ∈ P)
    (sq : ∀ x : R, x * x ∈ P)
    (neg_one : -1 ∉ P) :
    RingPreordering R where
  carrier := P
  add_mem' {x y} := by simpa using add
  mul_mem' {x y} := by simpa using mul
  zero_mem' := by simpa using sq 0
  one_mem' := by simpa using sq 1

@[deprecated "no replacement" (since := "2026-10-28"), simp]
theorem mem_mk' {x : R} : x ∈ mk' P add mul sq neg_one ↔ x ∈ P := .rfl

@[deprecated "no replacement" (since := "2026-10-28"), simp, norm_cast]
theorem coe_mk' : mk' P add mul sq neg_one = P := rfl

end mk'

section ne_top

@[deprecated Subsemiring.IsPreordering.one_notMem_support +typeChanged (since := "2026-10-28")]
theorem one_notMem_supportAddSubgroup (P : RingPreordering R) : 1 ∉ P.supportAddSubgroup :=
  fun h => RingPreordering.neg_one_notMem P h.2

@[deprecated Subsemiring.IsPreordering.one_notMem_support +typeChanged (since := "2026-10-28")]
theorem one_notMem_support (P : RingPreordering R) [P.HasIdealSupport] : 1 ∉ P.support := by
  simpa using one_notMem_supportAddSubgroup P

@[deprecated Subsemiring.IsPreordering.support_ne_top +typeChanged (since := "2026-10-28")]
theorem supportAddSubgroup_ne_top (P : RingPreordering R) : P.supportAddSubgroup ≠ ⊤ :=
  fun h => RingPreordering.neg_one_notMem P (by simp [h] : 1 ∈ P.supportAddSubgroup).2

@[deprecated Subsemiring.IsPreordering.support_ne_top +typeChanged (since := "2026-10-28")]
theorem support_ne_top (P : RingPreordering R) [P.HasIdealSupport] : P.support ≠ ⊤ := by
  apply_fun Submodule.toAddSubgroup
  simpa using supportAddSubgroup_ne_top P

@[deprecated "use the default constructor and
`Subsemiring.IsPreordering.support_ne_top`" (since := "2026-10-28")]
theorem IsOrdering.mk' (P : RingPreordering R) [HasMemOrNegMem P]
    (h : ∀ {x y}, x * y ∈ P.support → x ∈ P.support ∨ y ∈ P.support) : P.IsOrdering where
  ne_top' := support_ne_top P
  mem_or_mem' := h

end ne_top

namespace HasIdealSupport

@[deprecated "no replacement" (since := "2026-10-28")]
theorem smul_mem (P : RingPreordering R) [P.HasIdealSupport]
    (x : R) {a : R} (h₁a : a ∈ P) (h₂a : -a ∈ P) : x * a ∈ P := by
  rw [hasIdealSupport_iff] at ‹P.HasIdealSupport›
  simp [*]

@[deprecated "no replacement" (since := "2026-10-28")]
theorem neg_smul_mem (P : RingPreordering R) [P.HasIdealSupport]
    (x : R) {a : R} (h₁a : a ∈ P) (h₂a : -a ∈ P) : -(x * a) ∈ P := by
  rw [hasIdealSupport_iff] at ‹P.HasIdealSupport›
  simp [*]

end HasIdealSupport

@[deprecated
Subsemiring.IsPreordering.mul_mem_support_of_right +typeChanged (since := "2026-10-28")]
theorem hasIdealSupport_of_isUnit_two {P : RingPreordering R} (h : IsUnit (2 : R)) :
    P.HasIdealSupport := by
  rw [hasIdealSupport_iff]
  intro x a _ _
  rcases h.exists_right_inv with ⟨half, h2⟩
  set y := (1 + x) * half
  set z := (1 - x) * half
  rw [show x = y ^ 2 - z ^ 2 by
    linear_combination (-x - x * half * 2) * h2]
  ring_nf
  aesop (add simp sub_eq_add_neg)

@[deprecated
Subsemiring.IsPreordering.mul_mem_support_of_right +typeChanged (since := "2026-10-28")]
instance (P : RingPreordering R) [h : Fact (IsUnit (2 : R))] : P.HasIdealSupport :=
    hasIdealSupport_of_isUnit_two h.out

section Field

variable {F : Type*} [Field F]

set_option linter.deprecated false in
@[deprecated Subsemiring.IsPreordering.isPointed +typeChanged (since := "2026-10-28"),
  aesop unsafe 70% apply]
protected theorem eq_zero_of_mem_of_neg_mem
    {P : RingPreordering F} {x} (h : x ∈ P) (h2 : -x ∈ P) : x = 0 := by
  by_contra
  have mem : -x * x⁻¹ ∈ P := by aesop (erase simp neg_mul)
  field_simp at mem
  exact RingPreordering.neg_one_notMem P mem

@[deprecated Subsemiring.IsPreordering.isPointed +typeChanged (since := "2026-10-28")]
theorem supportAddSubgroup_eq_bot (P : RingPreordering F) : P.supportAddSubgroup = ⊥ := by
  ext; aesop (add simp mem_supportAddSubgroup)

@[deprecated "no replacement" (since := "2026-10-28")]
instance (P : RingPreordering F) : P.HasIdealSupport where
  smul_mem_support := by simp [supportAddSubgroup_eq_bot]

@[deprecated Subsemiring.IsPreordering.isPointed +typeChanged (since := "2026-10-28"), simp]
theorem support_eq_bot (P : RingPreordering F) : P.support = ⊥ := by
  exact Submodule.toAddSubgroup_eq_bot.mp (supportAddSubgroup_eq_bot P)

@[deprecated "no replacement" (since := "2026-10-28")]
instance (P : RingPreordering F) : P.support.IsPrime := by simpa using Ideal.isPrime_bot

end Field

@[deprecated Subsemiring.IsPreordering.isOrdering_iff +typeChanged (since := "2026-10-28")]
theorem isOrdering_iff {P : RingPreordering R} :
    P.IsOrdering ↔ ∀ a b : R, -(a * b) ∈ P → a ∈ P ∨ b ∈ P := by
  refine ⟨fun _ a b _ => ?_, fun h => ?_⟩
  · by_contra
    have : a * b ∈ P := by simpa using mul_mem (by aesop : -a ∈ P) (by aesop : -b ∈ P)
    have : a ∈ P.support ∨ b ∈ P.support :=
      Ideal.IsPrime.mem_or_mem inferInstance (by simp_all [mem_support])
    simp_all [mem_support]
  · have : HasMemOrNegMem P := ⟨by simp [h]⟩
    refine IsOrdering.mk' P (fun {x y} _ => ?_)
    by_contra
    have := h (-x) y
    have := h (-x) (-y)
    have := h x y
    have := h x (-y)
    cases (by aesop : x ∈ P ∨ -x ∈ P) <;> simp_all [mem_support]

end RingPreordering
