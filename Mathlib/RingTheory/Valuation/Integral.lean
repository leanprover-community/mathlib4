/-
Copyright (c) 2020 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Yakov Pechersky
-/
module

public import Mathlib.RingTheory.IntegralClosure.IntegrallyClosed
public import Mathlib.RingTheory.Valuation.ValuationRing

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Integral elements over the ring of integers of a valuation

The ring of integers is integrally closed inside the original ring.
-/

public section

universe u v w

namespace Valuation

namespace IsIntegers

section CommRing

variable {R : Type u} {Γ₀ : Type v} [CommRing R] [LinearOrderedCommGroupWithZero Γ₀]
variable {v : Valuation R Γ₀} {O : Type w} [CommRing O] [Algebra O R] (hv : IsIntegers v O)
include hv

open Polynomial

lemma isIntegral_iff_v_le_one {x : R} :
    IsIntegral O x ↔ v x ≤ 1 := by
  nontriviality R
  have : Nontrivial O := hv.nontrivial_iff.mpr inferInstance
  constructor
  · rintro ⟨f, hm, hf⟩
    by_cases hn : f.natDegree = 0
    · rw [Polynomial.natDegree_eq_zero] at hn
      obtain ⟨c, rfl⟩ := hn
      simp [map_eq_zero_iff _ hv.hom_inj, hm.ne_zero_of_C] at hf
    simp only [Polynomial.eval₂_eq_sum_range, Finset.sum_range_succ, hm.coeff_natDegree, map_one,
      one_mul, add_eq_zero_iff_eq_neg] at hf
    apply_fun v at hf
    simp only [map_neg, map_pow] at hf
    contrapose! hf
    refine ne_of_lt (v.map_sum_lt ?_ ?_)
    · simp [hn, (hf.trans' (zero_lt_one)).ne']
    · simp only [Finset.mem_range, map_mul, map_pow]
      intro _ hi
      exact mul_lt_of_le_one_of_lt (hv.map_le_one _) <| pow_lt_pow_right₀ hf hi
  · intro h
    obtain ⟨y, rfl⟩ := hv.exists_of_le_one h
    exact ⟨Polynomial.X - .C y, by monicity, by simp⟩

theorem mem_of_integral {x : R} (hx : IsIntegral O x) : x ∈ v.integer :=
  hv.isIntegral_iff_v_le_one.mp hx

protected theorem integralClosure : integralClosure O R = ⊥ :=
  bot_unique fun _ hr =>
    let ⟨x, hx⟩ := hv.exists_of_le_one (hv.mem_of_integral hr)
    Algebra.mem_bot.2 ⟨x, hx⟩

end CommRing

section FractionField

variable {K : Type u} {Γ₀ : Type v} [Field K] [LinearOrderedCommGroupWithZero Γ₀]
variable {v : Valuation K Γ₀} {O : Type w} [CommRing O]
variable [Algebra O K]
variable (hv : IsIntegers v O)

include hv in
theorem isIntegrallyClosed : IsIntegrallyClosed O := by
  have : IsFractionRing O K := hv.isFractionRing
  exact
    (IsIntegrallyClosed.integralClosure_eq_bot_iff K).mp (Valuation.IsIntegers.integralClosure hv)

instance isIntegrallyClosed_integers (v : Valuation K Γ₀) :
    IsIntegrallyClosed v.integer :=
  (Valuation.integer.isIntegers v).isIntegrallyClosed

end FractionField

end IsIntegers

/-! ## Deprecated aliases -/

section Deprecated

variable {R K Γ₀ O : Type*} [CommRing R] [Field K] [LinearOrderedCommGroupWithZero Γ₀]
  [CommRing O]

@[deprecated IsIntegers.isIntegral_iff_v_le_one +typeChanged (since := "2026-11-18")]
lemma Integers.isIntegral_iff_v_le_one [Algebra O R] {v : Valuation R Γ₀} (hv : Integers v O)
    {x : R} : IsIntegral O x ↔ v x ≤ 1 :=
  IsIntegers.isIntegral_iff_v_le_one hv

@[deprecated IsIntegers.mem_of_integral +typeChanged (since := "2026-11-18")]
theorem Integers.mem_of_integral [Algebra O R] {v : Valuation R Γ₀} (hv : Integers v O) {x : R}
    (hx : IsIntegral O x) : x ∈ v.integer :=
  IsIntegers.mem_of_integral hv hx

@[deprecated IsIntegers.integralClosure +typeChanged (since := "2026-11-18")]
protected theorem Integers.integralClosure [Algebra O R] {v : Valuation R Γ₀}
    (hv : Integers v O) : integralClosure O R = ⊥ :=
  IsIntegers.integralClosure hv

@[deprecated IsIntegers.isIntegrallyClosed +typeChanged (since := "2026-11-18")]
theorem Integers.isIntegrallyClosed [Algebra O K] {v : Valuation K Γ₀} (hv : Integers v O) :
    IsIntegrallyClosed O :=
  IsIntegers.isIntegrallyClosed hv

end Deprecated

end Valuation
