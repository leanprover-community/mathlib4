/-
Copyright (c) 2026 Michael Stoll. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll
-/
module

public import Mathlib.RingTheory.DedekindDomain.SInteger

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# Finite generation of `S`-units

Let `R` be a Dedekind domain with field of fractions `K`, and let `S` be a set of height one
primes of `R`. Sending an `S`-unit to its valuations at the primes in `S` is a homomorphism to
`S → Multiplicative ℤ` whose kernel is the image of `Rˣ`. So the `S`-units are finitely generated
when `S` is finite and `Rˣ` is finitely generated.

## Main definitions

* `Set.unitValuation`: the valuations of an `S`-unit at the primes in `S`.

## Main statements

* An unnamed instance that says the `S`-units are finitely generated when `S` is finite and `Rˣ`
  is finitely generated.

## TODO

If `S` is finite and the class group of `R` is torsion, then the range of `Set.unitValuation` has
finite index, so the rank of the `S`-units is the rank of `Rˣ` plus the cardinality of `S`
(Dirichlet's `S`-unit theorem).

## Tags

S-unit, finitely generated
-/

@[expose] public section

noncomputable section

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero

universe u v

variable {R : Type u} [CommRing R] [IsDedekindDomain R] {K : Type v} [Field K]
  [Algebra R K] [IsFractionRing R K] (v : HeightOneSpectrum R)

/-! ### Valuations of non-zero elements -/

/-- The multiplicative `v`-adic valuation on `Kˣ`. -/
def valuationOfNeZero : Kˣ →* Multiplicative ℤ :=
  unitsWithZeroEquiv.toMonoidHom.comp <| Units.map <| v.valuation K

@[simp]
theorem valuationOfNeZero_eq (x : Kˣ) : (v.valuationOfNeZero x : ℤᵐ⁰) = v.valuation K x :=
  coe_unitsWithZeroEquiv_eq_units_val _

/-- The multiplicative `v`-adic valuation on `Kˣ`, as a function. -/
@[deprecated valuationOfNeZero +typeChanged (since := "2026-11-29")]
def valuationOfNeZeroToFun (x : Kˣ) : Multiplicative ℤ :=
  v.valuationOfNeZero x

@[deprecated valuationOfNeZero_eq +typeChanged (since := "2026-11-29")]
theorem valuationOfNeZeroToFun_eq (x : Kˣ) :
    (v.valuationOfNeZeroToFun x : ℤᵐ⁰) = v.valuation K x :=
  v.valuationOfNeZero_eq x

theorem valuationOfNeZero_eq_iff {x : Kˣ} {m : Multiplicative ℤ} :
    v.valuationOfNeZero x = m ↔ v.valuation K x = m := by
  rw [← WithZero.coe_inj, valuationOfNeZero_eq]

@[simp]
theorem toAdd_valuationOfNeZero_eq_log (x : Kˣ) :
    (v.valuationOfNeZero x).toAdd = log (v.valuation K x) :=
  congr(log $(v.valuationOfNeZero_eq x))

variable (K) in
theorem valuationOfNeZero_surjective : Function.Surjective (v.valuationOfNeZero (K := K)) := by
  intro m
  obtain ⟨x, hx⟩ := v.valuation_surjective K m
  exact ⟨.mk0 x fun h ↦ by simp [h] at hx, v.valuationOfNeZero_eq_iff.mpr hx⟩

@[simp]
theorem valuation_of_unit_eq (x : Rˣ) :
    v.valuationOfNeZero (Units.map (algebraMap R K : R →* K) x) = 1 := by
  rw [valuationOfNeZero_eq_iff, Units.coe_map, eq_iff_le_not_lt]
  constructor
  · exact v.valuation_le_one x
  · obtain ⟨x, _, hx, _⟩ := x
    change ¬v.valuation K (algebraMap R K x) < 1
    apply_fun v.intValuation at hx
    rw [map_one, map_mul] at hx
    rw [not_lt, ← hx, ← mul_one <| v.valuation _ _, valuation_of_algebraMap]
    gcongr
    exact v.intValuation_le_one _

end IsDedekindDomain.HeightOneSpectrum

/-! ### Valuations on S-units -/

open IsDedekindDomain

namespace Set

variable {R : Type*} [CommRing R] [IsDedekindDomain R] (S : Set (HeightOneSpectrum R))
  (K : Type*) [Field K] [Algebra R K] [IsFractionRing R K]

/-- The valuations of an `S`-unit at the primes in `S`. -/
@[simps!]
def unitValuation : S.unit K →* S → Multiplicative ℤ :=
  .pi fun v ↦ v.val.valuationOfNeZero.comp (S.unit K).subtype

/-- The kernel of `Set.unitValuation` is the group of `∅`-units, that is, the image of `Rˣ`
(`IsDedekindDomain.unit_empty`). -/
theorem ker_unitValuation :
    (S.unitValuation K).ker = ((∅ : Set (HeightOneSpectrum R)).unit K).subgroupOf (S.unit K) := by
  ext x
  simpa [funext_iff, HeightOneSpectrum.valuationOfNeZero_eq_iff] using
    ⟨fun h v _ ↦ (em _).elim (h v) (S.unit_valuation_eq_one K x), fun h v _ ↦ h v id⟩

variable {S K} in
/-- The `S`-units are finitely generated when the units are and `S` is finite.
For the ring of integers of a number field this is the finite generation in **Dirichlet's
`S`-unit theorem**. -/
instance [IsMulFG Rˣ] [Finite S] : IsMulFG (S.unit K) :=
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) := unit_empty R K ▸ inferInstance
  .of_ker_le (S.unitValuation K) <|
    (S.ker_unitValuation K).trans_le (Subgroup.inclusion_range (unit_mono K S.empty_subset)).ge

end Set
