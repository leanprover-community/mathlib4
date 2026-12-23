/-
Copyright (c) 2022 David Kurniadi Angdinata. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: David Kurniadi Angdinata
-/
module

public import Mathlib.GroupTheory.QuotientGroup.UnitsModPow
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.AdicValuation.Valuation

import Mathlib.GroupTheory.FiniteAbelian.Basic

/-!
# `S`-integers and `S`-units of fraction fields of Dedekind domains

Let `K` be the field of fractions of a Dedekind domain `R`, and let `S` be a set of prime ideals in
the height one spectrum of `R`. An `S`-integer of `K` is defined to have `v`-adic valuation at most
one for all primes ideals `v` away from `S`, whereas an `S`-unit of `Kˣ` is defined to have `v`-adic
valuation exactly one for all prime ideals `v` away from `S`.

This file defines the subalgebra of `S`-integers of `K` and the subgroup of `S`-units of `Kˣ`, where
`K` can be specialised to the case of a number field or a function field separately.

## Main definitions

* `Set.integer`: `S`-integers.
* `Set.unit`: `S`-units.
* `Localization.submonoid`: the submonoid of non-zero elements of `R` that are not contained in any
  prime ideal away from `S`.
* `Set.unitValuation`: the valuations of an `S`-unit at the primes in `S`.

## Main statements

* `IsDedekindDomain.isLocalizationSInteger`: The ring of `S`-integers is a localization of `R` if
  every class in the class group has finite order.
* `IsDedekindDomain.isDedekindDomainSInteger`: The ring of `S`-integers of a Dedekind domain with
  every class in the class group of finite order is a Dedekind domain.
* `Set.unitEquivUnitsInteger`: The group of `S`-units is the group of units of the `S`-integers.
* `IsDedekindDomain.integer_empty`: The ring of `∅`-integers is the usual ring of integers.
* `IsDedekindDomain.unit_empty`: The group of `∅`-units is the usual group of units.
* An unnamed instance that says the `S`-units are finitely generated when `S` is finite and `Rˣ`
  is finitely generated.

## References

* {cite "marcus1977number"}[D Marcus, _Number Fields_]
* {cite "cassels1967algebraic"}[J W S Cassels, A Fröhlich, _Algebraic Number Theory_]
* {cite "Neukirch1992"}[J Neukirch, _Algebraic Number Theory_]

## TODO

* Add a proof that the group of `S`-units is the kernel of a map to a product.
* If `S` is finite and the class group of `R` is torsion, then the range of `Set.unitValuation` has
  finite index, so the rank of the `S`-units is the rank of `Rˣ` plus the cardinality of `S`
  (the rank part of Dirichlet's `S`-unit theorem).

## Tags

S-integer, S-unit
-/

@[expose] public noncomputable section

open IsDedekindDomain

open scoped nonZeroDivisors

universe u v

variable {R : Type u} [CommRing R] (S : Set <| HeightOneSpectrum R)
  (K : Type v) [Field K] [Algebra R K] [IsFractionRing R K]

/-! ## `S`-integers -/

namespace Set

variable [IsDedekindDomain R]

/-- The `R`-subalgebra of `S`-integers of `K`. -/
@[simps!]
def integer : Subalgebra R K :=
  {
    (⨅ (v) (_ : v ∉ S), (v.valuation K).valuationSubring.toSubring).copy
        {x : K | ∀ (v) (_ : v ∉ S), v.valuation K x ≤ 1} <|
      Set.ext fun _ => by simp [SetLike.mem_coe] with
    algebraMap_mem' := fun x v _ => v.valuation_le_one x }

theorem integer_eq :
    (S.integer K).toSubring =
      ⨅ (v) (_ : v ∉ S), (v.valuation K).valuationSubring.toSubring :=
  SetLike.ext' <| by ext; simp

theorem integer_valuation_le_one (x : S.integer K) {v : HeightOneSpectrum R} (hv : v ∉ S) :
    v.valuation K x ≤ 1 :=
  x.property v hv

variable {S} in
@[gcongr]
theorem integer_mono {T : Set (HeightOneSpectrum R)} (h : S ⊆ T) : S.integer K ≤ T.integer K :=
  fun _ hx v ↦ hx v ∘ mt (@h v)

end Set

namespace Localization

/-- The submonoid of non-zero elements of `R` that are not contained in any non-zero prime ideal
    away from `S`. -/
def submonoid : Submonoid R := Ideal.sInfPrimeCompl
  ((fun v : HeightOneSpectrum R ↦ v.asIdeal) '' Sᶜ)
  (by rintro _ ⟨v, _, rfl⟩; exact v.isPrime) ⊓ nonZeroDivisors R

@[simp]
lemma mem_submonoid_iff {r : R} :
    r ∈ submonoid S ↔ (∀ v ∉ S, r ∉ v.asIdeal) ∧ r ∈ nonZeroDivisors R := by
  simp [submonoid]

@[simp]
lemma submonoid_eq_primeCompl (P : HeightOneSpectrum R) :
    submonoid {P}ᶜ = Ideal.primeCompl P ⊓ nonZeroDivisors R := by
  ext
  simp

lemma submonoid_le_nonZeroDivisors : submonoid S ≤ R⁰ := inf_le_right

end Localization

instance [IsDomain R] [Finite (ClassGroup R)] : Fact (IsMulTorsion (ClassGroup R)) :=
  ⟨isMulTorsion_of_finite⟩

variable [IsDedekindDomain R]

namespace IsDedekindDomain

variable (R)

/-- If `S` is the whole set of places of `K`, then the `S`-integers are the whole of `K`. -/
@[simp] lemma integer_univ : (Set.univ : Set (HeightOneSpectrum R)).integer K = ⊤ := by
  ext
  tauto

/-- If `S` is the empty set, then the `S`-integers are the minimal `R`-subalgebra of `K` (which is
just `R` itself, via `Algebra.botEquivOfInjective` and `IsFractionRing.injective`). -/
@[simp] lemma integer_empty : (∅ : Set (HeightOneSpectrum R)).integer K = ⊥ := by
  ext x
  simp only [Set.integer, Set.mem_empty_iff_false, not_false_eq_true, true_implies]
  refine ⟨HeightOneSpectrum.mem_integers_of_valuation_le_one K x, ?_⟩
  rintro ⟨y, rfl⟩ v
  exact v.valuation_le_one y

open Ideal IsDedekindDomain.HeightOneSpectrum in
lemma exists_mul_algebraMap_eq_algebraMap [Fact (IsMulTorsion (ClassGroup R))]
    (z : S.integer K) : ∃ x : R × Localization.submonoid S,
      z * algebraMap R (S.integer K) x.2 = algebraMap R (S.integer K) x.1 := by
  -- `D` is the ideal of denominators of `z`.
  let D : Ideal R := (1 : Submodule R K).colon (Submodule.span R {(z : K)})
  have hD {r : R} : r ∈ D ↔ ∃ b : R, algebraMap R K b = algebraMap R K r * z := by
    simp [D, Submodule.mem_colon_singleton, Submodule.mem_one, Algebra.smul_def]
  have hD_ne_zero : D ≠ 0 := by
    obtain ⟨⟨a, b⟩, h⟩ := IsLocalization.surj R⁰ (z : K)
    exact fun h0 ↦ nonZeroDivisors.ne_zero b.property <| by
      simpa [h0] using hD.2 ⟨a, ((mul_comm _ _).trans h).symm⟩
  -- `D` is not contained in any prime `v ∉ S`, since `z` is a `v`-integer for such `v`.
  have hD_not_le {v : HeightOneSpectrum R} (hv : v ∉ S) : ¬ D ≤ v.asIdeal := fun hle ↦ by
    obtain ⟨n, d, hnd⟩ :=
      exists_primeCompl_mul_eq_of_integer v (z : K) (Set.integer_valuation_le_one S K z hv)
    exact d.property (hle (hD.2 ⟨n, ((mul_comm _ _).trans hnd).symm⟩))
  -- Since the class group is torsion, `D ^ n = (α)` for some `n ≠ 0` and `α ∈ R`.
  obtain ⟨n, hn, α, hα⟩ := ClassGroup.exists_pow_isPrincipal Fact.out D
  have hα_mem : α ∈ D := pow_le_self hn (hα ▸ Submodule.mem_span_singleton_self α)
  obtain ⟨β, hβ⟩ := hD.1 hα_mem
  have hα_mem' : α ∈ Localization.submonoid S := by
    rw [Localization.mem_submonoid_iff, mem_nonZeroDivisors_iff_ne_zero]
    refine ⟨?_, ?_⟩
    · intro v hv hαv
      exact hD_not_le hv <| IsPrime.le_of_pow_le <|
        hα.trans_le ((span_singleton_le_iff_mem v.asIdeal).2 hαv)
    · intro rfl
      exact hD_ne_zero (pow_eq_zero_iff hn |>.1 (by simp [hα]))
  exact ⟨(β, ⟨α, hα_mem'⟩), SetLike.coe_eq_coe.mp ((hβ.trans (mul_comm _ _)).symm)⟩

/-- When every class in the class group has finite order, the ring of `S`-integers is the
  localization of `R` at `Localization.submonoid S`, the submonoid of non-zero elements of `R`
  not contained in any prime ideal away from `S`. -/
instance isLocalizationSInteger [Fact (IsMulTorsion (ClassGroup R))] :
    IsLocalization (Localization.submonoid S) <| S.integer K where
  map_units := by
    rintro ⟨r, hr⟩
    have h₀ : algebraMap R K r ≠ 0 :=
      IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hr.2
    refine ⟨⟨⟨_, fun v _ ↦ v.valuation_le_one r⟩, ⟨(algebraMap R K r)⁻¹,
        fun _ _ ↦ by simp_all [HeightOneSpectrum.valuation_of_algebraMap,
          HeightOneSpectrum.intValuation_eq_one_iff.2]⟩,
      by simp [Subtype.ext_iff, h₀], by simp [Subtype.ext_iff, h₀]⟩, rfl⟩
  surj := exists_mul_algebraMap_eq_algebraMap R S K
  exists_of_eq := fun h ↦
    ⟨1, by simpa using (IsFractionRing.injective R K (congrArg Subtype.val h))⟩

/-- The ring of `S`-integers is a Dedekind domain when every element in the class group has finite
  order. -/
instance isDedekindDomainSInteger [Fact (IsMulTorsion (ClassGroup R))] :
    IsDedekindDomain (S.integer K) :=
  IsLocalization.isDedekindDomain _ (Localization.submonoid_le_nonZeroDivisors S) _

end IsDedekindDomain

/-! ## `S`-units -/

namespace Set

/-- The subgroup of `S`-units of `Kˣ`. -/
@[simps!]
def unit : Subgroup Kˣ :=
  (⨅ (v) (_ : v ∉ S), (v.valuation K).valuationSubring.unitGroup).copy
      {x : Kˣ | ∀ (v) (_ : v ∉ S), (v : HeightOneSpectrum R).valuation K x = 1} <|
    Set.ext fun _ => by
      simp only [mem_ofPred, SetLike.mem_coe, Subgroup.mem_iInf, Valuation.mem_unitGroup_iff]

theorem unit_eq :
    S.unit K = ⨅ (v) (_ : v ∉ S), (v.valuation K).valuationSubring.unitGroup :=
  Subgroup.copy_eq _ _ _

theorem unit_valuation_eq_one (x : S.unit K) {v : HeightOneSpectrum R} (hv : v ∉ S) :
    v.valuation K (x : Kˣ) = 1 :=
  x.property v hv

variable {S} in
@[gcongr]
theorem unit_mono {T : Set (HeightOneSpectrum R)} (h : S ⊆ T) : S.unit K ≤ T.unit K :=
  fun _ hx v ↦ hx v ∘ mt (@h v)

/-- The group of `S`-units is the group of units of the ring of `S`-integers. -/
@[simps apply_val_coe symm_apply_coe]
def unitEquivUnitsInteger : S.unit K ≃* (S.integer K)ˣ where
  toFun x :=
    ⟨⟨((x : Kˣ) : K), fun v hv => (x.property v hv).le⟩,
      ⟨((x⁻¹ : Kˣ) : K), fun v hv => (x⁻¹.property v hv).le⟩,
      Subtype.ext x.val.val_inv, Subtype.ext x.val.inv_val⟩
  invFun x :=
    ⟨Units.mk0 x fun hx => x.ne_zero (ZeroMemClass.coe_eq_zero.mp hx),
    fun v hv =>
      eq_one_of_one_le_mul_left (x.val.property v hv) (x.inv.property v hv) <|
        Eq.ge <| by
          rw [← map_mul, Units.val_mk0, Subtype.mk_eq_mk.mp x.val_inv, map_one]⟩
  map_mul' _ _ := by ext; rfl

end Set

variable (R) in
lemma IsDedekindDomain.unit_empty :
    (∅ : Set (HeightOneSpectrum R)).unit K = (Units.map (algebraMap R K : R →* K)).range := by
  ext
  refine ⟨fun hx ↦ ?_, fun ⟨u, hu⟩ v ↦ hu ▸ by simp [v.asIdeal.notMem_of_isUnit u.isUnit]⟩
  obtain ⟨a, ha⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ (hx · id |>.le)
  obtain ⟨b, hb⟩ := HeightOneSpectrum.mem_integers_of_valuation_le_one K _ (inv_mem hx · id |>.le)
  exact ⟨.mkOfMulEqOne a b <| FaithfulSMul.algebraMap_injective R K <| by simp_all, Units.ext ha⟩

/-! ## Valuations of non-zero elements -/

namespace IsDedekindDomain.HeightOneSpectrum

open WithZero Units

variable {K} (v : HeightOneSpectrum R)

/-- The multiplicative `v`-adic valuation on `Kˣ`. -/
def valuationOfNeZero : Kˣ →* Multiplicative ℤ :=
  unitsWithZeroEquiv.toMonoidHom.comp <| map <| v.valuation K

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
  rw [valuationOfNeZero_eq_iff, coe_map, eq_iff_le_not_lt]
  constructor
  · exact v.valuation_le_one x
  · obtain ⟨x, _, hx, _⟩ := x
    change ¬v.valuation K (algebraMap R K x) < 1
    apply_fun v.intValuation at hx
    rw [map_one, map_mul] at hx
    rw [not_lt, ← hx, ← mul_one <| v.valuation _ _, valuation_of_algebraMap]
    gcongr
    exact v.intValuation_le_one _

/-- The multiplicative `v`-adic valuation on `Kˣ` modulo `n`-th powers. -/
def valuationOfNeZeroMod (n : ℕ) : ModPow K n →* Multiplicative (ZMod n) :=
  QuotientGroup.lift _ ((Int.castAddHom (ZMod n)).toMultiplicative.comp v.valuationOfNeZero) <| by
    rintro _ ⟨x, rfl⟩
    simp

@[simp]
theorem valuationOfNeZeroMod_mk (n : ℕ) (x : Kˣ) :
    v.valuationOfNeZeroMod n (x : ModPow K n) = .ofAdd ((v.valuationOfNeZero x).toAdd : ZMod n) :=
  rfl

theorem valuationOfNeZeroMod_mk_eq_one_iff {n : ℕ} {x : Kˣ} :
    v.valuationOfNeZeroMod n (x : ModPow K n) = 1 ↔ (n : ℤ) ∣ log (v.valuation K x) := by
  simp [ZMod.intCast_zmod_eq_zero_iff_dvd]

theorem valuation_of_unit_mod_eq (n : ℕ) (x : Rˣ) :
    v.valuationOfNeZeroMod n (map (algebraMap R K : R →* K) x : ModPow K n) = 1 := by
  simp

end IsDedekindDomain.HeightOneSpectrum

/-! ## Valuations on S-units -/

namespace Set

open IsDedekindDomain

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

/-! ## Finite generation of `S`-units -/

variable {S K} in
/-- The `S`-units are finitely generated when the units (of `R`) are and `S` is finite.
For the ring of integers of a number field this is the finite generation in
**Dirichlet's S-unit theorem**. -/
instance [IsMulFG Rˣ] [Finite S] : IsMulFG (S.unit K) :=
  have : IsMulFG ((∅ : Set (HeightOneSpectrum R)).unit K) := unit_empty R K ▸ inferInstance
  .of_ker_le (S.unitValuation K) <|
    (S.ker_unitValuation K).trans_le (Subgroup.inclusion_range (unit_mono K S.empty_subset)).ge

variable {S K} in
/-- The `S`-units are finitely generated when the units (of `R`) are and `S` is finite.
For the ring of integers of a number field this is the finite generation in
**Dirichlet's S-unit theorem**. -/
instance [IsMulFG Rˣ] [Finite S] : IsMulFG (S.integer K)ˣ :=
  let e := unitEquivUnitsInteger S K
  .of_injective (e.symm : _ →* S.unit K) <| EquivLike.injective e.symm

end Set
