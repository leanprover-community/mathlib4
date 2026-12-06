/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning
-/
module

public import Mathlib.NumberTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.DiscreteValuationRing.Basic
public import Mathlib.RingTheory.LocalRing.Length
public import Mathlib.RingTheory.LocalRing.ResidueField.Separable
public import Mathlib.RingTheory.Unramified.LocalRing

import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.QuasiFinite.Basic

/-!
# Ramification index

Let `S/R` be an extension of rings, and let `q` be a prime ideal of `S` lying over a prime ideal
`p` of `R`. Let `Sq` be the localization of `S` and `q`, and let `pSq` be the image of `p` in `Sq`.
Then the ramification index of `q` over `R` is defined to be the length of the quotient `Sq/pSq` as
an `Sq`-module.

## Main definitions

* `Ideal.ramificationIdx q R`: The ramification index of `q` over `R`.

## Main statements

* `ramificationIdx'_eq_ramificationIdx`: The ramification index agrees with the usual definition in
  the case of Dedekind domains.
* `ramificationIdx_tower`: Ramification index is multiplicative in towers.
-/

@[expose] public section

namespace Ideal

section

variable {S : Type*} [CommRing S] (q : Ideal S) (R : Type*) [CommRing R] [Algebra R S]

open scoped Classical in
/-- Let `S/R` be an extension of rings, and let `q` be a prime ideal of `S` lying over a prime ideal
`p` of `R`. Let `Sq` be the localization of `S` and `q`, and let `pSq` be the image of `p` in `Sq`.
Then the ramification index of `q` over `R` is defined to be the length of the quotient `Sq/pSq` as
an `Sq`-module.

When `q` is not prime, we use a junk value of `0`.

This will eventually replace the existing definition of `Ideal.ramificationIdx'`. -/
noncomputable def ramificationIdx : ℕ :=
  if _ : q.IsPrime then
    letI Sq := Localization.AtPrime q
    (Module.length Sq (Sq ⧸ (q.under R).map (algebraMap R Sq))).toNat
  else 0

theorem ramificationIdx_def [q.IsPrime] :
    letI Sq := Localization.AtPrime q
    q.ramificationIdx R = (Module.length Sq (Sq ⧸ (q.under R).map (algebraMap R Sq))).toNat :=
  dite_eq_left _

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_def := ramificationIdx_def

theorem ramificationIdx_of_not_isPrime (hq : ¬ q.IsPrime) : q.ramificationIdx R = 0 :=
  dite_eq_right hq

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_of_not_isPrime :=
  ramificationIdx_of_not_isPrime

theorem ramificationIdx_eq_one [q.IsPrime] [Algebra.EssFiniteType R S]
    [Algebra.IsUnramifiedAt R q] : q.ramificationIdx R = 1 := by
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  let : Algebra Rp Sq := Localization.AtPrime.algebraOfLiesOver p q
  have : Algebra.EssFiniteType Rp Sq := Algebra.EssFiniteType.of_comp R Rp Sq
  rw [ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one, Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff,
    IsScalarTower.algebraMap_eq R Rp Sq, RingHom.coe_comp, ← map_map,
    Localization.AtPrime.map_eq_maximalIdeal]
  exact Algebra.FormallyUnramified.map_maximalIdeal

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_eq_one := ramificationIdx_eq_one

/-- The ramification index of the zero ideal is `1`. -/
@[simp]
theorem ramificationIdx_bot_eq_one [IsDomain S] : (⊥ : Ideal S).ramificationIdx R = 1 := by
  let Sq := Localization.AtPrime (⊥ : Ideal S)
  rw [ramificationIdx_def, IsScalarTower.algebraMap_eq R S Sq, RingHom.coe_comp, ← Ideal.map_map,
    Ideal.under, map_comap_bot, map_bot, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one,
    Module.length_eq_one_iff, isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def,
    IsLocalRing.isMaximal_iff, ← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_bot]

variable {q R} in
theorem ramificationIdx_eq_one_iff_of_isSeparable [q.IsPrime] [Algebra.EssFiniteType R S]
    [Algebra (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [IsScalarTower R (Localization.AtPrime (q.under R)) (Localization.AtPrime q)]
    [Algebra.IsSeparable (q.under R).ResidueField q.ResidueField] :
    q.ramificationIdx R = 1 ↔ Algebra.IsUnramifiedAt R q := by
  refine ⟨fun h ↦ ?_, fun _ ↦ ramificationIdx_eq_one q R⟩
  rw [ramificationIdx_def, ENat.toNat_eq_iff_eq_natCast, Nat.cast_one, Module.length_eq_one_iff,
    isSimpleModule_iff_isCoatom, ← Ideal.isMaximal_def, IsLocalRing.isMaximal_iff] at h
  let p := q.under R
  let Rp := Localization.AtPrime p
  let Sq := Localization.AtPrime q
  have := Algebra.EssFiniteType.of_comp R Rp Sq
  suffices Algebra.FormallyUnramified Rp Sq from Algebra.FormallyUnramified.comp R Rp Sq
  rw [Algebra.FormallyUnramified.iff_map_maximalIdeal_eq,
    ← Localization.AtPrime.map_eq_maximalIdeal, map_map, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq]
  exact ⟨‹_›, h⟩

variable {q R} in
theorem ramificationIdx_eq_one_iff [q.IsPrime] [Algebra.EssFiniteType R S]
    [Algebra.HasSeparableResidueFieldsAt R S (q.under R)] :
    q.ramificationIdx R = 1 ↔ Algebra.IsUnramifiedAt R q := by
  let := Localization.AtPrime.algebraOfLiesOver (q.under R) q
  exact ramificationIdx_eq_one_iff_of_isSeparable

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_eq_one_iff :=
  ramificationIdx_eq_one_iff

end

section

variable {R S T : Type*} [CommRing R] [CommRing S] [CommRing T]
  [Algebra R S] [Algebra R T] [Algebra S T] [IsScalarTower R S T]
  (p : Ideal R) (q : Ideal S) (r : Ideal T)

theorem ramificationIdx_eq [q.LiesOver p] [q.IsPrime] :
    letI Sq := Localization.AtPrime q
    q.ramificationIdx R = (Module.length Sq (Sq ⧸ p.map (algebraMap R Sq))).toNat := by
  rw [ramificationIdx_def, over_def q p]

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_eq := ramificationIdx_eq

theorem ramificationIdx_pos_of_mem_minimalPrimes [q.LiesOver p] [q.IsPrime]
    (hq : q ∈ (p.map (algebraMap R S)).minimalPrimes)
    [IsNoetherianRing (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q)))] :
    0 < q.ramificationIdx R := by
  let Sq := Localization.AtPrime q
  have hmax := IsLocalRing.maximalIdeal.isMaximal Sq
  rw [ramificationIdx_eq p q]
  apply ENat.toNat_pos
  · rw [← pos_iff_ne_zero, Module.length_pos_iff, Submodule.Quotient.nontrivial_iff,
      IsScalarTower.algebraMap_eq R S, RingHom.coe_comp, ← map_map, ← lt_top_iff_ne_top,
      q.over_def p]
    grw [map_mono map_comap_le, Localization.AtPrime.map_eq_maximalIdeal, hmax.lt_top]
  · rw [Module.length_eq_of_surjective (R := Sq ⧸ p.map (algebraMap R Sq)) Quotient.mk_surjective,
      Module.length_ne_top_iff, ← isArtinianRing_iff_isFiniteLength,
      isArtinianRing_iff_krullDimLE_zero, Ring.krullDimLE_zero_iff]
    intro r hr
    apply isMaximal_of_isIntegral_of_isMaximal_under (R := Sq)
    have key : map (algebraMap R S) p ≤ under S r := by
      have := r.ker_le_comap (algebraMap Sq _)
      rw [Ideal.Quotient.algebraMap_eq, mk_ker, map_le_iff_le_comap] at this
      rwa [map_le_iff_le_comap]
    have h1 := hq.2 (y := r.under S) ⟨hr.under S, key⟩
    simp_rw [← Localization.AtPrime.under_maximalIdeal (I := q),
      ← under_under (A := S) (B := Sq) (C := Sq ⧸ _),
      IsLocalization.under_le_under_iff q.primeCompl Sq] at h1
    rwa [← hmax.eq_of_le IsPrime.ne_top' (h1 (IsLocalRing.le_maximalIdeal_of_isPrime (r.under Sq)))]

variable {p} in
/-- This theorem proves positivity of `ramificationIdx` when `S` is a Dedekind domain.

In particular, the dimension and Noetherian assumptions hold under `[IsDedekindDomain S]`.

See `Ideal.ramificationIdx_pos` for a version that holds when `S` is finite as an `R`-module. -/
theorem ramificationIdx_pos_of_isDedekindDomain [q.IsPrime] [q.LiesOver p]
    (hp : p.map (algebraMap R S) ≠ ⊥) [Ring.DimensionLEOne S]
    [IsNoetherianRing (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q)))] :
    0 < q.ramificationIdx R :=
  ramificationIdx_pos_of_mem_minimalPrimes p q
    (mem_minimalPrimes_of_ne_bot hp (map_le_of_le_comap (q.over_def p).le))

variable {p} in
/-- This theorem proves positivity of `ramificationIdx` when `S` is a Dedekind domain.

In particular, the dimension and Noetherian assumptions hold under `[IsDedekindDomain S]`.

See `Ideal.ramificationIdx_pos` for a version that holds when `S` is finite as an `R`-module. -/
theorem ramificationIdx_pos_of_isDedekindDomain' [q.IsPrime] [q.LiesOver p]
    (hp : p ≠ ⊥) [FaithfulSMul R S] [Ring.DimensionLEOne S]
    [IsNoetherianRing (Localization.AtPrime q ⧸ p.map (algebraMap R (Localization.AtPrime q)))] :
    0 < q.ramificationIdx R :=
  ramificationIdx_pos_of_isDedekindDomain q (map_ne_bot_of_ne_bot hp)

variable (R) in
/-- This theorem proves positivity of `ramificationIdx` when `S` is finite as an `R`-module.

In particular, the integrality and Noetherian assumptions hold under `[Module.Finite R S]`.

See `Ideal.ramificationIdx_pos_of_isDedekindDomain` for a version that holds when `S` is a Dedekind
domain. -/
theorem ramificationIdx_pos [q.IsPrime] [Algebra.IsIntegral R S]
    [IsNoetherianRing (Localization.AtPrime q ⧸
      (q.under R).map (algebraMap R (Localization.AtPrime q)))] :
    0 < q.ramificationIdx R :=
  ramificationIdx_pos_of_mem_minimalPrimes (q.under R) q (IsIntegral.mem_minimalPrimes_map_under q)

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_pos := ramificationIdx_pos

namespace IsDedekindDomain

open UniqueFactorizationMonoid IsLocalization.AtPrime

theorem ramificationIdx_eq_of_map_eq_pow [q.LiesOver p] [q.IsPrime] (e : ℕ)
    [IsDomain (Localization.AtPrime q)] [IsDiscreteValuationRing (Localization.AtPrime q)]
    (hpS : p.map (algebraMap R (Localization.AtPrime q)) = IsLocalRing.maximalIdeal _ ^ e) :
    q.ramificationIdx R = e := by
  rw [ramificationIdx_eq p q, hpS, IsDiscreteValuationRing.length_quotient_pow_maximalIdeal,
    ENat.toNat_natCast]

theorem ramificationIdx_eq_normalizedFactors_count [IsDedekindDomain S]
    [q.LiesOver p] (hp0 : p.map (algebraMap R S) ≠ ⊥) :
    q.ramificationIdx R = (normalizedFactors (p.map (algebraMap R S))).count q := by
  by_cases hq : q.IsPrime; swap
  · rw [ramificationIdx_of_not_isPrime q R hq, eq_comm, Multiset.count_eq_zero]
    contrapose hq
    exact isPrime_of_prime (prime_of_normalized_factor q hq)
  have hq0 : q ≠ ⊥ := ne_bot_of_le_ne_bot hp0 (map_le_of_le_comap (q.over_def p).le)
  have : q.IsMaximal := hq.isMaximal hq0
  obtain ⟨I, hqI, h⟩ := Ideal.eq_prime_pow_mul_coprime hp0 q
  replace hqI : ¬ I ≤ q := by
    contrapose! hqI
    rw [sup_of_le_left hqI]
    exact hq.ne_top
  have := isDiscreteValuationRing_of_dedekind_domain S hq0 (Localization.AtPrime q)
  apply ramificationIdx_eq_of_map_eq_pow p q
  conv_lhs => rw [IsScalarTower.algebraMap_eq R S, RingHom.coe_comp, ← map_map, h, Ideal.map_mul,
    Ideal.map_pow,]
  rw [map_eq_maximalIdeal, map_eq_top_of_not_le (Localization.AtPrime q) hqI, mul_top]

theorem ramificationIdx_eq_factors_count [IsDedekindDomain S]
    [q.LiesOver p] (hp0 : p.map (algebraMap R S) ≠ ⊥) :
    q.ramificationIdx R = (factors (p.map (algebraMap R S))).count q := by
  rw [factors_eq_normalizedFactors, ← ramificationIdx_eq_normalizedFactors_count p q hp0]

open UniqueFactorizationMonoid in
theorem ramificationIdx_eq_multiplicity [IsDedekindDomain S]
    [q.IsPrime] [q.LiesOver p] (hp : p.map (algebraMap R S) ≠ ⊥) :
    q.ramificationIdx R = multiplicity q (p.map (algebraMap R S)) := by
  have hq : q ≠ ⊥ := ne_bot_of_le_ne_bot hp (map_le_of_le_comap (q.over_def p).le)
  rw [ramificationIdx_eq_normalizedFactors_count p q hp,
    multiplicity_eq_of_emultiplicity_eq_some (emultiplicity_eq_count_normalizedFactors
      (prime_of_isPrime hq inferInstance).irreducible hp), normalize_eq]

theorem multiplicity_map_eq_ramificationIdx_mul [IsDedekindDomain S] [IsDedekindDomain R]
    [q.LiesOver p] [q.IsPrime] (hq : q ≠ ⊥) (I : Ideal R) :
    multiplicity q (I.map (algebraMap R S)) = q.ramificationIdx R * multiplicity p I := by
  by_cases hI : I = ⊥
  · simp [hI]
  have hpq : FiniteMultiplicity p I := finiteMultiplicity (isPrime_of_liesOver q p).ne_top hI
  have hqp : q.comap (algebraMap R S) = p := (Ideal.over_def q p).symm
  by_cases hp : p.map (algebraMap R S) = ⊥
  · have hq1 : multiplicity q (I.map (algebraMap R S)) = 0 := by
      by_cases hI : I.map (algebraMap R S) = ⊥
      · rw [hI, bot_eq_zero, multiplicity_zero_right]
      · apply multiplicity_eq_zero_of_not_dvd
        contrapose hI
        rw [dvd_iff_le, map_le_iff_le_comap, hqp] at hI
        grw [eq_bot_iff, hI, hp]
    have hq2 : q.ramificationIdx R = 0 := by
      have := isDiscreteValuationRing_of_dedekind_domain S hq (Localization.AtPrime q)
      rw [ramificationIdx_eq p q, IsScalarTower.algebraMap_eq R S, Module.length_quotient,
        RingHom.coe_comp, ← map_map, hp, map_bot, IsDiscreteValuationRing.coheight_bot,
        ENat.toNat_top]
    rw [hq1, hq2, zero_mul]
  · rw [ramificationIdx_eq_multiplicity p q hp]
    refine multiplicity_map_eq_mul (prime_of_isPrime hq ‹_›) hpq (mapHom (algebraMap R S)) ?_
    simp [dvd_iff_le, map_le_iff_le_comap, hqp]

end IsDedekindDomain

@[deprecated "Use `Ideal.ramificationIdx` instead." (since := "2026-11-30")]
theorem ramificationIdx'_eq_ramificationIdx' [IsDedekindDomain S]
    [q.LiesOver p] [hq : q.IsPrime] (hpS : p.map (algebraMap R S) ≠ ⊥) :
    p.ramificationIdx' q = q.ramificationIdx R := by
  have hq' : q ≠ ⊥ := ne_bot_of_le_ne_bot hpS (map_le_of_le_comap (q.over_def p).le)
  rw [IsDedekindDomain.ramificationIdx'_eq_normalizedFactors_count hpS hq hq',
    IsDedekindDomain.ramificationIdx_eq_normalizedFactors_count p q hpS]

set_option linter.deprecated.deprecatedTarget false in
@[deprecated (since := "2026-07-01")] alias ramificationIdx_eq_ramificationIdx'' :=
  ramificationIdx'_eq_ramificationIdx'

@[deprecated "Use `Ideal.ramificationIdx` instead." (since := "2026-11-30")]
theorem ramificationIdx'_eq_ramificationIdx [IsDomain R] [IsDedekindDomain S]
    [Module.IsTorsionFree R S] [q.LiesOver p] [hq : q.IsPrime] (hp : p ≠ ⊥) :
    p.ramificationIdx' q = q.ramificationIdx R := by
  have hpS : p.map (algebraMap R S) ≠ ⊥ := map_ne_bot_of_ne_bot hp
  exact ramificationIdx'_eq_ramificationIdx' p q hpS

set_option linter.deprecated.deprecatedTarget false in
@[deprecated (since := "2026-07-01")] alias ramificationIdx_eq_ramificationIdx' :=
  ramificationIdx'_eq_ramificationIdx

/-- See `ramificationIdx_tower` for a version that does not assume primality. -/
theorem ramificationIdx_tower' [q.IsPrime] [r.IsPrime] [r.LiesOver q]
    [Algebra (Localization.AtPrime q) (Localization.AtPrime r)]
    [IsScalarTower S (Localization.AtPrime q) (Localization.AtPrime r)]
    [Module.Flat (Localization.AtPrime q) (Localization.AtPrime r)] :
    r.ramificationIdx R = q.ramificationIdx R * r.ramificationIdx S := by
  have : q.LiesOver (r.under R) := LiesOver.tower_bot r q (r.under R)
  let f := (Ideal.quotientEquivAlgOfEq (Localization.AtPrime r)
    (by rw [map_map, ← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq])).trans
      (Algebra.TensorProduct.quotIdealMapEquivTensorQuot (Localization.AtPrime r)
        ((r.under R).map (algebraMap R (Localization.AtPrime q))))
  rw [ramificationIdx_def, ramificationIdx_eq (r.under R), ramificationIdx_eq q,
    f.toLinearEquiv.length_eq, IsLocalRing.length_baseChange, ENat.toNat_mul,
    ← Localization.AtPrime.map_eq_maximalIdeal, map_map, ← RingHom.coe_comp,
    ← IsScalarTower.algebraMap_eq]

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_tower' := ramificationIdx_tower'

/-- See `ramificationIdx_tower'` for a version that only assumes local flatness. -/
theorem ramificationIdx_tower [r.LiesOver q] [Module.Flat S T] :
    r.ramificationIdx R = q.ramificationIdx R * r.ramificationIdx S := by
  by_cases hr : r.IsPrime
  · have : q.IsPrime := isPrime_of_liesOver r q
    let := Localization.AtPrime.algebraOfLiesOver q r
    apply ramificationIdx_tower'
  · rw [ramificationIdx_of_not_isPrime r R hr, ramificationIdx_of_not_isPrime r S hr, mul_zero]

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_tower := ramificationIdx_tower

theorem ramificationIdx_below_dvd [r.LiesOver q] [Module.Flat S T] :
    q.ramificationIdx R ∣ r.ramificationIdx R := by
  use r.ramificationIdx S
  rw [← ramificationIdx_tower]

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_below_dvd := ramificationIdx_below_dvd

theorem ramificationIdx_above_dvd [r.LiesOver q] [Module.Flat S T] :
    r.ramificationIdx S ∣ r.ramificationIdx R := by
  use q.ramificationIdx R
  rw [mul_comm, ← ramificationIdx_tower]

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_above_dvd := ramificationIdx_above_dvd

theorem ramificationIdx_below_le [r.IsPrime] [r.LiesOver q] [Module.Finite R T] [Module.Flat S T] :
    q.ramificationIdx R ≤ r.ramificationIdx R :=
  Nat.le_of_dvd (r.ramificationIdx_pos R) (q.ramificationIdx_below_dvd r)

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_below_le :=
  ramificationIdx_below_le

theorem ramificationIdx_above_le [r.IsPrime] [r.LiesOver q] [Module.Finite R T] [Module.Flat S T] :
    r.ramificationIdx S ≤ r.ramificationIdx R :=
  Nat.le_of_dvd (r.ramificationIdx_pos R) (q.ramificationIdx_above_dvd r)

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_above_le := ramificationIdx_above_le

set_option backward.isDefEq.respectTransparency.types false in
variable (R) in
open Pointwise in
@[simp]
theorem ramificationIdx_smul {G : Type*} [Group G] [MulSemiringAction G S] [SMulCommClass G R S]
    (g : G) : (g • q).ramificationIdx R = q.ramificationIdx R := by
  by_cases hq : q.IsPrime; swap
  · rw [ramificationIdx_of_not_isPrime, ramificationIdx_of_not_isPrime] <;> simpa
  · let p := q.under R
    let f₀ := MulSemiringAction.toAlgAut G R S g
    have hg : g • q = q.map f₀ := q.pointwise_smul_def
    let Sq := Localization.AtPrime q
    have : (map f₀ q).IsPrime := map_isPrime_of_equiv f₀.toRingEquiv
    let Sq' := Localization.AtPrime (q.map f₀)
    let f : Sq ≃ₐ[R] Sq' :=
      Localization.localAlgEquiv q (q.map f₀) f₀
        (comap_map_of_bijective (RingHomClass.toRingHom f₀) f₀.bijective).symm
    let : Algebra Sq Sq' := f.toRingHom.toAlgebra
    have : IsScalarTower R Sq Sq' := IsScalarTower.of_algHom f.toAlgHom
    let e : (Sq ⧸ p.map (algebraMap R Sq)) ≃ₐ[Sq] Sq' ⧸ p.map (algebraMap R Sq') :=
      Ideal.quotientEquivAlg _ _ (AlgEquiv.ofBijective (Algebra.ofId Sq Sq') f.bijective)
        (by rw [IsScalarTower.algebraMap_eq R Sq Sq', Ideal.map_map,
          ← AlgEquiv.toAlgHom_toRingHom, AlgEquiv.toAlgHom_ofBijective, Algebra.toRingHom_ofId,
          RingHom.coe_comp])
    have : (map (⇑f₀) q).LiesOver p := map_equiv_liesOver q p f₀
    rw [hg, ramificationIdx_eq p q, ramificationIdx_eq p (q.map f₀),
      e.toLinearEquiv.length_eq, Module.length_eq_of_surjective f.surjective]

@[deprecated (since := "2026-07-01")] alias ramificationIdx'_smul := ramificationIdx_smul

end

end Ideal
