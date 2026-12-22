/-
Copyright (c) 2022 María Inés de Frutos-Fernández. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: María Inés de Frutos-Fernández
-/
module

public import Mathlib.Algebra.Order.BigOperators.Ring.Finset
public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import Mathlib.RingTheory.UniqueFactorizationDomain.Finsupp

import Mathlib.Algebra.FiniteSupport.Basic
import Mathlib.Algebra.GroupWithZero.Torsion

/-!
# Factorization of ideals and fractional ideals of Dedekind domains

Every nonzero ideal `I` of a Dedekind domain `R` can be factored as a product `∏_v v^{n_v}` over the
maximal ideals of `R`, where the exponents `n_v` are natural numbers.

Similarly, every nonzero fractional ideal `I` of a Dedekind domain `R` can be factored as a product
`∏_v v^{n_v}` over the maximal ideals of `R`, where the exponents `n_v` are integers. We define
`FractionalIdeal.count K v I` (abbreviated as `val_v(I)` in the documentation) to be `n_v`, and we
prove some of its properties. If `I = 0`, we define `val_v(I) = 0`.

## Main definitions

* `FractionalIdeal.count` : If `I` is a nonzero fractional ideal, `a ∈ R`, and `J` is an ideal of
  `R` such that `I = a⁻¹J`, then we define `val_v(I)` as `(val_v(J) - val_v(a))`. If `I = 0`, we
  set `val_v(I) = 0`.

## Main results

* `Ideal.finite_factors` : Only finitely many maximal ideals of `R` divide a given nonzero ideal.
* `Ideal.finprod_heightOneSpectrum_factorization` : The ideal `I` equals the finprod
  `∏_v v^(val_v(I))`, where `val_v(I)` denotes the multiplicity of `v` in the factorization of `I`
  and `v` runs over the maximal ideals of `R`.
* `FractionalIdeal.finprod_heightOneSpectrum_factorization` : If `I` is a nonzero fractional ideal,
  `a ∈ R`, and `J` is an ideal of `R` such that `I = a⁻¹J`, then `I` is equal to the product
  `∏_v v^(val_v(J) - val_v(a))`.
* `FractionalIdeal.finprod_heightOneSpectrum_factorization'` : If `I` is a nonzero fractional
  ideal, then `I` is equal to the product `∏_v v^(val_v(I))`.
* `FractionalIdeal.finprod_heightOneSpectrum_factorization_principal` : For a nonzero `k = r/s ∈ K`,
  the fractional ideal `(k)` is equal to the product `∏_v v^(val_v(r) - val_v(s))`.
* `FractionalIdeal.finite_factors` : If `I ≠ 0`, then `val_v(I) = 0` for all but finitely many
  maximal ideals of `R`.
* `IsDedekindDomain.exists_sup_span_eq`: For all ideals `0 < I ≤ J`,
  there exists `a` such that `J = I + ⟨a⟩`.
* `ClassGroup.exists_mk0_eq_and_isCoprime`: every ideal class contains an integral ideal coprime
  to a given nonzero ideal.
* `ClassGroup.induction_on_prime`: an induction principle for the class group over the classes of
  prime ideals satisfying a property that passes to divisors.
* `Ideal.map_algebraMap_eq_finsetProd_pow`: if `p` is a maximal ideal, then the lift of `p`
  in an extension is the product of the primes over `p` to the power the ramification index.

## Implementation notes

Since we are only interested in the factorization of nonzero fractional ideals, we define
`val_v(0) = 0` so that every `val_v` is in `ℤ` and we can avoid having to use `WithTop ℤ`.

## Tags

dedekind domain, fractional ideal, ideal, factorization
-/

@[expose] public section

noncomputable section

open scoped nonZeroDivisors

open Set Function UniqueFactorizationMonoid IsDedekindDomain IsDedekindDomain.HeightOneSpectrum

variable {R : Type*} [CommRing R] {K : Type*} [Field K] [Algebra R K] [IsFractionRing R K]

/-! ### Factorization of ideals of Dedekind domains -/

variable [IsDedekindDomain R] (v : HeightOneSpectrum R)

namespace Ideal

variable (P : Ideal R) [P.IsPrime] (I : Ideal R)

/-- The number of times a prime ideal `P` occurs in the factorization of `I` is
`multiplicity P I`. -/
@[simp]
lemma count_normalizedFactors_eq_multiplicity :
    Multiset.count P (normalizedFactors I) = multiplicity P I := by
  obtain rfl | hP := eq_or_ne P 0
  · rw [multiplicity_zero_left, Multiset.count_eq_zero]
    exact zero_notMem_normalizedFactors I
  rw [multiplicity_eq_count_normalizedFactors (prime_of_isPrime hP inferInstance).irreducible,
    normalize_eq]

/-- The exponent of a prime ideal `P` in the factorization of `I` is `multiplicity P I`. -/
@[simp]
lemma factorization_eq_multiplicity : factorization I P = multiplicity P I := by
  rw [factorization_eq_count, count_normalizedFactors_eq_multiplicity]

/-- The count of a prime ideal `P` in the factors of `Associates.mk I` is `multiplicity P I`. -/
lemma count_associates_factors_eq_multiplicity :
    (Associates.mk P).count (Associates.mk I).factors = multiplicity P I := by
  obtain rfl | hP := eq_or_ne P 0
  · rw [Associates.mk_zero, multiplicity_zero_left, Associates.count,
      dite_eq_right not_irreducible_zero, Pi.zero_apply]
  obtain rfl | hI := eq_or_ne I 0
  · rw [Associates.mk_zero, Associates.factors_zero, multiplicity_zero_right, Associates.count_top]
  rw [count_associates_factors_eq hI inferInstance hP, count_normalizedFactors_eq_multiplicity]

end Ideal

namespace IsDedekindDomain.HeightOneSpectrum

@[deprecated Ideal.count_normalizedFactors_eq_multiplicity +typeChanged (since := "2026-11-14")]
lemma count_normalizedFactors_eq_multiplicity {I : Ideal R} (_hI : I ≠ ⊥)
    (p : HeightOneSpectrum R) :
    Multiset.count p.asIdeal (normalizedFactors I) = multiplicity p.asIdeal I :=
  Ideal.count_normalizedFactors_eq_multiplicity p.asIdeal I

@[deprecated Ideal.factorization_eq_multiplicity +typeChanged (since := "2026-11-14")]
lemma factorization_eq_multiplicity {I : Ideal R} (_hI : I ≠ ⊥) (p : HeightOneSpectrum R) :
    factorization I p.asIdeal = multiplicity p.asIdeal I :=
  Ideal.factorization_eq_multiplicity p.asIdeal I

/-- Given a maximal ideal `v` and an ideal `I` of `R`, `maxPowDividing` returns the maximal
  power of `v` dividing `I`. -/
def maxPowDividing (I : Ideal R) : Ideal R :=
  v.asIdeal ^ multiplicity v.asIdeal I

omit [IsDedekindDomain R] in
/-- The ideal `p.maxPowDividing I` is `p ^ multiplicity p I`. -/
lemma maxPowDividing_eq_pow_multiplicity (I : Ideal R) (p : HeightOneSpectrum R) :
    p.maxPowDividing I = p.asIdeal ^ multiplicity p.asIdeal I :=
  rfl

theorem maxPowDividing_eq_pow_multiset_count (I : Ideal R) :
    maxPowDividing v I = v.asIdeal ^ Multiset.count v.asIdeal (normalizedFactors I) := by
  rw [maxPowDividing, Ideal.count_normalizedFactors_eq_multiplicity]

theorem maxPowDividing_ne_one_iff {I : Ideal R} :
    v.maxPowDividing I ≠ 1 ↔ v.asIdeal ∈ normalizedFactors I := by
  rw [maxPowDividing_eq_pow_multiset_count, ne_eq, pow_eq_one_iff, Multiset.count_eq_zero,
    not_or, not_not, and_iff_right_of_imp fun h ↦ (irreducible_of_normalized_factor _ h).ne_one]

end IsDedekindDomain.HeightOneSpectrum

/-- Only finitely many maximal ideals of `R` divide a given nonzero ideal. -/
theorem Ideal.finite_factors {I : Ideal R} (hI : I ≠ 0) :
    {v : HeightOneSpectrum R | v.asIdeal ∣ I}.Finite := by
  rw [← Set.finite_coe_iff, Set.coe_ofPred]
  have h_fin := fintypeSubtypeDvd I hI
  refine Finite.of_injective
    (fun v => (⟨(v : HeightOneSpectrum R).asIdeal, v.property⟩ : { x // x ∣ I })) ?_
  intro v w hvw
  exact Subtype.coe_injective (HeightOneSpectrum.ext (by simpa using hvw))

/-- For every ideal `I` of `R`, the multiplicity of `v` in `I` is zero for all but
finitely many maximal ideals `v`. -/
@[fun_prop]
theorem Ideal.hasFiniteSupport_multiplicity (I : Ideal R) :
    (fun v : HeightOneSpectrum R ↦ multiplicity v.asIdeal I).HasFiniteSupport := by
  simp_rw [← Ideal.count_normalizedFactors_eq_multiplicity]
  exact (normalizedFactors I).hasFiniteSupport_count.comp_of_injective asIdeal_injective

/-- For every nonzero ideal `I` of `v`, there are finitely many maximal ideals `v` such that the
  multiplicity of `v` in the factorization of `I`, denoted `val_v(I)`, is nonzero. -/
@[deprecated Ideal.hasFiniteSupport_multiplicity +typeChanged (since := "2026-11-12")]
theorem Associates.finite_factors {I : Ideal R} (hI : I ≠ 0) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
      ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ) = 0 := by
  have h_supp : {v : HeightOneSpectrum R | ¬((Associates.mk v.asIdeal).count
      (Associates.mk I).factors : ℤ) = 0} = {v : HeightOneSpectrum R | v.asIdeal ∣ I} := by
    ext v
    simp_rw [Int.natCast_eq_zero]
    exact Associates.count_ne_zero_iff_dvd hI v.irreducible
  rw [Filter.eventually_cofinite, h_supp]
  exact Ideal.finite_factors hI

namespace Ideal

/-- For every ideal `I` of `R`, there are finitely many maximal ideals `v` such that
  `v^(val_v(I))` is not the unit ideal. -/
@[fun_prop]
theorem hasFiniteMulSupport (I : Ideal R) :
    HasFiniteMulSupport fun v : HeightOneSpectrum R ↦ v.maxPowDividing I :=
  (hasFiniteSupport_multiplicity I).hasFiniteMulSupport_fun_pow asIdeal

/-- For every ideal `I` of `R`, there are finitely many maximal ideals `v` such that
`v ^ multiplicity v I`, regarded as a fractional ideal, is not `(1)`. -/
@[fun_prop]
theorem hasFiniteMulSupport_zpow_multiplicity (I : Ideal R) :
    HasFiniteMulSupport fun v : HeightOneSpectrum R ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^
      (multiplicity v.asIdeal I : ℤ) := by
  simp_rw [zpow_natCast, ← FractionalIdeal.coeIdeal_pow]
  exact (hasFiniteMulSupport I).comp (FractionalIdeal.coeIdeal_one _)

/-- For every ideal `I` of `R`, there are finitely many maximal ideals `v` such that
`v ^ (-multiplicity v I)` is not the unit ideal. -/
@[fun_prop]
theorem hasFiniteMulSupport_zpow_neg_multiplicity (I : Ideal R) :
    HasFiniteMulSupport fun v : HeightOneSpectrum R ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^
      (-(multiplicity v.asIdeal I : ℤ)) := by
  simpa [HasFiniteMulSupport] using hasFiniteMulSupport_zpow_multiplicity I

/-- For every nonzero ideal `I` of `v`, there are finitely many maximal ideals `v` such that
`v^(val_v(I))`, regarded as a fractional ideal, is not `(1)`. -/
@[fun_prop,
  deprecated hasFiniteMulSupport_zpow_multiplicity +typeChanged (since := "2026-11-12")]
theorem hasFiniteMulSupport_coeIdeal {I : Ideal R} (_hI : I ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum R ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^
      ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ) := by
  simp_rw [count_associates_factors_eq_multiplicity]
  exact hasFiniteMulSupport_zpow_multiplicity I

@[deprecated hasFiniteMulSupport_zpow_multiplicity +typeChanged (since := "2026-11-10")]
alias hasFiniteMulSupport_coe := hasFiniteMulSupport_coeIdeal

/-- For every nonzero ideal `I` of `v`, there are finitely many maximal ideals `v` such that
`v^-(val_v(I))` is not the unit ideal. -/
@[fun_prop,
  deprecated hasFiniteMulSupport_zpow_neg_multiplicity +typeChanged (since := "2026-11-12")]
theorem hasFiniteMulSupport_inv {I : Ideal R} (_hI : I ≠ 0) :
    HasFiniteMulSupport fun v : HeightOneSpectrum R ↦ (v.asIdeal : FractionalIdeal R⁰ K) ^
      (-((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ)) := by
  simp_rw [count_associates_factors_eq_multiplicity]
  exact hasFiniteMulSupport_zpow_neg_multiplicity I

@[deprecated "Only used by deprecated lemmas." (since := "2026-11-20")]
private theorem pow_multiplicity_add_one_not_dvd_finprod (I : Ideal R) :
    ¬v.asIdeal ^ (multiplicity v.asIdeal I + 1) ∣
        ∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing I := by
  classical
  have hf := hasFiniteMulSupport I
  have h_ne_zero : v.maxPowDividing I ≠ 0 := pow_ne_zero _ v.ne_bot
  rw [← mul_finprod_cond_ne v hf, pow_add, pow_one, finprod_cond_ne _ _ hf]
  intro h_contr
  obtain ⟨w, hw, hvw'⟩ :=
    v.prime.exists_mem_finset_dvd ((mul_dvd_mul_iff_left h_ne_zero).mp h_contr)
  have hvw := v.prime.dvd_of_dvd_pow hvw'
  rw [v.prime.dvd_prime_iff_associated w.prime, associated_iff_eq] at hvw
  exact (Finset.mem_erase.mp hw).1 (HeightOneSpectrum.ext hvw.symm)

end Ideal

@[deprecated "Only used by deprecated lemmas." (since := "2026-11-20")]
theorem Associates.finprod_ne_zero (I : Ideal R) :
    Associates.mk (∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing I) ≠ 0 := by
  classical
  rw [Associates.mk_ne_zero, finprod_def]
  split_ifs
  · rw [Finset.prod_ne_zero_iff]
    intro v _
    apply pow_ne_zero _ v.ne_bot
  · exact one_ne_zero

namespace Ideal

@[deprecated "Only used by deprecated lemmas." (since := "2026-11-20")]
private theorem multiplicity_finprod_maxPowDividing (I : Ideal R) :
    multiplicity v.asIdeal (∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing I) =
      multiplicity v.asIdeal I := by
  have hfin : FiniteMultiplicity v.asIdeal (∏ᶠ w : HeightOneSpectrum R, w.maxPowDividing I) :=
    FiniteMultiplicity.of_prime_left v.prime
      (Associates.mk_ne_zero.mp (Associates.finprod_ne_zero I))
  refine le_antisymm ?_ (hfin.pow_dvd_iff_le_multiplicity.mp
    (finprod_mem_dvd v (hasFiniteMulSupport I)))
  rw [← Nat.lt_succ_iff, ← not_le, ← hfin.pow_dvd_iff_le_multiplicity]
  exact pow_multiplicity_add_one_not_dvd_finprod v I

/-- The ideal `I` equals the finprod `∏_v v^(val_v(I))`. -/
theorem finprod_heightOneSpectrum_factorization {I : Ideal R} (hI : I ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing I = I := by
  rw [finprod_eq_prod _ (hasFiniteMulSupport I),
    Finset.prod_congr rfl fun v _ ↦ maxPowDividing_eq_pow_multiset_count v I,
    ← Finset.prod_image (f := fun J ↦ J ^ Multiset.count J (normalizedFactors I))
      asIdeal_injective.injOn, Finset.prod_congr _ fun _ _ ↦ rfl,
    ← Finset.prod_multiset_count, prod_normalizedFactors_eq_self hI]
  ext
  simp only [Finset.mem_image, (hasFiniteMulSupport I).mem_toFinset, mem_mulSupport,
    maxPowDividing_ne_one_iff, Multiset.mem_toFinset]
  refine ⟨fun ⟨v, hv, h⟩ ↦ h ▸ hv, fun h ↦ ⟨⟨_, isPrime_of_prime (prime_of_normalized_factor _ h),
    ne_zero_of_mem_normalizedFactors h⟩, h, rfl⟩⟩

/-- For every nonzero ideal `I` of `v`, `v^(val_v(I) + 1)` does not divide `∏_v v^(val_v(I))`. -/
@[deprecated finprod_heightOneSpectrum_factorization +typeChanged (since := "2026-11-12")]
theorem finprod_not_dvd (I : Ideal R) (_hI : I ≠ 0) :
    ¬v.asIdeal ^ ((Associates.mk v.asIdeal).count (Associates.mk I).factors + 1) ∣
        ∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing I := by
  rw [count_associates_factors_eq_multiplicity]
  exact pow_multiplicity_add_one_not_dvd_finprod v I

/-- The multiplicity of `v` in `∏_v v^(val_v(I))` equals `val_v(I)`. -/
@[deprecated finprod_heightOneSpectrum_factorization +typeChanged (since := "2026-11-12")]
theorem finprod_count (I : Ideal R) (_hI : I ≠ 0) : (Associates.mk v.asIdeal).count
    (Associates.mk (∏ᶠ v : HeightOneSpectrum R, v.maxPowDividing I)).factors =
    (Associates.mk v.asIdeal).count (Associates.mk I).factors := by
  rw [count_associates_factors_eq_multiplicity, count_associates_factors_eq_multiplicity,
    multiplicity_finprod_maxPowDividing v I]

set_option backward.isDefEq.respectTransparency.types false in
/-- The ideal `I` equals the inf `⨅_v v^(val_v(I))`. -/
theorem iInf_maxPowDividing_eq {I : Ideal R} (h0 : I ≠ 0) :
    ⨅ i : HeightOneSpectrum R, i.maxPowDividing I = I := by
  nth_rw 2 [← Ideal.finprod_heightOneSpectrum_factorization h0]
  classical
  rw [finprod_def, dite_eq_left (Ideal.hasFiniteMulSupport I),
    Ideal.prod_eq_iInf_of_pairwise_isCoprime]
  · ext x
    constructor
    · aesop
    · simp only [Finite.mem_toFinset, mem_mulSupport, one_eq_top, ne_eq, Submodule.mem_iInf]
      intro h i
      by_cases i.maxPowDividing I = ⊤ <;> simp_all
  · intro x hx y hy hxy
    apply IsDedekindDomain.HeightOneSpectrum.isCoprime_pow_of_ne _ _ hxy

/-- A nonzero ideal `I` is the product `∏_v v ^ multiplicity v I`. -/
lemma finprod_heightOneSpectrum_pow_multiplicity {I : Ideal R} (hI : I ≠ ⊥) :
    ∏ᶠ p : HeightOneSpectrum R, p.asIdeal ^ multiplicity p.asIdeal I = I :=
  finprod_heightOneSpectrum_factorization hI

variable (K)

/-- The ideal `I` equals the finprod `∏_v v^(val_v(I))`, when both sides are regarded as fractional
ideals of `R`. -/
theorem finprod_heightOneSpectrum_zpow_multiplicity {I : Ideal R} (hI : I ≠ 0) :
    (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^
      (multiplicity v.asIdeal I : ℤ)) = I := by
  conv_rhs => rw [← Ideal.finprod_heightOneSpectrum_factorization hI]
  rw [FractionalIdeal.coeIdeal_finprod R⁰ K (le_refl _)]
  simp_rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, FractionalIdeal.coeIdeal_pow,
    zpow_natCast]

/-- The ideal `I` equals the finprod `∏_v v^(val_v(I))`, when both sides are regarded as fractional
ideals of `R`. -/
@[deprecated finprod_heightOneSpectrum_zpow_multiplicity +typeChanged (since := "2026-11-12")]
theorem finprod_heightOneSpectrum_factorization_coeIdeal {I : Ideal R} (hI : I ≠ 0) :
    (∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^
      ((Associates.mk v.asIdeal).count (Associates.mk I).factors : ℤ)) = I := by
  simp_rw [count_associates_factors_eq_multiplicity]
  exact finprod_heightOneSpectrum_zpow_multiplicity K hI

@[deprecated finprod_heightOneSpectrum_zpow_multiplicity +typeChanged (since := "2026-11-10")]
alias finprod_heightOneSpectrum_factorization_coe :=
  finprod_heightOneSpectrum_factorization_coeIdeal

end Ideal

/-! ### Factorization of fractional ideals of Dedekind domains -/

namespace FractionalIdeal

open Int IsLocalization

open Ideal in
/-- If `I` is a nonzero fractional ideal, `a ∈ R`, and `J` is an ideal of `R` such that
`I = a⁻¹J`, then `I` is equal to the product `∏_v v^(val_v(J) - val_v(a))`. -/
theorem finprod_heightOneSpectrum_factorization {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {a : R}
    {J : Ideal R} (haJ : I = spanSingleton R⁰ ((algebraMap R K) a)⁻¹ * ↑J) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^
      ((Associates.mk v.asIdeal).count (Associates.mk J).factors -
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) = I := by
  simp_rw [count_associates_factors_eq_multiplicity]
  have hJ_ne_zero : J ≠ 0 := ideal_factor_ne_zero hI haJ
  have hJ := finprod_heightOneSpectrum_zpow_multiplicity K hJ_ne_zero
  have ha_ne_zero : Ideal.span {a} ≠ 0 := constant_factor_ne_zero hI haJ
  have ha := finprod_heightOneSpectrum_zpow_multiplicity K ha_ne_zero
  rw [haJ, ← div_spanSingleton, div_eq_mul_inv, ← coeIdeal_span_singleton, ← hJ, ← ha,
    ← finprod_inv_distrib]
  simp_rw [← zpow_neg]
  rw [← finprod_mul_distrib (by fun_prop) (by fun_prop)]
  apply finprod_congr
  intro v
  rw [← zpow_add₀ ((@coeIdeal_ne_zero R _ K _ _ _ _).mpr v.ne_bot), sub_eq_add_neg]

/-- For a nonzero `k = r/s ∈ K`, the fractional ideal `(k)` is equal to the product
`∏_v v^(val_v(r) - val_v(s))`. -/
theorem finprod_heightOneSpectrum_factorization_principal_fraction {n : R} (hn : n ≠ 0) (d : ↥R⁰) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {n} : Ideal R)).factors -
        (Associates.mk v.asIdeal).count (Associates.mk ((Ideal.span {(↑d : R)}) :
        Ideal R)).factors : ℤ) = spanSingleton R⁰ (mk' K n d) := by
  have hd_ne_zero : (algebraMap R K) (d : R) ≠ 0 :=
    map_ne_zero_of_mem_nonZeroDivisors _ (IsFractionRing.injective R K) d.property
  have h0 : spanSingleton R⁰ (mk' K n d) ≠ 0 := by
    rw [spanSingleton_ne_zero_iff, IsFractionRing.mk'_eq_div, ne_eq, div_eq_zero_iff, not_or]
    exact ⟨(map_ne_zero_iff (algebraMap R K) (IsFractionRing.injective R K)).mpr hn, hd_ne_zero⟩
  have hI : spanSingleton R⁰ (mk' K n d) =
      spanSingleton R⁰ ((algebraMap R K) d)⁻¹ * ↑(Ideal.span {n} : Ideal R) := by
    rw [coeIdeal_span_singleton, ← map_mul]
    apply congr_arg
    rw [IsFractionRing.mk'_eq_div, div_eq_mul_inv, mul_comm]
  exact finprod_heightOneSpectrum_factorization h0 hI

open Classical in
/-- For a nonzero `k = r/s ∈ K`, the fractional ideal `(k)` is equal to the product
`∏_v v^(val_v(r) - val_v(s))`. -/
theorem finprod_heightOneSpectrum_factorization_principal {I : FractionalIdeal R⁰ K} (hI : I ≠ 0)
    (k : K) (hk : I = spanSingleton R⁰ k) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^
      ((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span
          {choose (exists_mk'_eq R⁰ k)} : Ideal R)).factors -
        (Associates.mk v.asIdeal).count (Associates.mk ((Ideal.span {(↑(choose
          (choose_spec (exists_mk'_eq R⁰ k)) : ↥R⁰) : R)}) : Ideal R)).factors : ℤ) = I := by
  set n : R := choose (exists_mk'_eq R⁰ k)
  set d : ↥R⁰ := choose (choose_spec (exists_mk'_eq R⁰ k))
  have hnd : mk' K n d = k := choose_spec (choose_spec (exists_mk'_eq R⁰ k))
  have hn0 : n ≠ 0 := by
    by_contra h
    rw [← hnd, h, IsFractionRing.mk'_eq_div, map_zero, zero_div, map_zero] at hk
    exact hI hk
  rw [finprod_heightOneSpectrum_factorization_principal_fraction hn0 d, hk, hnd]

variable (K)

open Classical in
/-- If `I` is a nonzero fractional ideal, `a ∈ R`, and `J` is an ideal of `R` such that `I = a⁻¹J`,
then we define `val_v(I)` as `(val_v(J) - val_v(a))`. If `I = 0`, we set `val_v(I) = 0`. -/
def count (I : FractionalIdeal R⁰ K) : ℤ :=
  dite (I = 0) (fun _ : I = 0 => 0) fun _ : ¬I = 0 =>
    let a := choose (exists_eq_spanSingleton_mul I)
    let J := choose (choose_spec (exists_eq_spanSingleton_mul I))
    ((Associates.mk v.asIdeal).count (Associates.mk J).factors -
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ)

/-- `val_v(0) = 0`. -/
lemma count_zero : count K v (0 : FractionalIdeal R⁰ K) = 0 := by simp only [count, dite_eq_left]

open Classical in
lemma count_ne_zero {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    count K v I = ((Associates.mk v.asIdeal).count (Associates.mk
      (choose (choose_spec (exists_eq_spanSingleton_mul I)))).factors -
      (Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {choose (exists_eq_spanSingleton_mul I)})).factors : ℤ) := by
  simp only [count, dite_eq_right hI]

open Classical in
/-- `val_v(I)` does not depend on the choice of `a` and `J` used to represent `I`. -/
theorem count_well_defined {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {a : R}
    {J : Ideal R} (h_aJ : I = spanSingleton R⁰ ((algebraMap R K) a)⁻¹ * ↑J) :
    count K v I = ((Associates.mk v.asIdeal).count (Associates.mk J).factors -
      (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors : ℤ) := by
  set a₁ := choose (exists_eq_spanSingleton_mul I)
  set J₁ := choose (choose_spec (exists_eq_spanSingleton_mul I))
  have h_a₁J₁ : I = spanSingleton R⁰ ((algebraMap R K) a₁)⁻¹ * ↑J₁ :=
    (choose_spec (choose_spec (exists_eq_spanSingleton_mul I))).2
  have h_a₁_ne_zero : a₁ ≠ 0 := (choose_spec (choose_spec (exists_eq_spanSingleton_mul I))).1
  have h_J₁_ne_zero : J₁ ≠ 0 := ideal_factor_ne_zero hI h_a₁J₁
  have h_a_ne_zero : Ideal.span {a} ≠ 0 := constant_factor_ne_zero hI h_aJ
  have h_J_ne_zero : J ≠ 0 := ideal_factor_ne_zero hI h_aJ
  have h_a₁' : spanSingleton R⁰ ((algebraMap R K) a₁) ≠ 0 := by
    rw [ne_eq, spanSingleton_eq_zero_iff, ← (algebraMap R K).map_zero,
      Injective.eq_iff (IsLocalization.injective K (le_refl R⁰))]
    exact h_a₁_ne_zero
  have h_a' : spanSingleton R⁰ ((algebraMap R K) a) ≠ 0 := by
    rw [ne_eq, spanSingleton_eq_zero_iff, ← (algebraMap R K).map_zero,
      Injective.eq_iff (IsLocalization.injective K (le_refl R⁰))]
    rw [ne_eq, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot] at h_a_ne_zero
    exact h_a_ne_zero
  have hv : Irreducible (Associates.mk v.asIdeal) :=
    Associates.irreducible_mk.mpr v.irreducible
  rw [h_a₁J₁, ← div_spanSingleton, ← div_spanSingleton, div_eq_div_iff h_a₁' h_a',
    ← coeIdeal_span_singleton, ← coeIdeal_span_singleton, ← coeIdeal_mul, ← coeIdeal_mul] at h_aJ
  rw [count, dite_eq_right hI, sub_eq_sub_iff_add_eq_add, ← natCast_add, ← natCast_add, natCast_inj,
    ← Associates.count_mul _ _ hv, ← Associates.count_mul _ _ hv, Associates.mk_mul_mk,
    Associates.mk_mul_mk, coeIdeal_injective h_aJ]
  · rw [ne_eq, Associates.mk_eq_zero]; exact h_J_ne_zero
  · rw [ne_eq, Associates.mk_eq_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]
    exact h_a₁_ne_zero
  · rw [ne_eq, Associates.mk_eq_zero]; exact h_J₁_ne_zero
  · rw [ne_eq, Associates.mk_eq_zero]; exact h_a_ne_zero

/-- For nonzero `I, I'`, `val_v(I*I') = val_v(I) + val_v(I')`. -/
theorem count_mul {I I' : FractionalIdeal R⁰ K} (hI : I ≠ 0) (hI' : I' ≠ 0) :
    count K v (I * I') = count K v I + count K v I' := by
  have hv : Irreducible (Associates.mk v.asIdeal) := by apply v.associates_irreducible
  obtain ⟨a, J, ha, haJ⟩ := exists_eq_spanSingleton_mul I
  have ha_ne_zero : Associates.mk (Ideal.span {a} : Ideal R) ≠ 0 := by
    rw [ne_eq, Associates.mk_eq_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha
  have hJ_ne_zero : Associates.mk J ≠ 0 := Associates.mk_ne_zero.mpr (ideal_factor_ne_zero hI haJ)
  obtain ⟨a', J', ha', haJ'⟩ := exists_eq_spanSingleton_mul I'
  have ha'_ne_zero : Associates.mk (Ideal.span {a'} : Ideal R) ≠ 0 := by
    rw [ne_eq, Associates.mk_eq_zero, Ideal.zero_eq_bot, Ideal.span_singleton_eq_bot]; exact ha'
  have hJ'_ne_zero : Associates.mk J' ≠ 0 :=
    Associates.mk_ne_zero.mpr (ideal_factor_ne_zero hI' haJ')
  have h_prod : I * I' = spanSingleton R⁰ ((algebraMap R K) (a * a'))⁻¹ * ↑(J * J') := by
    rw [haJ, haJ', mul_assoc, mul_comm (J : FractionalIdeal R⁰ K), mul_assoc, ← mul_assoc,
      ← map_mul (spanSingleton R⁰), coeIdeal_mul, map_mul (algebraMap R K), mul_inv,
      mul_comm (J : FractionalIdeal R⁰ K)]
  rw [count_well_defined K v hI haJ, count_well_defined K v hI' haJ',
    count_well_defined K v (mul_ne_zero hI hI') h_prod, ← Associates.mk_mul_mk,
    Associates.count_mul hJ_ne_zero hJ'_ne_zero hv, ← Ideal.span_singleton_mul_span_singleton,
    ← Associates.mk_mul_mk, Associates.count_mul ha_ne_zero ha'_ne_zero hv]
  push_cast
  ring

/-- For nonzero `I, I'`, `val_v(I*I') = val_v(I) + val_v(I')`. If `I` or `I'` is zero, then
`val_v(I*I') = 0`. -/
theorem count_mul' (I I' : FractionalIdeal R⁰ K) [Decidable (I ≠ 0 ∧ I' ≠ 0)] :
    count K v (I * I') = if I ≠ 0 ∧ I' ≠ 0 then count K v I + count K v I' else 0 := by
  split_ifs with h
  · exact count_mul K v h.1 h.2
  · rw [← mul_ne_zero_iff, not_ne_iff] at h
    rw [h, count_zero]

/-- `val_v(1) = 0`. -/
theorem count_one : count K v (1 : FractionalIdeal R⁰ K) = 0 := by
  have h1 : (1 : FractionalIdeal R⁰ K) =
      spanSingleton R⁰ ((algebraMap R K) 1)⁻¹ * ↑(1 : Ideal R) := by
    rw [(algebraMap R K).map_one, Ideal.one_eq_top, coeIdeal_top, mul_one, inv_one,
      map_one]
  rw [count_well_defined K v one_ne_zero h1, Ideal.span_singleton_one, Ideal.one_eq_top, sub_self]

theorem count_prod {ι} (s : Finset ι) (I : ι → FractionalIdeal R⁰ K) (hS : ∀ i ∈ s, I i ≠ 0) :
    count K v (∏ i ∈ s, I i) = ∑ i ∈ s, count K v (I i) := by
  classical
  induction s using Finset.induction with
  | empty => rw [Finset.prod_empty, Finset.sum_empty, count_one]
  | insert i s hi hrec =>
    have hS' : ∀ i ∈ s, I i ≠ 0 := fun j hj => hS j (Finset.mem_insert_of_mem hj)
    have hS0 : ∏ i ∈ s, I i ≠ 0 := Finset.prod_ne_zero_iff.mpr hS'
    have hi0 : I i ≠ 0 := hS i (Finset.mem_insert_self i s)
    rw [Finset.prod_insert hi, Finset.sum_insert hi, count_mul K v hi0 hS0, hrec hS']

/-- For every `n ∈ ℕ` and every ideal `I`, `val_v(I^n) = n*val_v(I)`. -/
theorem count_pow (n : ℕ) (I : FractionalIdeal R⁰ K) :
    count K v (I ^ n) = n * count K v I := by
  induction n with
  | zero => rw [pow_zero, ofNat_zero, zero_mul, count_one]
  | succ n h =>
    classical rw [pow_succ, count_mul']
    by_cases hI : I = 0
    · have h_neg : ¬(I ^ n ≠ 0 ∧ I ≠ 0) := by order
      rw [ite_eq_right h_neg, hI, count_zero, mul_zero]
    · rw [ite_eq_left (And.intro (pow_ne_zero n hI) hI), h, Nat.cast_add,
        Nat.cast_one]
      ring

/-- `val_v(v) = 1`, when `v` is regarded as a fractional ideal. -/
theorem count_self : count K v (v.asIdeal : FractionalIdeal R⁰ K) = 1 := by
  have hv : (v.asIdeal : FractionalIdeal R⁰ K) ≠ 0 := coeIdeal_ne_zero.mpr v.ne_bot
  have h_self : (v.asIdeal : FractionalIdeal R⁰ K) =
      spanSingleton R⁰ ((algebraMap R K) 1)⁻¹ * ↑v.asIdeal := by
    rw [(algebraMap R K).map_one, inv_one, map_one, one_mul]
  have hv_irred : Irreducible (Associates.mk v.asIdeal) := by apply v.associates_irreducible
  rw [count_well_defined K v hv h_self, Associates.count_self hv_irred,
    Ideal.span_singleton_one, ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one,
    Associates.count_zero hv_irred, ofNat_zero, sub_zero, ofNat_one]

/-- `val_v(v^n) = n` for every `n ∈ ℕ`. -/
theorem count_pow_self (n : ℕ) :
    count K v ((v.asIdeal : FractionalIdeal R⁰ K) ^ n) = n := by
  rw [count_pow, count_self, mul_one]

/-- `val_v(I⁻ⁿ) = -val_v(Iⁿ)` for every `n ∈ ℤ`. -/
theorem count_neg_zpow (n : ℤ) (I : FractionalIdeal R⁰ K) :
    count K v (I ^ (-n)) = -count K v (I ^ n) := by
  by_cases hI : I = 0
  · by_cases hn : n = 0
    · rw [hn, neg_zero, zpow_zero, count_one, neg_zero]
    · rw [hI, zero_zpow n hn, zero_zpow (-n) (neg_ne_zero.mpr hn), count_zero, neg_zero]
  · rw [eq_neg_iff_add_eq_zero, ← count_mul K v (zpow_ne_zero _ hI) (zpow_ne_zero _ hI),
      ← zpow_add₀ hI, neg_add_cancel, zpow_zero]
    exact count_one K v

theorem count_inv (I : FractionalIdeal R⁰ K) :
    count K v (I⁻¹) = -count K v I := by
  rw [← zpow_neg_one, count_neg_zpow K v (1 : ℤ) I, zpow_one]

/-- `val_v(Iⁿ) = n*val_v(I)` for every `n ∈ ℤ`. -/
theorem count_zpow (n : ℤ) (I : FractionalIdeal R⁰ K) :
    count K v (I ^ n) = n * count K v I := by
  obtain n | n := n
  · rw [ofNat_eq_natCast, zpow_natCast]
    exact count_pow K v n I
  · rw [negSucc_eq, count_neg_zpow, ← Int.natCast_succ, zpow_natCast, count_pow]
    ring

/-- `val_v(v^n) = n` for every `n ∈ ℤ`. -/
theorem count_zpow_self (n : ℤ) :
    count K v ((v.asIdeal : FractionalIdeal R⁰ K) ^ n) = n := by
  rw [count_zpow, count_self, mul_one]

/-- If `v ≠ w` are two maximal ideals of `R`, then `val_v(w) = 0`. -/
theorem count_maximal_coprime {w : HeightOneSpectrum R} (hw : w ≠ v) :
    count K v (w.asIdeal : FractionalIdeal R⁰ K) = 0 := by
  have hw_fact : (w.asIdeal : FractionalIdeal R⁰ K) =
      spanSingleton R⁰ ((algebraMap R K) 1)⁻¹ * ↑w.asIdeal := by
    rw [(algebraMap R K).map_one, inv_one, map_one, one_mul]
  have hw_ne_zero : (w.asIdeal : FractionalIdeal R⁰ K) ≠ 0 :=
    coeIdeal_ne_zero.mpr w.ne_bot
  have hv : Irreducible (Associates.mk v.asIdeal) := by apply v.associates_irreducible
  have hw' : Irreducible (Associates.mk w.asIdeal) := by apply w.associates_irreducible
  rw [count_well_defined K v hw_ne_zero hw_fact, Ideal.span_singleton_one, ← Ideal.one_eq_top,
    Associates.mk_one, Associates.factors_one, Associates.count_zero hv, ofNat_zero, sub_zero,
    natCast_eq_zero, ← pow_one (Associates.mk w.asIdeal), Associates.factors_prime_pow hw',
    Associates.count_some hv, Multiset.replicate_one, Multiset.count_eq_zero,
    Multiset.mem_singleton]
  simp only [Subtype.mk.injEq]
  rw [Associates.mk_eq_mk_iff_associated, associated_iff_eq, ← HeightOneSpectrum.ext_iff]
  exact Ne.symm hw

theorem count_maximal (w : HeightOneSpectrum R) [Decidable (w = v)] :
    count K v (w.asIdeal : FractionalIdeal R⁰ K) = if w = v then 1 else 0 := by
  split_ifs with h
  · rw [h, count_self]
  · exact count_maximal_coprime K v h

/-- `val_v(∏_{w ≠ v} w^{exps w}) = 0`. -/
theorem count_finprod_coprime (exps : HeightOneSpectrum R → ℤ) :
    count K v (∏ᶠ (w : HeightOneSpectrum R) (_ : w ≠ v),
      (w.asIdeal : (FractionalIdeal R⁰ K)) ^ exps w) = 0 := by
  apply finprod_mem_induction (s := {w | w ≠ v}) fun I => count K v I = 0
  · exact count_one K v
  · intro I I' hI hI'
    classical
    by_cases h : I ≠ 0 ∧ I' ≠ 0
    · rw [count_mul' K v, ite_eq_left h, hI, hI', add_zero]
    · rw [count_mul' K v, ite_eq_right h]
  · intro w hw
    rw [count_zpow, count_maximal_coprime K v hw, mul_zero]

theorem count_finsuppProd (exps : HeightOneSpectrum R →₀ ℤ) :
    count K v (exps.prod (HeightOneSpectrum.asIdeal · ^ ·)) = exps v := by
  rw [Finsupp.prod, count_prod]
  · classical simp only [count_zpow, count_maximal, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq',
      exps.mem_support_iff, ne_eq, ite_not, ite_eq_right_iff, @eq_comm ℤ 0, imp_self]
  · exact fun v hv ↦ zpow_ne_zero _ (coeIdeal_ne_zero.mpr v.ne_bot)

set_option backward.isDefEq.respectTransparency.types false in
/-- If `exps` is finitely supported, then `val_v(∏_w w^{exps w}) = exps v`. -/
theorem count_finprod (exps : HeightOneSpectrum R → ℤ)
    (h_exps : ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, exps v = 0) :
    count K v (∏ᶠ v : HeightOneSpectrum R,
      (v.asIdeal : FractionalIdeal R⁰ K) ^ exps v) = exps v := by
  convert count_finsuppProd K v (Finsupp.mk h_exps.toFinset exps (fun _ ↦ h_exps.mem_toFinset))
  rw [finprod_eq_finsetProd_of_mulSupport_subset (s := h_exps.toFinset), Finsupp.prod]
  · rfl
  · rw [Finite.coe_toFinset]
    intro v hv h
    rw [mem_mulSupport, h, zpow_zero] at hv
    exact hv (Eq.refl 1)

theorem count_coeIdeal {J : Ideal R} (hJ : J ≠ 0) :
    count K v J = (Associates.mk v.asIdeal).count (Associates.mk J).factors := by
  rw [count_well_defined K (J := J) (a := 1), Ideal.span_singleton_one, sub_eq_self,
    Nat.cast_eq_zero, ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one,
    Associates.count_zero v.associates_irreducible]
  · simpa only [ne_eq, coeIdeal_eq_zero]
  · simp only [map_one, inv_one, one_mul]

@[deprecated (since := "2026-11-10")] alias count_coe := count_coeIdeal

theorem count_coeIdeal_nonneg (J : Ideal R) : 0 ≤ count K v J := by
  by_cases hJ : J = 0
  · simp only [hJ, Submodule.zero_eq_bot, coeIdeal_bot, count_zero, le_refl]
  · classical simp only [count_coeIdeal K v hJ, Nat.cast_nonneg]

@[deprecated (since := "2026-11-10")] alias count_coe_nonneg := count_coeIdeal_nonneg

theorem count_mono {I J} (hI : I ≠ 0) (h : I ≤ J) : count K v J ≤ count K v I := by
  by_cases hJ : J = 0
  · exact (hI (FractionalIdeal.le_zero_iff.mp (h.trans hJ.le))).elim
  have := mul_le_mul_right h J⁻¹
  rw [inv_mul_cancel₀ hJ, FractionalIdeal.le_one_iff_exists_coeIdeal] at this
  obtain ⟨J', hJ'⟩ := this
  rw [← mul_inv_cancel_left₀ hJ I, ← hJ', count_mul K v hJ, le_add_iff_nonneg_right]
  · exact count_coeIdeal_nonneg K v J'
  · exact hJ' ▸ mul_ne_zero (inv_ne_zero hJ) hI

/-- If `I` is a nonzero fractional ideal, then `I` is equal to the product `∏_v v^(count K v I)`. -/
theorem finprod_heightOneSpectrum_factorization' {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) :
    ∏ᶠ v : HeightOneSpectrum R, (v.asIdeal : FractionalIdeal R⁰ K) ^ (count K v I) = I := by
  have h := (Classical.choose_spec (Classical.choose_spec (exists_eq_spanSingleton_mul I))).2
  conv_rhs => rw [← finprod_heightOneSpectrum_factorization hI h]
  apply finprod_congr
  intro w
  apply congr_arg
  rw [count_ne_zero K w hI]

variable {K}

/-- If `I ≠ 0`, then `val_v(I) = 0` for all but finitely many maximal ideals of `R`. -/
theorem finite_factors' {I : FractionalIdeal R⁰ K} (hI : I ≠ 0) {a : R}
    {J : Ideal R} (haJ : I = spanSingleton R⁰ ((algebraMap R K) a)⁻¹ * ↑J) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite,
      ((Associates.mk v.asIdeal).count (Associates.mk J).factors : ℤ) -
        (Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors = 0 := by
  have ha_ne_zero : Ideal.span {a} ≠ 0 := constant_factor_ne_zero hI haJ
  have hJ_ne_zero : J ≠ 0 := ideal_factor_ne_zero hI haJ
  have h_subset :
    {v : HeightOneSpectrum R | ¬((Associates.mk v.asIdeal).count (Associates.mk J).factors : ℤ) -
      ↑((Associates.mk v.asIdeal).count (Associates.mk (Ideal.span {a})).factors) = 0} ⊆
    {v : HeightOneSpectrum R | v.asIdeal ∣ J} ∪
      {v : HeightOneSpectrum R | v.asIdeal ∣ Ideal.span {a}} := by
    intro v hv
    have hv_irred : Irreducible v.asIdeal := v.irreducible
    by_contra h_notMem
    rw [mem_union, mem_ofPred_eq, mem_ofPred_eq] at h_notMem
    push Not at h_notMem
    rw [← Associates.count_ne_zero_iff_dvd ha_ne_zero hv_irred, not_not,
      ← Associates.count_ne_zero_iff_dvd hJ_ne_zero hv_irred, not_not] at h_notMem
    rw [mem_ofPred_eq, h_notMem.1, h_notMem.2, sub_self] at hv
    exact hv (Eq.refl 0)
  exact Finite.subset (Finite.union (Ideal.finite_factors (ideal_factor_ne_zero hI haJ))
    (Ideal.finite_factors (constant_factor_ne_zero hI haJ))) h_subset

open Classical in
/-- `val_v(I) = 0` for all but finitely many maximal ideals of `R`. -/
theorem finite_factors (I : FractionalIdeal R⁰ K) :
    ∀ᶠ v : HeightOneSpectrum R in Filter.cofinite, count K v I = 0 := by
  by_cases hI : I = 0
  · simp only [hI, count_zero, Filter.eventually_cofinite, not_true_eq_false, ofPred_false,
      finite_empty]
  · convert! finite_factors' hI (choose_spec (choose_spec (exists_eq_spanSingleton_mul I))).2
    rw [count_ne_zero K _ hI]

end FractionalIdeal

section div

/-- In a Dedekind domain, for every ideals `0 < I ≤ J` there exists `a` such that `J = I + ⟨a⟩`.
TODO: Show that this property uniquely characterizes Dedekind domains. -/
lemma IsDedekindDomain.exists_sup_span_eq {I J : Ideal R} (hIJ : I ≤ J) (hI : I ≠ 0) :
    ∃ a, I ⊔ Ideal.span {a} = J := by
  classical
  obtain ⟨I, rfl⟩ := Ideal.dvd_iff_le.mpr hIJ
  simp only [ne_eq, mul_eq_zero, not_or] at hI
  obtain ⟨hJ, hI⟩ := hI
  suffices ∃ a, ∃ K, J * K = Ideal.span {a} ∧ I + K = ⊤ by
    obtain ⟨a, K, e, e'⟩ := this
    exact ⟨a, by rw [← e, ← Ideal.add_eq_sup, ← mul_add, e', Ideal.mul_top]⟩
  let s := (I.finite_factors hI).toFinset
  have : ∀ p ∈ s, J * ∏ q ∈ s, q.asIdeal < J * ∏ q ∈ s \ {p}, q.asIdeal := by
    intro p hps
    conv_rhs => rw [← mul_one (J * _)]
    rw [Finset.prod_eq_mul_prod_sdiff_singleton_of_mem hps, ← mul_assoc,
      mul_right_comm _ p.asIdeal]
    refine mul_lt_mul_of_pos_left ?_ ?_
    · rw [Ideal.one_eq_top, lt_top_iff_ne_top]
      exact p.isPrime.ne_top
    · rw [Ideal.zero_eq_bot, bot_lt_iff_ne_bot, ← Ideal.zero_eq_bot,
        mul_ne_zero_iff, Finset.prod_ne_zero_iff]
      exact ⟨hJ, fun x _ ↦ x.ne_bot⟩
  choose! a ha ha' using fun p hps ↦ exists_mem_notMem_of_lt (this p hps)
  obtain ⟨K, hK⟩ : J ∣ Ideal.span {∑ p ∈ s, a p} := by
    rw [Ideal.dvd_iff_le, Ideal.span_singleton_le_iff_mem]
    exact sum_mem fun p hp ↦ Ideal.mul_le_left (ha p hp)
  refine ⟨_, _, hK.symm, ?_⟩
  by_contra H
  obtain ⟨p, hp, h⟩ := Ideal.exists_le_maximal _ H
  let p' : HeightOneSpectrum R := ⟨p, hp.isPrime, fun e ↦ hI (by simp_all)⟩
  have hp's : p' ∈ s := by simpa [p', s, Ideal.dvd_iff_le] using le_sup_left.trans h
  have H₁ : J * K ≤ J * p := Ideal.mul_mono_right (le_sup_right.trans h)
  replace H₁ := hK.trans_le H₁ (Ideal.mem_span_singleton_self _)
  have H₂ : ∑ q ∈ s \ {p'}, a q ∈ J * p := by
    refine sum_mem fun q hq ↦ ?_
    rw [Finset.mem_sdiff, Finset.mem_singleton] at hq
    refine Ideal.mul_mono_right ?_ (ha q hq.1)
    exact Ideal.prod_le_inf.trans (Finset.inf_le (b := p') (by simpa [hp's] using Ne.symm hq.2))
  apply ha' _ hp's
  have := IsDedekindDomain.inf_pow_eq_prod_of_prime s (fun i ↦ i.asIdeal) (fun _ ↦ 1)
    (fun i _ ↦ i.prime) (fun i _ j _ e ↦ mt HeightOneSpectrum.ext e)
  simp only [pow_one] at this
  have inst : Nonempty {x // x ∈ s} := ⟨_, hp's⟩
  rw [← this, Finset.inf_eq_iInf, iInf_subtype', Ideal.mul_iInf, Ideal.mem_iInf]
  rintro ⟨q, hq⟩
  by_cases hqp : q = p'
  · subst hqp
    convert sub_mem H₁ H₂
    rw [Finset.sum_eq_add_sum_sdiff_singleton_of_mem hp's, add_sub_cancel_right]
  · refine Ideal.mul_mono_right ?_ (ha p' hp's)
    exact Ideal.prod_le_inf.trans (Finset.inf_le (b := q) (by simpa [hq] using hqp))

/-- In a Dedekind domain, any ideal is spanned by two elements, where one of the element
could be any fixed non-zero element in the ideal. -/
lemma IsDedekindDomain.exists_eq_span_pair {I : Ideal R} {x : R} (hxI : x ∈ I) (hx : x ≠ 0) :
    ∃ y, I = .span {x, y} := by
  obtain ⟨y, rfl⟩ := exists_sup_span_eq (I.span_singleton_le_iff_mem.mpr hxI) (by simpa)
  simp_rw [← Ideal.span_union, Set.union_singleton, Set.pair_comm x]
  use y

lemma IsDedekindDomain.exists_add_spanSingleton_mul_eq
    {a b c : FractionalIdeal R⁰ K} (hac : a ≤ c) (ha : a ≠ 0) (hb : b ≠ 0) :
    ∃ x : K, a + FractionalIdeal.spanSingleton R⁰ x * b = c := by
  wlog hb' : b = 1
  · obtain ⟨x, e⟩ := this (a := b⁻¹ * a) (b := 1) (c := b⁻¹ * c) (by gcongr) (by simp [ha, hb])
      one_ne_zero rfl
    use x
    simpa [hb, ← mul_assoc, mul_add, mul_comm b (.spanSingleton _ _)] using congr(b * $e)
  subst hb'
  have H : Ideal.span {c.den.val} * a.num ≤ c.num * Ideal.span {a.den.val} := by
    rw [← FractionalIdeal.coeIdeal_le_coeIdeal K]
    simp only [FractionalIdeal.coeIdeal_mul, FractionalIdeal.coeIdeal_span_singleton, ←
      FractionalIdeal.den_mul_self_eq_num']
    ring_nf
    gcongr
  obtain ⟨x, hx⟩ := exists_sup_span_eq H
    (by simpa using FractionalIdeal.num_eq_zero_iff.not.mpr ha)
  refine ⟨algebraMap R K x / algebraMap R K (a.den.val * c.den.val), ?_⟩
  refine mul_left_injective₀ (b := .spanSingleton _
    (algebraMap R K (a.den.val * c.den.val))) ?_ ?_
  · simp
  · simp only [map_mul (algebraMap R K), mul_one, add_mul,
      ← map_mul (FractionalIdeal.spanSingleton R⁰),
      isUnit_iff_ne_zero, ne_eq, mul_eq_zero, FaithfulSMul.algebraMap_eq_zero_iff,
      nonZeroDivisors.coe_ne_zero, or_self, not_false_eq_true, IsUnit.div_mul_cancel]
    rw [map_mul (FractionalIdeal.spanSingleton R⁰), ← mul_assoc, mul_comm a,
      FractionalIdeal.den_mul_self_eq_num', ← mul_assoc, mul_right_comm,
      mul_comm c, FractionalIdeal.den_mul_self_eq_num', mul_comm]
    simp_rw [← FractionalIdeal.coeIdeal_span_singleton, ← FractionalIdeal.coeIdeal_mul,
      ← hx, ← FractionalIdeal.coeIdeal_sup]

/-- In a Dedekind domain, every ideal class contains an integral ideal coprime to a given nonzero
ideal `J`. -/
theorem ClassGroup.exists_mk0_eq_and_isCoprime (C : ClassGroup R) {J : Ideal R} (hJ : J ≠ ⊥) :
    ∃ I : (Ideal R)⁰, mk0 I = C ∧ IsCoprime (I : Ideal R) J := by
  simp only [Ideal.isCoprime_iff_sup_eq]
  obtain rfl | hJ_ne := eq_or_ne J ⊤
  · obtain ⟨I, rfl⟩ := mk0_surjective C
    exact ⟨I, rfl, by simp⟩
  obtain ⟨I₀, hI₀⟩ := mk0_surjective C⁻¹
  have hI₀_nz := nonZeroDivisors.coe_ne_zero I₀
  obtain ⟨a, ha⟩ := exists_sup_span_eq (Ideal.mul_le_left : I₀.val * J ≤ I₀) (mul_ne_zero hI₀_nz hJ)
  have ha₀ : a ≠ 0 := by
    intro rfl
    exact hJ_ne (mul_left_cancel₀ hI₀_nz (by simpa using ha))
  obtain ⟨I, hI⟩ := Ideal.dvd_iff_le.mpr (le_sup_right.trans_eq ha)
  rw [hI, ← Ideal.mul_sup, mul_eq_left₀ hI₀_nz, Ideal.one_eq_top, sup_comm] at ha
  refine ⟨⟨I, mem_nonZeroDivisors_of_ne_zero ?_⟩, ?_, ha⟩
  · contrapose! ha
    rwa [ha, zero_sup]
  · rw [← inv_inv C, ← hI₀]
    exact mk0_eq_mk0_inv_iff.mpr ⟨a, ha₀, by rw [mul_comm, ← hI]⟩

/-- An induction principle for the class group. Let `Q` be a property of ideals that passes to
divisors, and such that every class contains an ideal satisfying `Q`. Let `P` be a property of
classes. If `P` holds for `1`, and `P C` implies `P (mk0 𝔭 * C)` for every prime ideal `𝔭`
satisfying `Q`, then `P` holds for every class. -/
theorem ClassGroup.induction_on_prime (Q : Ideal R → Prop)
    (hQ : ∀ ⦃I I'⦄, I ≠ ⊥ → I' ∣ I → Q I → Q I')
    (hC : ∀ C : ClassGroup R, ∃ I : (Ideal R)⁰, mk0 I = C ∧ Q I) {motive : ClassGroup R → Prop}
    (one : motive 1)
    (mk0_mul : ∀ (𝔭 : (Ideal R)⁰) C, (𝔭 : Ideal R).IsPrime → Q 𝔭 → motive C →
      motive (mk0 𝔭 * C))
    (C : ClassGroup R) :
    motive C := by
  obtain ⟨⟨I, hI⟩, rfl, hI'⟩ := hC C
  induction I using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => simp at hI
  | h₂ I hu => simpa [Ideal.isUnit_iff.mp hu] using one
  | h₃ I 𝔭 hI₀ h𝔭 ih =>
    rw [← Submonoid.mk_mul_mk _ _ _ (mem_nonZeroDivisors_of_ne_zero h𝔭.ne_zero)
      (mem_nonZeroDivisors_of_ne_zero hI₀), map_mul]
    exact mk0_mul _ _ (Ideal.isPrime_of_prime h𝔭) (hQ (nonZeroDivisors.ne_zero hI) (by simp) hI')
      (ih _ <| hQ (nonZeroDivisors.ne_zero hI) (by simp) hI')

/-- An induction principle for the class group. Let `P` be a property of classes. If `P` holds for
`1`, and `P C` implies `P (mk0 𝔭 * C)` for every prime ideal `𝔭`, then `P` holds for every class. -/
@[elab_as_elim]
theorem ClassGroup.induction_on_prime' {motive : ClassGroup R → Prop} (one : motive 1)
    (mk0_mul : ∀ (𝔭 : (Ideal R)⁰) C, (𝔭 : Ideal R).IsPrime → motive C → motive (mk0 𝔭 * C))
    (C : ClassGroup R) :
    motive C :=
  ClassGroup.induction_on_prime (fun _ ↦ True) (by simp)
    (fun C ↦ by simpa using mk0_surjective C) one (by simpa only [true_imp_iff]) C

/-- An induction principle for the class group. Let `J` be a nonzero ideal and let `P` be a property
of classes. If `P` holds for `1`, and `P C` implies `P (mk0 𝔭 * C)` for every prime ideal `𝔭` not
dividing `J`, then `P` holds for every class. -/
@[elab_as_elim]
theorem ClassGroup.induction_on_not_dvd {J : Ideal R} (hJ : J ≠ ⊥) {motive : ClassGroup R → Prop}
    (one : motive 1) (mk0_mul : ∀ (𝔭 : (Ideal R)⁰) C, (𝔭 : Ideal R).IsPrime →
      ¬ (𝔭 : Ideal R) ∣ J → motive C → motive (mk0 𝔭 * C)) (C : ClassGroup R) :
    motive C :=
  ClassGroup.induction_on_prime (IsCoprime · J)
    (fun _ _ _ ⟨_, h⟩ hI ↦ (h ▸ hI).of_mul_left_left)
    (fun C ↦ exists_mk0_eq_and_isCoprime C hJ) one
    (fun 𝔭 C h𝔭 hc ↦ mk0_mul 𝔭 C h𝔭 fun hd ↦
      (h𝔭.isMaximal (nonZeroDivisors.coe_ne_zero 𝔭)).isCoprime_iff_not_le.mp hc
        (Ideal.le_of_dvd hd)) C

/-- Let `Q` be a property of ideals that passes to divisors, and such that every class contains an
ideal satisfying `Q`. If every prime ideal satisfying `Q` is principal, then `R` is a principal
ideal ring. -/
theorem IsPrincipalIdealRing.of_isPrime_of_forall_exists (Q : Ideal R → Prop)
    (hQ : ∀ ⦃I I'⦄, I ≠ ⊥ → I' ∣ I → Q I → Q I')
    (hC : ∀ C : ClassGroup R, ∃ I : (Ideal R)⁰, ClassGroup.mk0 I = C ∧ Q I)
    (h : ∀ 𝔭 : (Ideal R)⁰, (𝔭 : Ideal R).IsPrime → Q 𝔭 → (𝔭 : Ideal R).IsPrincipal) :
    IsPrincipalIdealRing R := by
  suffices ∀ C : ClassGroup R, C = 1 by
    refine ⟨fun I ↦ ?_⟩
    obtain rfl | hI := eq_or_ne I ⊥
    · exact bot_isPrincipal
    exact (ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hI)).mp <| this _
  refine ClassGroup.induction_on_prime Q hQ hC rfl fun 𝔭 C h𝔭 h𝔭' hC ↦ ?_
  rw [hC, mul_one, ClassGroup.mk0_eq_one_iff]
  exact h 𝔭 h𝔭 h𝔭'

/-- Let `J` be a nonzero ideal. If every prime ideal not dividing `J` is principal, then `R` is a
principal ideal ring. -/
theorem IsPrincipalIdealRing.of_isPrime_of_not_dvd {J : Ideal R} (hJ : J ≠ ⊥)
    (h : ∀ 𝔭 : (Ideal R)⁰, (𝔭 : Ideal R).IsPrime → ¬ (𝔭 : Ideal R) ∣ J →
      (𝔭 : Ideal R).IsPrincipal) :
    IsPrincipalIdealRing R := by
  refine ⟨fun I ↦ ?_⟩
  obtain rfl | hI := eq_or_ne I ⊥
  · exact bot_isPrincipal
  rw [← ClassGroup.mk0_eq_one_iff (mem_nonZeroDivisors_of_ne_zero hI)]
  induction ClassGroup.mk0 ⟨I, _⟩ using ClassGroup.induction_on_not_dvd hJ with
  | one => rfl
  | mk0_mul 𝔭 C h𝔭 hd hC =>
    rw [hC, mul_one, ClassGroup.mk0_eq_one_iff]
    exact h 𝔭 h𝔭 hd

namespace FractionalIdeal

/-- `c.divMod b a` (i.e. `c / b mod a`) is an arbitrary `x` such that `c = bx + a`.
This is zero if the above is not possible, i.e. when `a = 0` or `b = 0` or `¬ a ≤ c`. -/
noncomputable
def divMod (c b a : FractionalIdeal R⁰ K) : K :=
  letI := Classical.propDecidable
  if h : a ≤ c ∧ a ≠ 0 ∧ b ≠ 0 then
    (IsDedekindDomain.exists_add_spanSingleton_mul_eq h.1 h.2.1 h.2.2).choose else 0

lemma divMod_spec
    {a b c : FractionalIdeal R⁰ K} (hac : a ≤ c) (ha : a ≠ 0) (hb : b ≠ 0) :
    a + spanSingleton R⁰ (c.divMod b a) * b = c := by
  rw [divMod, dite_eq_left ⟨hac, ha, hb⟩]
  exact (IsDedekindDomain.exists_add_spanSingleton_mul_eq hac ha hb).choose_spec

@[simp]
lemma divMod_zero_left {I J : FractionalIdeal R⁰ K} : I.divMod 0 J = 0 := by
  simp [divMod]

@[simp]
lemma divMod_zero_right {I J : FractionalIdeal R⁰ K} : I.divMod J 0 = 0 := by
  simp [divMod]

@[simp]
lemma zero_divMod {I J : FractionalIdeal R⁰ K} :
    (0 : FractionalIdeal R⁰ K).divMod I J = 0 := by
  simp [divMod, ← and_assoc]

lemma divMod_zero_of_not_le {a b c : FractionalIdeal R⁰ K} (hac : ¬ a ≤ c) :
    c.divMod b a = 0 := by
  simp [divMod, hac]

/-- Let `I J I' J'` be nonzero fractional ideals in a Dedekind domain with `J ≤ I` and `J' ≤ I'`.
If `I/J = I'/J'` in the group of fractional ideals (i.e. `I * J' = I' * J`),
then `I/J ≃ I'/J'` as quotient `R`-modules. -/
noncomputable
def quotientEquiv (I J I' J' : FractionalIdeal R⁰ K)
    (H : I * J' = I' * J) (h : J ≤ I) (h' : J' ≤ I') (hJ' : J' ≠ 0) (hI : I ≠ 0) :
    (I ⧸ J.coeToSubmodule.comap I.coeToSubmodule.subtype) ≃ₗ[R]
      I' ⧸ J'.coeToSubmodule.comap I'.coeToSubmodule.subtype := by
  haveI : J' ⊓ spanSingleton R⁰ (I'.divMod I J') * I = spanSingleton R⁰ (I'.divMod I J') * J := by
    have := FractionalIdeal.sup_mul_inf J' (spanSingleton R⁰ (I'.divMod I J') * I)
    rwa [FractionalIdeal.sup_eq_add, divMod_spec h' hJ' hI, mul_left_comm, mul_comm J' I, H,
      mul_comm I' J, ← mul_assoc, (mul_left_injective₀ _).eq_iff] at this
    rintro rfl
    exact hJ' (by simpa using h')
  refine .ofBijective (Submodule.mapQ _ _ (LinearMap.restrict
    (Algebra.lsmul R _ _ (I'.divMod I J')) ?_) ?_) ⟨?_, ?_⟩
  · intro x hx
    refine (divMod_spec h' hJ' hI).le ?_
    exact Submodule.mem_sup_right (mul_mem_mul (mem_spanSingleton_self _ _) hx)
  · rw [← Submodule.comap_comp, LinearMap.subtype_comp_restrict, LinearMap.domRestrict,
      Submodule.comap_comp]
    refine Submodule.comap_mono ?_
    intro x hx
    refine (Submodule.mem_inf.mp (this.ge ?_)).1
    simp only [Algebra.lsmul_coe, smul_eq_mul]
    exact mul_mem_mul (mem_spanSingleton_self _ _) hx
  · rw [← LinearMap.ker_eq_bot, Submodule.mapQ, Submodule.ker_liftQ,
      LinearMap.ker_comp, Submodule.ker_mkQ, ← Submodule.comap_comp,
      LinearMap.subtype_comp_restrict, ← le_bot_iff, Submodule.map_le_iff_le_comap,
      Submodule.comap_bot, Submodule.ker_mkQ, LinearMap.domRestrict,
      Submodule.comap_comp, ← Submodule.map_le_iff_le_comap,
      Submodule.map_comap_eq, Submodule.range_subtype]
    by_cases H' : I'.divMod I J' = 0
    · obtain rfl : J' = I' := by simpa [H'] using divMod_spec h' hJ' hI
      obtain rfl : I = J := mul_left_injective₀ hJ' (H.trans (mul_comm _ _))
      exact inf_le_left
    rw [← inv_mul_eq_iff_eq_mul₀ (by simpa [spanSingleton_eq_zero_iff] using H'), mul_inf₀
      (zero_le _), inv_mul_cancel_left₀ (by simpa [spanSingleton_eq_zero_iff] using H')] at this
    rw [← this, inf_comm, coeToSubmodule_inf]
    refine inf_le_inf ?_ le_rfl
    intro x hx
    rw [spanSingleton_inv]
    convert! mul_mem_mul (mem_spanSingleton_self _ _) hx
    simp [H']
  · have H : Submodule.map (Algebra.lsmul R R K (I'.divMod I J')) ↑I =
        (spanSingleton R⁰ (I'.divMod I J') * I) := by
      ext x
      simp [Submodule.mem_span_singleton_mul]
    rw [← LinearMap.range_eq_top, Submodule.mapQ, Submodule.range_liftQ,
      LinearMap.range_comp, LinearMap.restrict, LinearMap.range_codRestrict,
      LinearMap.range_domRestrict, ← top_le_iff, H,
      ← LinearMap.range_eq_top.mpr (Submodule.mkQ_surjective _),
      ← Submodule.map_top, Submodule.map_le_iff_le_comap, Submodule.comap_map_eq, Submodule.ker_mkQ,
      ← Submodule.map_le_map_iff_of_injective I'.coeToSubmodule.injective_subtype,
      Submodule.map_top, Submodule.map_sup,
      Submodule.map_comap_eq, Submodule.map_comap_eq, Submodule.range_subtype, sup_comm,
      inf_eq_right.mpr, inf_eq_right.mpr]
    · exact le_trans (divMod_spec h' hJ' hI).ge (by simp)
    · exact le_trans (by simp) (divMod_spec h' hJ' hI).le
    · exact h'

end FractionalIdeal

end div

section primesOver

variable {S : Type*} [CommRing S] [Algebra S R] [Algebra.IsIntegral S R] [IsDomain S]
  [Module.IsTorsionFree S R]

open IsDedekindDomain Ideal.IsDedekindDomain

/--
If `p` is a maximal ideal, then the lift of `p` in an extension is the product of the primes
over `p` to the power the ramification index.
-/
theorem Ideal.map_algebraMap_eq_finsetProd_pow {p : Ideal S} [p.IsMaximal] (hp : p ≠ 0) :
    map (algebraMap S R) p = ∏ P ∈ p.primesOver R, P ^ P.ramificationIdx S := by
  have h : map (algebraMap S R) p ≠ 0 := map_ne_bot_of_ne_bot hp
  rw [← finprod_heightOneSpectrum_factorization (I := p.map (algebraMap S R)) h]
  let hF : Fintype {v : HeightOneSpectrum R | v.asIdeal ∣ map (algebraMap S R) p} :=
    (finite_factors h).fintype
  rw [finprod_eq_finsetProd_of_mulSupport_subset
    (s := {v | v.asIdeal ∣ p.map (algebraMap S R)}.toFinset), ← Finset.prod_set_coe,
    ← Finset.prod_set_coe]
  · let _ : Fintype {v : HeightOneSpectrum R // v.asIdeal ∣ map (algebraMap S R) p} := hF
    refine Fintype.prod_equiv (equivPrimesOver _ hp) _ _ fun ⟨v, _⟩ ↦ ?_
    have : v.asIdeal.LiesOver p := by rwa [Ideal.liesOver_iff_dvd_map v.isPrime.ne_top]
    simp [maxPowDividing_eq_pow_multiset_count, ramificationIdx_eq_factors_count p v h]
  · intro v hv
    simpa [maxPowDividing, Function.mem_mulSupport, IsPrime.ne_top _,
      multiplicity_eq_zero (FiniteMultiplicity.of_prime_left v.prime h)] using hv

end primesOver

/-!
### Lemmas about multiplicities

We collect here lemmas about the multiplicity of a prime ideal `p` in the factorization
of some ideal `I`.
These are phrased in terms of `multiplicity p.asIdeal I`.
-/

section multiplicity

@[simp]
lemma Ideal.emultiplicity_bot {R : Type*} [CommSemiring R] (I : Ideal R) : emultiplicity I ⊥ = ⊤ :=
  Submodule.zero_eq_bot (R := R) (M := R) ▸ emultiplicity_zero_right I

variable {R : Type*} [CommRing R] [IsDedekindDomain R]

namespace IsDedekindDomain.HeightOneSpectrum

variable (p : HeightOneSpectrum R) {I J : Ideal R}

lemma multiplicity_le_of_ideal_ge (h : J ≤ I) (hJ : J ≠ ⊥) :
    multiplicity p.asIdeal I ≤ multiplicity p.asIdeal J := by
  rw [← Ideal.count_normalizedFactors_eq_multiplicity _ J,
    ← Ideal.count_normalizedFactors_eq_multiplicity _ I]
  exact Ideal.count_le_of_ideal_ge h hJ _

open UniqueFactorizationMonoid Multiset in
lemma multiplicity_sup (hI : I ≠ ⊥) (hJ : J ≠ ⊥) :
    multiplicity p.asIdeal (I ⊔ J) = multiplicity p.asIdeal I ⊓ multiplicity p.asIdeal J := by
  rw [Ideal.sup_eq_prod_inf_factors hI hJ, ← Ideal.count_normalizedFactors_eq_multiplicity,
    ← Ideal.count_normalizedFactors_eq_multiplicity _ I,
    ← Ideal.count_normalizedFactors_eq_multiplicity _ J]
  rw [normalizedFactors_prod_inter_eq_inter]
  exact count_inter ..

variable (I J) in
lemma emultiplicity_sup :
    emultiplicity p.asIdeal (I ⊔ J) = emultiplicity p.asIdeal I ⊓ emultiplicity p.asIdeal J := by
  rcases eq_or_ne I ⊥ with rfl | hI
  · simp
  rcases eq_or_ne J ⊥ with rfl | hJ
  · simp
  have : I ⊔ J ≠ ⊥ := by grind
  have H {I' : Ideal R} (h : I' ≠ ⊥) : FiniteMultiplicity p.asIdeal I' :=
    FiniteMultiplicity.of_prime_left (prime p) h
  rw [(H this).emultiplicity_eq_multiplicity, (H hI).emultiplicity_eq_multiplicity,
    (H hJ).emultiplicity_eq_multiplicity, multiplicity_sup _ hI hJ]
  norm_cast

variable {ι : Type*} [Finite ι]

lemma emultiplicity_iSup (I : ι → Ideal R) :
    emultiplicity p.asIdeal (⨆ i, I i) = ⨅ i, emultiplicity p.asIdeal (I i) := by
  induction ι using Finite.induction_empty_option with
  | h_empty =>
    rw [iSup_of_empty, iInf_of_empty]
    exact emultiplicity_zero_right _
  | of_equiv e ih =>
    specialize ih (I ∘ e)
    rw [← sSup_range, ← sInf_range] at ih ⊢
    rw [EquivLike.range_comp I e] at ih
    rw [ih]
    exact congrArg _ <| EquivLike.range_comp (emultiplicity p.asIdeal <| I ·) e
  | h_option ih =>
    rw [iSup_option, emultiplicity_sup p .., ih, iInf_option]

lemma multiplicity_iSup [Nonempty ι] {I : ι → Ideal R} (hI : ∀ i, I i ≠ ⊥) :
    multiplicity p.asIdeal (⨆ i, I i) = ⨅ i, multiplicity p.asIdeal (I i) := by
  have H i : FiniteMultiplicity p.asIdeal (I i) :=
    FiniteMultiplicity.of_prime_left (prime p) <| hI i
  have H' : FiniteMultiplicity p.asIdeal (⨆ i, I i) := by
    refine FiniteMultiplicity.of_prime_left (prime p) ?_
    contrapose! hI
    rw [← bot_eq_zero, iSup_eq_bot] at hI
    exact ⟨Classical.ofNonempty, hI _⟩
  have := emultiplicity_iSup p I
  simp only [H'.emultiplicity_eq_multiplicity, (H _).emultiplicity_eq_multiplicity] at this
  exact mod_cast this

end IsDedekindDomain.HeightOneSpectrum

end multiplicity
