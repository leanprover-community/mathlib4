/-
Copyright (c) 2018 Kenny Lau. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Kenny Lau, Mario Carneiro, Johan Commelin, Amelia Livingston, Anne Baanen
-/
module

public import Mathlib.RingTheory.Algebraic.Integral
public import Mathlib.RingTheory.Localization.Algebra

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Integral and algebraic elements of a fraction field

## Implementation notes

See `Mathlib/RingTheory/Localization/Basic.lean` for a design overview.

## Tags

localization, ring localization, commutative ring localization, characteristic predicate,
commutative ring, field of fractions
-/

@[expose] public section

variable {R : Type*} [CommRing R] (M : Submonoid R) {S : Type*} [CommRing S]
variable [Algebra R S]

open Polynomial

namespace IsLocalization

section IntegerNormalization

open Polynomial

variable [IsLocalization M S]

set_option backward.isDefEq.respectTransparency.types false in
attribute [local instance] Polynomial.algebra Polynomial.isLocalization in
private theorem exists_integer_polynomial_multiple_and_support_subset (p : S[X]) :
    ∃ b ∈ M, ∃ (q : R[X]), q.map (algebraMap R S) = b • p ∧ q.support ⊆ p.support := by
  obtain ⟨⟨_, b, hb, rfl⟩, h⟩ := exists_integer_multiple (Submonoid.map C M) p
  rw [Subtype.coe_mk, C_eq_algebraMap, algebraMap_smul] at h
  obtain ⟨q', h₁, h₂⟩ := exists_support_eq_of_mem_lifts h
  exact ⟨b, hb, q', h₁, h₂ ▸ support_smul b p⟩

/-- `integerNormalization p` normalizes `p` to have integer coefficients
by clearing the denominators -/
@[no_expose] noncomputable def integerNormalization (p : S[X]) : R[X] :=
  (exists_integer_polynomial_multiple_and_support_subset M p).choose_spec.2.choose

theorem integerNormalization_spec (p : S[X]) :
    ∃ b ∈ M, (integerNormalization M p).map (algebraMap R S) = b • p :=
  let e := exists_integer_polynomial_multiple_and_support_subset M p
  ⟨e.choose, e.choose_spec.1, e.choose_spec.2.choose_spec.1⟩

theorem integerNormalization_support (p : S[X]) :
    (integerNormalization M p).support ⊆ p.support :=
  (exists_integer_polynomial_multiple_and_support_subset M p).choose_spec.2.choose_spec.2

variable {M} in
@[simp]
theorem integerNormalization_eq_zero_iff [IsDomain R] (hM : M ≤ nonZeroDivisors R) (p : S[X]) :
    integerNormalization M p = 0 ↔ p = 0 := by
  obtain ⟨_, hb₁, hb₂⟩ := integerNormalization_spec M p
  let := isDomain_of_le_nonZeroDivisors S hM
  let := (faithfulSMul_iff_algebraMap_injective R S).mpr <| IsLocalization.injective S hM
  let : Function.Injective <| mapRingHom (algebraMap R S) := by
    rw [coe_mapRingHom, map_injective_iff]
    exact IsLocalization.injective S hM
  rw [← _root_.map_eq_zero_iff (mapRingHom (algebraMap R S)) this, coe_mapRingHom, hb₂]
  exact smul_eq_zero_iff_right <| nonZeroDivisors.ne_zero (hM hb₁)

variable {R' : Type*} [CommRing R']

theorem integerNormalization_eval₂_eq_zero (g : S →+* R') (p : S[X]) {x : R'}
    (hx : eval₂ g x p = 0) : eval₂ (g.comp (algebraMap R S)) x (integerNormalization M p) = 0 :=
  let ⟨b, hb₁, hb₂⟩ := integerNormalization_spec M p
  _root_.trans (eval₂_map (algebraMap R S) g x).symm
    (by rw [hb₂, ← IsScalarTower.algebraMap_smul S b p, eval₂_smul, hx, mul_zero])

theorem integerNormalization_aeval_eq_zero [Algebra R R'] [Algebra S R'] [IsScalarTower R S R']
    (p : S[X]) {x : R'} (hx : aeval x p = 0) : aeval x (integerNormalization M p) = 0 := by
  rwa [aeval_def, IsScalarTower.algebraMap_eq R S R', integerNormalization_eval₂_eq_zero]

end IntegerNormalization

end IsLocalization

namespace IsFractionRing

open IsLocalization

variable {A K C : Type*} [CommRing A] [IsDomain A] [Field K] [Algebra A K] [IsFractionRing A K]
variable [CommRing C]

theorem integerNormalization_eq_zero_iff {p : K[X]} :
    integerNormalization (nonZeroDivisors A) p = 0 ↔ p = 0 :=
  IsLocalization.integerNormalization_eq_zero_iff le_rfl p

@[simp] theorem coeff_integerNormalization_eq_zero_iff (p : K[X]) (n : ℕ) :
    (integerNormalization (nonZeroDivisors A) p).coeff n = 0 ↔ p.coeff n = 0 := by
  obtain ⟨b, hb, hbp⟩ := integerNormalization_spec (nonZeroDivisors A) p
  rw [← (IsFractionRing.injective A K).eq_iff, map_zero, ← coeff_map, hbp,
    AddMonoidAlgebra.coeff_smul_apply, Algebra.smul_def, mul_eq_zero,
    or_iff_right (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb)]

/-- Clearing the denominators of a polynomial does not change its roots. -/
@[simp] theorem aroots_integerNormalization {L : Type*} [CommRing L] [IsDomain L] [Algebra A L]
    [Algebra K L] [IsScalarTower A K L] (p : K[X]) :
    (integerNormalization (nonZeroDivisors A) p).aroots L = p.aroots L := by
  obtain ⟨b, hb, hbp⟩ := integerNormalization_spec (nonZeroDivisors A) p
  rw [← aroots_map L K, hbp, ← algebraMap_smul K, aroots_smul_of_ne_zero]
  exact IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors hb

omit [IsDomain A] in
variable (A) in
theorem exists_linearCombination_eq_zero {V ι : Type*} [AddCommMonoid V] [Module A V]
    [Module K V] [IsScalarTower A K V] (f : ι → V) (v : ι →₀ K)
    (h : Finsupp.linearCombination K f v = 0) :
    ∃ b ∈ nonZeroDivisors A, ∃ v' : ι →₀ A, (∀ i, algebraMap A K (v' i) = b • v i) ∧
      Finsupp.linearCombination A f v' = 0 := by
  classical
  obtain ⟨⟨b, hb⟩, hv⟩ := exist_integer_multiples (nonZeroDivisors A) v.support v
  simp only [IsInteger, RingHom.mem_rangeS] at hv
  choose a ha using hv
  let v' : ι →₀ A := Finsupp.onFinset v.support
    (fun i ↦ if hi : i ∈ v.support then a i hi else 0) fun i h ↦ by by_contra hi; simp [hi] at h
  have hv' (i : ι) : algebraMap A K (v' i) = b • v i := by
    by_cases hi : i ∈ v.support
    · simp [v', Finsupp.mem_support_iff.mp hi, ha]
    · simp [v', Finsupp.notMem_support_iff.mp hi]
  refine ⟨b, hb, v', hv', ?_⟩
  rw [Finsupp.linearCombination_apply] at h ⊢
  rw [Finsupp.sum_of_support_subset _ (Finsupp.support_onFinset_subset) _ (by simp)]
  calc ∑ i ∈ v.support, v' i • f i = b • ∑ i ∈ v.support, v i • f i := by
        rw [Finset.smul_sum]
        exact Finset.sum_congr rfl fun i _ ↦ by rw [← algebraMap_smul K (v' i), hv', smul_assoc]
    _ = 0 := (congrArg (b • ·) h).trans (smul_zero b)

variable (A K C)

/-- An element of a ring is algebraic over the ring `A` iff it is algebraic
over the field of fractions of `A`.
-/
theorem isAlgebraic_iff [Algebra A C] [Algebra K C] [IsScalarTower A K C] {x : C} :
    IsAlgebraic A x ↔ IsAlgebraic K x := by
  constructor <;> rintro ⟨p, hp, px⟩
  · refine ⟨p.map (algebraMap A K), fun h => hp ?_, ?_⟩
    · ext i
      have : algebraMap A K (p.coeff i) = 0 :=
        _root_.trans (Polynomial.coeff_map _ _).symm (by simp [h])
      exact to_map_eq_zero_iff.mp this
    · exact (Polynomial.aeval_map_algebraMap K _ _).trans px
  · exact
      ⟨integerNormalization _ p, mt integerNormalization_eq_zero_iff.mp hp,
        integerNormalization_aeval_eq_zero _ p px⟩

variable {A K C}

/-- A ring is algebraic over the ring `A` iff it is algebraic over the field of fractions of `A`.
-/
theorem comap_isAlgebraic_iff [Algebra A C] [Algebra K C] [IsScalarTower A K C] :
    Algebra.IsAlgebraic A C ↔ Algebra.IsAlgebraic K C :=
  ⟨fun h => ⟨fun x => (isAlgebraic_iff A K C).mp (h.isAlgebraic x)⟩,
   fun h => ⟨fun x => (isAlgebraic_iff A K C).mpr (h.isAlgebraic x)⟩⟩

end IsFractionRing

open IsLocalization

section IsIntegral

variable {Rₘ Sₘ : Type*} [CommRing Rₘ] [CommRing Sₘ]
variable [Algebra R Rₘ] [IsLocalization M Rₘ]
variable [Algebra S Sₘ] [IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ]
variable {M}

open Polynomial

theorem RingHom.isIntegralElem_localization_at_leadingCoeff {R S : Type*} [CommSemiring R]
    [CommSemiring S] (f : R →+* S) (x : S) (p : R[X]) (hf : p.eval₂ f x = 0) (M : Submonoid R)
    (hM : p.leadingCoeff ∈ M) {Rₘ Sₘ : Type*} [CommRing Rₘ] [CommRing Sₘ] [Algebra R Rₘ]
    [IsLocalization M Rₘ] [Algebra S Sₘ] [IsLocalization (M.map f : Submonoid S) Sₘ] :
    (map Sₘ f M.le_comap_map : Rₘ →+* _).IsIntegralElem (algebraMap S Sₘ x) := by
  by_cases triv : (1 : Rₘ) = 0
  · exact ⟨0, ⟨_root_.trans leadingCoeff_zero triv.symm, eval₂_zero _ _⟩⟩
  have : Nontrivial Rₘ := nontrivial_of_ne 1 0 triv
  obtain ⟨b, hb⟩ := isUnit_iff_exists_inv.mp (map_units Rₘ ⟨p.leadingCoeff, hM⟩)
  refine ⟨p.map (algebraMap R Rₘ) * C b, ⟨?_, ?_⟩⟩
  · refine monic_mul_C_of_leadingCoeff_mul_eq_one ?_
    rwa [leadingCoeff_map_of_leadingCoeff_ne_zero (algebraMap R Rₘ)]
    refine fun hfp => zero_ne_one
      (_root_.trans (zero_mul b).symm (hfp ▸ hb) : (0 : Rₘ) = 1)
  · refine eval₂_mul_eq_zero_of_left _ _ _ ?_
    rw [eval₂_map, IsLocalization.map_comp, ← hom_eval₂ _ f (algebraMap S Sₘ) x]
    exact _root_.trans congr(algebraMap S Sₘ $hf) (map_zero _)

/-- Given a particular witness to an element being algebraic over an algebra `R → S`,
We can localize to a submonoid containing the leading coefficient to make it integral.
Explicitly, the map between the localizations will be an integral ring morphism -/
theorem is_integral_localization_at_leadingCoeff {x : S} (p : R[X]) (hp : aeval x p = 0)
    (hM : p.leadingCoeff ∈ M) :
    (map Sₘ (algebraMap R S)
            (show _ ≤ (Algebra.algebraMapSubmonoid S M).comap _ from M.le_comap_map) :
          Rₘ →+* _).IsIntegralElem
      (algebraMap S Sₘ x) :=
  haveI : IsLocalization (Submonoid.map (algebraMap R S) M) Sₘ :=
    inferInstanceAs (IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ)
  (algebraMap R S).isIntegralElem_localization_at_leadingCoeff x p hp M hM

/-- If `R → S` is an integral extension, `M` is a submonoid of `R`,
`Rₘ` is the localization of `R` at `M`,
and `Sₘ` is the localization of `S` at the image of `M` under the extension map,
then the induced map `Rₘ → Sₘ` is also an integral extension -/
theorem isIntegral_localization [Algebra.IsIntegral R S] :
    (map Sₘ (algebraMap R S)
          (show _ ≤ (Algebra.algebraMapSubmonoid S M).comap _ from M.le_comap_map) :
        Rₘ →+* _).IsIntegral := by
  intro x
  obtain ⟨⟨s, ⟨u, hu⟩⟩, hx⟩ := surj (Algebra.algebraMapSubmonoid S M) x
  obtain ⟨v, hv⟩ := hu
  obtain ⟨v', hv'⟩ := isUnit_iff_exists_inv'.1 (map_units Rₘ ⟨v, hv.1⟩)
  refine @IsIntegral.of_mul_unit Rₘ _ _ _ (localizationAlgebra M S) x (algebraMap S Sₘ u) v' ?_ ?_
  · replace hv' := congr((@algebraMap Rₘ Sₘ _ _ (localizationAlgebra M S)) $hv')
    rw [map_mul, map_one, localizationAlgebraMap_def, IsLocalization.map_eq] at hv'
    exact hv.2 ▸ hv'
  · obtain ⟨p, hp⟩ := Algebra.IsIntegral.isIntegral (R := R) s
    exact hx.symm ▸ is_integral_localization_at_leadingCoeff p hp.2 (hp.1.symm ▸ M.one_mem)

theorem isIntegral_localization' {R S : Type*} [CommRing R] [CommRing S] {f : R →+* S}
    (hf : f.IsIntegral) (M : Submonoid R) :
    (map (Localization (M.map (f : R →* S))) f
          (M.le_comap_map : _ ≤ Submonoid.comap (f : R →* S) _) :
        Localization M →+* _).IsIntegral :=
  let _ := f.toAlgebra
  have : Algebra.IsIntegral R S := ⟨hf⟩
  have : IsLocalization (Algebra.algebraMapSubmonoid S M)
    (Localization (Submonoid.map (f : R →* S) M)) := Localization.isLocalization
  isIntegral_localization

variable (M)

theorem IsLocalization.scaleRoots_commonDenom_mem_lifts (p : Rₘ[X])
    (hp : p.leadingCoeff ∈ (algebraMap R Rₘ).range) :
    p.scaleRoots (algebraMap R Rₘ <| IsLocalization.commonDenom M p.support p.coeff) ∈
      Polynomial.lifts (algebraMap R Rₘ) := by
  rw [Polynomial.lifts_iff_coeff_lifts]
  intro n
  rw [Polynomial.coeff_scaleRoots]
  by_cases h₁ : n ∈ p.support
  on_goal 1 => by_cases h₂ : n = p.natDegree
  · rwa [h₂, Polynomial.coeff_natDegree, tsub_self, pow_zero, _root_.mul_one]
  · have : n + 1 ≤ p.natDegree := lt_of_le_of_ne (Polynomial.le_natDegree_of_mem_supp _ h₁) h₂
    rw [← tsub_add_cancel_of_le (le_tsub_of_add_le_left this), pow_add, pow_one, mul_comm,
      _root_.mul_assoc, ← map_pow]
    change _ ∈ (algebraMap R Rₘ).range
    apply mul_mem
    · exact RingHom.mem_range_self _ _
    · rw [← Algebra.smul_def]
      exact ⟨_, IsLocalization.map_integerMultiple M p.support p.coeff ⟨n, h₁⟩⟩
  · rw [Polynomial.notMem_support_iff] at h₁
    rw [h₁, zero_mul]
    exact zero_mem (algebraMap R Rₘ).range

theorem IsIntegral.exists_multiple_integral_of_isLocalization [Algebra Rₘ S] [IsScalarTower R Rₘ S]
    (x : S) (hx : IsIntegral Rₘ x) : ∃ m : M, IsIntegral R (m • x) := by
  rcases subsingleton_or_nontrivial Rₘ with _ | nontriv
  · have := (algebraMap Rₘ S).codomain_trivial
    exact ⟨1, Polynomial.X, Polynomial.monic_X, Subsingleton.elim _ _⟩
  obtain ⟨p, hp₁, hp₂⟩ := hx
  -- Porting note: obtain doesn't support side goals
  have :=
    lifts_and_natDegree_eq_and_monic (IsLocalization.scaleRoots_commonDenom_mem_lifts M p ?_) ?_
  · obtain ⟨p', hp'₁, -, hp'₂⟩ := this
    refine ⟨IsLocalization.commonDenom M p.support p.coeff, p', hp'₂, ?_⟩
    rw [IsScalarTower.algebraMap_eq R Rₘ S, ← Polynomial.eval₂_map, hp'₁, Submonoid.smul_def,
      Algebra.smul_def, IsScalarTower.algebraMap_apply R Rₘ S]
    exact Polynomial.scaleRoots_eval₂_eq_zero _ hp₂
  · rw [hp₁.leadingCoeff]
    exact one_mem _
  · rwa [Polynomial.monic_scaleRoots_iff]

/-- If `t` is `R`-integral in `S[M⁻¹]` where `M` is a submonoid of `R`,
then `m • t` is integral in `S` for some `m ∈ M`. -/
lemma IsLocalization.exists_isIntegral_smul_of_isIntegral_map
    {R S Sₘ : Type*} [CommRing R] [CommRing S] [CommRing Sₘ] [Algebra R S] [Algebra S Sₘ]
    [Algebra R Sₘ] [IsScalarTower R S Sₘ] (M : Submonoid R)
    [IsLocalization (Algebra.algebraMapSubmonoid S M) Sₘ] {x : S}
    (hx : IsIntegral R (algebraMap S Sₘ x)) : ∃ m ∈ M, IsIntegral R (m • x) := by
  obtain ⟨p, hpm, hp⟩ := hx
  simp only [IsScalarTower.algebraMap_eq R S Sₘ, ← hom_eval₂,
    IsLocalization.map_eq_zero_iff (Algebra.algebraMapSubmonoid S M), Algebra.algebraMapSubmonoid,
    Subtype.exists, Submonoid.mem_map, exists_prop, exists_exists_and_eq_and] at hp
  obtain ⟨m, hm, e⟩ := hp
  exact ⟨m, hm, by simpa [Algebra.smul_def, leadingCoeff_mul_monic hpm] using!
    RingHom.isIntegralElem_leadingCoeff_mul (algebraMap R S) (C m * p) x (by simpa)⟩

/-- If `t` is `R`-integral in `S[1/r]` where `r : S` is integral over `R`,
then `r ^ n • t` is integral in `S` for some `n`. -/
lemma IsLocalization.Away.exists_isIntegral_mul_of_isIntegral_algebraMap
    {R S Sₘ : Type*} [CommRing R] [CommRing S] [CommRing Sₘ] [Algebra R S] [Algebra S Sₘ]
    [Algebra R Sₘ] [IsScalarTower R S Sₘ] {r : S} (hr : IsIntegral R r)
    [IsLocalization.Away r Sₘ] {x : S}
    (hx : IsIntegral R (algebraMap S Sₘ x)) : ∃ n, IsIntegral R (r ^ n * x) := by
  nontriviality S
  obtain ⟨p, hpm, hp⟩ := hx
  simp only [IsScalarTower.algebraMap_eq R S Sₘ, ← hom_eval₂,
    IsLocalization.map_eq_zero_iff (.powers r), Subtype.exists, Submonoid.mem_powers_iff,
    exists_prop, exists_exists_eq_and] at hp
  obtain ⟨m, hm⟩ := hp
  have := isIntegral_trans (R := R) _ (isIntegral_leadingCoeff_smul (R := integralClosure R S)
    (C ⟨r, hr⟩ ^ m * p.map (algebraMap _ _)) x (by simpa [← aeval_def] using hm))
  rw [← map_pow, (hpm.map _).leadingCoeff_C_mul] at this
  exact ⟨m, this⟩

lemma IsLocalization.Away.exists_isIntegral_mul_of_isIntegral_mk'
    {R S Sₘ : Type*} [CommRing R] [CommRing S] [CommRing Sₘ] [Algebra R S] [Algebra S Sₘ]
    [Algebra R Sₘ] [IsScalarTower R S Sₘ] {r : S} (hr : IsIntegral R r)
    [IsLocalization.Away r Sₘ] {x : S} {a : Submonoid.powers r}
    (hx : IsIntegral R (IsLocalization.mk' Sₘ x a)) : ∃ n, IsIntegral R (r ^ n * x) := by
  refine IsLocalization.Away.exists_isIntegral_mul_of_isIntegral_algebraMap (Sₘ := Sₘ) hr ?_
  obtain ⟨_, ⟨n, rfl⟩⟩ := a
  convert (hr.pow n).algebraMap.mul hx
  exact (mk'_spec'_mk ..).symm

set_option backward.isDefEq.respectTransparency.types false in
/-- If `t` is integral over `R[1/t]`, then it is integral over `R`. -/
lemma isIntegral_of_isIntegral_adjoin_of_mul_eq_one
    (t s : S) (hst : s * t = 1) (ht : IsIntegral (Algebra.adjoin R {s}) t) :
    IsIntegral R t := by
  nontriviality S
  let φ := aeval (R := R) s
  obtain ⟨q, hqm, hqt⟩ : φ.IsIntegralElem t := by
    obtain ⟨p, hpm, hpt⟩ := ht
    have : p.map (algebraMap _ S) ∈ lifts φ.toRingHom := (lifts_iff_coeff_lifts _).mpr
      (by simp [← AlgHom.mem_range, -AlgHom.mem_range', φ,
        ← Algebra.adjoin_singleton_eq_range_aeval])
    obtain ⟨q, hqp, hqd, hqm⟩ := lifts_and_degree_eq_and_monic this (hpm.map _)
    exact ⟨q, hqm, by rw [← eval_map, hqp, eval_map, hpt]⟩
  let N := q.support.sup (q.coeff · |>.natDegree)
  have hN (i : _) : (q.coeff i).natDegree ≤ N := by
    by_cases hi : i ∈ q.support
    · exact Finset.le_sup (f := (q.coeff · |>.natDegree)) hi
    · simp_all
  let q' := q.sum fun i r ↦ X ^ i * r.reflect N
  have (i : _) : aeval t (reflect N (q.coeff i)) = t ^ N * (aeval s (q.coeff i)) := by
    let : Invertible t := ⟨s, hst, (mul_comm _ _).trans hst⟩
    rw [aeval_def, ← eval₂_reflect_mul_pow _ _ N _ ((natDegree_reflect_le ..).trans (by simp [hN]))]
    simp +instances [mul_comm, this, aeval_def]
  refine ⟨q', ?_, ?_⟩
  · refine monic_of_natDegree_le_of_coeff_eq_one (q.natDegree + N) ?_ ?_
    · refine natDegree_sum_le_of_forall_le _ _ fun i hi ↦ ?_
      grw [natDegree_mul_le, natDegree_pow_le, natDegree_X_le, natDegree_reflect_le]
      simp [max_eq_left (hN _), le_natDegree_of_mem_supp _ hi]
    · simp only [sum, finsetSum_coeff, coeff_X_pow_mul', coeff_reflect, q']
      rw [Finset.sum_eq_single q.natDegree]
      · simp [hqm.leadingCoeff]
      · intro i hi₁ hi₂
        have : N + i < q.natDegree + N :=
          add_comm N i ▸ add_lt_add_left ((le_natDegree_of_mem_supp _ hi₁).lt_of_ne hi₂) _
        simpa [(le_natDegree_of_mem_supp _ hi₁).trans, revAt, this.not_ge] using
          coeff_eq_zero_of_natDegree_lt (by grind)
      · simp +contextual
  · trans t ^ N * q.sum (t ^ · * φ.toRingHom ·)
    · simp [φ, q', Polynomial.sum, ← aeval_def, this, mul_left_comm _ (t ^ N), ← Finset.mul_sum]
    · simp_rw [mul_comm (t ^ _), ← eval₂_eq_sum, hqt, zero_mul]

/-- If `t` is integral in `S[1/t]`, then it is integral in `S`. -/
lemma IsLocalization.Away.isIntegral_of_isIntegral_map
    {R S Sₘ : Type*} [CommRing R] [CommRing S] [CommRing Sₘ] [Algebra R S] [Algebra S Sₘ]
    [Algebra R Sₘ] [IsScalarTower R S Sₘ] (x : S) [IsLocalization.Away x Sₘ]
    (hx : IsIntegral R (algebraMap S Sₘ x)) : IsIntegral R x := by
  obtain ⟨p, hpm, hp⟩ := hx
  simp only [IsScalarTower.algebraMap_eq R S Sₘ, IsLocalization.map_eq_zero_iff (.powers x),
    Subtype.exists, Submonoid.mem_powers_iff, ← hom_eval₂, exists_prop, exists_exists_eq_and] at hp
  obtain ⟨n, hn⟩ := hp
  exact ⟨X ^ n * p, (monic_X_pow n).mul hpm, by simpa⟩

end IsIntegral

variable {A K : Type*} [CommRing A]

namespace IsIntegralClosure

variable (A)
variable {L : Type*} [Field K] [Field L] [Algebra A K] [Algebra A L] [IsFractionRing A K]
variable (C : Type*) [CommRing C] [IsDomain C] [Algebra C L] [IsIntegralClosure C A L]
variable [Algebra A C] [IsScalarTower A C L]

open Algebra

/-- If the field `L` is an algebraic extension of the integral domain `A`,
the integral closure `C` of `A` in `L` has fraction field `L`. -/
theorem isFractionRing_of_algebraic [Algebra.IsAlgebraic A L]
    (inj : ∀ x, algebraMap A L x = 0 → x = 0) : IsFractionRing C L :=
  { map_units := fun ⟨y, hy⟩ =>
      IsUnit.mk0 _
        (show algebraMap C L y ≠ 0 from fun h =>
          mem_nonZeroDivisors_iff_ne_zero.mp hy
            ((injective_iff_map_eq_zero (algebraMap C L)).mp (algebraMap_injective C A L) _ h))
    surj := fun z =>
      let ⟨x, hx, int⟩ := (Algebra.IsAlgebraic.isAlgebraic z).exists_integral_multiple
      ⟨⟨mk' C _ int, algebraMap _ _ x, mem_nonZeroDivisors_of_ne_zero fun h ↦
        hx (inj _ <| by rw [IsScalarTower.algebraMap_apply A C L, h, map_zero])⟩, by
        rw [algebraMap_mk', ← IsScalarTower.algebraMap_apply A C L, Algebra.smul_def, mul_comm]⟩
    exists_of_eq := fun {x y} h => ⟨1, by simpa using algebraMap_injective C A L h⟩ }

variable (K L)

/-- If the field `L` is a finite extension of the fraction field of the integral domain `A`,
the integral closure `C` of `A` in `L` has fraction field `L`. -/
theorem isFractionRing_of_finite_extension [IsDomain A] [Algebra K L] [IsScalarTower A K L]
    [FiniteDimensional K L] : IsFractionRing C L :=
  have : Algebra.IsAlgebraic A L := IsFractionRing.comap_isAlgebraic_iff.mpr
    (inferInstance : Algebra.IsAlgebraic K L)
  isFractionRing_of_algebraic A C
    fun _ hx =>
    IsFractionRing.to_map_eq_zero_iff.mp
      ((map_eq_zero <| algebraMap K L).mp <| (IsScalarTower.algebraMap_apply _ _ _ _).symm.trans hx)

end IsIntegralClosure

namespace integralClosure

variable {L : Type*} [Field K] [Field L] [Algebra A K] [IsFractionRing A K]

open Algebra

/-- If the field `L` is an algebraic extension of the integral domain `A`,
the integral closure of `A` in `L` has fraction field `L`. -/
theorem isFractionRing_of_algebraic [Algebra A L] [Algebra.IsAlgebraic A L]
    (inj : ∀ x, algebraMap A L x = 0 → x = 0) : IsFractionRing (integralClosure A L) L :=
  IsIntegralClosure.isFractionRing_of_algebraic A (integralClosure A L) inj

variable (K L)

/-- If the field `L` is a finite extension of the fraction field of the integral domain `A`,
the integral closure of `A` in `L` has fraction field `L`. -/
theorem isFractionRing_of_finite_extension [IsDomain A] [Algebra A L] [Algebra K L]
    [IsScalarTower A K L] [FiniteDimensional K L] : IsFractionRing (integralClosure A L) L :=
  IsIntegralClosure.isFractionRing_of_finite_extension A K L (integralClosure A L)

end integralClosure

section

variable {Rf Sf : Type*} [CommRing Rf] [CommRing Sf] [Algebra R Rf] [Algebra S Sf]
    [Algebra Rf Sf] [Algebra R Sf] [IsScalarTower R S Sf] [IsScalarTower R Rf Sf]

/-- Taking integral closure commutes with localizations. -/
-- We take in an arbitrary `Algebra (integralClosure R S) (integralClosure Rf Sf)` instance
-- so that it applies more easily.
protected lemma IsLocalization.integralClosure
    (M : Submonoid R) [IsLocalization M Rf] [IsLocalization (Algebra.algebraMapSubmonoid S M) Sf]
    [Algebra (integralClosure R S) (integralClosure Rf Sf)]
    [IsScalarTower (integralClosure R S) (integralClosure Rf Sf) Sf]
    [IsScalarTower R (integralClosure R S) (integralClosure Rf Sf)] :
    IsLocalization (Algebra.algebraMapSubmonoid (integralClosure R S) M)
      (integralClosure Rf Sf) := by
  refine ⟨⟨?_, ?_, ?_⟩⟩
  · rintro ⟨_, f, hf, rfl⟩
    convert
      (IsLocalization.map_units (S := Rf) ⟨f, hf⟩).map (algebraMap Rf (integralClosure Rf Sf))
    simp [← IsScalarTower.algebraMap_apply]
  · rintro ⟨s, hs⟩
    obtain ⟨⟨x, _, m₁, hm₁, rfl⟩, e⟩ := IsLocalization.surj (Algebra.algebraMapSubmonoid S M) s
    simp only [← IsScalarTower.algebraMap_apply] at e
    obtain ⟨⟨m₂, hm₂⟩, hm₂s⟩ := IsIntegral.exists_multiple_integral_of_isLocalization M _ hs
    simp only [Submonoid.smul_def, Algebra.smul_def] at hm₂s
    obtain ⟨m₃, hm₃, hm₃s⟩ := IsLocalization.exists_isIntegral_smul_of_isIntegral_map (Sₘ := Sf)
      M (x := m₂ • x) <| by
        simp only [Algebra.smul_def, map_mul, ← IsScalarTower.algebraMap_apply, ← e, ← mul_assoc]
        exact hm₂s.mul (.algebraMap (Algebra.IsIntegral.isIntegral _))
    refine ⟨⟨⟨_, hm₃s⟩, _, _, mul_mem hm₁ (mul_mem hm₂ hm₃), rfl⟩, ?_⟩
    apply (FaithfulSMul.algebraMap_injective (integralClosure Rf Sf) Sf)
    simp [← IsScalarTower.algebraMap_apply, e, ← mul_assoc, Algebra.smul_def]
    ring
  · rintro ⟨a, ha⟩ ⟨b, hb⟩ e
    have := congr(algebraMap _ Sf $e)
    have : algebraMap S Sf a = algebraMap S Sf b := by
      simpa only [← IsScalarTower.algebraMap_apply] using! this
    obtain ⟨⟨_, m, hm, rfl⟩, h⟩ :=
      (IsLocalization.eq_iff_exists (Algebra.algebraMapSubmonoid S M) _).mp this
    refine ⟨⟨_, m, hm, rfl⟩, FaithfulSMul.algebraMap_injective (integralClosure R S) S ?_⟩
    simpa only [← IsScalarTower.algebraMap_apply]

-- We take in an arbitrary `Algebra (integralClosure R S) (integralClosure Rf Sf)` instance
-- so that it applies more easily.
protected lemma IsLocalization.Away.integralClosure
    (f : R) [IsLocalization.Away f Rf] [IsLocalization.Away (algebraMap R S f) Sf]
    [Algebra (integralClosure R S) (integralClosure Rf Sf)]
    [IsScalarTower (integralClosure R S) (integralClosure Rf Sf) Sf]
    [IsScalarTower R (integralClosure R S) (integralClosure Rf Sf)] :
    IsLocalization.Away (algebraMap R (integralClosure R S) f) (integralClosure Rf Sf) := by
  convert IsLocalization.integralClosure (S := S) (Rf := Rf) (Sf := Sf) (.powers f)
  simp

end
namespace IsFractionRing

variable (R S K)

/-- `S` is algebraic over `R` iff a fraction ring of `S` is algebraic over `R` -/
theorem isAlgebraic_iff' [Field K] [IsDomain R] [Algebra R K] [Algebra S K]
    [Module.IsTorsionFree R K] [IsFractionRing S K] [IsScalarTower R S K] :
    Algebra.IsAlgebraic R S ↔ Algebra.IsAlgebraic R K := by
  simp only [Algebra.isAlgebraic_def]
  constructor
  · intro h x
    let := MulActionWithZero.nontrivial S K
    let := FractionRing.liftAlgebra R K
    have := FractionRing.isScalarTower_liftAlgebra R K
    rw [IsFractionRing.isAlgebraic_iff R (FractionRing R) K, isAlgebraic_iff_isIntegral]
    obtain ⟨a : S, b, ha, rfl⟩ := div_surjective S x
    obtain ⟨f, hf₁, hf₂⟩ := h b
    rw [div_eq_mul_inv]
    refine .mul ?_ (.inv ?_) <;> exact isAlgebraic_iff_isIntegral.mp <|
      (h _).algebraMap.extendScalars (FaithfulSMul.algebraMap_injective R _)
  · intro h x
    obtain ⟨f, hf₁, hf₂⟩ := h (algebraMap S K x)
    use f, hf₁
    rw [Polynomial.aeval_algebraMap_apply] at hf₂
    exact
      (injective_iff_map_eq_zero (algebraMap S K)).1 (FaithfulSMul.algebraMap_injective _ _) _
        hf₂

open nonZeroDivisors

variable {S K}

/-- If the `S`-multiples of `a` are contained in some `R`-span, then `Frac(S)`-multiples of `a`
are contained in the equivalent `Frac(R)`-span. -/
theorem ideal_span_singleton_map_subset {L : Type*} [IsDomain R] [IsDomain S] [Field K] [Field L]
    [Algebra R K] [Algebra R L] [Algebra S L] [Algebra.IsAlgebraic R S] [IsFractionRing S L]
    [Algebra K L] [IsScalarTower R S L] [IsScalarTower R K L] {a : S} {b : Set S}
    (inj : Function.Injective (algebraMap R L))
    (h : (Ideal.span ({a} : Set S) : Set S) ⊆ Submodule.span R b) :
    (Ideal.span ({algebraMap S L a} : Set L) : Set L) ⊆ Submodule.span K (algebraMap S L '' b) := by
  intro x hx
  obtain ⟨x', rfl⟩ := Ideal.mem_span_singleton.mp hx
  obtain ⟨y', z', rfl⟩ := IsLocalization.exists_mk'_eq S⁰ x'
  obtain ⟨y, z, hz0, yz_eq⟩ :=
    Algebra.IsAlgebraic.exists_smul_eq_mul R y' (nonZeroDivisors.coe_ne_zero z')
  have injRS : Function.Injective (algebraMap R S) := by
    refine
      Function.Injective.of_comp (show Function.Injective (algebraMap S L ∘ algebraMap R S) from ?_)
    rwa [← RingHom.coe_comp, ← IsScalarTower.algebraMap_eq]
  have hz0' : algebraMap R S z ∈ S⁰ :=
    map_mem_nonZeroDivisors (algebraMap R S) injRS (mem_nonZeroDivisors_of_ne_zero hz0)
  have mk_yz_eq : IsLocalization.mk' L y' z' = IsLocalization.mk' L y ⟨_, hz0'⟩ := by
    rw [Algebra.smul_def, mul_comm _ y, mul_comm _ y'] at yz_eq
    exact IsLocalization.mk'_eq_of_eq (by rw [mul_comm _ y, mul_comm _ y', yz_eq])
  suffices hy : algebraMap S L (a * y) ∈ Submodule.span K ((algebraMap S L) '' b) by
    rw [mk_yz_eq, IsFractionRing.mk'_eq_div, ← IsScalarTower.algebraMap_apply,
      IsScalarTower.algebraMap_apply R K L, div_eq_mul_inv, ← mul_assoc, mul_comm, ← map_inv₀, ←
      Algebra.smul_def, ← map_mul]
    exact (Submodule.span K _).smul_mem _ hy
  refine Submodule.span_subset_span R K _ ?_
  rw [Submodule.span_algebraMap_image_of_tower]
  -- Note: https://github.com/leanprover-community/mathlib4/pull/8386 had to specify the value of `f` here:
  exact Submodule.mem_map_of_mem (f := LinearMap.restrictScalars _ _)
    (h (Ideal.mem_span_singleton.mpr ⟨y, rfl⟩))

end IsFractionRing

open nonZeroDivisors in
lemma isAlgebraic_of_isFractionRing (R S K L) [CommRing R] [CommRing S] [Field K] [CommRing L]
    [Algebra R S] [Algebra R K] [Algebra R L] [Algebra S L] [Algebra K L] [IsScalarTower R S L]
    [IsScalarTower R K L] [IsFractionRing S L]
    [Algebra.IsIntegral R S] : Algebra.IsAlgebraic K L := by
  constructor
  intro x
  obtain ⟨x, s, rfl⟩ := IsLocalization.exists_mk'_eq S⁰ x
  apply IsIntegral.isAlgebraic
  rw [IsLocalization.mk'_eq_mul_mk'_one]
  apply RingHom.IsIntegralElem.mul
  · apply IsIntegral.tower_top (R := R)
    apply IsIntegral.map (IsScalarTower.toAlgHom R S L)
    exact Algebra.IsIntegral.isIntegral x
  · change IsIntegral _ _
    rw [← isAlgebraic_iff_isIntegral, ← IsAlgebraic.invOf_iff, isAlgebraic_iff_isIntegral]
    apply IsIntegral.tower_top (R := R)
    apply IsIntegral.map (IsScalarTower.toAlgHom R S L)
    exact Algebra.IsIntegral.isIntegral (s : S)

namespace IsLocalization

section NormalizedGCDMonoid

variable {R S : Type*} [CommRing R] [NormalizedGCDMonoid R] (M : Submonoid R) [CommRing S]
variable [Algebra R S] [IsLocalization M S] (p : S[X])

/-- The normalized primitive part of the integer normalization of a polynomial `p` if `p ≠ 0`. If
    `p = 0`, this is `0`. In practice, if `S` is a localization of `R`, this takes a polynomial `p`
    with coefficients in `S` and returns a polynomial in `R[X]` that is proportional to `p`,
    primitive and normalized. -/
noncomputable def normalizedPrimPartIntegerNormalization :=
  letI := Classical.decEq S
  if p = 0 then 0 else
  normalize (integerNormalization M p).primPart

@[simp]
lemma normalizedPrimPartIntegerNormalization_zero :
    normalizedPrimPartIntegerNormalization M (0 : S[X]) = 0 := by
  simp [normalizedPrimPartIntegerNormalization]

variable {p} in
lemma normalizedPrimPartIntegerNormalization_of_ne_zero (hp : p ≠ 0) :
    normalizedPrimPartIntegerNormalization M p = normalize (integerNormalization M p).primPart := by
  simp [normalizedPrimPartIntegerNormalization, hp]

@[simp]
lemma normalize_normalizedPrimPartIntegerNormalization :
    normalize (normalizedPrimPartIntegerNormalization M p) =
    normalizedPrimPartIntegerNormalization M p := by
  by_cases hp : p = 0 <;> simp [hp, normalizedPrimPartIntegerNormalization]

@[simp]
lemma normalizedPrimPartIntegerNormalization_eq_zero_iff :
    normalizedPrimPartIntegerNormalization M p = 0 ↔ p = 0 := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  simp [normalizedPrimPartIntegerNormalization, hp, primPart_ne_zero]

variable {p} in
lemma normalizedPrimPartIntegerNormalization_ne_zero (hp : p ≠ 0) :
    normalizedPrimPartIntegerNormalization M p ≠ 0 := by simp [hp]

lemma normalizedPrimPartIntegerNormalization_algebraMap [Nontrivial S] {p : R[X]} (hp : p ≠ 0) :
    normalizedPrimPartIntegerNormalization M (p.map (algebraMap R S)) = normalize p.primPart := by
  have := (algebraMap R S).domain_nontrivial
  let : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have : p.map (algebraMap R S) ≠ 0 := by
    rwa [Polynomial.map_ne_zero_iff <| IsLocalization.injective S hM]
  obtain ⟨b, hbM, h1⟩ := integerNormalization_spec M (p.map (algebraMap R S))
  have : integerNormalization M (p.map (algebraMap R S)) = C b * p := by
    apply Polynomial.map_injective _ (IsLocalization.injective S hM)
    simp [← smul_eq_C_mul, h1]
  grind [normalizedPrimPartIntegerNormalization, normalize_eq_normalize_iff_associated,
    associated_primPart_C_mul, nonZeroDivisors.ne_zero (hM hbM)]

@[simp]
theorem normalizedPrimPartIntegerNormalization_C_mul {a : S} (ha : a ≠ 0) :
    normalizedPrimPartIntegerNormalization M (C a * p) =
      normalizedPrimPartIntegerNormalization M p := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  let : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have := isDomain_of_le_nonZeroDivisors S hM
  simp only [normalizedPrimPartIntegerNormalization, hp, mul_ne_zero (C_ne_zero.mpr ha) hp,
    ↓reduceIte, normalize_eq_normalize_iff_associated]
  obtain ⟨b, hbM, hb⟩ := integerNormalization_spec M p
  obtain ⟨c, hcM, hc⟩ := integerNormalization_spec M (C a * p)
  let y := (sec M a).2
  let z := (sec M a).1
  have : b * y ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero (hM hbM))
    (nonZeroDivisors.ne_zero (hM y.property))
  apply (associated_primPart_C_mul _ this).symm.trans
  have : Associated (C (b * (y : R)) * integerNormalization M (C a * p)).primPart
      (C (c * z) * integerNormalization M p).primPart := by
    apply Associated.of_eq <| congr_arg primPart
      <| map_injective _ (IsLocalization.injective S hM) _
    simp only [Polynomial.map_mul, map_C, hc, hb, map_mul, y, z, sec_spec' M a,
      ← algebraMap_smul S c, ← algebraMap_smul S b, smul_eq_C_mul]
    ring
  apply this.trans
  have : c * z ≠ 0 := mul_ne_zero (nonZeroDivisors.ne_zero (hM hcM)) (sec_fst_ne_zero ha)
  exact associated_primPart_C_mul _ this

variable {p} in
theorem normalizedPrimPartIntegerNormalization_isPrimitive (hp : p ≠ 0) :
    (normalizedPrimPartIntegerNormalization M p).IsPrimitive := by
  rw [normalizedPrimPartIntegerNormalization, ite_eq_right hp]
  exact isPrimitive_of_dvd (integerNormalization M p).isPrimitive_primPart (by simp)

theorem normalizedPrimPartIntegerNormalization_dvd' :
    ∃ c : S, p = C c * (normalizedPrimPartIntegerNormalization M p).map (algebraMap R S) := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp
  obtain ⟨b, hb1, hb2⟩ := integerNormalization_spec M p
  obtain ⟨u, hu⟩ := IsLocalization.map_units S ⟨b, hb1⟩
  have : p = (u⁻¹).val • (integerNormalization M p).map (algebraMap R S) := by
    rw [hb2, ← invOf_smul_eq_iff, invOf_units, inv_inv, hu, algebraMap_smul]
  nth_rw 1 [this]
  rw [eq_C_content_mul_primPart (integerNormalization M p), smul_eq_C_mul]
  simp only [Polynomial.map_mul, map_C, normalizedPrimPartIntegerNormalization, hp, ↓reduceIte,
    normalize_apply, coe_normUnit]
  let v := (normUnit (integerNormalization M p).primPart.leadingCoeff)⁻¹
  use (u⁻¹).val * ((algebraMap R S) (integerNormalization M p).content) * algebraMap R S v
  simp only [map_mul, v]
  conv => enter [2]; rw [mul_assoc]
  conv => enter [2,2]; rw [mul_comm, mul_assoc, ← map_mul, ← map_mul, Units.mul_inv,
    map_one]
  simp [mul_assoc]

theorem normalizedPrimPartIntegerNormalization_dvd :
    (normalizedPrimPartIntegerNormalization M p).map (algebraMap R S) ∣ p := by
  obtain ⟨c, hc⟩ := normalizedPrimPartIntegerNormalization_dvd' M p
  use C c
  grind

@[simp]
lemma degree_normalizedPrimPartIntegerNormalization :
    (normalizedPrimPartIntegerNormalization M p).degree = p.degree := by
  rcases eq_or_ne p 0 with rfl | hp
  · simp [normalizedPrimPartIntegerNormalization]
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  let : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have := isDomain_of_le_nonZeroDivisors S hM
  obtain ⟨_, hc⟩ := normalizedPrimPartIntegerNormalization_dvd' M p
  nth_rw 2 [hc]
  rw [degree_mul, degree_C (by grind), zero_add, degree_eq_natDegree (by simp [hp]),
    degree_eq_natDegree (by grind), natDegree_map_of_leadingCoeff_ne_zero _
    (by simp [map_ne_zero_iff, IsLocalization.injective _ hM, hp])]

@[simp]
lemma natDegree_normalizedPrimPartIntegerNormalization :
    (normalizedPrimPartIntegerNormalization M p).natDegree = p.natDegree :=
  natDegree_eq_of_degree_eq (degree_normalizedPrimPartIntegerNormalization M p)

variable {p} in
theorem normalizedPrimPartIntegerNormalization_irreducible (hpdeg : p.natDegree ≠ 0)
    (hpirr : Irreducible p) : Irreducible (normalizedPrimPartIntegerNormalization M p) := by
  have hp := hpirr.ne_zero
  have := Nontrivial.of_polynomial_ne hp
  have := (algebraMap R S).domain_nontrivial
  let : IsDomain R := {}
  have hM := IsLocalization.le_nonZeroDivisors M S
  have := isDomain_of_le_nonZeroDivisors S hM
  let q := normalizedPrimPartIntegerNormalization M p
  obtain ⟨c, hc⟩ := normalizedPrimPartIntegerNormalization_dvd' M p
  have hc0 : c ≠ 0 := by grind
  have hmapq : ¬IsUnit (q.map (algebraMap R S)) := by
    contrapose hpdeg
    rw [hc, natDegree_mul (C_ne_zero.mpr hc0) hpdeg.ne_zero, natDegree_C,
      natDegree_eq_zero_of_isUnit hpdeg, add_zero]
  refine ⟨fun h ↦ hmapq (h.map (mapRingHom _)), fun a b hab ↦ ?_⟩
  have unit_of_map_unit {a : R[X]} (haq : a ∣ q) (ha : IsUnit (a.map (algebraMap R S))) :
      IsUnit a := by
    have hapr := isPrimitive_of_dvd (normalizedPrimPartIntegerNormalization_isPrimitive M hp) haq
    have ha0 : a ≠ 0 := fun h ↦ ha.ne_zero (by simp [h])
    have hadeg : a.natDegree = 0 := by
      have : (algebraMap R S) a.leadingCoeff ≠ 0 := by
        simpa using (IsLocalization.injective S hM).ne (leadingCoeff_ne_zero.mpr ha0)
      rw [← natDegree_map_of_leadingCoeff_ne_zero (algebraMap R S) this]
      exact natDegree_eq_zero_of_isUnit ha
    exact (isPrimitive_iff_isUnit_of_natDegree_eq_zero hadeg).mp hapr
  -- The factorization `q = a * b` induces a factorization of `p`.  Irreducibility of `p`
  -- makes one mapped factor a unit, and `unit_of_map_unit` reflects that fact back to `R[X]`.
  have hpab : p = (C c * a.map (algebraMap R S)) * b.map (algebraMap R S) := by
    rw [hc, hab, mul_assoc, Polynomial.map_mul]
  rcases hpirr.isUnit_or_isUnit hpab with ha | hb
  · exact .inl (unit_of_map_unit ⟨b, hab⟩ (IsUnit.mul_iff.mp ha).2)
  · exact .inr (unit_of_map_unit ⟨a, by grind⟩ hb)

end NormalizedGCDMonoid

end IsLocalization
