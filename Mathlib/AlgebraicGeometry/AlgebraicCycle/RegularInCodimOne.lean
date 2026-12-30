import Mathlib.AlgebraicGeometry.AlgebraicCycle.DedekindDivisor
import Mathlib.RingTheory.ClassGroup.Basic
import Mathlib.RingTheory.DedekindDomain.Dvr
import Mathlib.RingTheory.DedekindDomain.Factorization
import Mathlib.RingTheory.DiscreteValuationRing.Basic
import Mathlib.RingTheory.Ideal.KrullsHeightTheorem
import Mathlib.RingTheory.Ideal.MinimalPrime.Noetherian

/-!
# Regularity in Codimension One and Weil Divisor Class Groups

Defines `IsRegularInCodimensionOne R` for a Noetherian integral domain `R` whose localizations
at all height-1 prime ideals are discrete valuation rings, and constructs the height-1 valuation
`regularOrderAt` on `FractionRing R`.

Scope: codimension one throughout. This generalises `DedekindDivisor` from Dedekind domains
(Krull dimension ≤ 1) to arbitrary Noetherian domains regular in codimension one.
-/

namespace AlgebraicGeometry.AlgebraicCycle

section RegularInCodimOne

/-- A Noetherian integral domain `R` is regular in codimension one if for every height-1 prime
ideal `P` of `R`, the localization `Localization.AtPrime P` is a discrete valuation ring. -/
class IsRegularInCodimensionOne (R : Type*) [CommRing R] [IsDomain R] : Prop where
  isNoetherianRing : IsNoetherianRing R
  dvr_at_heightOne : ∀ (P : Ideal R) [P.IsPrime], P.height = 1 →
    IsDiscreteValuationRing (Localization.AtPrime P)

attribute [instance] IsRegularInCodimensionOne.isNoetherianRing

/-- Every Dedekind domain is regular in codimension one. -/
instance IsDedekindDomain.to_isRegularInCodimensionOne (R : Type*) [CommRing R]
    [IsDedekindDomain R] : IsRegularInCodimensionOne R where
  isNoetherianRing := inferInstance
  dvr_at_heightOne P hP hheight := by
    have hne : P ≠ ⊥ := by
      intro hbot
      rw [hbot, Ideal.height_bot] at hheight
      exact one_ne_zero hheight.symm
    let v : IsDedekindDomain.HeightOneSpectrum R := ⟨P, hP, hne⟩
    exact IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R hne (Localization.AtPrime P)

/-- The order of vanishing of `f ∈ (FractionRing R)ˣ` at a height-1 prime `P` of a ring `R`
that is regular in codimension one, defined via `IsDiscreteValuationRing.addVal` on
`Localization.AtPrime P`. Using `(FractionRing R)ˣ` keeps `f ≠ 0` in the type. -/
noncomputable def regularOrderAt {R : Type*} [CommRing R] [IsDomain R]
    [hreg : IsRegularInCodimensionOne R] (P : Ideal R) [hP : P.IsPrime]
    (hheight : P.height = 1) (f : (FractionRing R)ˣ) : ℤ :=
  letI : IsDiscreteValuationRing (Localization.AtPrime P) :=
    hreg.dvr_at_heightOne P hheight
  let nd := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) f.val)
  let v := IsDiscreteValuationRing.addVal (Localization.AtPrime P)
  ((v (algebraMap R (Localization.AtPrime P) nd.1)).getD 0 : ℤ) -
    ((v (algebraMap R (Localization.AtPrime P) nd.2.val)).getD 0 : ℤ)

/-- The type of height-1 prime ideals of `R`. -/
structure HeightOnePrime (R : Type*) [CommRing R] where
  /-- The underlying prime ideal. -/
  asIdeal : Ideal R
  isPrime : asIdeal.IsPrime
  height_eq_one : asIdeal.height = 1

attribute [instance] HeightOnePrime.isPrime

/-- If `P` is a height-1 prime of a domain `R` and `r ∈ P` with `r ≠ 0`, then `P` is a minimal
prime over `Ideal.span {r}`. -/
lemma heightOne_minimal_over {R : Type*} [CommRing R] [IsDomain R]
    (P : Ideal R) [hP : P.IsPrime] (hheight : P.height = 1) {r : R} (hr : r ≠ 0) (hrP : r ∈ P) :
    P ∈ (Ideal.span {r}).minimalPrimes := by
  refine ⟨⟨hP, Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hrP)⟩, ?_⟩
  intro Q ⟨hQ, hrQ⟩ hQP
  have hQ_ne : Q ≠ ⊥ := by
    intro hbot
    have hrQ' : r ∈ Q := hrQ (Ideal.subset_span (Set.mem_singleton r))
    rw [hbot, Ideal.mem_bot] at hrQ'
    exact hr hrQ'
  by_contra hne
  have hlt : Q < P := lt_of_le_not_ge hQP hne
  have hbot_lt : (⊥ : Ideal R) < Q := bot_lt_iff_ne_bot.mpr hQ_ne
  -- A chain `⊥ < Q < P` gives `P.height ≥ 2`, contradicting `P.height = 1`.
  have h2 : (2 : ℕ∞) ≤ P.height := by
    haveI : (⊥ : Ideal R).FiniteHeight :=
      ⟨Or.inr (by rw [Ideal.height_bot]; exact ne_of_lt (WithTop.coe_lt_top 0))⟩
    haveI : Q.FiniteHeight :=
      ⟨Or.inr (ne_of_lt (lt_of_le_of_lt (Ideal.height_mono hQP) (by rw [hheight]; exact WithTop.coe_lt_top 1)))⟩
    have hq1 : (1 : ℕ∞) ≤ Q.height := by
      have h0 : (⊥ : Ideal R).height < Q.height :=
        Ideal.height_strict_mono_of_isPrime hbot_lt
      rw [Ideal.height_bot] at h0
      exact Order.add_one_le_of_lt h0
    have hp2 : Q.height + 1 ≤ P.height :=
      Order.add_one_le_of_lt (Ideal.height_strict_mono_of_isPrime hlt)
    exact le_trans (by norm_num) (le_trans (add_le_add_right hq1 1) (by simpa [add_comm] using hp2))
  rw [hheight] at h2
  exact absurd h2 (by decide)

/-- The set of height-1 primes `P` where `regularOrderAt P hheight f ≠ 0` is finite, because any
such `P` must contain either the numerator or denominator of `f` and hence be a minimal prime
over `(r)` or `(s)`. -/
lemma regularOrderAt_finite_support {R : Type*} [CommRing R] [IsDomain R]
    [hreg : IsRegularInCodimensionOne R] (f : (FractionRing R)ˣ) :
    {P : HeightOnePrime R | regularOrderAt P.asIdeal P.height_eq_one f ≠ 0}.Finite := by
  let nd := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) f.val)
  have hnd : IsLocalization.mk' (FractionRing R) nd.1 nd.2 = f.val :=
    Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors R) f.val)
  have hr_ne : nd.1 ≠ 0 := by
    intro h0
    apply f.ne_zero
    rw [← hnd, h0, IsLocalization.mk'_zero]
  have hs_ne : nd.2.val ≠ 0 := nonZeroDivisors.ne_zero nd.2.2
  have hfin_r : (Ideal.span {nd.1}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (R := R) (Ideal.span {nd.1})
  have hfin_s : (Ideal.span {nd.2.val}).minimalPrimes.Finite :=
    Ideal.finite_minimalPrimes_of_isNoetherianRing (R := R) (Ideal.span {nd.2.val})
  have hinj : Set.InjOn HeightOnePrime.asIdeal
      {P : HeightOnePrime R | regularOrderAt P.asIdeal P.height_eq_one f ≠ 0} := by
    intro P₁ _ P₂ _ h
    cases P₁; cases P₂; simp only at h; subst h; rfl
  refine Set.Finite.of_finite_image (Set.Finite.subset (hfin_r.union hfin_s) ?_) hinj
  rintro _ ⟨P, hP_ne, rfl⟩
  dsimp only [regularOrderAt] at hP_ne
  by_cases hrP : nd.1 ∈ P.asIdeal
  · exact Or.inl (heightOne_minimal_over P.asIdeal P.height_eq_one hr_ne hrP)
  · by_cases hsP : nd.2.val ∈ P.asIdeal
    · exact Or.inr (heightOne_minimal_over P.asIdeal P.height_eq_one hs_ne hsP)
    · exfalso
      apply hP_ne
      letI : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
        hreg.dvr_at_heightOne P.asIdeal P.height_eq_one
      obtain ⟨ur, hur⟩ := IsLocalization.AtPrime.isUnit_to_map_iff
        (Localization.AtPrime P.asIdeal) P.asIdeal nd.1 |>.mpr hrP
      obtain ⟨us, hus⟩ := IsLocalization.AtPrime.isUnit_to_map_iff
        (Localization.AtPrime P.asIdeal) P.asIdeal nd.2.val |>.mpr hsP
      change ((IsDiscreteValuationRing.addVal (Localization.AtPrime P.asIdeal)
          (algebraMap R (Localization.AtPrime P.asIdeal) nd.1)).getD 0 : ℤ) -
        ((IsDiscreteValuationRing.addVal (Localization.AtPrime P.asIdeal)
          (algebraMap R (Localization.AtPrime P.asIdeal) nd.2.val)).getD 0 : ℤ) = 0
      rw [← hur, ← hus, IsDiscreteValuationRing.addVal_eq_zero_of_unit,
        IsDiscreteValuationRing.addVal_eq_zero_of_unit]
      rfl

/-- The group of Weil divisors on `Spec R` (finitely supported `ℤ`-linear combinations
of height-1 prime ideals). -/
abbrev WeilDivisor (R : Type*) [CommRing R] := HeightOnePrime R →₀ ℤ

/-- The principal Weil divisor `div(f)` of `f ∈ (FractionRing R)ˣ` on a domain `R`
that is regular in codimension one. -/
noncomputable def regularPrincipalDivisor {R : Type*} [CommRing R] [IsDomain R]
    [IsRegularInCodimensionOne R] (f : (FractionRing R)ˣ) : WeilDivisor R :=
  Finsupp.onFinset (regularOrderAt_finite_support f).toFinset
    (fun P => regularOrderAt P.asIdeal P.height_eq_one f)
    (fun P hP => (regularOrderAt_finite_support f).mem_toFinset.mpr hP)

/-- The subgroup of principal Weil divisors on `Spec R`. -/
noncomputable def regularPrincipalDivisorSubgroup (R : Type*) [CommRing R] [IsDomain R]
    [IsRegularInCodimensionOne R] : AddSubgroup (WeilDivisor R) :=
  AddSubgroup.closure (Set.range (regularPrincipalDivisor (R := R)))

/-- The Weil divisor class group `Cl(R)` of a domain `R` regular in codimension one. -/
abbrev WeilDivisorClassGroup (R : Type*) [CommRing R] [IsDomain R]
    [IsRegularInCodimensionOne R] :=
  WeilDivisor R ⧸ regularPrincipalDivisorSubgroup R

/-- For a Dedekind domain `R`, the height-1 primes are exactly the nonzero prime ideals
(`IsDedekindDomain.HeightOneSpectrum R`). -/
noncomputable def heightOnePrimeEquivHeightOneSpectrum (R : Type*) [CommRing R]
    [IsDedekindDomain R] : HeightOnePrime R ≃ IsDedekindDomain.HeightOneSpectrum R where
  toFun P := ⟨P.asIdeal, P.isPrime, by
    intro hbot
    have h := P.height_eq_one
    rw [hbot, Ideal.height_bot] at h
    exact one_ne_zero h.symm⟩
  invFun v := ⟨v.asIdeal, v.isPrime, by
    haveI : (⊥ : Ideal R).FiniteHeight :=
      ⟨Or.inr (by rw [Ideal.height_bot]; exact ne_of_lt (WithTop.coe_lt_top 0))⟩
    have hge1 : (1 : ℕ∞) ≤ v.asIdeal.height := by
      have h0 : (⊥ : Ideal R).height < v.asIdeal.height :=
        Ideal.height_strict_mono_of_isPrime (bot_lt_iff_ne_bot.mpr v.ne_bot)
      rw [Ideal.height_bot] at h0
      exact Order.add_one_le_of_lt h0
    have hle1 : v.asIdeal.height ≤ 1 := by
      have hkrull : ringKrullDim R ≤ 1 := Ring.krullDimLE_iff.mp inferInstance
      have hle := Ideal.height_le_ringKrullDim_of_isPrime (I := v.asIdeal)
      exact WithBot.coe_le_coe.mp (le_trans hle (by simpa using hkrull))
    exact le_antisymm hle1 hge1⟩
  left_inv P := by cases P; rfl
  right_inv v := by cases v; rfl

/-- In a UFD, every height-1 prime ideal is principal. -/
lemma heightOnePrime_isPrincipal_of_ufd {R : Type*} [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] (P : HeightOnePrime R) :
    P.asIdeal.IsPrincipal := by
  have hne : P.asIdeal ≠ ⊥ := by
    intro hbot
    have h := P.height_eq_one
    rw [hbot, Ideal.height_bot] at h
    exact one_ne_zero h.symm
  obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  -- Factor `x` into irreducibles; one of them lies in `P.asIdeal`
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod hx_ne
  have hprod_mem : (UniqueFactorizationMonoid.factors x).prod ∈ P.asIdeal := by
    have hmul_mem : (UniqueFactorizationMonoid.factors x).prod * ↑u ∈ P.asIdeal := by
      rwa [hu]
    exact (P.isPrime.mem_or_mem hmul_mem).resolve_right (fun h =>
      P.isPrime.ne_top (Ideal.eq_top_of_isUnit_mem P.asIdeal h u.isUnit))
  have hex : ∃ p ∈ UniqueFactorizationMonoid.factors x, p ∈ P.asIdeal := by
    suffices h : ∀ m : Multiset R, m.prod ∈ P.asIdeal → ∃ p ∈ m, p ∈ P.asIdeal from
      h _ hprod_mem
    intro m hm
    induction m using Multiset.induction_on with
    | zero =>
      rw [Multiset.prod_zero] at hm
      exact absurd (Ideal.eq_top_of_isUnit_mem P.asIdeal hm isUnit_one) P.isPrime.ne_top
    | cons a s ih =>
      rw [Multiset.prod_cons] at hm
      rcases P.isPrime.mem_or_mem hm with ha | hs
      · exact ⟨a, Multiset.mem_cons_self a s, ha⟩
      · obtain ⟨p, hp, hpP⟩ := ih hs
        exact ⟨p, Multiset.mem_cons_of_mem hp, hpP⟩
  obtain ⟨p, hp_mem_fac, hp_mem⟩ := hex
  have hp_prime : Prime p := UniqueFactorizationMonoid.prime_of_factor p hp_mem_fac
  have hp_ideal_prime : (Ideal.span {p}).IsPrime :=
    (Ideal.span_singleton_prime hp_prime.ne_zero).mpr hp_prime
  have hp_ne_bot : (Ideal.span {p} : Ideal R) ≠ ⊥ :=
    Ideal.span_singleton_eq_bot.not.mpr hp_prime.ne_zero
  have h_eq : Ideal.span {p} = P.asIdeal := by
    by_contra hne_eq
    have hle : Ideal.span {p} ≤ P.asIdeal := Ideal.span_le.mpr (Set.singleton_subset_iff.mpr hp_mem)
    have hlt : Ideal.span {p} < P.asIdeal := lt_of_le_of_ne hle hne_eq
    have hbot_lt : (⊥ : Ideal R) < Ideal.span {p} := bot_lt_iff_ne_bot.mpr hp_ne_bot
    haveI : (⊥ : Ideal R).FiniteHeight :=
      ⟨Or.inr (by rw [Ideal.height_bot]; exact ne_of_lt (WithTop.coe_lt_top 0))⟩
    haveI : (Ideal.span {p} : Ideal R).FiniteHeight :=
      ⟨Or.inr (ne_of_lt (lt_of_le_of_lt (Ideal.height_mono hle)
        (by rw [P.height_eq_one]; exact WithTop.coe_lt_top 1)))⟩
    have h2 : (2 : ℕ∞) ≤ P.asIdeal.height := by
      have hq1 : (1 : ℕ∞) ≤ (Ideal.span {p} : Ideal R).height := by
        have h0 := Ideal.height_strict_mono_of_isPrime hbot_lt
        rw [Ideal.height_bot] at h0
        exact Order.add_one_le_of_lt h0
      have hp2 : (Ideal.span {p} : Ideal R).height + 1 ≤ P.asIdeal.height :=
        Order.add_one_le_of_lt (Ideal.height_strict_mono_of_isPrime hlt)
      exact le_trans (by norm_num) (le_trans (add_le_add_right hq1 1) (by simpa [add_comm] using hp2))
    rw [P.height_eq_one] at h2
    exact absurd h2 (by decide)
  exact ⟨⟨p, h_eq.symm⟩⟩

/-- For a UFD `R` that is regular in codimension one, `WeilDivisorClassGroup R` is a
subsingleton (every Weil divisor is principal). -/
theorem weilDivisorClassGroup_subsingleton_of_ufd (R : Type*) [CommRing R] [IsDomain R]
    [UniqueFactorizationMonoid R] [hreg : IsRegularInCodimensionOne R] :
    Subsingleton (WeilDivisorClassGroup R) := by
  rw [subsingleton_iff_forall_eq 0]
  intro x
  induction x using QuotientAddGroup.induction_on with
  | H D =>
    rw [QuotientAddGroup.eq_zero_iff]
    refine Finsupp.induction D (zero_mem _) (fun P c D' _ _ hD' => ?_)
    rw [show Finsupp.single P c = c • Finsupp.single P 1 by simp]
    refine add_mem (zsmul_mem ?_ c) hD'
    -- Show `Finsupp.single P 1 = regularPrincipalDivisor fp`
    obtain ⟨p, hp_eq⟩ := heightOnePrime_isPrincipal_of_ufd P
    have hp_ne : p ≠ 0 := by
      intro h0
      have hbot : P.asIdeal = ⊥ := by simp [hp_eq, h0]
      have h := P.height_eq_one
      rw [hbot, Ideal.height_bot] at h
      exact one_ne_zero h.symm
    let fp : (FractionRing R)ˣ :=
      Units.mk0 (algebraMap R (FractionRing R) p)
        (IsFractionRing.to_map_ne_zero_of_mem_nonZeroDivisors (mem_nonZeroDivisors_of_ne_zero hp_ne))
    have h_single : Finsupp.single P 1 = regularPrincipalDivisor fp := by
      ext Q
      dsimp only [regularPrincipalDivisor]
      rw [Finsupp.onFinset_apply]
      dsimp only [regularOrderAt]
      let nd := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) fp.val)
      have hnd : IsLocalization.mk' (FractionRing R) nd.1 nd.2 = fp.val :=
        Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors R) fp.val)
      have hnd_eq : nd.1 = p * nd.2.val :=
        IsFractionRing.injective R (FractionRing R) (by
          simpa [fp, map_mul] using IsLocalization.mk'_eq_iff_eq_mul.mp hnd)
      letI : IsDiscreteValuationRing (Localization.AtPrime Q.asIdeal) :=
        hreg.dvr_at_heightOne Q.asIdeal Q.height_eq_one
      let v := IsDiscreteValuationRing.addVal (Localization.AtPrime Q.asIdeal)
      have hv_nd2 : v (algebraMap R (Localization.AtPrime Q.asIdeal) nd.2.val) ≠ ⊤ := by
        rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
        intro h0
        have hinj : Function.Injective (algebraMap R (Localization.AtPrime Q.asIdeal)) :=
          IsLocalization.injective (Localization.AtPrime Q.asIdeal) Q.asIdeal.primeCompl_le_nonZeroDivisors
        exact nonZeroDivisors.ne_zero nd.2.2 (hinj (h0.trans (map_zero _).symm))
      have hv_add : ((v (algebraMap R (Localization.AtPrime Q.asIdeal) nd.1)).getD 0 : ℤ) -
          ((v (algebraMap R (Localization.AtPrime Q.asIdeal) nd.2.val)).getD 0 : ℤ) =
          ((v (algebraMap R (Localization.AtPrime Q.asIdeal) p)).getD 0 : ℤ) := by
        rw [hnd_eq, map_mul, AddValuation.map_mul]
        have hv_p : v (algebraMap R (Localization.AtPrime Q.asIdeal) p) ≠ ⊤ := by
          rw [ne_eq, IsDiscreteValuationRing.addVal_eq_top_iff]
          intro h0
          have hinj : Function.Injective (algebraMap R (Localization.AtPrime Q.asIdeal)) :=
            IsLocalization.injective (Localization.AtPrime Q.asIdeal) Q.asIdeal.primeCompl_le_nonZeroDivisors
          exact hp_ne (hinj (h0.trans (map_zero _).symm))
        obtain ⟨a, ha⟩ := Option.ne_none_iff_exists'.mp hv_p
        obtain ⟨b, hb⟩ := Option.ne_none_iff_exists'.mp hv_nd2
        rw [ha, hb]
        change ((a + b : ℕ) : ℤ) - (b : ℤ) = (a : ℤ)
        omega
      rw [hv_add]
      by_cases hQP : Q = P
      · subst hQP
        rw [Finsupp.single_eq_same]
        have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime Q.asIdeal) =
            Ideal.span {algebraMap R (Localization.AtPrime Q.asIdeal) p} := by
          rw [← IsLocalization.AtPrime.map_eq_maximalIdeal Q.asIdeal]
          conv_lhs => arg 2; rw [hp_eq]
          rw [Ideal.map_span, Set.image_singleton]
        have hirr : Irreducible (algebraMap R (Localization.AtPrime Q.asIdeal) p) := by
          rw [IsDiscreteValuationRing.irreducible_iff_uniformizer]
          exact hmax
        have hv1 : v (algebraMap R (Localization.AtPrime Q.asIdeal) p) = 1 :=
          IsDiscreteValuationRing.addVal_uniformizer hirr
        rw [hv1]
        rfl
      · rw [Finsupp.single_eq_of_ne hQP]
        have hpQ : p ∉ Q.asIdeal := by
          intro hpQ
          have hle : P.asIdeal ≤ Q.asIdeal := by
            rw [hp_eq, Ideal.span_le, Set.singleton_subset_iff]
            exact hpQ
          apply hQP
          have h_eq : Q.asIdeal = P.asIdeal := by
            by_contra hne_eq
            have hlt : P.asIdeal < Q.asIdeal := lt_of_le_of_ne hle (Ne.symm hne_eq)
            haveI : P.asIdeal.FiniteHeight :=
              ⟨Or.inr (by rw [P.height_eq_one]; exact ne_of_lt (WithTop.coe_lt_top 1))⟩
            have h2 : (2 : ℕ∞) ≤ Q.asIdeal.height := by
              have h1 : P.asIdeal.height < Q.asIdeal.height :=
                Ideal.height_strict_mono_of_isPrime hlt
              rw [P.height_eq_one] at h1
              exact Order.add_one_le_of_lt h1
            rw [Q.height_eq_one] at h2
            exact absurd h2 (by decide)
          cases P; cases Q; simp only at h_eq; subst h_eq; rfl
        obtain ⟨up, hup⟩ := IsLocalization.AtPrime.isUnit_to_map_iff
          (Localization.AtPrime Q.asIdeal) Q.asIdeal p |>.mpr hpQ
        rw [← hup, IsDiscreteValuationRing.addVal_eq_zero_of_unit]
        rfl
    rw [h_single]
    exact AddSubgroup.subset_closure ⟨fp, rfl⟩

/-- Every Noetherian UFD is regular in codimension one: each height-1 prime is principal,
so its localization has a principal maximal ideal and is not a field, hence is a DVR. -/
instance UniqueFactorizationMonoid.to_isRegularInCodimensionOne (R : Type*) [CommRing R]
    [IsDomain R] [IsNoetherianRing R] [UniqueFactorizationMonoid R] :
    IsRegularInCodimensionOne R where
  isNoetherianRing := inferInstance
  dvr_at_heightOne P hP hheight := by
    let P' : HeightOnePrime R := ⟨P, hP, hheight⟩
    obtain ⟨p, hp_eq⟩ := heightOnePrime_isPrincipal_of_ufd P'
    have hp_ne : p ≠ 0 := by
      intro h0
      have hbot : P = ⊥ := by change P'.asIdeal = ⊥; simp [hp_eq, h0]
      rw [hbot, Ideal.height_bot] at hheight
      exact one_ne_zero hheight.symm
    have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime P) =
        Ideal.span {algebraMap R (Localization.AtPrime P) p} := by
      rw [← IsLocalization.AtPrime.map_eq_maximalIdeal P]
      conv_lhs => arg 2; change P'.asIdeal; rw [hp_eq]
      rw [Ideal.map_span, Set.image_singleton]
    have hne_zero : algebraMap R (Localization.AtPrime P) p ≠ 0 := by
      intro h0
      have hinj : Function.Injective (algebraMap R (Localization.AtPrime P)) :=
        IsLocalization.injective (Localization.AtPrime P) P.primeCompl_le_nonZeroDivisors
      exact hp_ne (hinj (h0.trans (map_zero _).symm))
    have hnotfield : ¬ IsField (Localization.AtPrime P) := by
      intro hf
      letI := hf.toField
      have htop : IsLocalRing.maximalIdeal (Localization.AtPrime P) = ⊥ :=
        IsLocalRing.maximalIdeal_eq_bot
      rw [htop, eq_comm, Ideal.span_singleton_eq_bot] at hmax
      exact hne_zero hmax
    have hprin : (IsLocalRing.maximalIdeal (Localization.AtPrime P)).IsPrincipal :=
      ⟨⟨algebraMap R (Localization.AtPrime P) p, hmax⟩⟩
    exact ((IsDiscreteValuationRing.TFAE (Localization.AtPrime P) hnotfield).out 5 1).mp hprin

section DedekindCompatibility

/-- The additive homomorphism `WeilDivisor R →+ Additive (ClassGroup R)` for a Dedekind domain
`R`, sending `[P]` to `ClassGroup.mk0 P`. -/
noncomputable def weilDivisorToClassGroup (R : Type*) [CommRing R] [IsDedekindDomain R] :
    WeilDivisor R →+ Additive (ClassGroup R) :=
  Finsupp.liftAddHom (fun P : HeightOnePrime R =>
    { toFun := fun c => c • Additive.ofMul (ClassGroup.mk0
        ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero
          (heightOnePrimeEquivHeightOneSpectrum R P).ne_bot⟩)
      map_zero' := zero_smul _ _
      map_add' := fun a b => add_zsmul _ a b })

/-- `weilDivisorToClassGroup R` is surjective: every ideal class has an integral representative
`I`, which factors as a finite product of height-1 primes. -/
theorem weilDivisorToClassGroup_surjective (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Function.Surjective (weilDivisorToClassGroup R) := by
  intro c
  classical
  obtain ⟨I, hI⟩ := ClassGroup.mk0_surjective (Additive.toMul c)
  have hI_ne : I.1 ≠ ⊥ := nonZeroDivisors.ne_zero I.2
  have hfin : (Function.support fun v : IsDedekindDomain.HeightOneSpectrum R =>
      ((Associates.mk v.asIdeal).count (Associates.mk I.1).factors : ℤ)).Finite := by
    refine Set.Finite.subset (Ideal.finite_factors hI_ne) ?_
    intro v hv
    rw [Function.mem_support] at hv
    have hne0 : (Associates.mk v.asIdeal).count (Associates.mk I.1).factors ≠ 0 := by
      intro h0; apply hv; simp [h0]
    exact (Associates.count_ne_zero_iff_dvd hI_ne
      (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible).mp hne0
  let D : WeilDivisor R :=
    Finsupp.onFinset (hfin.toFinset.image (heightOnePrimeEquivHeightOneSpectrum R).symm)
      (fun P => ((Associates.mk P.asIdeal).count (Associates.mk I.1).factors : ℤ))
      (fun P hP => by
        rw [Finset.mem_image]
        refine ⟨heightOnePrimeEquivHeightOneSpectrum R P, ?_, by simp⟩
        exact hfin.mem_toFinset.mpr hP)
  refine ⟨D, ?_⟩
  apply Additive.toMul.injective
  rw [← hI]
  dsimp only [weilDivisorToClassGroup]
  rw [Finsupp.liftAddHom_apply, Finsupp.sum]
  rw [toMul_sum]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_zsmul, toMul_ofMul]
  -- `∏ P, P^{count P I} = I` by `Ideal.finprod_heightOneSpectrum_factorization`
  have hfac := (Ideal.finprod_heightOneSpectrum_factorization (I := I.1) hI_ne).symm
  have h_eq : (⟨I.1, I.2⟩ : nonZeroDivisors (Ideal R)) =
      ∏ P ∈ D.support, (⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero
        (heightOnePrimeEquivHeightOneSpectrum R P).ne_bot⟩ : nonZeroDivisors (Ideal R)) ^
          (D P).toNat := by
    ext1
    have hfin_pow : (Function.mulSupport fun v : IsDedekindDomain.HeightOneSpectrum R =>
        (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ : nonZeroDivisors (Ideal R)) ^
          ((Associates.mk v.asIdeal).count (Associates.mk I.1).factors)).Finite := by
      refine Set.Finite.subset (Ideal.finite_factors hI_ne) ?_
      intro v hv
      rw [Function.mem_mulSupport] at hv
      have hne0 : (Associates.mk v.asIdeal).count (Associates.mk I.1).factors ≠ 0 := by
        intro h0; apply hv; simp [h0]
      exact (Associates.count_ne_zero_iff_dvd hI_ne
        (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible).mp hne0
    have h_mul : ∀ v : IsDedekindDomain.HeightOneSpectrum R,
        v.maxPowDividing I.1 = v.asIdeal ^ ((Associates.mk v.asIdeal).count (Associates.mk I.1).factors) := by
      intro v
      rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing,
        UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
          (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible,
        normalize_eq, ← Ideal.count_associates_factors_eq hI_ne v.isPrime v.ne_bot]
    change I.1 = (nonZeroDivisors (Ideal R)).subtype _
    rw [hfac, finprod_congr h_mul]
    have h_sub : (nonZeroDivisors (Ideal R)).subtype
        (∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R,
          (⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ : nonZeroDivisors (Ideal R)) ^
            ((Associates.mk v.asIdeal).count (Associates.mk I.1).factors)) =
        ∏ᶠ v : IsDedekindDomain.HeightOneSpectrum R,
          v.asIdeal ^ ((Associates.mk v.asIdeal).count (Associates.mk I.1).factors) :=
      map_finprod _ hfin_pow
    rw [← h_sub]
    congr 1
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin.toFinset) (fun v hv => by
      rw [Function.mem_mulSupport] at hv
      rw [Finset.mem_coe, hfin.mem_toFinset, Function.mem_support]
      intro h0; apply hv; simp [Nat.cast_eq_zero.mp h0])]
    symm
    refine Finset.prod_bij (fun P _ => heightOnePrimeEquivHeightOneSpectrum R P)
      (fun P hP => by
        rw [Finsupp.mem_support_iff] at hP
        rw [hfin.mem_toFinset, Function.mem_support]
        exact hP)
      (fun P₁ _ P₂ _ h => (heightOnePrimeEquivHeightOneSpectrum R).injective h)
      (fun v hv => by
        refine ⟨(heightOnePrimeEquivHeightOneSpectrum R).symm v, ?_, by simp⟩
        rw [Finsupp.mem_support_iff]
        exact hfin.mem_toFinset.mp hv)
      (fun P _ => by
        dsimp only [D, Finsupp.onFinset_apply, heightOnePrimeEquivHeightOneSpectrum]
        simp)
  have hmk : ClassGroup.mk0 I =
      ∏ P ∈ D.support, ClassGroup.mk0 ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero
        (heightOnePrimeEquivHeightOneSpectrum R P).ne_bot⟩ ^ D P := by
    conv_lhs => rw [show I = ⟨I.1, I.2⟩ from rfl, h_eq, map_prod]
    refine Finset.prod_congr rfl (fun P _ => ?_)
    rw [map_pow, ← zpow_natCast]
    rfl
  exact hmk.symm

/-- For a Dedekind domain `R`, `regularOrderAt` agrees with `PMP3.dedekindOrderAt` under
`heightOnePrimeEquivHeightOneSpectrum`. -/
lemma regularOrderAt_eq_dedekindOrderAt {R : Type*} [CommRing R] [IsDedekindDomain R]
    (P : HeightOnePrime R) (f : (FractionRing R)ˣ) :
    regularOrderAt P.asIdeal P.height_eq_one f =
      PMP3.dedekindOrderAt (heightOnePrimeEquivHeightOneSpectrum R P) f := by
  -- Both sides are additive homomorphisms `(FractionRing R)ˣ →+ ℤ` that send
  -- a uniformizer of `Localization.AtPrime P.asIdeal` to `1` and vanish on units.
  -- Specifically, for `f = n / d`, both equal `ord_P(n) - ord_P(d)`.
  let v := heightOnePrimeEquivHeightOneSpectrum R P
  letI : IsDiscreteValuationRing (Localization.AtPrime P.asIdeal) :=
    IsRegularInCodimensionOne.dvr_at_heightOne P.asIdeal P.height_eq_one
  have h_int : ∀ r : R, r ≠ 0 →
      ((IsDiscreteValuationRing.addVal (Localization.AtPrime P.asIdeal)
        (algebraMap R (Localization.AtPrime P.asIdeal) r)).getD 0 : ℤ) =
        ((Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
    intro r hr
    obtain ⟨ϖ, hϖ⟩ := IsDiscreteValuationRing.exists_irreducible (Localization.AtPrime P.asIdeal)
    have hr_loc : algebraMap R (Localization.AtPrime P.asIdeal) r ≠ 0 := by
      intro h0
      have hinj := IsLocalization.injective (Localization.AtPrime P.asIdeal)
        P.asIdeal.primeCompl_le_nonZeroDivisors
      exact hr (hinj (h0.trans (map_zero _).symm))
    obtain ⟨n, u, hu⟩ := IsDiscreteValuationRing.eq_unit_mul_pow_irreducible hr_loc hϖ
    have hlhs : ((IsDiscreteValuationRing.addVal (Localization.AtPrime P.asIdeal)
        (algebraMap R (Localization.AtPrime P.asIdeal) r)).getD 0 : ℤ) = n := by
      rw [hu, AddValuation.map_mul, IsDiscreteValuationRing.addVal_eq_zero_of_unit, zero_add,
        AddValuation.map_pow, IsDiscreteValuationRing.addVal_uniformizer hϖ, nsmul_eq_mul, mul_one]
      rfl
    rw [hlhs]
    have h_map_lhs : Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal)) (Ideal.span {r}) =
        (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ^ n := by
      rw [Ideal.map_span, Set.image_singleton, hu, Ideal.span_singleton_mul_left_unit u.isUnit,
        ← Ideal.span_singleton_pow, ← (IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
    have h_fac := Ideal.finprod_heightOneSpectrum_factorization
      (Ideal.span_singleton_eq_bot.not.mpr hr)
    have h_map_rhs : Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal)) (Ideal.span {r}) =
        (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ^
          ((Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {r})).factors) := by
      let φ : Ideal R →* Ideal (Localization.AtPrime P.asIdeal) :=
        { toFun := Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal))
          map_one' := by rw [Ideal.one_eq_top, Ideal.map_top, ← Ideal.one_eq_top]
          map_mul' := fun I J => Ideal.map_mul _ I J }
      dsimp only [IsDedekindDomain.HeightOneSpectrum.maxPowDividing] at h_fac
      have h_lhs_eq : Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal)) (Ideal.span {r}) =
          φ (∏ᶠ w : IsDedekindDomain.HeightOneSpectrum R,
            w.asIdeal ^ multiplicity w.asIdeal (Ideal.span {r})) :=
        congrArg φ h_fac.symm
      refine h_lhs_eq.trans ?_
      rw [map_finprod φ ((Ideal.finite_factors
        (Ideal.span_singleton_eq_bot.not.mpr hr)).subset (fun w hw => by
          rw [Function.mem_mulSupport] at hw
          have hne : multiplicity w.asIdeal (Ideal.span {r}) ≠ 0 := by
            intro h0; apply hw; rw [h0, pow_zero]
          simpa using pow_dvd_of_le_multiplicity (Nat.one_le_iff_ne_zero.mpr hne)))]
      rw [finprod_eq_single _ v]
      · simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, map_pow]
        congr 1
        · exact IsLocalization.AtPrime.map_eq_maximalIdeal P.asIdeal (Localization.AtPrime P.asIdeal)
        · exact (Ideal.count_associates_factors_eq_multiplicity (I := Ideal.span {r})
            (P := P.asIdeal)).symm
      · intro w hw
        simp only [φ, MonoidHom.coe_mk, OneHom.coe_mk, map_pow]
        have hnot : ¬ (w.asIdeal ≤ P.asIdeal) := by
          intro hle
          apply hw
          ext1
          exact w.isMaximal.eq_of_le v.isPrime.ne_top hle
        have htop : Ideal.map (algebraMap R (Localization.AtPrime P.asIdeal)) w.asIdeal = ⊤ :=
          IsLocalization.AtPrime.map_eq_top_of_not_le (Localization.AtPrime P.asIdeal) hnot
        rw [htop, ← Ideal.one_eq_top, one_pow]
    have h_pow_eq : (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ^
        ((Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {r})).factors) =
        (IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal)) ^ n :=
      h_map_rhs.symm.trans h_map_lhs
    have h_max_ne_bot : IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) ≠ ⊥ := by
      rw [(IsDiscreteValuationRing.irreducible_iff_uniformizer ϖ).mp hϖ]
      exact Ideal.span_singleton_eq_bot.not.mpr hϖ.ne_zero
    have h_max_ne_top : IsLocalRing.maximalIdeal (Localization.AtPrime P.asIdeal) ≠ ⊤ :=
      (IsLocalRing.maximalIdeal.isMaximal _).ne_top
    have h_nat := (Ideal.pow_right_strictAnti _ h_max_ne_bot h_max_ne_top).injective h_pow_eq
    exact congrArg (Nat.cast (R := ℤ)) h_nat.symm
  dsimp only [regularOrderAt]
  let nd := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) f.val)
  have hnd : IsLocalization.mk' (FractionRing R) nd.1 nd.2 = f.val :=
    Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors R) f.val)
  have hr_ne : nd.1 ≠ 0 := by
    intro h0; apply f.ne_zero; rw [← hnd, h0, IsLocalization.mk'_zero]
  have hs_ne : nd.2.val ≠ 0 := nonZeroDivisors.ne_zero nd.2.2
  rw [h_int nd.1 hr_ne, h_int nd.2.val hs_ne]
  have hf_eq : f = Units.mk0 (IsLocalization.mk' (FractionRing R) nd.1 nd.2)
      (by rw [hnd]; exact f.ne_zero) := Units.ext hnd.symm
  have h_ded : PMP3.dedekindOrderAt v f =
      ((Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {nd.1})).factors : ℤ) -
      ((Associates.mk P.asIdeal).count (Associates.mk (Ideal.span {nd.2.val})).factors : ℤ) := by
    rw [hf_eq, PMP3.dedekindOrderAt_mk' v hr_ne (hf := rfl)]
    rfl
  exact h_ded.symm

private lemma coeIdeal_span_singleton_eq_prod {R : Type*} [CommRing R] [IsDedekindDomain R]
    (r : R) (hr : r ≠ 0) (s : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (hs : ∀ w : IsDedekindDomain.HeightOneSpectrum R, w.asIdeal ∣ Ideal.span {r} → w ∈ s) :
    (Ideal.span {r} : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      ∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
        ((Associates.mk w.asIdeal).count (Associates.mk (Ideal.span {r})).factors : ℤ) := by
  have h_fac := Ideal.finprod_heightOneSpectrum_factorization
    (Ideal.span_singleton_eq_bot.not.mpr hr)
  conv_lhs => rw [← h_fac]
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
  swap
  · intro w hw
    rw [Function.mem_mulSupport] at hw
    have hne : multiplicity w.asIdeal (Ideal.span {r}) ≠ 0 := by
      intro h0; apply hw; rw [IsDedekindDomain.HeightOneSpectrum.maxPowDividing, h0, pow_zero]
    exact hs w (by
      rw [← pow_one w.asIdeal]
      exact pow_dvd_of_le_multiplicity (Nat.one_le_iff_ne_zero.mpr hne))
  rw [show (↑(∏ i ∈ s, i.maxPowDividing (Ideal.span {r})) :
        FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      ∏ i ∈ s, (i.maxPowDividing (Ideal.span {r}) :
        FractionalIdeal (nonZeroDivisors R) (FractionRing R)) by
    simpa only [FractionalIdeal.coeIdealHom_apply] using
      map_prod (FractionalIdeal.coeIdealHom (nonZeroDivisors R) (FractionRing R))
        (fun i => i.maxPowDividing (Ideal.span {r})) s]
  refine Finset.prod_congr rfl fun w _ => ?_
  simp only [IsDedekindDomain.HeightOneSpectrum.maxPowDividing,
    FractionalIdeal.coeIdeal_pow, zpow_natCast,
    Ideal.count_associates_factors_eq_multiplicity]

private lemma ker_weilDivisorToClassGroup_le (R : Type*) [CommRing R] [IsDedekindDomain R] :
    (weilDivisorToClassGroup R).ker ≤ regularPrincipalDivisorSubgroup R := by
  intro D hD
  rw [AddMonoidHom.mem_ker] at hD
    -- `weilDivisorToClassGroup R D = 0` means `∏ P, P^{D P}` is principal `(f)`
  let I : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ :=
    ∏ P ∈ D.support, (FractionalIdeal.mk0 (FractionRing R)
      ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero
        (heightOnePrimeEquivHeightOneSpectrum R P).ne_bot⟩) ^ D P
  have hI_mk : ClassGroup.mk (FractionRing R) I = 1 := by
    have h0 : Additive.toMul (weilDivisorToClassGroup R D) = 1 := by rw [hD]; rfl
    rw [← h0]
    dsimp only [weilDivisorToClassGroup]
    rw [Finsupp.liftAddHom_apply, Finsupp.sum, toMul_sum]
    simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_zsmul, toMul_ofMul, I, map_prod,
      map_zpow, ClassGroup.mk_mk0]
  obtain ⟨f, hf⟩ := ClassGroup.mk_eq_one_iff.mp hI_mk
  have hf_ne : f ≠ 0 := by
    intro h0
    apply I.ne_zero
    ext x
    have hx : x ∈ (I.1 : Submodule R (FractionRing R)) ↔ x ∈ Submodule.span R {f} :=
      SetLike.ext_iff.mp hf x
    simpa [h0] using hx
  let fu : (FractionRing R)ˣ := Units.mk0 f hf_ne
  have hD_eq : D = regularPrincipalDivisor fu := by
    ext P
    dsimp only [regularPrincipalDivisor]
    rw [Finsupp.onFinset_apply, regularOrderAt_eq_dedekindOrderAt]
    let v := heightOnePrimeEquivHeightOneSpectrum R P
    have hI_eq : I.val = ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum R,
        (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
          D ((heightOnePrimeEquivHeightOneSpectrum R).symm w) := by
      dsimp only [I]
      push_cast
      simp only [FractionalIdeal.coe_mk0]
      rw [finprod_eq_prod_of_mulSupport_subset _
        (s := D.support.map (heightOnePrimeEquivHeightOneSpectrum R).toEmbedding)]
      · rw [Finset.prod_map]
        refine Finset.prod_congr rfl fun Q _ => ?_
        dsimp only [Equiv.toEmbedding_apply]
        rfl
      · intro w hw
        rw [Function.mem_mulSupport] at hw
        simp only [Finset.mem_coe, Finset.mem_map, Finsupp.mem_support_iff,
          Equiv.toEmbedding_apply]
        refine ⟨(heightOnePrimeEquivHeightOneSpectrum R).symm w, ?_, by simp⟩
        intro h0; apply hw; simp [h0]
    -- Take `FractionalIdeal.count` at `v` of `I.1 = spanSingleton _ f`
    have hc1 : FractionalIdeal.count (FractionRing R) v I.val =
        D ((heightOnePrimeEquivHeightOneSpectrum R).symm v) := by
      rw [hI_eq, FractionalIdeal.count_finprod]
      · exact (D.support.finite_toSet.image (heightOnePrimeEquivHeightOneSpectrum R)).subset
          (fun w hw => by
            simp only [Set.mem_image, Finset.mem_coe, Finsupp.mem_support_iff] at hw ⊢
            exact ⟨(heightOnePrimeEquivHeightOneSpectrum R).symm w, hw, by simp⟩)
    have hc2 : FractionalIdeal.count (FractionRing R) v I.val = PMP3.dedekindOrderAt v fu := by
      have hsp : I.val = FractionalIdeal.spanSingleton (nonZeroDivisors R) f := by
        ext x; exact SetLike.ext_iff.mp hf x
      rw [hsp]
      let nd := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) f)
      have hnd : IsLocalization.mk' (FractionRing R) nd.1 nd.2 = f :=
        Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors R) f)
      have hnd1 : nd.1 ≠ 0 := by
        intro h0; apply hf_ne; rw [← hnd, h0, IsLocalization.mk'_zero]
      have hnd2 : nd.2.val ≠ 0 := nonZeroDivisors.ne_zero nd.2.property
      have hsp_eq : FractionalIdeal.spanSingleton (nonZeroDivisors R) f =
          (Ideal.span {nd.1} : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) *
          (Ideal.span {nd.2.val} : FractionalIdeal (nonZeroDivisors R) (FractionRing R))⁻¹ := by
        have h_div : f = algebraMap R (FractionRing R) nd.1 *
            (algebraMap R (FractionRing R) nd.2.val)⁻¹ := by
          rw [← hnd, ← div_eq_mul_inv,
            eq_div_iff (IsLocalization.map_units (FractionRing R) nd.2).ne_zero,
            mul_comm, IsLocalization.mk'_spec']
        rw [h_div, map_mul, ← FractionalIdeal.spanSingleton_inv]
        simp [FractionalIdeal.coeIdeal_span_singleton]
      rw [hsp_eq, FractionalIdeal.count_mul, FractionalIdeal.count_inv]
      · rw [FractionalIdeal.count_coeIdeal (K := FractionRing R) v
            (Ideal.span_singleton_eq_bot.not.mpr hnd1),
          FractionalIdeal.count_coeIdeal (K := FractionRing R) v
            (Ideal.span_singleton_eq_bot.not.mpr hnd2)]
        have hfu : fu = Units.mk0 (IsLocalization.mk' (FractionRing R) nd.1 nd.2)
            (by rw [hnd]; exact hf_ne) := Units.ext hnd.symm
        rw [hfu, PMP3.dedekindOrderAt_mk' v hnd1 (hf := rfl)]
        rfl
      · exact FractionalIdeal.coeIdeal_ne_zero.mpr (Ideal.span_singleton_eq_bot.not.mpr hnd1)
      · exact inv_ne_zero (FractionalIdeal.coeIdeal_ne_zero.mpr
          (Ideal.span_singleton_eq_bot.not.mpr hnd2))
    simpa [v] using hc1.symm.trans hc2
  rw [hD_eq]
  exact AddSubgroup.subset_closure ⟨fu, rfl⟩

private lemma inv_prod_zpow {R : Type*} [CommRing R] [IsDedekindDomain R]
    (s : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e : IsDedekindDomain.HeightOneSpectrum R → ℤ) :
    (∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^ e w)⁻¹ =
      ∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^ (-e w) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha, mul_inv, ← zpow_neg, ih]

private lemma prod_zpow_mul {R : Type*} [CommRing R] [IsDedekindDomain R]
    (s : Finset (IsDedekindDomain.HeightOneSpectrum R))
    (e₁ e₂ : IsDedekindDomain.HeightOneSpectrum R → ℤ) :
    (∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^ e₁ w) *
      (∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^ e₂ w) =
      ∏ w ∈ s, (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
        (e₁ w + e₂ w) := by
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun w _ => ?_
  rw [← zpow_add₀ (FractionalIdeal.coeIdeal_ne_zero.mpr w.ne_bot)]

private lemma le_ker_weilDivisorToClassGroup (R : Type*) [CommRing R] [IsDedekindDomain R] :
    regularPrincipalDivisorSubgroup R ≤ (weilDivisorToClassGroup R).ker := by
  rw [regularPrincipalDivisorSubgroup, AddSubgroup.closure_le]
  rintro _ ⟨f, rfl⟩
  rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
  dsimp only [weilDivisorToClassGroup, AddMonoidHom.coe_mk, ZeroHom.coe_mk]
  rw [Finsupp.liftAddHom_apply, Finsupp.sum]
  apply Additive.toMul.injective
  rw [toMul_sum, toMul_zero]
  simp only [AddMonoidHom.coe_mk, ZeroHom.coe_mk, toMul_zsmul, toMul_ofMul]
  simp only [ClassGroup.mk0, MonoidHom.comp_apply, ← map_zpow, ← map_prod]
  apply ClassGroup.mk_eq_one_iff.mpr
  let D := regularPrincipalDivisor f
  let I : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ :=
    ∏ P ∈ D.support, FractionalIdeal.mk0 (FractionRing R)
      ⟨P.asIdeal, mem_nonZeroDivisors_of_ne_zero
        (heightOnePrimeEquivHeightOneSpectrum R P).ne_bot⟩ ^ D P
  refine ⟨f.val, ?_⟩
  have hI_eq : I.val = ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum R,
      (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
        PMP3.dedekindOrderAt w f := by
    dsimp only [I]
    push_cast
    simp only [FractionalIdeal.coe_mk0]
    rw [finprod_eq_prod_of_mulSupport_subset _
      (s := D.support.map (heightOnePrimeEquivHeightOneSpectrum R).toEmbedding)]
    · rw [Finset.prod_map]
      refine Finset.prod_congr rfl fun Q _ => ?_
      dsimp only [Equiv.toEmbedding_apply, D, regularPrincipalDivisor]
      rw [Finsupp.onFinset_apply, regularOrderAt_eq_dedekindOrderAt]
      rfl
    · intro w hw
      rw [Function.mem_mulSupport] at hw
      simp only [Finset.mem_coe, Finset.mem_map, Finsupp.mem_support_iff,
        Equiv.toEmbedding_apply]
      refine ⟨(heightOnePrimeEquivHeightOneSpectrum R).symm w, ?_, by simp⟩
      intro h0
      apply hw
      have hD0 : PMP3.dedekindOrderAt w f = 0 := by
        have := regularOrderAt_eq_dedekindOrderAt
          ((heightOnePrimeEquivHeightOneSpectrum R).symm w) f
        simp only [Equiv.apply_symm_apply] at this
        rw [← this]
        simpa [D, regularPrincipalDivisor] using h0
      simp [hD0]
  let nd := Classical.choose (IsLocalization.mk'_surjective (nonZeroDivisors R) f.val)
  have hnd : IsLocalization.mk' (FractionRing R) nd.1 nd.2 = f.val :=
    Classical.choose_spec (IsLocalization.mk'_surjective (nonZeroDivisors R) f.val)
  have hnd1 : nd.1 ≠ 0 := by
    intro h0; apply f.ne_zero; rw [← hnd, h0, IsLocalization.mk'_zero]
  have hnd2 : nd.2.val ≠ 0 := nonZeroDivisors.ne_zero nd.2.property
  have hfu : f = Units.mk0 (IsLocalization.mk' (FractionRing R) nd.1 nd.2)
      (by rw [hnd]; exact f.ne_zero) := Units.ext hnd.symm
  have hsp_eq : FractionalIdeal.spanSingleton (nonZeroDivisors R) f.val =
      (Ideal.span {nd.1} : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) *
      (Ideal.span {nd.2.val} : FractionalIdeal (nonZeroDivisors R) (FractionRing R))⁻¹ := by
    have h_div : f.val = algebraMap R (FractionRing R) nd.1 *
        (algebraMap R (FractionRing R) nd.2.val)⁻¹ := by
      rw [← hnd, ← div_eq_mul_inv,
        eq_div_iff (IsLocalization.map_units (FractionRing R) nd.2).ne_zero,
        mul_comm, IsLocalization.mk'_spec']
    rw [h_div, map_mul, ← FractionalIdeal.spanSingleton_inv]
    simp [FractionalIdeal.coeIdeal_span_singleton]
  have h_fac1 := Ideal.finprod_heightOneSpectrum_factorization
    (Ideal.span_singleton_eq_bot.not.mpr hnd1)
  have h_fac2 := Ideal.finprod_heightOneSpectrum_factorization
    (Ideal.span_singleton_eq_bot.not.mpr hnd2)
  -- Both `I.val` and `spanSingleton f.val` equal `∏ᶠ w, w.asIdeal ^ dedekindOrderAt w f`
  have h_sp_fac : FractionalIdeal.spanSingleton (nonZeroDivisors R) f.val =
      ∏ᶠ w : IsDedekindDomain.HeightOneSpectrum R,
        (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
          PMP3.dedekindOrderAt w f := by
    rw [hsp_eq]
    classical
    let s1 := (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hnd1)).toFinset
    let s2 := (Ideal.finite_factors (Ideal.span_singleton_eq_bot.not.mpr hnd2)).toFinset
    let s := s1 ∪ s2 ∪ D.support.map (heightOnePrimeEquivHeightOneSpectrum R).toEmbedding
    have hs1 := coeIdeal_span_singleton_eq_prod nd.1 hnd1 s (fun w hw =>
      Finset.mem_union_left _ (Finset.mem_union_left _ ((Set.Finite.mem_toFinset _).mpr hw)))
    let b : R := nd.2.val
    have hs2 := coeIdeal_span_singleton_eq_prod b hnd2 s (fun w hw =>
      Finset.mem_union_left _ (Finset.mem_union_right _ ((Set.Finite.mem_toFinset _).mpr hw)))
    rw [hs1, hs2, inv_prod_zpow]
    refine (prod_zpow_mul s _ _).trans ?_
    rw [finprod_eq_prod_of_mulSupport_subset _ (s := s)]
    · refine Finset.prod_congr rfl fun w _ => ?_
      congr 1
      rw [hfu, PMP3.dedekindOrderAt_mk' w hnd1 (hf := rfl), sub_eq_add_neg]
    · intro w hw
      rw [Function.mem_mulSupport] at hw
      refine Finset.mem_coe.mpr (Finset.mem_union_right _ ?_)
      simp only [Finset.mem_map, Finsupp.mem_support_iff, Equiv.toEmbedding_apply]
      refine ⟨(heightOnePrimeEquivHeightOneSpectrum R).symm w, ?_, by simp⟩
      intro h0
      apply hw
      have hD0 : PMP3.dedekindOrderAt w f = 0 := by
        have := regularOrderAt_eq_dedekindOrderAt
          ((heightOnePrimeEquivHeightOneSpectrum R).symm w) f
        simp only [Equiv.apply_symm_apply] at this
        rw [← this]
        dsimp only [D] at h0
        simpa [regularPrincipalDivisor] using h0
      simp [hD0]
  ext x
  exact SetLike.ext_iff.mp (hI_eq.trans h_sp_fac.symm) x

/-- Kernel of `weilDivisorToClassGroup R` equals `regularPrincipalDivisorSubgroup R`. -/
theorem ker_weilDivisorToClassGroup (R : Type*) [CommRing R] [IsDedekindDomain R] :
    (weilDivisorToClassGroup R).ker = regularPrincipalDivisorSubgroup R :=
  le_antisymm (ker_weilDivisorToClassGroup_le R) (le_ker_weilDivisorToClassGroup R)

/-- Compatibility of `WeilDivisorClassGroup R` with `ClassGroup R` for any Dedekind domain `R`. -/
noncomputable def weilDivisorClassGroupEquivClassGroup (R : Type*) [CommRing R]
    [IsDedekindDomain R] :
    WeilDivisorClassGroup R ≃+ Additive (ClassGroup R) :=
  (QuotientAddGroup.quotientAddEquivOfEq (ker_weilDivisorToClassGroup R).symm).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (weilDivisorToClassGroup R)
      (weilDivisorToClassGroup_surjective R))

end DedekindCompatibility

end RegularInCodimOne

end AlgebraicGeometry.AlgebraicCycle
