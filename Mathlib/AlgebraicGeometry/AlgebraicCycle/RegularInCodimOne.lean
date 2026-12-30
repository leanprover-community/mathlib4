import Mathlib.AlgebraicGeometry.AlgebraicCycle.DedekindDivisor
import Mathlib.RingTheory.DedekindDomain.Dvr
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

end RegularInCodimOne

end AlgebraicGeometry.AlgebraicCycle
