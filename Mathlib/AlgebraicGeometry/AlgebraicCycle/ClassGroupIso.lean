module

public import Mathlib.RingTheory.ClassGroup.Basic
public import Mathlib.RingTheory.DedekindDomain.Factorization
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.DedekindDivisor

/-!
  # PMP 3 — Codimension-1 Chow Group & Ideal Class Group Isomorphism
  `weilChowGroupEquivClassGroup` identifies `CH¹(Spec R)` with `ClassGroup R` for a
  Dedekind domain `R`, and is natural with respect to ideal extension; see `Pullback`.

  Scope: codimension one throughout. Pullback is defined for injective ring homomorphisms
  of Dedekind domains, where torsion-freeness gives flatness. Pushforward is defined for
  finite extensions only. Nothing here covers `CHⁱ` for `i > 1`.
-/

public section

namespace PMP3

open AlgebraicGeometry IsDedekindDomain

/-- Codimension-1 algebraic cycles on `Spec (.of R)` for a Dedekind domain `R`:
    cycles supported on nonzero primes `x.asIdeal ≠ ⊥` (the Dedekind-specific form
    of codimension one, i.e., support away from the generic point `⊥`).
    Note: `AlgebraicCycle.IsWeilDivisor` uses `Order.coheight x = 1`, which on a
    1-dimensional `Spec R` selects `⊥` (the generic point) rather than height-1 primes. -/
@[expose, nolint unusedArguments]
noncomputable def CodimOneCycle (R : Type*) [CommRing R] [IsDedekindDomain R] :
    AddSubgroup (AlgebraicCycle (Spec (.of R)) ℤ) where
  carrier := { D | ∀ ⦃x : Spec (.of R)⦄, D x ≠ 0 → x.asIdeal ≠ ⊥ }
  zero_mem' x hx := absurd rfl hx
  add_mem' {D₁ D₂} h₁ h₂ x hx := by
    by_cases h1 : D₁ x = 0
    · apply h₂
      intro h2
      apply hx
      change D₁ x + D₂ x = 0
      rw [h1, h2, add_zero]
    · exact h₁ h1
  neg_mem' {D} h x hx := by
    apply h
    intro h0
    apply hx
    change -D x = 0
    rw [h0, neg_zero]

/-- Subgroup of `CodimOneCycle R` of cycles rationally equivalent to zero. -/
@[expose] noncomputable def weilRationallyEquivalentToZero (R : Type*) [CommRing R] [IsDedekindDomain R] :
    AddSubgroup (CodimOneCycle R) :=
  (dedekindRationallyEquivalentToZero R).comap (CodimOneCycle R).subtype

/-- The codimension-1 Chow group `CH¹(Spec R)` of a Dedekind domain `R`. -/
abbrev WeilChowGroup (R : Type*) [CommRing R] [IsDedekindDomain R] :=
  CodimOneCycle R ⧸ weilRationallyEquivalentToZero R

/-- `WeilChowGroup R` is an abelian group. -/
noncomputable instance (R : Type*) [CommRing R] [IsDedekindDomain R] :
    AddCommGroup (WeilChowGroup R) :=
  QuotientAddGroup.Quotient.addCommGroup (weilRationallyEquivalentToZero R)

/-- The class of a height-1 prime `v : HeightOneSpectrum R` in `ClassGroup R`. -/
@[expose] noncomputable def heightOneClass {R : Type*} [CommRing R] [IsDedekindDomain R]
    (v : HeightOneSpectrum R) : ClassGroup R :=
  ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩

/-- Map a codimension-1 cycle on `Spec (.of R)` to `Additive (ClassGroup R)` via
    `∑ᶠ v : HeightOneSpectrum R, D(v) • Additive.ofMul (heightOneClass v)`. -/
@[expose] noncomputable def codimOneToClassGroupFun {R : Type*} [CommRing R] [IsDedekindDomain R]
    (D : CodimOneCycle R) : Additive (ClassGroup R) :=
  ∑ᶠ v : HeightOneSpectrum R,
    (D.1 ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v)

/-- `codimOneToClassGroupFun` is an `AddMonoidHom`. -/
@[expose] noncomputable def codimOneToClassGroup (R : Type*) [CommRing R] [IsDedekindDomain R] :
    CodimOneCycle R →+ Additive (ClassGroup R) where
  toFun := codimOneToClassGroupFun
  map_zero' := by
    simp only [codimOneToClassGroupFun]
    convert finsum_zero with v
    change (0 : ℤ) • Additive.ofMul (heightOneClass v) = 0
    exact zero_zsmul _
  map_add' D₁ D₂ := by
    have hfin : ∀ D : CodimOneCycle R,
        (Function.support fun v : HeightOneSpectrum R =>
          (D.1 ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v)).Finite := by
      intro D
      have hsupp : (Function.support (D.1 : Spec (.of R) → ℤ)).Finite := by
        have hloc := D.1.supportLocallyFiniteWithinDomain'
        choose U hU_nhds hU_fin using hloc
        obtain ⟨s, hs⟩ := CompactSpace.isCompact_univ.elim_nhds_subcover
          (fun x => U x trivial) (fun x _ => hU_nhds x trivial)
        have hsub : Function.support (D.1 : Spec (.of R) → ℤ) ⊆
            ⋃ x ∈ s, (U x trivial ∩ Function.support (D.1 : Spec (.of R) → ℤ)) := by
          intro y hy
          obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
          exact Set.mem_iUnion₂.mpr ⟨x, hx, hyU, hy⟩
        exact (s.finite_toSet.biUnion fun x _ => hU_fin x trivial).subset hsub
      refine (hsupp.preimage (f := fun v : HeightOneSpectrum R => (⟨v.asIdeal, v.isPrime⟩ : Spec (.of R))) ?_).subset ?_
      · intro v₁ _ v₂ _ hv
        cases v₁; cases v₂
        simp only [PrimeSpectrum.mk.injEq] at hv
        congr 1
      · intro v hv
        simp only [Function.mem_support, ne_eq, Set.mem_preimage] at hv ⊢
        intro h0
        apply hv
        rw [h0, zero_zsmul]
    calc
      codimOneToClassGroupFun (D₁ + D₂)
          = ∑ᶠ v : HeightOneSpectrum R,
              ((D₁.1 ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v) +
               (D₂.1 ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v)) := by
            simp only [codimOneToClassGroupFun, AddSubgroup.coe_add]
            congr 1; ext v
            change (D₁.1 ⟨v.asIdeal, v.isPrime⟩ + D₂.1 ⟨v.asIdeal, v.isPrime⟩) •
              Additive.ofMul (heightOneClass v) = _
            exact add_zsmul _ _ _
      _ = codimOneToClassGroupFun D₁ + codimOneToClassGroupFun D₂ :=
            finsum_add_distrib (hfin D₁) (hfin D₂)

/-- Reverse inclusion: if `D ∈ (codimOneToClassGroup R).ker`, then `D ∈ weilRationallyEquivalentToZero R`. -/
theorem ker_le_weilRationallyEquivalentToZero (R : Type*) [CommRing R] [IsDedekindDomain R]
    (D : CodimOneCycle R) (hD : codimOneToClassGroup R D = 0) :
    D ∈ weilRationallyEquivalentToZero R := by
  have hsupp : (Function.support (D.1 : Spec (.of R) → ℤ)).Finite := by
    have hloc := D.1.supportLocallyFiniteWithinDomain'
    choose U hU_nhds hU_fin using hloc
    obtain ⟨s, hs⟩ := CompactSpace.isCompact_univ.elim_nhds_subcover
      (fun x => U x trivial) (fun x _ => hU_nhds x trivial)
    have hsub : Function.support (D.1 : Spec (.of R) → ℤ) ⊆
        ⋃ x ∈ s, (U x trivial ∩ Function.support (D.1 : Spec (.of R) → ℤ)) := by
      intro y hy
      obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hyU, hy⟩
    exact (s.finite_toSet.biUnion fun x _ => hU_fin x trivial).subset hsub
  have hfin_v : (Function.support fun v : HeightOneSpectrum R =>
      D.1 ⟨v.asIdeal, v.isPrime⟩).Finite := by
    refine hsupp.preimage (f := fun v : HeightOneSpectrum R => (⟨v.asIdeal, v.isPrime⟩ : Spec (.of R))) ?_
    intro v₁ _ v₂ _ hv
    cases v₁; cases v₂
    simp only [PrimeSpectrum.mk.injEq] at hv
    congr 1
  -- The fractional ideal `I = ∏ᶠ v, (v.asIdeal : FractionalIdeal R⁰ (FractionRing R)) ^ D(v)`
  -- has `ClassGroup.mk I = 1`, hence is principal `spanSingleton R⁰ f`.
  -- Comparing exponents at each `v : HeightOneSpectrum R` gives `D.1 = dedekindOrderAtPoint f`.
  let I : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ :=
    ∏ᶠ v : HeightOneSpectrum R,
      (FractionalIdeal.mk0 (FractionRing R)
        ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩) ^
        (D.1 ⟨v.asIdeal, v.isPrime⟩)
  have hI_mk : ClassGroup.mk (FractionRing R) I = 1 := by
    have h0 : Additive.toMul (codimOneToClassGroup R D) = 1 := by
      rw [hD]; rfl
    rw [← h0]
    simp only [codimOneToClassGroup, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      codimOneToClassGroupFun, I]
    rw [map_finprod]
    · simp only [map_zpow, heightOneClass, ClassGroup.mk_mk0]
      have h_prod_eq : ∏ᶠ v : HeightOneSpectrum R,
          ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^
            D.1 { asIdeal := v.asIdeal, isPrime := v.isPrime } =
          Additive.toMul (∑ᶠ v : HeightOneSpectrum R,
            D.1 { asIdeal := v.asIdeal, isPrime := v.isPrime } •
              Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) := by
        rw [finsum_eq_sum_of_support_subset _ (s := hfin_v.toFinset) (fun v hv => by
          rw [Function.mem_support] at hv
          rw [Finset.mem_coe, hfin_v.mem_toFinset, Function.mem_support]
          intro h0; apply hv; simp [h0])]
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_v.toFinset) (fun v hv => by
          rw [Function.mem_mulSupport] at hv
          rw [Finset.mem_coe, hfin_v.mem_toFinset, Function.mem_support]
          intro h0; apply hv; simp [h0])]
        simp [toMul_sum, toMul_zsmul, toMul_ofMul]
      exact h_prod_eq
    · exact hfin_v.subset (fun v hv h0 => hv (by simp [h0]))
  obtain ⟨k, hk⟩ := ClassGroup.mk_eq_one_iff.mp hI_mk
  have hk_ne : k ≠ 0 := by
    intro hk0
    simp [hk0] at hk
    exact I.ne_zero (by ext x; rw [← FractionalIdeal.mem_coe, hk]; simp)
  let f : (FractionRing R)ˣ := Units.mk0 k hk_ne
  obtain ⟨n, d, _, hnd⟩ := IsFractionRing.div_surjective (A := R) k
  have hn : n ≠ 0 := by
    intro hn0
    apply hk_ne
    rw [← hnd, hn0, map_zero, zero_div]
  have hdiv : ∀ v : HeightOneSpectrum R, D.1 ⟨v.asIdeal, v.isPrime⟩ = dedekindOrderAt v f := by
    intro v
    have h_eq : (∏ᶠ w : HeightOneSpectrum R,
        (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
          (D.1 ⟨w.asIdeal, w.isPrime⟩)) =
        ∏ᶠ w : HeightOneSpectrum R,
        (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
          (dedekindOrderAt w f) := by
      have hI_coe : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
          ∏ᶠ w : HeightOneSpectrum R,
            (w.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
              (D.1 ⟨w.asIdeal, w.isPrime⟩) := by
        simp only [I]
        change (Units.coeHom (FractionalIdeal (nonZeroDivisors R) (FractionRing R))) _ = _
        rw [map_finprod]
        · simp only [map_zpow, Units.coeHom_apply]; rfl
        · exact hfin_v.subset (fun w hw h0 => hw (by simp [h0]))
      rw [← hI_coe]
      have hI_span : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
          FractionalIdeal.spanSingleton (nonZeroDivisors R) k := by
        ext x
        rw [← FractionalIdeal.mem_coeToSubmodule, hk]
        rfl
      rw [hI_span]
      have hmk : (f : FractionRing R) = IsLocalization.mk' (FractionRing R) n ⟨d, ‹_›⟩ := by
        rw [IsFractionRing.mk'_eq_div]
        exact hnd.symm
      have hprin := FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction
        (K := FractionRing R) hn ⟨d, ‹_›⟩
      rw [← (show (f : FractionRing R) = k from rfl), hmk, ← hprin]
      simp_rw [dedekindOrderAt_mk' _ hn ⟨d, ‹_›⟩ f hmk]
    have h_count := congr_arg (FractionalIdeal.count (FractionRing R) v) h_eq
    have h1 : ∀ᶠ w : HeightOneSpectrum R in Filter.cofinite,
        D.1 ⟨w.asIdeal, w.isPrime⟩ = 0 :=
      Filter.eventually_cofinite.mpr hfin_v
    have h2 : ∀ᶠ w : HeightOneSpectrum R in Filter.cofinite,
        dedekindOrderAt w f = 0 := by
      have hmk : (f : FractionRing R) = IsLocalization.mk' (FractionRing R) n ⟨d, ‹_›⟩ := by
        rw [IsFractionRing.mk'_eq_div]
        exact hnd.symm
      have hI_span : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
          FractionalIdeal.spanSingleton (nonZeroDivisors R) k := by
        ext x
        rw [← FractionalIdeal.mem_coeToSubmodule, hk]
        rfl
      have haJ : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
          FractionalIdeal.spanSingleton (nonZeroDivisors R) ((algebraMap R (FractionRing R) d)⁻¹) *
            ↑(Ideal.span {n} : Ideal R) := by
        rw [hI_span, ← hnd, div_eq_inv_mul, map_mul, FractionalIdeal.coeIdeal_span_singleton]
      have hfin' := FractionalIdeal.finite_factors'
        (I := (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)))
        I.ne_zero haJ
      refine hfin'.mono fun w hw => ?_
      rw [dedekindOrderAt_mk' w hn ⟨d, ‹_›⟩ f hmk]
      exact hw
    rw [FractionalIdeal.count_finprod (FractionRing R) v (fun w => D.1 ⟨w.asIdeal, w.isPrime⟩) h1,
      FractionalIdeal.count_finprod (FractionRing R) v (fun w => dedekindOrderAt w f) h2] at h_count
    exact h_count
  have hEq : (D : AlgebraicCycle (Spec (.of R)) ℤ) =
      dedekindPrincipalDivisor R f (hfin_v.image (fun v : HeightOneSpectrum R =>
        (⟨v.asIdeal, v.isPrime⟩ : Spec (.of R))) |>.subset (fun x hx => by
        rcases x with ⟨P, hP⟩
        have hne : P ≠ ⊥ := by
          intro hbot
          subst hbot
          exact hx (by simp [dedekindOrderAtPoint])
        refine ⟨⟨P, hP, hne⟩, ?_, rfl⟩
        change dedekindOrderAtPoint f ⟨P, hP⟩ ≠ 0 at hx
        simp only [dedekindOrderAtPoint, dif_pos hne] at hx
        simpa [hdiv ⟨P, hP, hne⟩] using hx)) := by
    ext ⟨P, hP⟩
    by_cases hbot : P = ⊥
    · subst hbot
      have h0 : D.1 ⟨⊥, hP⟩ = 0 := by
        by_contra hne
        exact D.2 hne rfl
      change D.1 ⟨⊥, hP⟩ = dedekindOrderAtPoint f ⟨⊥, hP⟩
      simp [h0, dedekindOrderAtPoint]
    · change D.1 ⟨P, hP⟩ = dedekindOrderAtPoint f ⟨P, hP⟩
      simp [dedekindOrderAtPoint, hbot, hdiv ⟨P, hP, hbot⟩]
  rw [weilRationallyEquivalentToZero, AddSubgroup.mem_comap]
  exact AddSubgroup.subset_closure ⟨f, _, hEq⟩

/-- Forward inclusion: every generator in `weilRationallyEquivalentToZero R` lies in
    `(codimOneToClassGroup R).ker`. -/
theorem weilRationallyEquivalentToZero_le_ker (R : Type*) [CommRing R] [IsDedekindDomain R] :
    weilRationallyEquivalentToZero R ≤ (codimOneToClassGroup R).ker := by
  intro D hD
  rw [weilRationallyEquivalentToZero, AddSubgroup.mem_comap] at hD
  -- Extend `codimOneToClassGroup` to all of `AlgebraicCycle (Spec (.of R)) ℤ`
  let allToClass : AlgebraicCycle (Spec (.of R)) ℤ →+ Additive (ClassGroup R) :=
    { toFun := fun C => ∑ᶠ v : HeightOneSpectrum R,
        (C ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v)
      map_zero' := by
        convert finsum_zero with v
        change (0 : ℤ) • Additive.ofMul (heightOneClass v) = 0
        exact zero_zsmul _
      map_add' := fun C₁ C₂ => by
        have hfin : ∀ C : AlgebraicCycle (Spec (.of R)) ℤ,
            (Function.support fun v : HeightOneSpectrum R =>
              (C ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v)).Finite := by
          intro C
          have hsupp : (Function.support (C : Spec (.of R) → ℤ)).Finite := by
            have hloc := C.supportLocallyFiniteWithinDomain'
            choose U hU_nhds hU_fin using hloc
            obtain ⟨s, hs⟩ := CompactSpace.isCompact_univ.elim_nhds_subcover
              (fun x => U x trivial) (fun x _ => hU_nhds x trivial)
            have hsub : Function.support (C : Spec (.of R) → ℤ) ⊆
                ⋃ x ∈ s, (U x trivial ∩ Function.support (C : Spec (.of R) → ℤ)) := by
              intro y hy
              obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
              exact Set.mem_iUnion₂.mpr ⟨x, hx, hyU, hy⟩
            exact (s.finite_toSet.biUnion fun x _ => hU_fin x trivial).subset hsub
          refine (hsupp.preimage (f := fun v : HeightOneSpectrum R =>
            (⟨v.asIdeal, v.isPrime⟩ : Spec (.of R))) (fun v₁ _ v₂ _ hv => by
              cases v₁; cases v₂; simp only [PrimeSpectrum.mk.injEq] at hv; congr 1)).subset ?_
          intro v hv h0
          apply hv
          simp only [Function.mem_support, ne_eq] at h0 ⊢
          rw [h0, zero_zsmul]
        calc
          (∑ᶠ v : HeightOneSpectrum R,
              ((C₁ + C₂) ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v))
              = ∑ᶠ v : HeightOneSpectrum R,
                  ((C₁ ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v) +
                   (C₂ ⟨v.asIdeal, v.isPrime⟩) • Additive.ofMul (heightOneClass v)) := by
                congr 1; ext v
                change (C₁ ⟨v.asIdeal, v.isPrime⟩ + C₂ ⟨v.asIdeal, v.isPrime⟩) •
                  Additive.ofMul (heightOneClass v) = _
                exact add_zsmul _ _ _
          _ = _ := finsum_add_distrib (hfin C₁) (hfin C₂) }
  have hgen : dedekindRationallyEquivalentToZero R ≤ allToClass.ker := by
    rw [dedekindRationallyEquivalentToZero, AddSubgroup.closure_le]
    rintro C ⟨f, hfin, rfl⟩
    rw [SetLike.mem_coe, AddMonoidHom.mem_ker]
    obtain ⟨n, d, hd_mem, hnd⟩ := IsFractionRing.div_surjective (A := R) (f : FractionRing R)
    have hn : n ≠ 0 := by
      intro hn0
      apply f.ne_zero
      rw [← hnd, hn0, map_zero, zero_div]
    have hmk : (f : FractionRing R) = IsLocalization.mk' (FractionRing R) n ⟨d, hd_mem⟩ := by
      rw [IsFractionRing.mk'_eq_div]
      exact hnd.symm
    have hfin_v : (Function.support fun v : HeightOneSpectrum R => dedekindOrderAt v f).Finite := by
      refine (hfin.preimage (f := fun v : HeightOneSpectrum R =>
        (⟨v.asIdeal, v.isPrime⟩ : Spec (.of R))) (fun v₁ _ v₂ _ hv => by
          cases v₁; cases v₂; simp only [PrimeSpectrum.mk.injEq] at hv; congr 1)).subset ?_
      intro v hv
      simp only [Function.mem_support, ne_eq] at hv ⊢
      change dedekindOrderAtPoint f ⟨v.asIdeal, v.isPrime⟩ ≠ 0
      simpa [dedekindOrderAtPoint, v.ne_bot] using hv
    have hI_prin := FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction
      (K := FractionRing R) hn ⟨d, hd_mem⟩
    simp_rw [← dedekindOrderAt_mk' _ hn ⟨d, hd_mem⟩ f hmk] at hI_prin
    let I : (FractionalIdeal (nonZeroDivisors R) (FractionRing R))ˣ :=
      ∏ᶠ v : HeightOneSpectrum R,
        (FractionalIdeal.mk0 (FractionRing R)
          ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩) ^
          dedekindOrderAt v f
    have hI_coe : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
        FractionalIdeal.spanSingleton (nonZeroDivisors R) (f : FractionRing R) := by
      have h1 : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
          ∏ᶠ v : HeightOneSpectrum R,
            (v.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
              dedekindOrderAt v f := by
        simp only [I]
        change (Units.coeHom (FractionalIdeal (nonZeroDivisors R) (FractionRing R))) _ = _
        rw [map_finprod]
        · simp only [map_zpow, Units.coeHom_apply]; rfl
        · exact hfin_v.subset (fun v hv h0 => hv (by simp [h0]))
      rw [h1, hI_prin, ← hmk]
    have hmk1 : ClassGroup.mk (FractionRing R) I = 1 :=
      ClassGroup.mk_eq_one_iff.mpr ⟨f, by rw [hI_coe]; rfl⟩
    apply Additive.toMul.injective
    change Additive.toMul (allToClass (dedekindPrincipalDivisor R f hfin)) = 1
    rw [← hmk1]
    simp only [allToClass, AddMonoidHom.coe_mk, ZeroHom.coe_mk, I]
    rw [map_finprod]
    · simp only [map_zpow, heightOneClass, ClassGroup.mk_mk0]
      have h_eq_v : (fun v : HeightOneSpectrum R =>
          (dedekindPrincipalDivisor R f hfin ⟨v.asIdeal, v.isPrime⟩) •
            Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)) =
          (fun v : HeightOneSpectrum R =>
            dedekindOrderAt v f •
              Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)) := by
        ext v
        change (dedekindOrderAtPoint f ⟨v.asIdeal, v.isPrime⟩ : ℤ) •
          (Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩) :
            Additive (ClassGroup R)) = _
        simp [dedekindOrderAtPoint, v.ne_bot]; rfl
      rw [h_eq_v]
      have h_prod_eq : Additive.toMul (∑ᶠ v : HeightOneSpectrum R,
          dedekindOrderAt v f • Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) =
          ∏ᶠ v : HeightOneSpectrum R, ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^
            dedekindOrderAt v f := by
        rw [finsum_eq_sum_of_support_subset _ (s := hfin_v.toFinset) (fun v hv => by
          rw [Function.mem_support] at hv
          rw [Finset.mem_coe, hfin_v.mem_toFinset, Function.mem_support]
          intro h0; apply hv; simp [h0])]
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_v.toFinset) (fun v hv => by
          rw [Function.mem_mulSupport] at hv
          rw [Finset.mem_coe, hfin_v.mem_toFinset, Function.mem_support]
          intro h0; apply hv; simp [h0])]
        simp [toMul_sum, toMul_zsmul, toMul_ofMul]
      exact h_prod_eq
    · exact hfin_v.subset (fun v hv h0 => hv (by simp [h0]))
  exact hgen hD

/-- Surjectivity of `codimOneToClassGroup R`. -/
theorem codimOneToClassGroup_surjective (R : Type*) [CommRing R] [IsDedekindDomain R] :
    Function.Surjective (codimOneToClassGroup R) := by
  intro c
  obtain ⟨I, hI⟩ : ∃ I, ClassGroup.mk (FractionRing R) I = Additive.toMul c := by
    obtain ⟨I, hI⟩ := QuotientGroup.mk'_surjective _ (ClassGroup.equiv (FractionRing R) (Additive.toMul c))
    exact ⟨I, (ClassGroup.equiv (FractionRing R)).injective (by
      rw [ClassGroup.equiv_mk, ← hI]; congr 1; ext x; simp)⟩
  have hfin_I : (Function.support fun v : HeightOneSpectrum R =>
      FractionalIdeal.count (FractionRing R) v (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R))).Finite :=
    Filter.eventually_cofinite.mp (FractionalIdeal.finite_factors (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)))
  let Dfun : Spec (.of R) → ℤ := fun x =>
    by
      classical
      exact if hx : x.asIdeal ≠ ⊥ then
        FractionalIdeal.count (FractionRing R) ⟨x.asIdeal, x.isPrime, hx⟩
          (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R))
      else 0
  have hfin_D : (Function.support Dfun).Finite := by
    refine (hfin_I.image (fun v : HeightOneSpectrum R =>
      (⟨v.asIdeal, v.isPrime⟩ : Spec (.of R)))).subset ?_
    intro ⟨P, hP⟩ hx
    simp only [Function.mem_support, ne_eq, Dfun] at hx
    have hne : P ≠ ⊥ := by
      intro hbot
      subst hbot
      exact hx (by simp)
    refine ⟨⟨P, hP, hne⟩, ?_, rfl⟩
    change Dfun ⟨P, hP⟩ ≠ 0 at hx
    simp only [Dfun, dif_pos hne] at hx
    exact hx
  let D : CodimOneCycle R :=
    ⟨{ toFun := Dfun
       supportWithinDomain' := fun _ _ => Set.mem_univ _
       supportLocallyFiniteWithinDomain' := fun _ _ =>
         ⟨Set.univ, Filter.univ_mem, hfin_D.subset Set.inter_subset_right⟩ },
     fun x hx => by
       simp only [Dfun] at hx
       by_contra hbot
       exact hx (by simp [hbot])⟩
  refine ⟨D, ?_⟩
  apply Additive.toMul.injective
  have hI_eq : (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) =
      ∏ᶠ v : HeightOneSpectrum R,
        (v.asIdeal : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) ^
          (FractionalIdeal.count (FractionRing R) v
            (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) :=
    (FractionalIdeal.finprod_heightOneSpectrum_factorization' (FractionRing R) I.ne_zero).symm
  have h_mk_eq : ClassGroup.mk (FractionRing R) I =
      Additive.toMul (codimOneToClassGroup R D) := by
    have hI_unit : I = ∏ᶠ v : HeightOneSpectrum R,
        (FractionalIdeal.mk0 (FractionRing R)
          ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩) ^
          (FractionalIdeal.count (FractionRing R) v
            (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) := by
      apply Units.ext
      change (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R)) = _
      conv_lhs => rw [hI_eq]
      change _ = (Units.coeHom (FractionalIdeal (nonZeroDivisors R) (FractionRing R))) _
      rw [map_finprod]
      · simp only [map_zpow, Units.coeHom_apply]; rfl
      · exact hfin_I.subset (fun v hv h0 => hv (by simp [h0]))
    nth_rw 1 [hI_unit]
    rw [map_finprod]
    · simp only [map_zpow, ClassGroup.mk_mk0]
      change _ = Additive.toMul (∑ᶠ v : HeightOneSpectrum R,
        Dfun ⟨v.asIdeal, v.isPrime⟩ • Additive.ofMul (heightOneClass v))
      have h_eq_v : (fun v : HeightOneSpectrum R =>
          Dfun ⟨v.asIdeal, v.isPrime⟩ • Additive.ofMul (heightOneClass v)) =
          (fun v : HeightOneSpectrum R =>
            (FractionalIdeal.count (FractionRing R) v
              (I : FractionalIdeal (nonZeroDivisors R) (FractionRing R))) •
              Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩)) := by
        ext v
        simp [Dfun, v.ne_bot, heightOneClass]
      rw [h_eq_v]
      have h_prod_eq : ∏ᶠ v : HeightOneSpectrum R,
          ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^
            FractionalIdeal.count (FractionRing R) v I.1 =
          Additive.toMul (∑ᶠ v : HeightOneSpectrum R,
            FractionalIdeal.count (FractionRing R) v I.1 •
              Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) := by
        rw [finsum_eq_sum_of_support_subset _ (s := hfin_I.toFinset) (fun v hv => by
          rw [Function.mem_support] at hv
          rw [Finset.mem_coe, hfin_I.mem_toFinset, Function.mem_support]
          intro h0; apply hv; simp [h0])]
        rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_I.toFinset) (fun v hv => by
          rw [Function.mem_mulSupport] at hv
          rw [Finset.mem_coe, hfin_I.mem_toFinset, Function.mem_support]
          intro h0; apply hv; simp [h0])]
        simp [toMul_sum, toMul_zsmul, toMul_ofMul]
      exact h_prod_eq
    · exact hfin_I.subset (fun v hv h0 => hv (by simp [h0]))
  exact h_mk_eq.symm.trans hI

/-- Kernel equality: `weilRationallyEquivalentToZero R = (codimOneToClassGroup R).ker`. -/
theorem weilRationallyEquivalentToZero_eq_ker (R : Type*) [CommRing R] [IsDedekindDomain R] :
    weilRationallyEquivalentToZero R = (codimOneToClassGroup R).ker :=
  le_antisymm (weilRationallyEquivalentToZero_le_ker R)
    (fun _ h => ker_le_weilRationallyEquivalentToZero R _ h)

/-- **Main Theorem (Dedekind Chow–Class Group Isomorphism):**
    For any Dedekind domain `R`, `WeilChowGroup R ≃+ Additive (ClassGroup R)`.
    This is the 1-dimensional (Dedekind) case, using only codimension-1 cycles
    (`CodimOneCycle R`) rather than general higher-dimensional Chow groups. -/
@[expose] noncomputable def weilChowGroupEquivClassGroup (R : Type*) [CommRing R] [IsDedekindDomain R] :
    WeilChowGroup R ≃+ Additive (ClassGroup R) :=
  (QuotientAddGroup.quotientAddEquivOfEq (weilRationallyEquivalentToZero_eq_ker R)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective (codimOneToClassGroup R)
      (codimOneToClassGroup_surjective R))

end PMP3
