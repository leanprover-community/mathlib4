module

public import Mathlib.RingTheory.AdjoinRoot
public import Mathlib.RingTheory.Polynomial.Basic
public import Mathlib.AlgebraicGeometry.AlgebraicCycle.DedekindChowCorollaries

/-!
  # PMP 3 — Two-Chart Model of `CH¹(ℙ¹_ℚ) ≃+ ℤ`
  A two-chart model of `ℙ¹_ℚ`, and a proof that its first Chow group is `ℤ`.
  The model is `Div(𝔸¹_ℚ) ⊕ ℤ`; it is not the scheme `ℙ¹`.
  The degree is residue-weighted on the affine chart and carries weight one at the point at infinity.

  Scope: codimension one throughout. Pullback is defined for injective ring homomorphisms
  of Dedekind domains, where torsion-freeness gives flatness. Pushforward is defined for
  finite extensions only. Nothing here covers `CHⁱ` for `i > 1`.

  1. `p1OrdInfty f`: for `f = p / q ∈ ℚ(t)ˣ`, `q.natDeg - p.natDeg` (the `(t⁻¹)`-adic valuation,
     independent of `p1Degree`).
  2. `p1PrincipalDivisor f`: `(dedekindPrincipalDivisor (Polynomial ℚ) f _, p1OrdInfty f)`.
  3. `p1Degree D`: residue-weighted degree `∑ᶠ v, D_aff(v) * deg(v) + D_∞` (weight `1` at `∞`).
  4. `p1ChowGroupEquivInt : P1ChowGroup ≃+ ℤ`, using `weilChowGroup_subsingleton_of_pid (Polynomial ℚ)`
     and `p1Degree (p1PrincipalDivisor f) = 0`.
-/

@[expose] public section

namespace PMP3

open IsDedekindDomain AlgebraicGeometry

/-- Two-chart model of divisors on `ℙ¹_ℚ`: a codimension-1 cycle on `𝔸¹_ℚ = Spec ℚ[t]`
    together with an integer multiplicity at `∞`. -/
abbrev P1Divisor := CodimOneCycle (Polynomial ℚ) × ℤ

/-- Order of vanishing of `f ∈ ℚ(t)ˣ` at `∞` (the `(t⁻¹)`-adic valuation):
    for `f = p / q` with `p, q ≠ 0`, `ord_∞(f) = deg(q) - deg(p)`. -/
noncomputable def p1OrdInfty (f : (FractionRing (Polynomial ℚ))ˣ) : ℤ :=
  let n : Polynomial ℚ := Classical.choose (IsFractionRing.div_surjective (A := Polynomial ℚ) (f : FractionRing (Polynomial ℚ)))
  let d : Polynomial ℚ := Classical.choose (Classical.choose_spec (IsFractionRing.div_surjective (A := Polynomial ℚ) (f : FractionRing (Polynomial ℚ))))
  (d.natDegree : ℤ) - (n.natDegree : ℤ)

/-- Well-definedness of `p1OrdInfty`: for any `n, d : Polynomial ℚ` with `n ≠ 0`, `d ≠ 0`
    and `(f : FractionRing (Polynomial ℚ)) = algebraMap _ _ n / algebraMap _ _ d`,
    `p1OrdInfty f = d.natDegree - n.natDegree`. -/
theorem p1OrdInfty_eq_sub (f : (FractionRing (Polynomial ℚ))ˣ)
    {n d : Polynomial ℚ} (hn : n ≠ 0) (hd : d ≠ 0)
    (hnd : (f : FractionRing (Polynomial ℚ)) =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) n /
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) d) :
    p1OrdInfty f = (d.natDegree : ℤ) - (n.natDegree : ℤ) := by
  let h := IsFractionRing.div_surjective (A := Polynomial ℚ) (f : FractionRing (Polynomial ℚ))
  let n' : Polynomial ℚ := Classical.choose h
  let d' : Polynomial ℚ := Classical.choose (Classical.choose_spec h)
  have hd'_mem : d' ∈ nonZeroDivisors (Polynomial ℚ) :=
    (Classical.choose_spec (Classical.choose_spec h)).1
  have hnd' : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) n' /
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) d' =
      (f : FractionRing (Polynomial ℚ)) :=
    (Classical.choose_spec (Classical.choose_spec h)).2
  have hd' : d' ≠ 0 := nonZeroDivisors.ne_zero hd'_mem
  have hn' : n' ≠ 0 := by
    intro hn'0
    apply f.ne_zero
    rw [← hnd', hn'0, map_zero, zero_div]
  have hcross : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (n * d') =
      algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) (n' * d) := by
    have hd_nz : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) d ≠ 0 := by simp [hd]
    have hd'_nz : algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) d' ≠ 0 := by simp [hd']
    rw [map_mul, map_mul]
    have heq := hnd.symm.trans hnd'.symm
    field_simp [hd_nz, hd'_nz] at heq
    rw [heq, mul_comm]
  have hpoly : n * d' = n' * d :=
    IsFractionRing.injective (Polynomial ℚ) (FractionRing (Polynomial ℚ)) hcross
  have hdeg : n.natDegree + d'.natDegree = n'.natDegree + d.natDegree := by
    rw [← Polynomial.natDegree_mul hn hd', ← Polynomial.natDegree_mul hn' hd, hpoly]
  change (d'.natDegree : ℤ) - (n'.natDegree : ℤ) = (d.natDegree : ℤ) - (n.natDegree : ℤ)
  omega

/-- Residue degree of a height-1 prime `v : HeightOneSpectrum (Polynomial ℚ)` over `ℚ`,
    equal to `Module.finrank ℚ (Polynomial ℚ ⧸ v.asIdeal)`. -/
noncomputable def p1ResidueDegree (v : HeightOneSpectrum (Polynomial ℚ)) : ℤ :=
  Module.finrank ℚ (Polynomial ℚ ⧸ v.asIdeal)

/-- For `v.asIdeal = Ideal.span {p}` with `p ≠ 0`, `p1ResidueDegree v = p.natDegree`. -/
theorem p1ResidueDegree_span_singleton (v : HeightOneSpectrum (Polynomial ℚ))
    {p : Polynomial ℚ} (hp : p ≠ 0) (hv : v.asIdeal = Ideal.span {p}) :
    p1ResidueDegree v = p.natDegree := by
  simp only [p1ResidueDegree]
  rw [hv]
  exact congr_arg (Nat.cast : ℕ → ℤ)
    ((AdjoinRoot.powerBasis hp).finrank.trans (AdjoinRoot.powerBasis_dim hp))

/-- **Existence Witness on `𝔸¹_ℚ`:** Every codimension-1 cycle on `Spec ℚ[t]` is the
    principal divisor of some `g ∈ ℚ(t)ˣ`. -/
theorem a1_codimOne_exists_principal (D : CodimOneCycle (Polynomial ℚ)) :
    ∃ g : (FractionRing (Polynomial ℚ))ˣ,
      ∀ v : HeightOneSpectrum (Polynomial ℚ),
        D.1 ⟨v.asIdeal, v.isPrime⟩ = dedekindOrderAt v g := by
  have hsub : Subsingleton (WeilChowGroup (Polynomial ℚ)) :=
    weilChowGroup_subsingleton_of_pid (Polynomial ℚ)
  have hzero : (QuotientAddGroup.mk D : WeilChowGroup (Polynomial ℚ)) = 0 :=
    Subsingleton.elim _ _
  have hmem : D ∈ weilRationallyEquivalentToZero (Polynomial ℚ) :=
    (QuotientAddGroup.eq_zero_iff _).mp hzero
  have hker : codimOneToClassGroup (Polynomial ℚ) D = 0 := by
    rw [weilRationallyEquivalentToZero_eq_ker] at hmem
    exact hmem
  -- Extract `g` from `hker : codimOneToClassGroup (Polynomial ℚ) D = 0`
  have hsupp : (Function.support (D.1 : Spec (.of (Polynomial ℚ)) → ℤ)).Finite := by
    have hloc := D.1.supportLocallyFiniteWithinDomain'
    choose U hU_nhds hU_fin using hloc
    obtain ⟨s, hs⟩ := CompactSpace.isCompact_univ.elim_nhds_subcover
      (fun x => U x trivial) (fun x _ => hU_nhds x trivial)
    have hsub : Function.support (D.1 : Spec (.of (Polynomial ℚ)) → ℤ) ⊆
        ⋃ x ∈ s, (U x trivial ∩ Function.support (D.1 : Spec (.of (Polynomial ℚ)) → ℤ)) := by
      intro y hy
      obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
      exact Set.mem_iUnion₂.mpr ⟨x, hx, hyU, hy⟩
    exact (s.finite_toSet.biUnion fun x _ => hU_fin x trivial).subset hsub
  have hfin_v : (Function.support fun v : HeightOneSpectrum (Polynomial ℚ) =>
      D.1 ⟨v.asIdeal, v.isPrime⟩).Finite := by
    refine hsupp.preimage (f := fun v : HeightOneSpectrum (Polynomial ℚ) =>
      (⟨v.asIdeal, v.isPrime⟩ : Spec (.of (Polynomial ℚ)))) ?_
    intro v₁ _ v₂ _ hv
    cases v₁; cases v₂
    simp only [PrimeSpectrum.mk.injEq] at hv
    congr 1
  let I : (FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ)))ˣ :=
    ∏ᶠ v : HeightOneSpectrum (Polynomial ℚ),
      (FractionalIdeal.mk0 (FractionRing (Polynomial ℚ))
        ⟨v.asIdeal, mem_nonZeroDivisors_iff_ne_zero.mpr v.ne_bot⟩) ^
        (D.1 ⟨v.asIdeal, v.isPrime⟩)
  have hI_mk : ClassGroup.mk (FractionRing (Polynomial ℚ)) I = 1 := by
    have h0 : Additive.toMul (codimOneToClassGroup (Polynomial ℚ) D) = 1 := by
      rw [hker]; rfl
    rw [← h0]
    simp only [codimOneToClassGroup, AddMonoidHom.coe_mk, ZeroHom.coe_mk,
      codimOneToClassGroupFun, I]
    rw [map_finprod]
    · simp only [map_zpow, heightOneClass, ClassGroup.mk_mk0]
      have h_prod_eq : ∏ᶠ v : HeightOneSpectrum (Polynomial ℚ),
          ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩ ^
            D.1 { asIdeal := v.asIdeal, isPrime := v.isPrime } =
          Additive.toMul (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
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
    exact I.ne_zero (by ext x; rw [← FractionalIdeal.mem_coeToSubmodule, hk]; simp)
  let g : (FractionRing (Polynomial ℚ))ˣ := Units.mk0 k hk_ne
  refine ⟨g, fun v => ?_⟩
  obtain ⟨n, d, hd_mem, hnd⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ) k
  have hn : n ≠ 0 := by
    intro hn0
    apply hk_ne
    rw [← hnd, hn0, map_zero, zero_div]
  have hmk : (g : FractionRing (Polynomial ℚ)) = IsLocalization.mk' (FractionRing (Polynomial ℚ)) n ⟨d, hd_mem⟩ := by
    rw [IsFractionRing.mk'_eq_div]
    exact hnd.symm
  have hI_span : (I : FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))) =
      FractionalIdeal.spanSingleton (nonZeroDivisors (Polynomial ℚ)) k := by
    ext x
    rw [← FractionalIdeal.mem_coeToSubmodule, hk]
    rfl
  have h_eq : (∏ᶠ w : HeightOneSpectrum (Polynomial ℚ),
      (w.asIdeal : FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))) ^
        (D.1 ⟨w.asIdeal, w.isPrime⟩)) =
      ∏ᶠ w : HeightOneSpectrum (Polynomial ℚ),
      (w.asIdeal : FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))) ^
        (dedekindOrderAt w g) := by
    have hI_coe : (I : FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))) =
        ∏ᶠ w : HeightOneSpectrum (Polynomial ℚ),
          (w.asIdeal : FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))) ^
            (D.1 ⟨w.asIdeal, w.isPrime⟩) := by
      simp only [I]
      change (Units.coeHom (FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ)))) _ = _
      rw [map_finprod]
      · simp only [map_zpow, Units.coeHom_apply]; rfl
      · exact hfin_v.subset (fun w hw h0 => hw (by simp [h0]))
    rw [← hI_coe, hI_span]
    have hprin := FractionalIdeal.finprod_heightOneSpectrum_factorization_principal_fraction
      (K := FractionRing (Polynomial ℚ)) hn ⟨d, hd_mem⟩
    rw [← (show (g : FractionRing (Polynomial ℚ)) = k from rfl), hmk, ← hprin]
    simp_rw [dedekindOrderAt_mk' _ hn ⟨d, hd_mem⟩ g hmk]
  have h_count := congr_arg (FractionalIdeal.count (FractionRing (Polynomial ℚ)) v) h_eq
  have h1 : ∀ᶠ w : HeightOneSpectrum (Polynomial ℚ) in Filter.cofinite,
      D.1 ⟨w.asIdeal, w.isPrime⟩ = 0 :=
    Filter.eventually_cofinite.mpr hfin_v
  have h2 : ∀ᶠ w : HeightOneSpectrum (Polynomial ℚ) in Filter.cofinite,
      dedekindOrderAt w g = 0 := by
    have haJ : (I : FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))) =
        FractionalIdeal.spanSingleton (nonZeroDivisors (Polynomial ℚ))
          ((algebraMap (Polynomial ℚ) (FractionRing (Polynomial ℚ)) d)⁻¹) *
          ↑(Ideal.span {n} : Ideal (Polynomial ℚ)) := by
      rw [hI_span, ← hnd, div_eq_inv_mul, map_mul, FractionalIdeal.coeIdeal_span_singleton]
    have hfin' := FractionalIdeal.finite_factors'
      (I := (I : FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))))
      I.ne_zero haJ
    refine hfin'.mono fun w hw => ?_
    rw [dedekindOrderAt_mk' w hn ⟨d, hd_mem⟩ g hmk]
    exact hw
  rw [FractionalIdeal.count_finprod (FractionRing (Polynomial ℚ)) v (fun w => D.1 ⟨w.asIdeal, w.isPrime⟩) h1,
    FractionalIdeal.count_finprod (FractionRing (Polynomial ℚ)) v (fun w => dedekindOrderAt w g) h2] at h_count
  exact h_count

/-- Residue-weighted degree of a divisor `D = (D_aff, d_∞)` in the `ℙ¹_ℚ` model:
    `∑ᶠ v : HeightOneSpectrum (Polynomial ℚ), D_aff(v) * [κ(v) : ℚ] + d_∞`.
    (Weight at `∞` is `1` since `κ(∞) = ℚ`.) -/
noncomputable def p1DegreeFun (D : P1Divisor) : ℤ :=
  (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
    D.1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) + D.2

/-- `p1DegreeFun` as an `AddMonoidHom`. -/
noncomputable def p1Degree : P1Divisor →+ ℤ where
  toFun := p1DegreeFun
  map_zero' := by
    simp only [p1DegreeFun, Prod.snd_zero, add_zero]
    convert finsum_zero with v
    change (0 : ℤ) * p1ResidueDegree v = 0
    exact zero_mul _
  map_add' D₁ D₂ := by
    have hfin : ∀ D : P1Divisor,
        (Function.support fun v : HeightOneSpectrum (Polynomial ℚ) =>
          D.1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v).Finite := by
      intro D
      have hsupp : (Function.support (D.1.1 : Spec (.of (Polynomial ℚ)) → ℤ)).Finite := by
        have hloc := D.1.1.supportLocallyFiniteWithinDomain'
        choose U hU_nhds hU_fin using hloc
        obtain ⟨s, hs⟩ := CompactSpace.isCompact_univ.elim_nhds_subcover
          (fun x => U x trivial) (fun x _ => hU_nhds x trivial)
        have hsub : Function.support (D.1.1 : Spec (.of (Polynomial ℚ)) → ℤ) ⊆
            ⋃ x ∈ s, (U x trivial ∩ Function.support (D.1.1 : Spec (.of (Polynomial ℚ)) → ℤ)) := by
          intro y hy
          obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
          exact Set.mem_iUnion₂.mpr ⟨x, hx, hyU, hy⟩
        exact (s.finite_toSet.biUnion fun x _ => hU_fin x trivial).subset hsub
      refine (hsupp.preimage (f := fun v : HeightOneSpectrum (Polynomial ℚ) =>
        (⟨v.asIdeal, v.isPrime⟩ : Spec (.of (Polynomial ℚ)))) (fun v₁ _ v₂ _ hv => by
          cases v₁; cases v₂; simp only [PrimeSpectrum.mk.injEq] at hv; congr 1)).subset ?_
      intro v hv h0
      apply hv
      simp only [Function.mem_support, ne_eq] at h0 ⊢
      rw [h0, zero_mul]
    simp only [p1DegreeFun, Prod.fst_add, Prod.snd_add]
    have h_eq : (fun v : HeightOneSpectrum (Polynomial ℚ) =>
        (D₁.1 + D₂.1).1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) =
        (fun v : HeightOneSpectrum (Polynomial ℚ) =>
          D₁.1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v +
          D₂.1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) := by
      ext v
      change (D₁.1.1 ⟨v.asIdeal, v.isPrime⟩ + D₂.1.1 ⟨v.asIdeal, v.isPrime⟩) *
        p1ResidueDegree v = _
      exact add_mul _ _ _
    rw [h_eq, finsum_add_distrib (hfin D₁) (hfin D₂)]
    ring

/-- Surjectivity of `p1Degree`: `(0, n)` has degree `n`. -/
theorem p1Degree_surjective : Function.Surjective p1Degree := by
  intro n
  refine ⟨(0, n), ?_⟩
  simp only [p1Degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, p1DegreeFun]
  have h0 : (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
      (0 : CodimOneCycle (Polynomial ℚ)).1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) = 0 := by
    convert finsum_zero with v
    change (0 : ℤ) * p1ResidueDegree v = 0
    exact zero_mul _
  rw [h0, zero_add]

/-- Principal divisor of `f ∈ ℚ(t)ˣ` in the `ℙ¹_ℚ` model:
    `(div_{𝔸¹}(f), p1OrdInfty f)`. -/
noncomputable def p1PrincipalDivisor (f : (FractionRing (Polynomial ℚ))ˣ)
    (hfin : (Function.support (dedekindOrderAtPoint f)).Finite) : P1Divisor :=
  (⟨dedekindPrincipalDivisor (Polynomial ℚ) f hfin, fun x hx => by
    simp only [dedekindPrincipalDivisor] at hx
    change dedekindOrderAtPoint f x ≠ 0 at hx
    by_contra hbot
    exact hx (by simp [dedekindOrderAtPoint, hbot])⟩,
   p1OrdInfty f)

/-- Subgroup of `P1Divisor` generated by principal divisors `p1PrincipalDivisor f hfin`. -/
noncomputable def p1RationallyEquivalentToZero : AddSubgroup P1Divisor :=
  AddSubgroup.closure
    { D | ∃ (f : (FractionRing (Polynomial ℚ))ˣ)
      (hfin : (Function.support (dedekindOrderAtPoint f)).Finite),
      D = p1PrincipalDivisor f hfin }

/-- The Chow group `CH¹(ℙ¹_ℚ)` of the two-chart model. -/
abbrev P1ChowGroup := P1Divisor ⧸ p1RationallyEquivalentToZero

/-- For any nonzero `p : Polynomial ℚ`, the residue-weighted sum of prime exponents of `(p)`
    equals `p.natDegree`. -/
theorem poly_weighted_count_eq_natDegree (p : Polynomial ℚ) (hp : p ≠ 0) :
    (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
      ((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {p} : Ideal (Polynomial ℚ))).factors : ℤ) *
        p1ResidueDegree v) = p.natDegree := by
  induction p using UniqueFactorizationMonoid.induction_on_prime with
  | h₁ => exact absurd rfl hp
  | h₂ u hu =>
    have htop : (Ideal.span {(u : Polynomial ℚ)} : Ideal (Polynomial ℚ)) = ⊤ :=
      Ideal.span_singleton_eq_top.mpr hu
    have hdeg : u.natDegree = 0 := Polynomial.natDegree_eq_zero_of_isUnit hu
    rw [htop, ← Ideal.one_eq_top, Associates.mk_one, Associates.factors_one]
    have h0 : ∀ p : Associates (Ideal (Polynomial ℚ)), p.count 0 = 0 := fun _ => by
      simp only [Associates.count]; split_ifs <;> rfl
    simp [hdeg, h0]
  | h₃ r q hr hq ih =>
    have hq_ne : q ≠ 0 := hq.ne_zero
    have hqr : q * r ≠ 0 := mul_ne_zero hq_ne hr
    have ih_r := ih hr
    have hspan : (Ideal.span {q * r} : Ideal (Polynomial ℚ)) =
        Ideal.span {q} * Ideal.span {r} := (Ideal.span_singleton_mul_span_singleton q r).symm
    have hq_ideal_ne : (Ideal.span {q} : Ideal (Polynomial ℚ)) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr hq_ne
    have hr_ideal_ne : (Ideal.span {r} : Ideal (Polynomial ℚ)) ≠ ⊥ :=
      Ideal.span_singleton_eq_bot.not.mpr hr
    have hq_prime : (Ideal.span {q} : Ideal (Polynomial ℚ)).IsPrime :=
      Ideal.span_singleton_prime hq_ne |>.mpr hq
    let v₀ : HeightOneSpectrum (Polynomial ℚ) := ⟨Ideal.span {q}, hq_prime, hq_ideal_ne⟩
    classical
    have hv₀_count : ∀ v : HeightOneSpectrum (Polynomial ℚ),
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {q} : Ideal (Polynomial ℚ))).factors : ℤ) =
          if v = v₀ then 1 else 0 := by
      intro v
      by_cases hv : v = v₀
      · subst hv
        have h1 : (Associates.mk v₀.asIdeal).count (Associates.mk v₀.asIdeal).factors = 1 :=
          Associates.count_self
            (Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime hq_ideal_ne hq_prime).irreducible)
        simp [v₀, h1]
      · have hne_mk : Associates.mk v.asIdeal ≠ Associates.mk v₀.asIdeal := by
          intro hmk
          apply hv
          ext1
          have hassoc : Associated v.asIdeal v₀.asIdeal := Associates.mk_eq_mk_iff_associated.mp hmk
          obtain ⟨u, hu⟩ := hassoc
          have hu1 : (u : Ideal (Polynomial ℚ)) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
          simpa [hu1] using hu
        have h0 : (Associates.mk v.asIdeal).count (Associates.mk v₀.asIdeal).factors = 0 := by
          by_contra hne0
          have hdvd : Associates.mk v.asIdeal ∣ Associates.mk v₀.asIdeal :=
            Associates.mk_dvd_mk.mpr ((Associates.count_ne_zero_iff_dvd hq_ideal_ne
              (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible).mp hne0)
          apply hne_mk
          exact ((Associates.irreducible_mk.mpr
            (Ideal.prime_of_isPrime hq_ideal_ne hq_prime).irreducible).dvd_iff.mp hdvd).elim
            (fun h => absurd h (Associates.irreducible_mk.mpr
              (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible).not_isUnit)
            (fun h => by
              obtain ⟨u, hu⟩ := h
              rw [Subsingleton.elim u 1, Units.val_one, mul_one] at hu
              exact hu.symm)
        simp [hv, v₀, h0]
    have hq_sum : (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {q} : Ideal (Polynomial ℚ))).factors : ℤ) *
          p1ResidueDegree v) = q.natDegree := by
      have h_eq : (fun v : HeightOneSpectrum (Polynomial ℚ) =>
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {q} : Ideal (Polynomial ℚ))).factors : ℤ) *
            p1ResidueDegree v) =
          (fun v : HeightOneSpectrum (Polynomial ℚ) =>
            if v = v₀ then p1ResidueDegree v₀ else 0) := by
        ext v
        rw [hv₀_count v]
        split_ifs with hv <;> simp [hv]
      rw [h_eq, finsum_eq_single _ v₀ (fun v hv => by simp [hv])]
      simp [p1ResidueDegree_span_singleton v₀ hq_ne rfl]
    -- Additivity of `count` on `Ideal.span {q} * Ideal.span {r}`
    have hcount_add : ∀ v : HeightOneSpectrum (Polynomial ℚ),
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {q * r} : Ideal (Polynomial ℚ))).factors : ℤ) =
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {q} : Ideal (Polynomial ℚ))).factors : ℤ) +
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {r} : Ideal (Polynomial ℚ))).factors : ℤ) := by
      intro v
      rw [hspan, ← Associates.mk_mul_mk,
        Associates.count_mul (Associates.mk_ne_zero.mpr hq_ideal_ne) (Associates.mk_ne_zero.mpr hr_ideal_ne)
          (Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime v.ne_bot v.isPrime).irreducible)]
      push_cast
      rfl
    have hfin_q : (Function.support fun v : HeightOneSpectrum (Polynomial ℚ) =>
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {q} : Ideal (Polynomial ℚ))).factors : ℤ) *
          p1ResidueDegree v).Finite :=
      (Set.finite_singleton v₀).subset (fun v hv => by
        simp only [Function.mem_support, ne_eq] at hv
        by_contra hne
        exact hv (by simp [hv₀_count v, show v ≠ v₀ from hne]))
    have hfin_r : (Function.support fun v : HeightOneSpectrum (Polynomial ℚ) =>
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {r} : Ideal (Polynomial ℚ))).factors : ℤ) *
          p1ResidueDegree v).Finite := by
      have hfr := FractionalIdeal.finite_factors
        (I := ((Ideal.span {r} : Ideal (Polynomial ℚ)) :
          FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))))
      refine (Filter.eventually_cofinite.mp hfr).subset (fun v hv => ?_)
      simp only [Function.mem_support, ne_eq] at hv ⊢
      intro h0
      apply hv
      have h0' : (Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {r} : Ideal (Polynomial ℚ))).factors = 0 := by
        rw [FractionalIdeal.count_coeIdeal (FractionRing (Polynomial ℚ)) v hr_ideal_ne] at h0
        exact Int.ofNat.inj h0
      simp [h0']
    have hsum_add : (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
        ((Associates.mk v.asIdeal).count
          (Associates.mk (Ideal.span {q * r} : Ideal (Polynomial ℚ))).factors : ℤ) *
          p1ResidueDegree v) =
        (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {q} : Ideal (Polynomial ℚ))).factors : ℤ) *
            p1ResidueDegree v) +
        (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {r} : Ideal (Polynomial ℚ))).factors : ℤ) *
            p1ResidueDegree v) := by
      have h_eq : (fun v : HeightOneSpectrum (Polynomial ℚ) =>
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {q * r} : Ideal (Polynomial ℚ))).factors : ℤ) *
            p1ResidueDegree v) =
          (fun v : HeightOneSpectrum (Polynomial ℚ) =>
            ((Associates.mk v.asIdeal).count
              (Associates.mk (Ideal.span {q} : Ideal (Polynomial ℚ))).factors : ℤ) *
              p1ResidueDegree v +
            ((Associates.mk v.asIdeal).count
              (Associates.mk (Ideal.span {r} : Ideal (Polynomial ℚ))).factors : ℤ) *
              p1ResidueDegree v) := by
        ext v
        rw [hcount_add v, add_mul]
      rw [h_eq, finsum_add_distrib hfin_q hfin_r]
    rw [hsum_add, hq_sum, ih_r, Polynomial.natDegree_mul hq_ne hr]
    push_cast
    ring

/-- **Crux Identity:** Every principal divisor on `ℙ¹_ℚ` has degree `0`:
    `p1OrdInfty f = -∑ᶠ v, dedekindOrderAt v f * p1ResidueDegree v`. -/
theorem p1Degree_p1PrincipalDivisor (f : (FractionRing (Polynomial ℚ))ˣ)
    (hfin : (Function.support (dedekindOrderAtPoint f)).Finite) :
    p1Degree (p1PrincipalDivisor f hfin) = 0 := by
  obtain ⟨n, d, hd_mem, hnd⟩ := IsFractionRing.div_surjective (A := Polynomial ℚ)
    (f : FractionRing (Polynomial ℚ))
  have hd : d ≠ 0 := nonZeroDivisors.ne_zero hd_mem
  have hn : n ≠ 0 := by
    intro hn0
    apply f.ne_zero
    rw [← hnd, hn0, map_zero, zero_div]
  have hmk : (f : FractionRing (Polynomial ℚ)) =
      IsLocalization.mk' (FractionRing (Polynomial ℚ)) n ⟨d, hd_mem⟩ := by
    rw [IsFractionRing.mk'_eq_div]
    exact hnd.symm
  have hord : p1OrdInfty f = (d.natDegree : ℤ) - (n.natDegree : ℤ) :=
    p1OrdInfty_eq_sub f hn hd hnd.symm
  have hfin_n : (Function.support fun v : HeightOneSpectrum (Polynomial ℚ) =>
      ((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {n} : Ideal (Polynomial ℚ))).factors : ℤ) *
        p1ResidueDegree v).Finite := by
    have hfn := FractionalIdeal.finite_factors
      (I := ((Ideal.span {n} : Ideal (Polynomial ℚ)) :
        FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))))
    refine (Filter.eventually_cofinite.mp hfn).subset (fun v hv => ?_)
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0
    apply hv
    have h0' : (Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {n} : Ideal (Polynomial ℚ))).factors = 0 := by
      rw [FractionalIdeal.count_coeIdeal (FractionRing (Polynomial ℚ)) v
        (Ideal.span_singleton_eq_bot.not.mpr hn)] at h0
      exact Int.ofNat.inj h0
    simp [h0']
  have hfin_d : (Function.support fun v : HeightOneSpectrum (Polynomial ℚ) =>
      ((Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {d} : Ideal (Polynomial ℚ))).factors : ℤ) *
        p1ResidueDegree v).Finite := by
    have hfd := FractionalIdeal.finite_factors
      (I := ((Ideal.span {d} : Ideal (Polynomial ℚ)) :
        FractionalIdeal (nonZeroDivisors (Polynomial ℚ)) (FractionRing (Polynomial ℚ))))
    refine (Filter.eventually_cofinite.mp hfd).subset (fun v hv => ?_)
    simp only [Function.mem_support, ne_eq] at hv ⊢
    intro h0
    apply hv
    have h0' : (Associates.mk v.asIdeal).count
        (Associates.mk (Ideal.span {d} : Ideal (Polynomial ℚ))).factors = 0 := by
      rw [FractionalIdeal.count_coeIdeal (FractionRing (Polynomial ℚ)) v
        (Ideal.span_singleton_eq_bot.not.mpr hd)] at h0
      exact Int.ofNat.inj h0
    simp [h0']
  have haff : (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
      (p1PrincipalDivisor f hfin).1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) =
      (n.natDegree : ℤ) - (d.natDegree : ℤ) := by
    have h_eq : (fun v : HeightOneSpectrum (Polynomial ℚ) =>
        (p1PrincipalDivisor f hfin).1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) =
        (fun v : HeightOneSpectrum (Polynomial ℚ) =>
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {n} : Ideal (Polynomial ℚ))).factors : ℤ) *
            p1ResidueDegree v -
          ((Associates.mk v.asIdeal).count
            (Associates.mk (Ideal.span {d} : Ideal (Polynomial ℚ))).factors : ℤ) *
            p1ResidueDegree v) := by
      ext v
      change dedekindOrderAtPoint f ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v = _
      simp only [dedekindOrderAtPoint, dif_pos v.ne_bot,
        dedekindOrderAt_mk' v hn ⟨d, hd_mem⟩ f hmk, sub_mul]
    rw [h_eq, finsum_sub_distrib hfin_n hfin_d,
      poly_weighted_count_eq_natDegree n hn, poly_weighted_count_eq_natDegree d hd]
  simp only [p1Degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, p1DegreeFun]
  rw [haff, show (p1PrincipalDivisor f hfin).2 = p1OrdInfty f from rfl, hord]
  ring

/-- Forward inclusion: `p1RationallyEquivalentToZero ≤ p1Degree.ker`. -/
theorem p1RationallyEquivalentToZero_le_ker :
    p1RationallyEquivalentToZero ≤ p1Degree.ker := by
  rw [p1RationallyEquivalentToZero, AddSubgroup.closure_le]
  rintro D ⟨f, hfin, rfl⟩
  exact p1Degree_p1PrincipalDivisor f hfin

/-- Reverse inclusion: `p1Degree.ker ≤ p1RationallyEquivalentToZero` via
    `a1_codimOne_exists_principal` + `p1Degree_p1PrincipalDivisor`. -/
theorem ker_le_p1RationallyEquivalentToZero :
    p1Degree.ker ≤ p1RationallyEquivalentToZero := by
  intro D hD
  rw [AddMonoidHom.mem_ker] at hD
  obtain ⟨g, hg⟩ := a1_codimOne_exists_principal D.1
  have hfin : (Function.support (dedekindOrderAtPoint g)).Finite := by
    have hsupp : (Function.support (D.1.1 : Spec (.of (Polynomial ℚ)) → ℤ)).Finite := by
      have hloc := D.1.1.supportLocallyFiniteWithinDomain'
      choose U hU_nhds hU_fin using hloc
      obtain ⟨s, hs⟩ := CompactSpace.isCompact_univ.elim_nhds_subcover
        (fun x => U x trivial) (fun x _ => hU_nhds x trivial)
      have hsub : Function.support (D.1.1 : Spec (.of (Polynomial ℚ)) → ℤ) ⊆
          ⋃ x ∈ s, (U x trivial ∩ Function.support (D.1.1 : Spec (.of (Polynomial ℚ)) → ℤ)) := by
        intro y hy
        obtain ⟨x, hx, hyU⟩ := Set.mem_iUnion₂.mp (hs.2 (Set.mem_univ y))
        exact Set.mem_iUnion₂.mpr ⟨x, hx, hyU, hy⟩
      exact (s.finite_toSet.biUnion fun x _ => hU_fin x trivial).subset hsub
    refine hsupp.subset fun ⟨P, hP⟩ hx => ?_
    change dedekindOrderAtPoint g ⟨P, hP⟩ ≠ 0 at hx
    have hne : P ≠ ⊥ := by
      intro hbot
      subst hbot
      exact hx (by simp [dedekindOrderAtPoint])
    simp only [dedekindOrderAtPoint, dif_pos hne] at hx
    change D.1.1 ⟨P, hP⟩ ≠ 0
    rw [hg ⟨P, hP, hne⟩]
    exact hx
  have hD_eq : D = p1PrincipalDivisor g hfin := by
    ext ⟨P, hP⟩
    · by_cases hbot : P = ⊥
      · subst hbot
        have h0 : D.1.1 ⟨⊥, hP⟩ = 0 := by
          by_contra hne
          exact D.1.2 hne rfl
        change D.1.1 ⟨⊥, hP⟩ = dedekindOrderAtPoint g ⟨⊥, hP⟩
        simp [h0, dedekindOrderAtPoint]
      · change D.1.1 ⟨P, hP⟩ = dedekindOrderAtPoint g ⟨P, hP⟩
        simp [dedekindOrderAtPoint, hbot, hg ⟨P, hP, hbot⟩]
    · have h0 := p1Degree_p1PrincipalDivisor g hfin
      have haff : (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
          D.1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) =
          (∑ᶠ v : HeightOneSpectrum (Polynomial ℚ),
            (p1PrincipalDivisor g hfin).1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v) := by
        congr 1; ext v
        change D.1.1 ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v =
          dedekindOrderAtPoint g ⟨v.asIdeal, v.isPrime⟩ * p1ResidueDegree v
        simp only [dedekindOrderAtPoint, dif_pos v.ne_bot, hg v]
      simp only [p1Degree, AddMonoidHom.coe_mk, ZeroHom.coe_mk, p1DegreeFun] at hD h0
      linarith
  rw [hD_eq]
  exact AddSubgroup.subset_closure ⟨g, hfin, rfl⟩

/-- **Main Theorem (Two-Chart `ℙ¹_ℚ` Chow Group):** `P1ChowGroup ≃+ ℤ`. -/
noncomputable def p1ChowGroupEquivInt : P1ChowGroup ≃+ ℤ :=
  (QuotientAddGroup.quotientAddEquivOfEq
    (le_antisymm p1RationallyEquivalentToZero_le_ker ker_le_p1RationallyEquivalentToZero)).trans
    (QuotientAddGroup.quotientKerEquivOfSurjective p1Degree p1Degree_surjective)

end PMP3
