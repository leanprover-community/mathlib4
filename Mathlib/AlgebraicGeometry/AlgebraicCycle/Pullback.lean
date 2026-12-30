module

public import Mathlib.AlgebraicGeometry.AlgebraicCycle.ClassGroupIso
public import Mathlib.RingTheory.ClassGroup.ExtendedHom
public import Mathlib.RingTheory.DedekindDomain.Factorization

/-!
# Flat Pullback on Codimension-1 Chow Groups of Dedekind Domains

For an injective ring homomorphism `f : R →+* S` between Dedekind domains, `S` is
torsion-free over `R` and hence flat (since Dedekind domains are Prüfer).
Thus `Spec f : Spec S → Spec R` induces a contravariant flat pullback
`weilChowGroupPullback f hf : WeilChowGroup R →+ WeilChowGroup S`.

On codimension-1 cycles, flat pullback sends `[P]` to `∑ Q, e(Q/P) • [Q]`
(ramification index only, without residue degree `f(Q/P)`), matching ideal
extension `I ↦ I · S` on `ClassGroup` under `weilChowGroupEquivClassGroup`.

Scope: codimension one throughout. Pullback is defined for injective ring homomorphisms
of Dedekind domains, where torsion-freeness gives flatness. Pushforward is defined for
finite extensions only. Nothing here covers `CHⁱ` for `i > 1`.
-/

@[expose] public section

namespace PMP3

open IsDedekindDomain AlgebraicGeometry

section Pullback

variable {R S : Type*} [CommRing R] [IsDedekindDomain R]
  [CommRing S] [IsDedekindDomain S]

/-- Ramification index `e(w / v)` of a height-1 prime `w` of `S` over a height-1 prime `v`
of `R` along `f : R →+* S`, defined as the multiplicity of `w.asIdeal` in `Ideal.map f v.asIdeal`. -/
noncomputable def ramificationCount (f : R →+* S)
    (v : HeightOneSpectrum R) (w : HeightOneSpectrum S) : ℕ :=
  (Associates.mk w.asIdeal).count (Associates.mk (Ideal.map f v.asIdeal)).factors

/-- If `ramificationCount f v w ≠ 0`, then `v.asIdeal = Ideal.comap f w.asIdeal`. -/
lemma eq_comap_of_ramificationCount_ne_zero (f : R →+* S) (hf : Function.Injective f)
    (v : HeightOneSpectrum R) (w : HeightOneSpectrum S)
    (h : ramificationCount f v w ≠ 0) :
    v.asIdeal = Ideal.comap f w.asIdeal := by
  have hmap_ne : Ideal.map f v.asIdeal ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hfx : f x ∈ Ideal.map f v.asIdeal := Ideal.mem_map_of_mem f hx_mem
    rw [hbot, Ideal.mem_bot] at hfx
    exact hx_ne (hf (hfx.trans f.map_zero.symm))
  have hdvd : w.asIdeal ∣ Ideal.map f v.asIdeal :=
    (Associates.count_ne_zero_iff_dvd hmap_ne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible).mp h
  have hle : Ideal.map f v.asIdeal ≤ w.asIdeal := Ideal.le_of_dvd hdvd
  have hle_comap : v.asIdeal ≤ Ideal.comap f w.asIdeal := Ideal.map_le_iff_le_comap.mp hle
  have hne_top : Ideal.comap f w.asIdeal ≠ ⊤ :=
    (w.isPrime.comap f).ne_top
  exact v.isMaximal.eq_of_le hne_top hle_comap

/-- The underlying function on `PrimeSpectrum S` for flat pullback of a codimension-1 cycle
`D : CodimOneCycle R` along an injective ring hom `f : R →+* S`.
At a height-1 prime `w` of `S`, if `Ideal.comap f w.asIdeal ≠ ⊥` (say `v`), the value is
`D v.asPrime * ramificationCount f v w`; otherwise `0`. -/
noncomputable def codimOnePullbackFun (f : R →+* S) (D : CodimOneCycle R)
    (y : PrimeSpectrum S) : ℤ :=
  if hy : y.asIdeal ≠ ⊥ then
    if hcomap : Ideal.comap f y.asIdeal ≠ ⊥ then
      let w : HeightOneSpectrum S := ⟨y.asIdeal, y.isPrime, hy⟩
      let v : HeightOneSpectrum R := ⟨Ideal.comap f y.asIdeal, y.isPrime.comap f, hcomap⟩
      D.1 ⟨v.asIdeal, v.isPrime⟩ * (ramificationCount f v w : ℤ)
    else 0
  else 0

lemma codimOnePullbackFun_supportLocallyFinite (f : R →+* S) (D : CodimOneCycle R) :
    ∀ y : PrimeSpectrum S, ∃ U ∈ nhds y,
      (U ∩ Function.support (codimOnePullbackFun f D)).Finite := by
  intro y
  obtain ⟨U, hU_nhds, hU_fin⟩ :=
    D.1.supportLocallyFiniteWithinDomain (PrimeSpectrum.comap f y) (Set.mem_univ _)
  refine ⟨PrimeSpectrum.comap f ⁻¹' U,
    (PrimeSpectrum.continuous_comap (f := f)).continuousAt.preimage_mem_nhds hU_nhds, ?_⟩
  have hsub : (PrimeSpectrum.comap f ⁻¹' U) ∩ Function.support (codimOnePullbackFun f D) ⊆
      ⋃ v ∈ U ∩ Function.support D.1,
        {z : PrimeSpectrum S | PrimeSpectrum.comap f z = v ∧
          z ∈ Function.support (codimOnePullbackFun f D)} := by
    intro z ⟨hzU, hz_supp⟩
    rw [Function.mem_support] at hz_supp
    dsimp only [codimOnePullbackFun] at hz_supp
    split_ifs at hz_supp with hz_ne hcomap_ne
    · refine Set.mem_biUnion ⟨hzU, ?_⟩ ⟨rfl, ?_⟩
      · intro h0
        apply hz_supp
        rw [show (⟨Ideal.comap f z.asIdeal, z.isPrime.comap f⟩ : PrimeSpectrum R) =
          PrimeSpectrum.comap f z from rfl, h0, zero_mul]
      · simpa [codimOnePullbackFun, hz_ne, hcomap_ne] using hz_supp
    · exact absurd rfl hz_supp
    · exact absurd rfl hz_supp
  refine Set.Finite.subset (hU_fin.biUnion fun v _ => ?_) hsub
  by_cases hv_bot : v.asIdeal = ⊥
  · refine Set.Finite.subset Set.finite_empty ?_
    intro z ⟨hz_eq, hz_supp⟩
    rw [Function.mem_support] at hz_supp
    dsimp only [codimOnePullbackFun] at hz_supp
    split_ifs at hz_supp with hz_ne hcomap_ne
    · exact absurd (by simpa [← hz_eq] using hv_bot) hcomap_ne
    · exact absurd rfl hz_supp
    · exact absurd rfl hz_supp
  · let v' : HeightOneSpectrum R := ⟨v.asIdeal, v.isPrime, hv_bot⟩
    have hinj : Set.InjOn (fun z : PrimeSpectrum S => Associates.mk z.asIdeal)
        {z : PrimeSpectrum S | PrimeSpectrum.comap f z = v ∧
          z ∈ Function.support (codimOnePullbackFun f D)} := by
      intro z₁ _ z₂ _ hmk
      have hassoc : Associated z₁.asIdeal z₂.asIdeal := Associates.mk_eq_mk_iff_associated.mp hmk
      obtain ⟨u, hu⟩ := hassoc
      have hu1 : (u : Ideal S) = ⊤ := Ideal.isUnit_iff.mp u.isUnit
      ext1
      simpa [hu1] using hu
    let S_set : Set (Associates (Ideal S)) :=
      match (Associates.mk (Ideal.map f v'.asIdeal)).factors with
      | ⊤ => ∅
      | WithTop.some m => {a | ∃ h : Irreducible a, ⟨a, h⟩ ∈ m}
    have hS_fin : S_set.Finite := by
      cases hfac : (Associates.mk (Ideal.map f v'.asIdeal)).factors with
      | none => simp [S_set, hfac]
      | some m =>
        have hm : {a : Associates (Ideal S) | ∃ h : Irreducible a, ⟨a, h⟩ ∈ m} ⊆
            {a | a ∈ m.map Subtype.val} := by
          intro a ⟨h, ha⟩
          exact Multiset.mem_map.mpr ⟨⟨a, h⟩, ha, rfl⟩
        simpa [S_set, hfac] using (m.map Subtype.val).finite_toSet.subset hm
    refine Set.Finite.of_finite_image (Set.Finite.subset hS_fin ?_) hinj
    rintro _ ⟨z, ⟨hz_eq, hz_supp⟩, rfl⟩
    rw [Function.mem_support] at hz_supp
    dsimp only [codimOnePullbackFun] at hz_supp
    split_ifs at hz_supp with hz_ne hcomap_ne
    · have hcount_ne : (Associates.mk z.asIdeal).count
          (Associates.mk (Ideal.map f v'.asIdeal)).factors ≠ 0 := by
        intro h0
        apply hz_supp
        have hv_eq : Ideal.comap f z.asIdeal = v'.asIdeal :=
          congrArg PrimeSpectrum.asIdeal hz_eq
        have h0' : (Associates.mk z.asIdeal).count
            (Associates.mk (Ideal.map f (Ideal.comap f z.asIdeal))).factors = 0 := by
          rw [hv_eq]; exact h0
        dsimp only [ramificationCount]
        rw [h0', Nat.cast_zero, mul_zero]
      have hirr : Irreducible (Associates.mk z.asIdeal) :=
        Associates.irreducible_mk.mpr (Ideal.prime_of_isPrime hz_ne z.isPrime).irreducible
      cases hfac : (Associates.mk (Ideal.map f v'.asIdeal)).factors with
      | none =>
        exfalso
        apply hcount_ne
        simp only [Associates.count, hfac]
        split_ifs <;> rfl
      | some m =>
        simp only [S_set, hfac, Set.mem_setOf_eq]
        refine ⟨hirr, ?_⟩
        rw [Associates.count, dif_pos hirr, hfac] at hcount_ne
        exact Multiset.count_pos.mp (Nat.pos_of_ne_zero hcount_ne)
    · exact absurd rfl hz_supp
    · exact absurd rfl hz_supp

/-- Flat pullback on `CodimOneCycle` along a ring homomorphism `f : R →+* S`. -/
noncomputable def codimOnePullback (f : R →+* S) : CodimOneCycle R →+ CodimOneCycle S where
  toFun D :=
    ⟨⟨codimOnePullbackFun f D, fun _ _ => Set.mem_univ _, fun y _ => by
      obtain ⟨U, hU_nhds, hU_fin⟩ := codimOnePullbackFun_supportLocallyFinite f D y
      exact ⟨U, hU_nhds, hU_fin.subset (fun z hz => ⟨hz.1, hz.2⟩)⟩⟩,
    by
      intro y hy
      by_contra hbot
      apply hy
      change codimOnePullbackFun f D y = 0
      simp [codimOnePullbackFun, hbot]⟩
  map_zero' := by
    ext y
    change codimOnePullbackFun f 0 y = 0
    dsimp only [codimOnePullbackFun]
    split_ifs
    · exact zero_mul _
    · rfl
    · rfl
  map_add' D₁ D₂ := by
    ext y
    change codimOnePullbackFun f (D₁ + D₂) y =
      codimOnePullbackFun f D₁ y + codimOnePullbackFun f D₂ y
    dsimp only [codimOnePullbackFun]
    split_ifs with hy hcomap
    · exact add_mul _ _ _
    · rfl
    · rfl

/-- On a single height-1 prime `v` of `R`, `codimOnePullback f` evaluates at a height-1 prime
`w` of `S` to `ramificationCount f v w` if `v.asIdeal = Ideal.comap f w.asIdeal`, and `0`
otherwise. That is, `[P] ↦ ∑_Q e(Q/P) • [Q]` (ramification index only, no residue degree). -/
lemma codimOnePullback_apply_heightOne (f : R →+* S) (D : CodimOneCycle R)
    (w : HeightOneSpectrum S) :
    (codimOnePullback f D).1 ⟨w.asIdeal, w.isPrime⟩ =
      if hcomap : Ideal.comap f w.asIdeal ≠ ⊥ then
        D.1 ⟨Ideal.comap f w.asIdeal, w.isPrime.comap f⟩ *
          (ramificationCount f ⟨Ideal.comap f w.asIdeal, w.isPrime.comap f, hcomap⟩ w : ℤ)
      else 0 := by
  change codimOnePullbackFun f D ⟨w.asIdeal, w.isPrime⟩ = _
  dsimp only [codimOnePullbackFun]
  rw [dif_pos w.ne_bot]

/-- On a single height-1 prime `v` of `R`, `ClassGroup.map f hf` sends `[v]` to
`∑_w e(w / v) • [w]` in `Additive (ClassGroup S)`. -/
lemma classGroupMap_mk0_heightOne (f : R →+* S) (hf : Function.Injective f)
    (v : HeightOneSpectrum R) :
    Additive.ofMul (ClassGroup.map f hf (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) =
      ∑ᶠ w : HeightOneSpectrum S,
        (ramificationCount f v w : ℤ) •
          Additive.ofMul (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) := by
  have hmap_ne : Ideal.map f v.asIdeal ≠ ⊥ := by
    intro hbot
    obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
    have hfx : f x ∈ Ideal.map f v.asIdeal := Ideal.mem_map_of_mem f hx_mem
    rw [hbot, Ideal.mem_bot] at hfx
    exact hx_ne (hf (hfx.trans f.map_zero.symm))
  rw [ClassGroup.map_mk0 f hf ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩]
  have hfac := (Ideal.finprod_heightOneSpectrum_factorization
    (I := Ideal.map f v.asIdeal) hmap_ne).symm
  have hfin : (Function.mulSupport fun w : HeightOneSpectrum S =>
      (⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ : nonZeroDivisors (Ideal S)) ^
        ramificationCount f v w).Finite := by
    refine (Set.Finite.subset (Ideal.finite_factors hmap_ne) ?_)
    intro w hw
    rw [Function.mem_mulSupport] at hw
    have hne0 : ramificationCount f v w ≠ 0 := by
      intro h0; apply hw; simp [h0]
    exact (Associates.count_ne_zero_iff_dvd hmap_ne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible).mp hne0
  have hmk0 : ClassGroup.mk0 ⟨Ideal.map f v.asIdeal, mem_nonZeroDivisors_of_ne_zero hmap_ne⟩ =
      ∏ᶠ w : HeightOneSpectrum S,
        (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ^
          ramificationCount f v w := by
    have h_eq : (⟨Ideal.map f v.asIdeal, mem_nonZeroDivisors_of_ne_zero hmap_ne⟩ :
        nonZeroDivisors (Ideal S)) =
        ∏ᶠ w : HeightOneSpectrum S,
          (⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩ : nonZeroDivisors (Ideal S)) ^
            ramificationCount f v w := by
      ext1
      have h_mul : ∀ w : HeightOneSpectrum S,
          w.maxPowDividing (Ideal.map f v.asIdeal) = w.asIdeal ^ ramificationCount f v w := by
        intro w
        rw [HeightOneSpectrum.maxPowDividing,
          UniqueFactorizationMonoid.multiplicity_eq_count_normalizedFactors
            (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible,
          normalize_eq, ← Ideal.count_associates_factors_eq hmap_ne w.isPrime w.ne_bot]
        rfl
      change Ideal.map f v.asIdeal = (nonZeroDivisors (Ideal S)).subtype _
      rw [hfac, map_finprod _ hfin]
      exact finprod_congr h_mul
    rw [h_eq, map_finprod]
    · simp only [map_pow]
    · exact hfin
  rw [hmk0]
  -- Convert `Additive.ofMul (∏ᶠ w, ...)` to `∑ᶠ w, ...` via `finprod_eq_prod`
  have hfin_mk0 : (Function.mulSupport fun w : HeightOneSpectrum S =>
      (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) ^
        ramificationCount f v w).Finite := by
    refine Set.Finite.subset (Ideal.finite_factors hmap_ne) ?_
    intro w hw
    rw [Function.mem_mulSupport] at hw
    have hne0 : ramificationCount f v w ≠ 0 := by
      intro h0; apply hw; simp [h0]
    exact (Associates.count_ne_zero_iff_dvd hmap_ne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible).mp hne0
  rw [finprod_eq_prod_of_mulSupport_subset _ (s := hfin_mk0.toFinset)
    (fun _ hw => hfin_mk0.mem_toFinset.mpr hw)]
  have hsum : (∑ᶠ w : HeightOneSpectrum S, (ramificationCount f v w : ℤ) •
        Additive.ofMul (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) =
      ∑ w ∈ hfin_mk0.toFinset, (ramificationCount f v w : ℤ) •
        Additive.ofMul (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) :=
    finsum_eq_sum_of_support_subset _ (s := hfin_mk0.toFinset) (fun w hw => by
      rw [Function.mem_support] at hw
      rw [Finset.mem_coe, hfin_mk0.mem_toFinset, Function.mem_mulSupport]
      intro h0
      apply hw
      rw [natCast_zsmul, ← ofMul_pow, h0, ofMul_one])
  rw [hsum]
  simp only [ofMul_prod, ofMul_pow, natCast_zsmul]

/-- `codimOneToClassGroup` intertwines `codimOnePullback f` and `ClassGroup.map f hf`. -/
lemma codimOneToClassGroup_codimOnePullback (f : R →+* S) (hf : Function.Injective f)
    (D : CodimOneCycle R) :
    codimOneToClassGroup S (codimOnePullback f D) =
      Additive.ofMul (ClassGroup.map f hf (Additive.toMul (codimOneToClassGroup R D))) := by
  classical
  -- `PrimeSpectrum R` is compact, so `D.1.support` is finite.
  have hD_fin : (Function.support D.1).Finite := by
    choose U hU_nhds hU_fin using fun x : PrimeSpectrum R =>
      D.1.supportLocallyFiniteWithinDomain x (Set.mem_univ x)
    obtain ⟨t, ht⟩ := PrimeSpectrum.compactSpace.isCompact_univ.elim_nhds_subcover U
      (fun x _ => hU_nhds x)
    refine Set.Finite.subset (t.finite_toSet.biUnion fun x _ => hU_fin x) ?_
    intro z hz
    obtain ⟨x, hx, hzU⟩ := Set.mem_iUnion₂.mp (ht.2 (Set.mem_univ z))
    exact Set.mem_biUnion hx ⟨hzU, hz⟩
  have hR_fin : (Function.support fun v : HeightOneSpectrum R => D.1 ⟨v.asIdeal, v.isPrime⟩).Finite := by
    refine Set.Finite.of_finite_image (f := fun v : HeightOneSpectrum R => (⟨v.asIdeal, v.isPrime⟩ : PrimeSpectrum R))
      (hD_fin.subset ?_) (fun v₁ _ v₂ _ h => by ext1; exact congrArg PrimeSpectrum.asIdeal h)
    rintro _ ⟨v, hv, rfl⟩
    exact hv
  let S_R : Finset (HeightOneSpectrum R) := hR_fin.toFinset
  have hS_R_sub : (Function.support fun v : HeightOneSpectrum R =>
      D.1 ⟨v.asIdeal, v.isPrime⟩ •
        Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) ⊆ S_R := by
    intro v hv
    rw [Function.mem_support] at hv
    rw [Finset.mem_coe, hR_fin.mem_toFinset, Function.mem_support]
    intro h0; apply hv; rw [h0, zero_smul]
  have hLHS : codimOneToClassGroup R D =
      ∑ v ∈ S_R, D.1 ⟨v.asIdeal, v.isPrime⟩ •
        Additive.ofMul (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩) :=
    finsum_eq_sum_of_support_subset _ hS_R_sub
  -- Map `Additive.ofMul (ClassGroup.map f hf (Additive.toMul _))` over `S_R`
  have hmap_sum : Additive.ofMul (ClassGroup.map f hf (Additive.toMul (codimOneToClassGroup R D))) =
      ∑ v ∈ S_R, D.1 ⟨v.asIdeal, v.isPrime⟩ •
        Additive.ofMul (ClassGroup.map f hf
          (ClassGroup.mk0 ⟨v.asIdeal, mem_nonZeroDivisors_of_ne_zero v.ne_bot⟩)) := by
    rw [hLHS]
    simp only [toMul_sum, toMul_zsmul, map_prod, map_zpow, ofMul_prod, ofMul_zpow, toMul_ofMul]
  rw [hmap_sum]
  simp_rw [classGroupMap_mk0_heightOne f hf]
  -- For each `v ∈ S_R`, `ramificationCount f v w ≠ 0` has finite support `S_w v`
  have hw_fin : ∀ v : HeightOneSpectrum R,
      (Function.support fun w : HeightOneSpectrum S => ramificationCount f v w).Finite := by
    intro v
    have hmap_ne : Ideal.map f v.asIdeal ≠ ⊥ := by
      intro hbot
      obtain ⟨x, hx_mem, hx_ne⟩ := Submodule.exists_mem_ne_zero_of_ne_bot v.ne_bot
      have hfx : f x ∈ Ideal.map f v.asIdeal := Ideal.mem_map_of_mem f hx_mem
      rw [hbot, Ideal.mem_bot] at hfx
      exact hx_ne (hf (hfx.trans f.map_zero.symm))
    refine Set.Finite.subset (Ideal.finite_factors hmap_ne) ?_
    intro w hw
    rw [Function.mem_support] at hw
    exact (Associates.count_ne_zero_iff_dvd hmap_ne
      (Ideal.prime_of_isPrime w.ne_bot w.isPrime).irreducible).mp hw
  let S_w : HeightOneSpectrum R → Finset (HeightOneSpectrum S) := fun v => (hw_fin v).toFinset
  have hRHS_eq : (∑ v ∈ S_R, D.1 ⟨v.asIdeal, v.isPrime⟩ •
        ∑ᶠ w : HeightOneSpectrum S, (ramificationCount f v w : ℤ) •
          Additive.ofMul (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) =
      ∑ v ∈ S_R, ∑ w ∈ S_w v, (D.1 ⟨v.asIdeal, v.isPrime⟩ * (ramificationCount f v w : ℤ)) •
        Additive.ofMul (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) := by
    refine Finset.sum_congr rfl (fun v _ => ?_)
    have hw_sub : (Function.support fun w : HeightOneSpectrum S =>
        (ramificationCount f v w : ℤ) •
          Additive.ofMul (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩)) ⊆ S_w v := by
      intro w hw
      rw [Function.mem_support] at hw
      rw [Finset.mem_coe, (hw_fin v).mem_toFinset, Function.mem_support]
      intro h0; apply hw; rw [h0, Nat.cast_zero, zero_smul]
    rw [finsum_eq_sum_of_support_subset _ hw_sub, Finset.smul_sum]
    refine Finset.sum_congr rfl (fun w _ => ?_)
    rw [smul_smul]
  rw [hRHS_eq]
  -- Now compare with `codimOneToClassGroup S (codimOnePullback f D)`
  have hdisj : (S_R : Set (HeightOneSpectrum R)).PairwiseDisjoint S_w := by
    intro v₁ _ v₂ _ hne
    dsimp only [Function.onFun]
    rw [Finset.disjoint_left]
    intro w hw₁ hw₂
    apply hne
    rw [Finset.mem_coe] at *
    have h1 : ramificationCount f v₁ w ≠ 0 := by
      have := (hw_fin v₁).mem_toFinset.mp hw₁
      rw [Function.mem_support] at this
      intro h0; apply this; simp [h0]
    have h2 : ramificationCount f v₂ w ≠ 0 := by
      have := (hw_fin v₂).mem_toFinset.mp hw₂
      rw [Function.mem_support] at this
      intro h0; apply this; simp [h0]
    ext1
    exact (eq_comap_of_ramificationCount_ne_zero f hf v₁ w h1).trans
      (eq_comap_of_ramificationCount_ne_zero f hf v₂ w h2).symm
  have hLHS_sum : codimOneToClassGroup S (codimOnePullback f D) =
      ∑ w ∈ S_R.biUnion S_w, (codimOnePullback f D).1 ⟨w.asIdeal, w.isPrime⟩ •
        Additive.ofMul (ClassGroup.mk0 ⟨w.asIdeal, mem_nonZeroDivisors_of_ne_zero w.ne_bot⟩) := by
    refine finsum_eq_sum_of_support_subset _ (fun w hw => ?_)
    rw [Function.mem_support] at hw
    rw [codimOnePullback_apply_heightOne] at hw
    split_ifs at hw with hcomap
    · set v : HeightOneSpectrum R := ⟨Ideal.comap f w.asIdeal, w.isPrime.comap f, hcomap⟩
      have hv_supp : v ∈ S_R := by
        apply hR_fin.mem_toFinset.mpr
        rw [Function.mem_support]
        intro h0
        apply hw
        rw [h0, zero_mul, zero_smul]
      have hw_supp : w ∈ S_w v := by
        apply (hw_fin v).mem_toFinset.mpr
        rw [Function.mem_support]
        intro h0
        apply hw
        rw [h0, Nat.cast_zero, mul_zero, zero_smul]
      exact Finset.mem_biUnion.mpr ⟨v, hv_supp, hw_supp⟩
    · exact absurd (zero_smul _ _) hw
  rw [hLHS_sum, Finset.sum_biUnion hdisj]
  refine Finset.sum_congr rfl (fun v _ => Finset.sum_congr rfl (fun w hw => ?_))
  rw [codimOnePullback_apply_heightOne]
  have hram : ramificationCount f v w ≠ 0 := by
    have := (hw_fin v).mem_toFinset.mp hw
    rw [Function.mem_support] at this
    intro h0; apply this; simp [h0]
  have hcomap_eq : v.asIdeal = Ideal.comap f w.asIdeal :=
    eq_comap_of_ramificationCount_ne_zero f hf v w hram
  have hcomap_ne : Ideal.comap f w.asIdeal ≠ ⊥ := by
    rw [← hcomap_eq]; exact v.ne_bot
  rw [dif_pos hcomap_ne]
  have hv_eq : (⟨Ideal.comap f w.asIdeal, w.isPrime.comap f, hcomap_ne⟩ : HeightOneSpectrum R) = v := by
    ext1; exact hcomap_eq.symm
  rw [hv_eq, show (⟨Ideal.comap f w.asIdeal, w.isPrime.comap f⟩ : PrimeSpectrum R) =
    ⟨v.asIdeal, v.isPrime⟩ from PrimeSpectrum.ext hcomap_eq.symm]

/-- Flat pullback on `WeilChowGroup` along an injective ring homomorphism `f : R →+* S`
between Dedekind domains, induced by `codimOnePullback f` (which sends `[P] ↦ ∑_Q e(Q/P) • [Q]`,
ramification index only). -/
noncomputable def weilChowGroupPullback (f : R →+* S) (hf : Function.Injective f) :
    WeilChowGroup R →+ WeilChowGroup S :=
  QuotientAddGroup.lift (weilRationallyEquivalentToZero R)
    ((QuotientAddGroup.mk' (weilRationallyEquivalentToZero S)).comp (codimOnePullback f))
    (by
      intro D hD
      rw [AddMonoidHom.mem_ker, AddMonoidHom.comp_apply, QuotientAddGroup.mk'_apply,
        QuotientAddGroup.eq_zero_iff]
      have h0 : codimOneToClassGroup R D = 0 :=
        (weilRationallyEquivalentToZero_eq_ker R).le hD
      have h1 : codimOneToClassGroup S (codimOnePullback f D) = 0 := by
        rw [codimOneToClassGroup_codimOnePullback f hf D, h0]
        simp
      exact (weilRationallyEquivalentToZero_eq_ker S).ge h1)

/-- The flat pullback `weilChowGroupPullback f hf` commutes with ideal extension `ClassGroup.map f hf`
under `weilChowGroupEquivClassGroup`. -/
theorem weilChowGroupEquivClassGroup_pullback (f : R →+* S) (hf : Function.Injective f)
    (x : WeilChowGroup R) :
    weilChowGroupEquivClassGroup S (weilChowGroupPullback f hf x) =
      Additive.ofMul (ClassGroup.map f hf (Additive.toMul (weilChowGroupEquivClassGroup R x))) := by
  induction x using QuotientAddGroup.induction_on with
  | H D => exact codimOneToClassGroup_codimOnePullback f hf D

/-- Sanity check: for `f = RingHom.id R`, `weilChowGroupPullback` is the identity. -/
theorem weilChowGroupPullback_id (x : WeilChowGroup R) :
    weilChowGroupPullback (RingHom.id R) Function.injective_id x = x := by
  apply (weilChowGroupEquivClassGroup R).injective
  rw [weilChowGroupEquivClassGroup_pullback]
  simp [ClassGroup.map_id]

/-- Sanity check: the flat pullback of a rationally-trivial (principal) divisor is rationally
equivalent to zero. -/
theorem codimOnePullback_principal (f : R →+* S) (hf : Function.Injective f)
    (D : CodimOneCycle R) (hD : D ∈ weilRationallyEquivalentToZero R) :
    codimOnePullback f D ∈ weilRationallyEquivalentToZero S := by
  have h0 : codimOneToClassGroup R D = 0 :=
    (weilRationallyEquivalentToZero_eq_ker R).le hD
  have h1 : codimOneToClassGroup S (codimOnePullback f D) = 0 := by
    rw [codimOneToClassGroup_codimOnePullback f hf, h0]
    simp
  exact (weilRationallyEquivalentToZero_eq_ker S).ge h1

end Pullback

end PMP3
