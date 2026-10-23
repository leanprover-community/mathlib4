/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Group.AddChar
public import Mathlib.MeasureTheory.Measure.Haar.Basic

import Mathlib.Analysis.Real.Cardinality
import Mathlib.MeasureTheory.Measure.EverywherePos
import Mathlib.MeasureTheory.Measure.RegularityCompacts
import Mathlib.Topology.Algebra.Group.Paracompact
import Mathlib.Topology.Algebra.OpenSubgroup

/-!
# Haar-measurable homomorphisms are continuous

This file proves that a homomorphism `f : G →* H` from a locally compact group to an arbitrary
topological group is continuous as soon as preimages of open sets are Haar-null-measurable. No
separability, metrisability or Hausdorff assumption is made on `G` or `H`.

## Main declarations

* `MonoidHom.continuous_of_nullMeasurableSet_preimage`: The main theorem.
* `MonoidHom.continuous_of_nullMeasurable`, `MonoidHom.continuous_of_measurable`: Versions for
  null-measurable and measurable homomorphisms.
* `AddChar.continuous_of_nullMeasurable`, `AddChar.continuous_of_measurable`: Versions for additive
  characters.

## Proof outline

By Steinhaus' theorem, it is enough that `f ⁻¹' U` is not null for `U` a neighbourhood of `1`.
Assume it is null. Passing to an open subgroup, `G` is σ-compact. By Halmos' theorem, `f ⁻¹' U` is
contained in a null set invariant under a normal subgroup of index at most continuum, so we may
quotient `H` to assume that it has cardinality at most continuum. The existence of `σ`-disjoint open
refinements (`exists_isOpen_pairwise_disjoint_subset_smul`) then provides a disjoint family of open
sets of `H` with null preimages whose union has non-null preimage. All subunions have
null-measurable preimage, which contradicts the existence of Bernstein sets.

## References

The theorem for Hausdorff groups is Theorem 1.1 of [T. Banakh, *Automatic continuity of measurable
homomorphisms on Čech-complete topological groups*](https://arxiv.org/abs/2206.02481). The proof
given here is different.
-/

public section

open Cardinal Function MeasureTheory Measure Set TopologicalSpace Topology
open scoped ENNReal Pointwise

variable {G H : Type*} [Group G] [TopologicalSpace G] [IsTopologicalGroup G]
  [MeasurableSpace G] [BorelSpace G] [Group H] [TopologicalSpace H] [IsTopologicalGroup H]

/-- Auxiliary lemma for `MonoidHom.measure_preimage_ne_zero`, which removes the assumptions that `f`
is surjective and that `H` is small. -/
@[to_additive /-- Auxiliary lemma for `AddMonoidHom.measure_preimage_ne_zero`, which removes the
assumptions that `f` is surjective and that `H` is small. -/]
private lemma MonoidHom.measure_preimage_ne_zero_aux (μ : Measure G) [μ.IsHaarMeasure]
    [SigmaFinite μ] [μ.InnerRegularCompactLTTop] {f : G →* H}
    (hf : ∀ O : Set H, IsOpen O → NullMeasurableSet (f ⁻¹' O) μ) (hfsurj : Surjective f)
    {φ : H → ℝ} (hφ : Injective φ) {U : Set H} (hU : U ∈ 𝓝 1) : μ (f ⁻¹' U) ≠ 0 := by
  intro hU₀
  obtain ⟨D, hDo, hDcover, hDU, hDdisj⟩ := exists_isOpen_pairwise_disjoint_subset_smul hU
  have hD₀ (n : ℕ) (h : H) : μ (f ⁻¹' D n h) = 0 := by
    obtain ⟨a, rfl⟩ := hfsurj h
    refine measure_mono_null (t := a • f ⁻¹' U) (fun x hx ↦ ?_) (by rwa [measure_smul])
    simpa [mem_smul_set_iff_inv_smul_mem] using hDU _ _ hx
  obtain ⟨n, hn⟩ : ∃ n, μ (f ⁻¹' ⋃ h, D n h) ≠ 0 := by
    by_contra! h
    refine NeZero.ne μ <| measure_univ_eq_zero.1 <|
      measure_mono_null (fun x _ ↦ ?_) (measure_iUnion_null h)
    obtain ⟨n, h, hx⟩ := hDcover (f x)
    exact mem_iUnion.2 ⟨n, mem_iUnion.2 ⟨h, hx⟩⟩
  obtain ⟨A, hAD, hA, hAD'⟩ := (hf _ (isOpen_iUnion (hDo n))).exists_measurable_subset_ae_eq
  rw [← measure_congr hAD', ← pos_iff_ne_zero] at hn
  obtain ⟨E, hE, hEA, hE₀, hE'⟩ := exists_subset_measure_lt_top hA hn
  have hED (x : G) (hx : x ∈ E) : ∃ h, f x ∈ D n h := by simpa using hAD (hEA hx)
  classical
  let F (x : G) : ℝ := if h : ∃ h, f x ∈ D n h then φ h.choose else 0
  have hF {x : G} {h : H} (hx : f x ∈ D n h) : F x = φ h := by
    have hex : ∃ h, f x ∈ D n h := ⟨h, hx⟩
    simp only [F, dite_eq_left hex]
    by_contra hne
    exact disjoint_left.1 (hDdisj n fun heq ↦ hne (congrArg φ heq)) hex.choose_spec hx
  obtain ⟨T, hT⟩ := exists_not_nullMeasurableSet_preimage hE₀.ne' hE'.ne F <| by
    intro r
    by_cases hr : ∃ h, φ h = r
    · obtain ⟨h, rfl⟩ := hr
      refine measure_mono_null ?_ (hD₀ n h)
      rintro x ⟨hxE, hx⟩
      obtain ⟨h', hh'⟩ := hED x hxE
      obtain rfl := hφ ((hF hh').symm.trans hx)
      exact hh'
    · convert measure_empty (μ := μ)
      refine eq_empty_of_forall_notMem fun x hx ↦ hr ?_
      obtain ⟨h, hh⟩ := hED x hx.1
      exact ⟨h, (hF hh).symm.trans hx.2⟩
  refine hT ?_
  convert hE.nullMeasurableSet.inter
    (hf (⋃ h ∈ φ ⁻¹' T, D n h) (isOpen_biUnion fun h _ ↦ hDo n h)) using 1
  ext x
  refine and_congr_right fun hx ↦ ?_
  obtain ⟨h, hh⟩ := hED x hx
  simp only [mem_preimage, mem_iUnion, exists_prop]
  exact ⟨fun hT ↦ ⟨h, by rwa [← hF hh], hh⟩, fun ⟨h', hT, hh'⟩ ↦ by rwa [hF hh']⟩

variable [LocallyCompactSpace G]

/-- Under a null-measurable homomorphism from a σ-compact locally compact group, the preimage of a
neighbourhood of `1` is not null. -/
@[to_additive /-- Under a null-measurable homomorphism from a σ-compact locally compact additive
group, the preimage of a neighbourhood of `0` is not null. -/]
lemma MonoidHom.measure_preimage_ne_zero [SigmaCompactSpace G] (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] {f : G →* H}
    (hf : ∀ O : Set H, IsOpen O → NullMeasurableSet (f ⁻¹' O) μ) {U : Set H} (hU : U ∈ 𝓝 1) :
    μ (f ⁻¹' U) ≠ 0 := by
  intro hU₀
  obtain ⟨K, Z, hK, hKc, hUZ, hZ, hZK⟩ := exists_normal_subgroup_card_quotient_le_continuum μ hU₀
  -- Replace `H` by the quotient of `f.range` by the image of `K`.
  let M : Subgroup f.range := K.map f.rangeRestrict
  have hM : M.Normal := hK.map _ f.rangeRestrict_surjective
  let f₂ : G →* f.range ⧸ M := (QuotientGroup.mk' M).comp f.rangeRestrict
  have hf₂ : Surjective f₂ := (QuotientGroup.mk'_surjective M).comp f.rangeRestrict_surjective
  have hf₂K {a b : G} (hab : a⁻¹ * b ∈ K) : f₂ a = f₂ b :=
    QuotientGroup.eq.2 ⟨a⁻¹ * b, hab, by simp⟩
  obtain ⟨φ⟩ : Nonempty (G ⧸ K ↪ ℝ) := by
    rw [← lift_mk_le', mk_real]; simpa using hKc
  let ψ (h : f.range ⧸ M) : ℝ := φ (surjInv hf₂ h : G)
  have hψ : Injective ψ := fun h h' hh ↦ by
    simpa only [surjInv_eq] using hf₂K (QuotientGroup.eq.1 (φ.injective hh))
  let U₂ : Set (f.range ⧸ M) := (↑) '' ((↑) ⁻¹' U : Set f.range)
  have hU₂ : U₂ ∈ 𝓝 1 := by
    refine QuotientGroup.isOpenMap_coe.image_mem_nhds (x := 1) ?_
    exact continuous_subtypeVal.continuousAt.preimage_mem_nhds (by simpa using hU)
  refine measure_preimage_ne_zero_aux μ (f := f₂) (fun O hO ↦ ?_) hf₂ hψ hU₂ <|
    measure_mono_null ?_ hZ
  · obtain ⟨O', hO', hO'O⟩ := isOpen_induced_iff.1 (hO.preimage QuotientGroup.continuous_mk)
    convert hf O' hO' using 1
    ext x
    exact (Set.ext_iff.1 hO'O (f.rangeRestrict x)).symm
  · rintro x ⟨u, hu, hux⟩
    obtain ⟨k, hk, hkx⟩ := QuotientGroup.eq.1 hux
    have hfk : f k = (u : H)⁻¹ * f x := congrArg Subtype.val hkx
    have : x * k⁻¹ ∈ Z := hUZ <| by simpa [hfk] using hu
    simpa using hZK _ this k hk

@[to_additive]
private lemma MonoidHom.continuous_of_nullMeasurableSet_preimage_aux [SigmaCompactSpace G]
    (μ : Measure G) [μ.IsHaarMeasure] [μ.InnerRegularCompactLTTop] (f : G →* H)
    (hf : ∀ O : Set H, IsOpen O → NullMeasurableSet (f ⁻¹' O) μ) : Continuous f := by
  refine continuous_of_continuousAt_one _ fun V hV ↦ ?_
  rw [map_one] at hV
  rw [Filter.mem_map]
  obtain ⟨U, hU, hUo, hUinv, hUV⟩ : ∃ U ∈ 𝓝 (1 : H), IsOpen U ∧ U⁻¹ = U ∧ U * U ⊆ V := by
    obtain ⟨W, hW, hW1, hWV⟩ := exists_open_nhds_one_mul_subset hV
    exact ⟨W ∩ W⁻¹, (hW.inter hW.inv).mem_nhds ⟨hW1, by simpa using hW1⟩, hW.inter hW.inv,
      by simp [inter_comm], (mul_subset_mul inter_subset_left inter_subset_left).trans hWV⟩
  obtain ⟨A, hAU, hA, hAU'⟩ := (hf U hUo).exists_measurable_subset_ae_eq
  have hA₀ := measure_preimage_ne_zero μ hf hU
  rw [← measure_congr hAU', ← pos_iff_ne_zero] at hA₀
  obtain ⟨B, hB, hBA, hB₀, hB'⟩ := exists_subset_measure_lt_top hA hA₀
  refine Filter.mem_of_superset (div_mem_nhds_one_of_haar_pos_ne_top μ B hB hB₀ hB'.ne) ?_
  rintro _ ⟨a, ha, b, hb, rfl⟩
  have hb' : (f b)⁻¹ ∈ U := by rw [← hUinv]; simpa using hAU (hBA hb)
  simpa [div_eq_mul_inv] using hUV (mul_mem_mul (hAU (hBA ha)) hb')

/-- **Automatic continuity**: a homomorphism from a locally compact group to any topological group
under which preimages of open sets are Haar-null-measurable is continuous. -/
@[to_additive /-- **Automatic continuity**: a homomorphism from a locally compact additive group to
any additive topological group under which preimages of open sets are Haar-null-measurable is
continuous. -/]
theorem MonoidHom.continuous_of_nullMeasurableSet_preimage (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] (f : G →* H)
    (hf : ∀ O : Set H, IsOpen O → NullMeasurableSet (f ⁻¹' O) μ) : Continuous f := by
  obtain ⟨L, hL, hL1⟩ := exists_compact_mem_nhds (1 : G)
  let K : Subgroup G := .closure L
  have hKo : IsOpen (K : Set G) :=
    K.isOpen_of_mem_nhds <| Filter.mem_of_superset hL1 Subgroup.subset_closure
  have hKσ : IsSigmaCompact (K : Set G) := Subgroup.isSigmaCompact_closure hL.isSigmaCompact
  have hemb : IsOpenEmbedding K.subtype := hKo.isOpenEmbedding_subtypeVal
  have : LocallyCompactSpace K := hemb.locallyCompactSpace
  have : SigmaCompactSpace K := isSigmaCompact_iff_sigmaCompactSpace.1 hKσ
  have : (μ.comap K.subtype).IsHaarMeasure :=
    IsHaarMeasure.comap (mH := inferInstance) μ hemb
  have : (μ.comap K.subtype).InnerRegularCompactLTTop :=
    InnerRegularCompactLTTop.comap' μ hemb
  have hqmp : QuasiMeasurePreserving K.subtype (μ.comap K.subtype) μ :=
    ⟨hemb.continuous.measurable.aemeasurable, by
      rw [hemb.measurableEmbedding.map_comap]; exact restrict_le_self.absolutelyContinuous⟩
  have hcont : Continuous (f.comp K.subtype) :=
    continuous_of_nullMeasurableSet_preimage_aux (μ.comap K.subtype) _
      fun O hO ↦ (hf O hO).preimage hqmp
  exact continuous_of_continuousAt_one f <|
    (hemb.continuousAt_iff (g := f) (x := 1)).1 hcont.continuousAt

variable [MeasurableSpace H] [OpensMeasurableSpace H]

/-- A Haar-null-measurable homomorphism from a locally compact group to any topological group is
continuous. -/
@[to_additive /-- A Haar-null-measurable homomorphism from a locally compact additive group to any
additive topological group is continuous. -/]
theorem MonoidHom.continuous_of_nullMeasurable (μ : Measure G) [μ.IsHaarMeasure]
    [μ.InnerRegularCompactLTTop] (f : G →* H) (hf : NullMeasurable f μ) : Continuous f :=
  f.continuous_of_nullMeasurableSet_preimage μ fun _ hO ↦ hf hO.measurableSet

/-- A measurable homomorphism from a locally compact group to any topological group is
continuous. -/
@[to_additive /-- A measurable homomorphism from a locally compact additive group to any additive
topological group is continuous. -/]
theorem MonoidHom.continuous_of_measurable (f : G →* H) (hf : Measurable f) : Continuous f :=
  f.continuous_of_nullMeasurable (haarMeasure (Classical.arbitrary _)) hf.nullMeasurable

namespace AddChar
variable {A M : Type*} [AddGroup A] [TopologicalSpace A] [IsTopologicalAddGroup A]
  [LocallyCompactSpace A] [MeasurableSpace A] [BorelSpace A] [Group M] [TopologicalSpace M]
  [IsTopologicalGroup M] [MeasurableSpace M] [OpensMeasurableSpace M]

/-- A Haar-null-measurable additive character from a locally compact group to any topological group
is continuous. -/
theorem continuous_of_nullMeasurable (μ : Measure A) [μ.IsAddHaarMeasure]
    [μ.InnerRegularCompactLTTop] (ψ : AddChar A M) (hψ : NullMeasurable ψ μ) : Continuous ψ :=
  ψ.toAddMonoidHom.continuous_of_nullMeasurable μ (measurable_ofMul.comp_nullMeasurable hψ)

/-- A measurable additive character from a locally compact group to any topological group is
continuous. -/
theorem continuous_of_measurable (ψ : AddChar A M) (hψ : Measurable ψ) : Continuous ψ :=
  ψ.toAddMonoidHom.continuous_of_measurable hψ

end AddChar
