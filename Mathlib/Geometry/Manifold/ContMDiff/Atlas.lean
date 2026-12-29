/-
Copyright (c) 2020 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel, Floris van Doorn
-/
module

public import Mathlib.Geometry.Manifold.ContMDiff.Defs

import Mathlib.Geometry.Manifold.ContMDiff.NormedSpace

/-!
# Smoothness of charts and local structomorphisms

We show that the model with corners, charts, extended charts and their inverses are `C^n`,
and that local structomorphisms are `C^n` with `C^n` inverses.

## Implementation notes

This file uses the name `writtenInExtend` (in analogy to `writtenInExtChart`) to refer to a
composition `ψ.extend J ∘ f ∘ φ.extend I` of `f : M → N` with charts `ψ` and `φ` extended by the
appropriate models with corners. This is not a definition, so technically deviating from the naming
convention.

`isLocalStructomorphOn` is another made-up name.
-/

assert_not_exists mfderiv

public section

open Set Filter ChartedSpace IsManifold
open scoped Manifold Topology ContDiff

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  -- declare a `C^n` manifold `M` over the pair `(E, H)`.
  {E : Type*}
  [NormedAddCommGroup E] [NormedSpace 𝕜 E] {H : Type*} [TopologicalSpace H]
  {I : ModelWithCorners 𝕜 E H} {M : Type*} [TopologicalSpace M] [ChartedSpace H M] {n : ℕ∞ω}
  -- declare a topological space `M'`.
  {M' : Type*} [TopologicalSpace M']
  -- declare functions, sets, points and smoothness indices
  {e : OpenPartialHomeomorph M H} {x : M}

/-! ### Atlas members are `C^n` -/

section Atlas

variable (I) in
theorem ModelWithCorners.contMDiff : ContMDiff I 𝓘(𝕜, E) n I := by
  intro x
  refine contMDiffAt_iff.mpr ⟨I.continuousAt, ?_⟩
  simpa using contDiffWithinAt_id.congr (fun y hy ↦ by simpa using! I.right_inv hy) (by simp)
@[deprecated (since := "2026-06-16")] alias contMDiff_model := ModelWithCorners.contMDiff

variable (I) in
theorem ModelWithCorners.contMDiffOn_symm : ContMDiffOn 𝓘(𝕜, E) I n I.symm (range I) := by
  intro x hx
  apply contMDiffWithinAt_iff.mpr ⟨by fun_prop, ?_⟩
  simpa using contDiffWithinAt_id.congr (fun y hy ↦ by simpa using! I.right_inv hy) (by simp [hx])
@[deprecated (since := "2026-06-16")]
alias contMDiffOn_model_symm := ModelWithCorners.contMDiffOn_symm

/-- An atlas member is `C^n` for any `n`. -/
theorem contMDiffOn_of_mem_maximalAtlas (h : e ∈ maximalAtlas I n M) :
    ContMDiffOn I I n e e.source := by
  intro x hx
  refine contMDiffWithinAt_iff.2 ⟨e.continuousOn x hx, ?_⟩
  exact (I.contDiffWithinAt_chartAt_extendCoordChange h (mem_chart_source H x) hx).mono
    inter_subset_right

/-- The inverse of an atlas member is `C^n` for any `n`. -/
theorem contMDiffOn_symm_of_mem_maximalAtlas (h : e ∈ maximalAtlas I n M) :
    ContMDiffOn I I n e.symm e.target := by
  intro x hx
  refine contMDiffWithinAt_iff.2 ⟨e.continuousOn_symm x hx, ?_⟩
  have := I.contDiffWithinAt_extendCoordChange_chartAt h (e.map_target hx)
    (mem_chart_source H (e.symm x))
  rw [e.extend_target, e.extend_coe, Function.comp_apply, e.right_inv hx] at this
  have hs : (extChartAt I x).symm ⁻¹' e.target ∩ (extChartAt I x).target =
      I.symm ⁻¹' e.target ∩ range I := by
    simp only [mfld_simps]
  rw [hs]
  exact this

theorem contMDiffAt_of_mem_maximalAtlas (h : e ∈ maximalAtlas I n M) (hx : x ∈ e.source) :
    ContMDiffAt I I n e x :=
  (contMDiffOn_of_mem_maximalAtlas h).contMDiffAt <| e.open_source.mem_nhds hx

@[deprecated contMDiffOn_symm_of_mem_maximalAtlas +typeChanged (since := "2026-12-27")]
theorem contMDiffAt_symm_of_mem_maximalAtlas {x : H} (h : e ∈ maximalAtlas I n M)
    (hx : x ∈ e.target) : ContMDiffAt I I n e.symm x :=
  (contMDiffOn_symm_of_mem_maximalAtlas h).contMDiffAt <| e.open_target.mem_nhds hx

theorem contMDiffOn_chart [IsManifold I n M] :
    ContMDiffOn I I n (chartAt H x) (chartAt H x).source :=
  contMDiffOn_of_mem_maximalAtlas <| chart_mem_maximalAtlas x

theorem contMDiffOn_chart_symm [IsManifold I n M] :
    ContMDiffOn I I n (chartAt H x).symm (chartAt H x).target :=
  contMDiffOn_symm_of_mem_maximalAtlas <| chart_mem_maximalAtlas x

theorem OpenPartialHomeomorph.contMDiffAt_extend {x : M}
    (he : e ∈ maximalAtlas I n M) (hx : x ∈ e.source) :
    ContMDiffAt I 𝓘(𝕜, E) n (e.extend I) x :=
  (I.contMDiff _).comp x <| contMDiffAt_of_mem_maximalAtlas he hx

theorem OpenPartialHomeomorph.contMDiffOn_extend (he : e ∈ maximalAtlas I n M) :
    ContMDiffOn I 𝓘(𝕜, E) n (e.extend I) e.source :=
  fun _x' hx' ↦ (e.contMDiffAt_extend he hx').contMDiffWithinAt

theorem contMDiffAt_extChartAt' [IsManifold I n M] {x' : M} (h : x' ∈ (chartAt H x).source) :
    ContMDiffAt I 𝓘(𝕜, E) n (extChartAt I x) x' :=
  (chartAt H x).contMDiffAt_extend (chart_mem_maximalAtlas x) h

theorem contMDiffAt_extChartAt : ContMDiffAt I 𝓘(𝕜, E) n (extChartAt I x) x := by
  rw [contMDiffAt_iff_source]
  apply contMDiffWithinAt_id.congr_of_eventuallyEq_of_mem _ (by simp)
  filter_upwards [self_mem_nhdsWithin] with y hy
  exact PartialEquiv.right_inv (extChartAt I x) hy

theorem contMDiffOn_extChartAt [IsManifold I n M] :
    ContMDiffOn I 𝓘(𝕜, E) n (extChartAt I x) (chartAt H x).source :=
  (chartAt H x).contMDiffOn_extend (chart_mem_maximalAtlas x)

theorem contMDiffOn_extend_symm (he : e ∈ maximalAtlas I n M) :
    ContMDiffOn 𝓘(𝕜, E) I n (e.extend I).symm (I '' e.target) := by
  refine (contMDiffOn_symm_of_mem_maximalAtlas he).comp
    (I.contMDiffOn_symm.mono <| image_subset_range _ _) ?_
  simp_rw [image_subset_iff, PartialEquiv.restr_coe_symm, I.toPartialEquiv_coe_symm,
    preimage_preimage, I.left_inv, preimage_id']; rfl

theorem contMDiffOn_extChartAt_symm [IsManifold I n M] (x : M) :
    ContMDiffOn 𝓘(𝕜, E) I n (extChartAt I x).symm (extChartAt I x).target := by
  convert! contMDiffOn_extend_symm (chart_mem_maximalAtlas (I := I) x)
  · rw [extChartAt_target, I.image_eq]
  · infer_instance

theorem contMDiffWithinAt_extChartAt_symm_target [IsManifold I n M]
    (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) :
    ContMDiffWithinAt 𝓘(𝕜, E) I n (extChartAt I x).symm (extChartAt I x).target y :=
  contMDiffOn_extChartAt_symm x y hy

@[deprecated contMDiffWithinAt_extChartAt_symm_target +typeChanged (since := "2026-12-27")]
theorem contMDiffWithinAt_extChartAt_symm_range [IsManifold I n M]
    (x : M) {y : E} (hy : y ∈ (extChartAt I x).target) :
    ContMDiffWithinAt 𝓘(𝕜, E) I n (extChartAt I x).symm (range I) y :=
  (contMDiffWithinAt_extChartAt_symm_target x hy).mono_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin_of_mem hy)

theorem contMDiffWithinAt_extChartAt_symm_target_self (x : M) :
    ContMDiffWithinAt 𝓘(𝕜, E) I n (extChartAt I x).symm (extChartAt I x).target
      (extChartAt I x x) := by
  rw [contMDiffWithinAt_iff_target]
  constructor
  · exact continuousOn_extChartAt_symm x _ (mem_extChartAt_target x)
  · apply contMDiffWithinAt_id.congr_of_mem (fun y hy ↦ ?_) (by simp)
    convert! PartialEquiv.right_inv (extChartAt I x) hy
    simp

@[deprecated contMDiffWithinAt_extChartAt_symm_target_self +typeChanged (since := "2026-12-27")]
theorem contMDiffWithinAt_extChartAt_symm_range_self (x : M) :
    ContMDiffWithinAt 𝓘(𝕜, E) I n (extChartAt I x).symm (range I) (extChartAt I x x) :=
  (contMDiffWithinAt_extChartAt_symm_target_self x).mono_of_mem_nhdsWithin
    (extChartAt_target_mem_nhdsWithin x)

/-- An element of `contDiffGroupoid n I` is `C^n`. -/
theorem contMDiffOn_of_mem_contDiffGroupoid {e' : PartialHomeomorph H H}
    (h : e' ∈ contDiffGroupoid n I) : ContMDiffOn I I n e' e'.source := by
  intro x hx
  refine contMDiffWithinAt_iff.2 ⟨e'.continuousOn x hx, ?_⟩
  simpa only [mfld_simps] using! h.1 (I x) (by simp [hx])

lemma OpenPartialHomeomorph.mem_maximalAtlas_of_contMDiffOn [IsManifold I n M]
    (φ : OpenPartialHomeomorph M H) (hφ : ContMDiffOn I I n φ φ.source)
    (hφ' : ContMDiffOn I I n φ.symm φ.target) :
    φ ∈ maximalAtlas I n M := by
  simp only [mfld_simps, IsManifold.mem_maximalAtlas_iff, StructureGroupoid.maximalAtlas,
    contDiffGroupoid, mem_groupoid_of_pregroupoid, contDiffPregroupoid,
    ← contMDiffOn_iff_contDiffOn]
  intro x
  have he' := contMDiffOn_of_mem_maximalAtlas (I := I) (n := n)
    (chart_mem_maximalAtlas x)
  have he'' := contMDiffOn_symm_of_mem_maximalAtlas (I := I) (n := n)
    (chart_mem_maximalAtlas x)
  refine ⟨⟨?_, ?_⟩, ?_, ?_⟩
  all_goals apply I.contMDiff.comp_contMDiffOn
  · apply he'.comp (hφ'.comp (I.contMDiffOn_symm.mono (by simp)) (by grind)) (by grind)
  · apply hφ.comp (he''.comp (I.contMDiffOn_symm.mono (by simp)) (by grind)) (by grind)
  · exact hφ.comp (he''.comp (I.contMDiffOn_symm.mono (by simp)) (by grind)) (by grind)
  · exact he'.comp (hφ'.comp (I.contMDiffOn_symm.mono (by simp)) (by grind)) (by grind)

lemma symm_trans_trans_mem_maximalAtlas_of_contMDiffOn
    {ϕ ϕ' : OpenPartialHomeomorph M H} (hϕ : ϕ ∈ maximalAtlas I n M) (hϕ' : ϕ' ∈ maximalAtlas I n M)
    {f : OpenPartialHomeomorph M M} (hf : ContMDiffOn I I n f f.source)
    (hf' : ContMDiffOn I I n f.symm f.target) :
    ϕ.symm.trans (f.trans ϕ') ∈ maximalAtlas I n H := by
  refine (ϕ.symm.trans (f.trans ϕ')).mem_maximalAtlas_of_contMDiffOn ?_ ?_
  · exact (contMDiffOn_of_mem_maximalAtlas hϕ').comp
      (hf.comp ((contMDiffOn_symm_of_mem_maximalAtlas hϕ).mono fun z hz ↦ hz.1) fun z hz ↦ hz.2.1)
      fun z hz ↦ hz.2.2
  · exact (contMDiffOn_of_mem_maximalAtlas hϕ).comp
      (hf'.comp ((contMDiffOn_symm_of_mem_maximalAtlas hϕ').mono fun z hz ↦ hz.1.1)
        fun z hz ↦ hz.1.2)
      fun z hz ↦ hz.2

lemma symm_trans_trans_mem_contDiffGroupoid_of_contMDiffOn
    {ϕ ϕ' : OpenPartialHomeomorph M H} (hϕ : ϕ ∈ maximalAtlas I n M) (hϕ' : ϕ' ∈ maximalAtlas I n M)
    {f : OpenPartialHomeomorph M M} (hf : ContMDiffOn I I n f f.source)
    (hf' : ContMDiffOn I I n f.symm f.target) :
    (ϕ.symm.trans (f.trans ϕ')).toPartialHomeomorph ∈ contDiffGroupoid n I := by
  simpa [OpenPartialHomeomorph.refl_trans, OpenPartialHomeomorph.refl_symm] using
    compatible_of_mem_maximalAtlas (refl_mem_maximalAtlas (I := I) (n := n))
      (symm_trans_trans_mem_maximalAtlas_of_contMDiffOn hϕ hϕ' hf hf')

lemma IsManifold.mem_maximalAtlas_iff_contMDiffOn [IsManifold I n M]
    (φ : OpenPartialHomeomorph M H) :
    φ ∈ maximalAtlas I n M ↔ ContMDiffOn I I n φ φ.source ∧ ContMDiffOn I I n φ.symm φ.target :=
  ⟨fun h ↦ ⟨contMDiffOn_of_mem_maximalAtlas h, contMDiffOn_symm_of_mem_maximalAtlas h⟩,
   fun ⟨hφ, hφ'⟩ ↦ φ.mem_maximalAtlas_of_contMDiffOn hφ hφ'⟩

end Atlas

/-! ### (local) structomorphisms are `C^n` -/

section IsLocalStructomorph

variable [IsManifold I n M] [ChartedSpace H M'] [IsM' : IsManifold I n M']

theorem isLocalStructomorphOn_contDiffGroupoid_iff_aux {f : OpenPartialHomeomorph M M'}
    (hf : LiftPropOn (contDiffGroupoid n I).IsLocalStructomorphWithinAt f f.source) :
    ContMDiffOn I I n f f.source := by
  intro x hx
  -- It suffices to show regularity in a neighborhood of each `x`
  let c := chartAt H x
  let c' := chartAt H (f x)
  obtain ⟨-, hxf⟩ := hf x hx
  -- Since `f` is a local structomorph, it is locally equal to some transferred element `e` of
  -- the `contDiffGroupoid`.
  obtain
    ⟨e, he, he' : EqOn (c' ∘ f ∘ c.symm) e (c.target ∩ c.symm ⁻¹' f.source ∩ e.source),
      hex : e.source ∈ 𝓝[c.target ∩ c.symm ⁻¹' f.source] (c x)⟩ :=
    hxf (by simp only [hx, mfld_simps])
  -- We choose a convenient set `s` in `M`.
  let s : Set M := f.source ∩ f ⁻¹' c'.source ∩ (c.source ∩ c ⁻¹' e.source)
  have hs : s ∈ 𝓝 x := by
    have hc : Tendsto c (𝓝 x) (𝓝[c.target ∩ c.symm ⁻¹' f.source] (c x)) := by
      refine tendsto_nhdsWithin_iff.2 ⟨c.continuousAt (mem_chart_source H x), ?_⟩
      filter_upwards [chart_source_mem_nhds H x, f.open_source.mem_nhds hx] with y hyc hyf
      simp only [c, hyc, hyf, mfld_simps]
    refine inter_mem ((f.isOpen_inter_preimage c'.open_source).mem_nhds ?_)
      (inter_mem (chart_source_mem_nhds H x) (hc hex))
    exact ⟨hx, mem_chart_source H (f x)⟩
  refine ContMDiffAt.contMDiffWithinAt (ContMDiffOn.contMDiffAt ?_ hs)
  have hfe : ∀ y ∈ s, c' (f y) = e (c y) := by
    rintro y ⟨⟨hyf, -⟩, hyc, hye⟩
    rw [← he' ⟨⟨c.map_source hyc, by simpa only [mem_preimage, c.left_inv hyc] using hyf⟩, hye⟩]
    simp only [Function.comp_apply, c.left_inv hyc]
  -- We need to show `f` is `ContMDiffOn` the domain `s`.  We show this in two
  -- steps: `f` is equal to `c'.symm ∘ e ∘ c` on that domain and that function is
  -- `ContMDiffOn` it.
  have H₁ : ContMDiffOn I I n (c'.symm ∘ e ∘ c) s := by
    have hc' : ContMDiffOn I I n c'.symm _ := contMDiffOn_chart_symm
    have he'' : ContMDiffOn I I n e _ := contMDiffOn_of_mem_contDiffGroupoid he
    have hc : ContMDiffOn I I n c _ := contMDiffOn_chart
    exact hc'.comp (he''.comp (hc.mono fun y hy ↦ hy.2.1) fun y hy ↦ hy.2.2)
      fun y hy ↦ show e (c y) ∈ c'.target from hfe y hy ▸ c'.map_source hy.1.2
  exact H₁.congr fun y hy ↦ by
    rw [Function.comp_apply, Function.comp_apply, ← hfe y hy, c'.left_inv hy.1.2]

/-- Let `M` and `M'` be manifolds with the same model-with-corners, `I`.  Then `f : M → M'`
is a local structomorphism for `I`, if and only if it is manifold-`C^n` on the domain of definition
in both directions. -/
theorem isLocalStructomorphOn_contDiffGroupoid_iff (f : OpenPartialHomeomorph M M') :
    LiftPropOn (contDiffGroupoid n I).IsLocalStructomorphWithinAt f f.source ↔
      ContMDiffOn I I n f f.source ∧ ContMDiffOn I I n f.symm f.target := by
  constructor
  · intro h
    refine ⟨isLocalStructomorphOn_contDiffGroupoid_iff_aux h,
      isLocalStructomorphOn_contDiffGroupoid_iff_aux ?_⟩
    -- todo: we can generalize this part of the proof to a lemma
    intro X hX
    let x := f.symm X
    have hx : x ∈ f.source := f.symm.mapsTo hX
    let c := chartAt H x
    let c' := chartAt H X
    have hfx : f x = X := f.right_inv hX
    obtain ⟨-, hxf⟩ := h x hx
    rw [hfx] at hxf
    refine ⟨(f.symm.continuousAt hX).continuousWithinAt, fun h2x => ?_⟩
    -- The local structomorphism `e` given by the assumption `h`, restricted to the source of the
    -- transition map `c.symm ≫ₕ f ≫ₕ c'`.
    obtain ⟨e, he, hec, hef, hex⟩ :
      ∃ e : PartialHomeomorph H H,
        e ∈ contDiffGroupoid n I ∧
          (∀ y ∈ e.source, c.symm y ∈ f.source ∧ f (c.symm y) ∈ c'.source ∧ y ∈ c.target) ∧
            (∀ y ∈ e.source, c' (f (c.symm y)) = e y) ∧ ∀ᶠ y in 𝓝 x, c y ∈ e.source := by
      obtain ⟨e, he, hef, hex⟩ := hxf (by simp only [hx, mfld_simps])
      let t := c.target ∩ c.symm ⁻¹' (f.source ∩ f ⁻¹' c'.source)
      refine ⟨(PartialHomeomorph.ofSet t).trans e,
        (contDiffGroupoid n I).trans (ofSet_mem_contDiffGroupoid t) he,
        fun y hy ↦ ⟨hy.1.2.1, hy.1.2.2, hy.1.1⟩, fun y hy ↦ hef ⟨⟨hy.1.1, hy.1.2.1⟩, hy.2⟩, ?_⟩
      have hcx := (c.map_nhdsWithin_eq_target_inter (mem_chart_source H x) f.source).le hex
      rw [nhdsWithin_eq_nhds.2 (f.open_source.mem_nhds hx)] at hcx
      have hc' : c'.source ∈ 𝓝 (f x) := by rw [hfx]; exact chart_source_mem_nhds H X
      filter_upwards [hcx, chart_source_mem_nhds H x, f.open_source.mem_nhds hx,
        (f.continuousAt hx).preimage_mem_nhds hc']
        with y hy hyc hyf hyc'
      refine ⟨⟨c.map_source hyc, ?_⟩, hy⟩
      rw [mem_preimage, c.left_inv hyc]
      exact ⟨hyf, hyc'⟩
    refine ⟨e.symm, StructureGroupoid.symm _ he, ?_, ?_⟩
    · rintro y ⟨-, hy⟩
      have hy' := e.map_target hy
      obtain ⟨h₁, h₂, h₃⟩ := hec _ hy'
      have : y = c' (f (c.symm (e.symm y))) := by rw [hef _ hy', e.right_inv hy]
      calc
        c (f.symm (c'.symm y)) = c (f.symm (c'.symm (c' (f (c.symm (e.symm y)))))) := by rw [← this]
        _ = e.symm y := by rw [c'.left_inv h₂, f.left_inv h₁, c.right_inv h₃]
    · have hX' : ∀ᶠ y in 𝓝[c'.target ∩ c'.symm ⁻¹' f.target] (c' X),
          c (f.symm (c'.symm y)) ∈ e.source ∧ f.symm (c'.symm y) ∈ c.source := by
        have : Tendsto c'.symm (𝓝[c'.target ∩ c'.symm ⁻¹' f.target] (c' X)) (𝓝[f.target] X) :=
          (c'.symm_map_nhdsWithin_target_inter (mem_chart_source H X) f.target).le
        exact this.eventually <| nhdsWithin_le_nhds <|
          (f.symm.continuousAt hX).eventually (hex.and (chart_source_mem_nhds H x))
      filter_upwards [hX', self_mem_nhdsWithin] with y ⟨hye, hyc⟩ hy
      have : e (c (f.symm (c'.symm y))) = y := by
        rw [← hef _ hye, c.left_inv hyc, f.right_inv hy.2, c'.right_inv hy.1]
      exact this ▸ e.map_source hye
  · -- We now show the converse: an open partial homeomorphism `f : M → M'` which is `C^n` in both
    -- directions is a local structomorphism.  We do this by proposing
    -- `((chart_at H x).symm.trans f).trans (chart_at H (f x))` as a candidate for a structomorphism
    -- of `H`.
    rintro ⟨h₁, h₂⟩ x hx
    refine ⟨(h₁ x hx).continuousWithinAt, ?_⟩
    let c := chartAt H x
    let c' := chartAt H (f x)
    rintro (hx' : c x ∈ c.target ∩ c.symm ⁻¹' f.source)
    -- propose `(c.symm.trans f).trans c'` as a candidate for a local structomorphism of `H`
    refine ⟨((c.symm.trans f).trans c').toPartialHomeomorph, ⟨?_, ?_⟩,
      (?_ : EqOn (c' ∘ f ∘ c.symm) _ _), ?_⟩
    · -- regularity of the candidate local structomorphism in the forward direction
      intro y hy
      simp only [mfld_simps] at hy
      have H : ContMDiffWithinAt I I n f (f ≫ₕ c').source ((extChartAt I x).symm y) := by
        refine (h₁ ((extChartAt I x).symm y) ?_).mono ?_
        · simp only [c, hy, mfld_simps]
        · mfld_set_tac
      have hy' : (extChartAt I x).symm y ∈ c.source := by simp only [c, hy, mfld_simps]
      have hy'' : f ((extChartAt I x).symm y) ∈ c'.source := by
        simp only [c, hy, mfld_simps]
      rw [contMDiffWithinAt_iff_of_mem_source hy' hy''] at H
      convert! H.2.mono _
      · simp only [c, hy, mfld_simps]
      · dsimp [c, c']; mfld_set_tac
    · -- regularity of the candidate local structomorphism in the reverse direction
      intro y hy
      simp only [mfld_simps] at hy
      have H : ContMDiffWithinAt I I n f.symm (f.symm ≫ₕ c).source
          ((extChartAt I (f x)).symm y) := by
        refine (h₂ ((extChartAt I (f x)).symm y) ?_).mono ?_
        · simp only [c', hy, mfld_simps]
        · mfld_set_tac
      have hy' : (extChartAt I (f x)).symm y ∈ c'.source := by simp only [c', hy, mfld_simps]
      have hy'' : f.symm ((extChartAt I (f x)).symm y) ∈ c.source := by
        simp only [c', hy, mfld_simps]
      rw [contMDiffWithinAt_iff_of_mem_source hy' hy''] at H
      convert! H.2.mono _
      · simp only [c', hy, mfld_simps]
      · dsimp [c, c']; mfld_set_tac
    -- now check the candidate local structomorphism agrees with `f` where it is supposed to
    · simp only [mfld_simps]; apply eqOn_refl
    · refine inter_mem self_mem_nhdsWithin ?_
      have : Tendsto c.symm (𝓝[c.target ∩ c.symm ⁻¹' f.source] (c x)) (𝓝[f.source] x) :=
        (c.symm_map_nhdsWithin_target_inter (mem_chart_source H x) f.source).le
      exact this ((f.continuousOn x hx).preimage_mem_nhdsWithin (chart_source_mem_nhds H (f x)))

end IsLocalStructomorph

variable {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F] {G : Type*} [TopologicalSpace G]
  {J : ModelWithCorners 𝕜 F G} {N : Type*} [TopologicalSpace N] [ChartedSpace G N]
  {n : ℕ∞ω} {f : M → N} {s : Set M}
  {φ : OpenPartialHomeomorph M H} {ψ : OpenPartialHomeomorph N G}

/-- This is a smooth analogue of `OpenPartialHomeomorph.continuousWithinAt_writtenInExtend_iff`. -/
theorem OpenPartialHomeomorph.contMDiffWithinAt_writtenInExtend_iff {y : M}
    (hφ : φ ∈ maximalAtlas I n M) (hψ : ψ ∈ maximalAtlas J n N)
    (hy : y ∈ φ.source) (hgy : f y ∈ ψ.source) (hmaps : MapsTo f s ψ.source) :
    ContMDiffWithinAt 𝓘(𝕜, E) 𝓘(𝕜, F) n (ψ.extend J ∘ f ∘ (φ.extend I).symm)
      ((φ.extend I).symm ⁻¹' s ∩ (φ.extend I).target) (φ.extend I y) ↔
        ContMDiffWithinAt I J n f s y := by
  rw [contMDiffWithinAt_iff_of_mem_maximalAtlas hφ hψ hy hgy]
  refine ⟨fun h ↦ ⟨?_, ?_⟩, fun h ↦ ?_⟩
  · rw [← φ.continuousWithinAt_writtenInExtend_iff (I := I) (I' := J) hy hgy hmaps]
    exact h.continuousWithinAt
  · rwa [← contMDiffWithinAt_iff_contDiffWithinAt]
  · rw [contMDiffWithinAt_iff_contDiffWithinAt]
    exact h.2

theorem OpenPartialHomeomorph.contMDiffOn_writtenInExtend_iff
    (hφ : φ ∈ maximalAtlas I n M) (hψ : ψ ∈ maximalAtlas J n N)
    (hs : s ⊆ φ.source) (hmaps : MapsTo f s ψ.source) :
    ContMDiffOn 𝓘(𝕜, E) 𝓘(𝕜, F) n (ψ.extend J ∘ f ∘ (φ.extend I).symm) (φ.extend I '' s) ↔
      ContMDiffOn I J n f s := by
  refine forall_mem_image.trans <| forall₂_congr fun x hx ↦ ?_
  rw [(φ.extend I).image_eq_target_inter_inv_preimage (by rwa [φ.extend_source]), inter_comm]
  exact contMDiffWithinAt_writtenInExtend_iff hφ hψ (hs hx) (hmaps hx) hmaps
