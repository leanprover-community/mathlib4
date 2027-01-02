/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Analysis.Convex.Gauge
public import Mathlib.Analysis.LocallyConvex.WithSeminorms
public import Mathlib.Analysis.RCLike.TangentCone

/-!
# Sets that can be targets of charts on a manifold with corners

A chart on a manifold with boundary or corners, read in the model vector space `E`, takes values
in a set that doesn't have to be open. In this file we define two predicates on sets in a normed
space that describe these sets without mentioning manifolds or models with corners.

## Main definitions

* `IsModelRange 𝕜 C`: the set `C` is closed, has nonempty interior, and is convex over `ℝ`,
  if `𝕜` is `ℝ` or `ℂ`, or is the whole space otherwise. These are precisely the ranges of
  models with corners, see `isModelRange_iff_exists_range_eq`.
* `IsChartTarget 𝕜 s`: the set `s` is relatively open in a set `C` such that `IsModelRange 𝕜 C`.

## Main results

* `IsChartTarget.uniqueDiffOn`: a chart target is a set of unique differentiability;
* `IsChartTarget.subset_closure_interior`: a chart target is included in the closure of its
  interior;
* `IsChartTarget.isLocallyClosed`, `IsChartTarget.locallyCompactSpace`,
  `IsChartTarget.locallyPathConnectedSpace`: topological properties of chart targets;
* `IsChartTarget.inter_isOpen`, `IsChartTarget.prod`, `IsChartTarget.pi`,
  `IsChartTarget.image_continuousLinearEquiv`: operations that preserve chart targets.

## Implementation notes

The set `C` in the definition of `IsChartTarget` depends on `s`. In contrast to this, extended
charts of a manifold with a model with corners `I` have targets that are relatively open
in the same set `Set.range I`.
-/

public section

open Set Topology

variable {𝕜 : Type*} [NontriviallyNormedField 𝕜]
  {E : Type*} [NormedAddCommGroup E] [NormedSpace 𝕜 E]
  {F : Type*} [NormedAddCommGroup F] [NormedSpace 𝕜 F]

/-- If a set is `ℝ`-convex for some normed space structure, then it is `ℝ`-convex for the
normed space structure coming from an `IsRCLikeNormedField 𝕜`. Useful when constructing model
spaces to avoid diamond issues when populating the field `convex_range'`. -/
lemma Convex.convex_isRCLikeNormedField [NormedSpace ℝ E] [h : IsRCLikeNormedField 𝕜]
    {s : Set E} (hs : Convex ℝ s) :
    letI := h.rclike
    letI := NormedSpace.restrictScalars ℝ 𝕜 E
    Convex ℝ s := by
  let := h.rclike
  let := NormedSpace.restrictScalars ℝ 𝕜 E
  simp only [Convex, StarConvex] at hs ⊢
  intro u hu v hv a b ha hb hab
  convert hs hu hv ha hb hab using 2
  · rw [← @algebraMap_smul (R := ℝ) (A := 𝕜), ← @algebraMap_smul (R := ℝ) (A := 𝕜)]
  · rw [← @algebraMap_smul (R := ℝ) (A := 𝕜), ← @algebraMap_smul (R := ℝ) (A := 𝕜)]

/-! ### Ranges of models with corners -/

variable (𝕜) in
open scoped Classical in
/-- A predicate saying that a set in a normed space over `𝕜` can be the range of a model with
corners: it is closed, has nonempty interior, and is convex over `ℝ`, if `𝕜` is `ℝ` or `ℂ`,
or is the whole space otherwise. See also `isModelRange_iff_exists_range_eq`.

If `E` already has a real normed space structure, then use `IsModelRange.of_convex` and
`IsModelRange.convex` instead of the constructor and the projection `IsModelRange.convex'`. -/
structure IsModelRange (C : Set E) : Prop where
  isClosed : IsClosed C
  nonempty_interior : (interior C).Nonempty
  /-- Use `IsModelRange.convex` or `IsModelRange.eq_univ` instead. -/
  convex' :
    if h : IsRCLikeNormedField 𝕜 then
      letI := h.rclike 𝕜
      letI : NormedSpace ℝ E := NormedSpace.restrictScalars ℝ 𝕜 E
      Convex ℝ C
    else C = univ

namespace IsModelRange

variable {C : Set E}

theorem of_convex [IsRCLikeNormedField 𝕜] [NormedSpace ℝ E] (hc : IsClosed C)
    (hconv : Convex ℝ C) (hne : (interior C).Nonempty) : IsModelRange 𝕜 C where
  isClosed := hc
  nonempty_interior := hne
  convex' := by
    rw [dite_eq_left ‹_›]
    exact hconv.convex_isRCLikeNormedField

theorem eq_univ (hC : IsModelRange 𝕜 C) (h : ¬IsRCLikeNormedField 𝕜) : C = univ := by
  simpa [h] using hC.convex'

theorem convex [NormedSpace ℝ E] (hC : IsModelRange 𝕜 C) : Convex ℝ C := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let : RCLike 𝕜 := h.rclike
    have H := hC.convex'
    simp only [h, ↓reduceDIte] at H
    simp only [Convex, StarConvex] at H ⊢
    intro u hu v hv a b ha hb hab
    convert H hu hv ha hb hab using 2
    · rw [← @algebraMap_smul (R := ℝ) (A := 𝕜)]
      rfl
    · rw [← @algebraMap_smul (R := ℝ) (A := 𝕜)]
      rfl
  · simp [hC.eq_univ h, convex_univ]

variable (𝕜 E) in
protected theorem univ : IsModelRange 𝕜 (univ : Set E) where
  isClosed := isClosed_univ
  nonempty_interior := by simp
  convex' := by
    split_ifs with h
    · let := h.rclike
      let := NormedSpace.restrictScalars ℝ 𝕜 E
      exact convex_univ
    · rfl

protected theorem uniqueDiffOn (hC : IsModelRange 𝕜 C) : UniqueDiffOn 𝕜 C := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    exact uniqueDiffOn_convex_of_isRCLikeNormedField hC.convex hC.nonempty_interior
  · simp [hC.eq_univ h, uniqueDiffOn_univ]

theorem closure_interior_eq (hC : IsModelRange 𝕜 C) : closure (interior C) = C := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    rw [hC.convex.closure_interior_eq_closure_of_nonempty_interior hC.nonempty_interior,
      hC.isClosed.closure_eq]
  · simp [hC.eq_univ h]

protected theorem prod {D : Set F} (hC : IsModelRange 𝕜 C) (hD : IsModelRange 𝕜 D) :
    IsModelRange 𝕜 (C ×ˢ D) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    let := NormedSpace.restrictScalars ℝ 𝕜 F
    refine .of_convex (hC.isClosed.prod hD.isClosed) (hC.convex.prod hD.convex) ?_
    simpa [interior_prod_eq] using ⟨hC.nonempty_interior, hD.nonempty_interior⟩
  · simpa [hC.eq_univ h, hD.eq_univ h] using IsModelRange.univ 𝕜 (E × F)

protected theorem pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] {C : ∀ i, Set (E i)} (hC : ∀ i, IsModelRange 𝕜 (C i)) :
    IsModelRange 𝕜 (univ.pi C) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike
    let := fun i ↦ NormedSpace.restrictScalars ℝ 𝕜 (E i)
    refine .of_convex (isClosed_set_pi fun i _ ↦ (hC i).isClosed)
      (convex_pi fun i _ ↦ (hC i).convex) ?_
    simpa [interior_pi_set finite_univ, univ_pi_nonempty_iff] using
      fun i ↦ (hC i).nonempty_interior
  · obtain rfl : C = fun i ↦ univ := funext fun i ↦ (hC i).eq_univ h
    simpa using IsModelRange.univ 𝕜 (∀ i, E i)

theorem image_continuousLinearEquiv (hC : IsModelRange 𝕜 C) (e : E ≃L[𝕜] F) :
    IsModelRange 𝕜 (e '' C) := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    let := NormedSpace.restrictScalars ℝ 𝕜 F
    refine .of_convex (e.toHomeomorph.isClosed_image.2 hC.isClosed)
      (hC.convex.linear_image (e.toLinearEquiv.toLinearMap.restrictScalars ℝ)) ?_
    have := e.toHomeomorph.image_interior C
    exact this ▸ hC.nonempty_interior.image e
  · simpa [hC.eq_univ h] using IsModelRange.univ 𝕜 F

/-- A set satisfying `IsModelRange` is a retract of the whole space. -/
theorem exists_continuous_retraction (hC : IsModelRange 𝕜 C) :
    ∃ r : E → E, Continuous r ∧ (∀ x, r x ∈ C) ∧ ∀ x ∈ C, r x = x := by
  by_cases h : IsRCLikeNormedField 𝕜
  · let := h.rclike
    let := NormedSpace.restrictScalars ℝ 𝕜 E
    obtain ⟨c, hc⟩ := hC.nonempty_interior
    -- Shift `C` so that `0` is an interior point, then use the gauge of the shifted set.
    set K : Set E := (c + ·) ⁻¹' C
    have hK₀ : K ∈ 𝓝 0 :=
      (continuous_const_add c).continuousAt.preimage_mem_nhds
        (by simpa using mem_interior_iff_mem_nhds.1 hc)
    have hKconv : Convex ℝ K := hC.convex.translate_preimage_right c
    have hKmem {x : E} : gauge K x ≤ 1 ↔ c + x ∈ C := by
      rw [gauge_le_one_iff_mem_closure hKconv hK₀,
        (hC.isClosed.preimage (continuous_const_add c)).closure_eq, mem_preimage]
    have hpos (x : E) : 0 < max 1 (gauge K x) := by positivity
    refine ⟨fun x ↦ c + (max 1 (gauge K (x - c)))⁻¹ • (x - c), ?_, fun x ↦ ?_, fun x hx ↦ ?_⟩
    · have := continuous_gauge hKconv hK₀
      have : ∀ x, max 1 (gauge K (x - c)) ≠ 0 := fun x ↦ (hpos _).ne'
      fun_prop (disch := assumption)
    · rw [← hKmem, gauge_smul_of_nonneg (inv_nonneg.2 (hpos _).le), smul_eq_mul,
        inv_mul_le_one₀ (hpos _)]
      exact le_max_right _ _
    · have : gauge K (x - c) ≤ 1 := hKmem.2 (by simpa)
      simp [this]
  · exact ⟨id, continuous_id, by simp [hC.eq_univ h], fun _ _ ↦ rfl⟩

end IsModelRange

/-! ### Chart targets -/

variable (𝕜) in
/-- A predicate saying that a set `s` in a normed space over `𝕜` can be the target of a chart
on a manifold, possibly with boundary or corners:
it is relatively open in a set that satisfies `IsModelRange`. -/
def IsChartTarget (s : Set E) : Prop :=
  ∃ C u : Set E, IsModelRange 𝕜 C ∧ IsOpen u ∧ s = C ∩ u

theorem IsModelRange.isChartTarget_inter {C u : Set E} (hC : IsModelRange 𝕜 C) (hu : IsOpen u) :
    IsChartTarget 𝕜 (C ∩ u) :=
  ⟨C, u, hC, hu, rfl⟩

theorem IsModelRange.isChartTarget {C : Set E} (hC : IsModelRange 𝕜 C) : IsChartTarget 𝕜 C := by
  simpa using hC.isChartTarget_inter isOpen_univ

theorem IsOpen.isChartTarget {s : Set E} (hs : IsOpen s) : IsChartTarget 𝕜 s := by
  simpa using (IsModelRange.univ 𝕜 E).isChartTarget_inter hs

/-- If `𝕜` is neither `ℝ` nor `ℂ`, then chart targets are precisely the open sets. -/
theorem isChartTarget_iff_isOpen {s : Set E} (h : ¬IsRCLikeNormedField 𝕜) :
    IsChartTarget 𝕜 s ↔ IsOpen s := by
  refine ⟨?_, IsOpen.isChartTarget⟩
  rintro ⟨C, u, hC, hu, rfl⟩
  simpa [hC.eq_univ h]

namespace IsChartTarget

variable {s : Set E}

theorem inter_isOpen (hs : IsChartTarget 𝕜 s) {u : Set E} (hu : IsOpen u) :
    IsChartTarget 𝕜 (s ∩ u) := by
  obtain ⟨C, v, hC, hv, rfl⟩ := hs
  rw [inter_assoc]
  exact hC.isChartTarget_inter (hv.inter hu)

protected theorem uniqueDiffOn (hs : IsChartTarget 𝕜 s) : UniqueDiffOn 𝕜 s := by
  obtain ⟨C, u, hC, hu, rfl⟩ := hs
  exact hC.uniqueDiffOn.inter hu

theorem subset_closure_interior (hs : IsChartTarget 𝕜 s) : s ⊆ closure (interior s) := by
  obtain ⟨C, u, hC, hu, rfl⟩ := hs
  rw [interior_inter, hu.interior_eq]
  nth_rw 1 [← hC.closure_interior_eq]
  exact hu.closure_inter

protected theorem isLocallyClosed (hs : IsChartTarget 𝕜 s) : IsLocallyClosed s := by
  obtain ⟨C, u, hC, hu, rfl⟩ := hs
  exact hC.isClosed.isLocallyClosed.inter hu.isLocallyClosed

protected theorem locallyCompactSpace [LocallyCompactSpace E] (hs : IsChartTarget 𝕜 s) :
    LocallyCompactSpace s :=
  hs.isLocallyClosed.locallyCompactSpace

/-- A chart target in a real vector space is locally path connected.
In particular, it is locally connected. -/
protected theorem locallyPathConnectedSpace [NormedSpace ℝ E] (hs : IsChartTarget 𝕜 s) :
    LocallyPathConnectedSpace s := by
  obtain ⟨C, u, hC, hu, rfl⟩ := hs
  have := hC.convex.locallyPathConnectedSpace
  exact (IsOpenEmbedding.inclusion inter_subset_left
    (by simpa using hu.preimage continuous_subtypeVal)).locallyPathConnectedSpace

protected theorem prod {t : Set F} (hs : IsChartTarget 𝕜 s) (ht : IsChartTarget 𝕜 t) :
    IsChartTarget 𝕜 (s ×ˢ t) := by
  obtain ⟨C, u, hC, hu, rfl⟩ := hs
  obtain ⟨D, v, hD, hv, rfl⟩ := ht
  rw [← prod_inter_prod]
  exact (hC.prod hD).isChartTarget_inter (hu.prod hv)

protected theorem pi {ι : Type*} [Fintype ι] {E : ι → Type*} [∀ i, NormedAddCommGroup (E i)]
    [∀ i, NormedSpace 𝕜 (E i)] {s : ∀ i, Set (E i)} (hs : ∀ i, IsChartTarget 𝕜 (s i)) :
    IsChartTarget 𝕜 (univ.pi s) := by
  choose C u hC hu hs using hs
  obtain rfl : s = fun i ↦ C i ∩ u i := funext hs
  rw [pi_inter_distrib]
  exact (IsModelRange.pi hC).isChartTarget_inter (isOpen_set_pi finite_univ fun i _ ↦ hu i)

theorem image_continuousLinearEquiv (hs : IsChartTarget 𝕜 s) (e : E ≃L[𝕜] F) :
    IsChartTarget 𝕜 (e '' s) := by
  obtain ⟨C, u, hC, hu, rfl⟩ := hs
  rw [image_inter e.injective]
  exact (hC.image_continuousLinearEquiv e).isChartTarget_inter
    (e.toHomeomorph.isOpenMap u hu)

end IsChartTarget
