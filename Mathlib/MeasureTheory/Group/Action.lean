/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Dynamics.Ergodic.MeasurePreserving
public import Mathlib.Dynamics.Minimal
public import Mathlib.MeasureTheory.Group.Defs
public import Mathlib.MeasureTheory.Measure.Regular

/-!
# Measures invariant under group actions

A measure `μ : Measure α` is said to be _invariant_ under an action of a group `G` if scalar
multiplication by `c : G` is a measure-preserving map for all `c`. In this file we define a
typeclass for measures invariant under action of an (additive or multiplicative) group and prove
some basic properties of such measures.
-/

public section

open scoped ENNReal NNReal Pointwise Topology symmDiff
open MeasureTheory.Measure Set Function Filter

namespace MeasureTheory

universe u v w

variable {G : Type u} {M : Type v} {α : Type w}

namespace SMulInvariantMeasure

@[to_additive]
instance zero [MeasurableSpace α] [SMul M α] : SMulInvariantMeasure M α (0 : Measure α) :=
  ⟨fun _ => Measure.map_zero _⟩

variable [SMul M α] {m : MeasurableSpace α} {μ ν : Measure α}

@[to_additive]
instance add [MeasurableConstSMul M α] [SMulInvariantMeasure M α μ] [SMulInvariantMeasure M α ν] :
    SMulInvariantMeasure M α (μ + ν) :=
  ⟨fun c => by
    rw [Measure.map_add _ _ (measurable_const_smul c), map_smul_eq_self, map_smul_eq_self]⟩

@[to_additive]
instance smul [MeasurableConstSMul M α] [SMulInvariantMeasure M α μ] (c : ℝ≥0∞) :
    SMulInvariantMeasure M α (c • μ) :=
  ⟨fun a => by rw [Measure.map_smul _ (measurable_const_smul a).aemeasurable, map_smul_eq_self]⟩

@[to_additive]
instance smul_nnreal [MeasurableConstSMul M α] [SMulInvariantMeasure M α μ] (c : ℝ≥0) :
    SMulInvariantMeasure M α (c • μ) :=
  SMulInvariantMeasure.smul c

end SMulInvariantMeasure

section AE_smul

variable {m : MeasurableSpace α} [SMul G α] [MeasurableConstSMul G α]
  (μ : Measure α) [SMulInvariantMeasure G α μ] {s : Set α}

/-- See also `measure_preimage_smul_of_nullMeasurableSet` and `measure_preimage_smul`. -/
@[to_additive
/-- See also `measure_preimage_smul_of_nullMeasurableSet` and `measure_preimage_smul`. -/]
theorem measure_preimage_smul_le (c : G) (s : Set α) : μ ((c • ·) ⁻¹' s) ≤ μ s :=
  (outerMeasure_le_iff (m := .map (c • ·) μ.toOuterMeasure)).2
    (fun _s hs ↦ (SMulInvariantMeasure.measure_preimage_smul _ hs).le) _

/-- See also `smul_ae`. -/
@[to_additive /-- See also `vadd_ae`. -/]
theorem tendsto_smul_ae (c : G) : Filter.Tendsto (c • ·) (ae μ) (ae μ) := fun s hs ↦
  eq_bot_mono (measure_preimage_smul_le μ c sᶜ) hs

variable {μ}

@[to_additive]
theorem measure_preimage_smul_null (h : μ s = 0) (c : G) : μ ((c • ·) ⁻¹' s) = 0 :=
  eq_bot_mono (measure_preimage_smul_le μ c _) h

@[to_additive]
theorem measure_preimage_smul_of_nullMeasurableSet (hs : NullMeasurableSet s μ) (c : G) :
    μ ((c • ·) ⁻¹' s) = μ s := by
  rw [← measure_toMeasurable s,
    ← SMulInvariantMeasure.measure_preimage_smul c (measurableSet_toMeasurable μ s)]
  refine (measure_congr ?_).symm
  exact tendsto_smul_ae μ c hs.toMeasurable_ae_eq

end AE_smul

section AE

variable {m : MeasurableSpace α} [Group G] [MulAction G α] [MeasurableConstSMul G α]
  (μ : Measure α) [SMulInvariantMeasure G α μ]

@[to_additive (attr := simp)]
theorem measure_preimage_smul (c : G) (s : Set α) : μ ((c • ·) ⁻¹' s) = μ s :=
  (measure_preimage_smul_le μ c s).antisymm <| by
    simpa [preimage_preimage] using measure_preimage_smul_le μ c⁻¹ ((c • ·) ⁻¹' s)

@[to_additive (attr := simp)]
theorem measure_smul (c : G) (s : Set α) : μ (c • s) = μ s := by
  simpa only [preimage_smul_inv] using measure_preimage_smul μ c⁻¹ s

@[to_additive (attr := simp)]
theorem measure_inter_inv_smul (c : G) (s t : Set α) : μ (s ∩ c⁻¹ • t) = μ (c • s ∩ t) := by
  rw [← measure_smul _ c, smul_set_inter, smul_smul, mul_inv_cancel, one_smul]

@[to_additive (attr := simp)]
theorem measure_inv_smul_inter (c : G) (s t : Set α) : μ (c⁻¹ • s ∩ t) = μ (s ∩ c • t) := by
  simpa [inv_inv] using (measure_inter_inv_smul _ c⁻¹ _ _).symm

@[to_additive (attr := simp)]
theorem measure_union_inv_smul (c : G) (s t : Set α) : μ (s ∪ c⁻¹ • t) = μ (c • s ∪ t) := by
  rw [← measure_smul _ c, smul_set_union, smul_smul, mul_inv_cancel, one_smul]

@[to_additive (attr := simp)]
theorem measure_inv_smul_union (c : G) (s t : Set α) : μ (c⁻¹ • s ∪ t) = μ (s ∪ c • t) := by
  simpa [inv_inv] using (measure_union_inv_smul _ c⁻¹ _ _).symm

@[to_additive (attr := simp)]
theorem measure_sdiff_inv_smul (c : G) (s t : Set α) : μ (s \ c⁻¹ • t) = μ (c • s \ t) := by
  rw [← measure_smul _ c, smul_set_sdiff, smul_smul, mul_inv_cancel, one_smul]

@[to_additive (attr := simp)]
theorem measure_inv_smul_sdiff (c : G) (s t : Set α) : μ (c⁻¹ • s \ t) = μ (s \ c • t) := by
  simpa [inv_inv] using (measure_sdiff_inv_smul _ c⁻¹ _ _).symm

@[to_additive (attr := simp)]
theorem measure_symmDiff_inv_smul (c : G) (s t : Set α) : μ (s ∆ (c⁻¹ • t)) = μ ((c • s) ∆ t) := by
  rw [← measure_smul _ c, smul_set_symmDiff, smul_smul, mul_inv_cancel, one_smul]

@[to_additive (attr := simp)]
theorem measure_inv_smul_symmDiff (c : G) (s t : Set α) : μ ((c⁻¹ • s) ∆ t) = μ (s ∆ (c • t)) := by
  simpa [inv_inv] using (measure_symmDiff_inv_smul _ c⁻¹ _ _).symm

variable {μ}

@[to_additive]
theorem measure_smul_eq_zero_iff {s} (c : G) : μ (c • s) = 0 ↔ μ s = 0 := by
  rw [measure_smul]

@[to_additive]
theorem measure_smul_null {s} (h : μ s = 0) (c : G) : μ (c • s) = 0 :=
  (measure_smul_eq_zero_iff _).2 h

@[to_additive (attr := simp)]
theorem smul_mem_ae (c : G) {s : Set α} : c • s ∈ ae μ ↔ s ∈ ae μ := by
  simp only [mem_ae_iff, ← smul_set_compl, measure_smul_eq_zero_iff]

@[to_additive (attr := simp)]
theorem smul_ae (c : G) : c • ae μ = ae μ := by
  ext s
  simp only [mem_smul_filter, preimage_smul, smul_mem_ae]

@[to_additive (attr := simp)]
theorem eventuallyEmptyOrUniv_smul_set_ae (c : G) {s : Set α} :
    EventuallyEmptyOrUniv (c • s : Set α) (ae μ) ↔ EventuallyEmptyOrUniv s (ae μ) := by
  rw [← preimage_smul_inv, eventuallyEmptyOrUniv_preimage, Filter.map_smul, smul_ae]

@[to_additive (attr := simp)]
theorem smul_set_ae_le (c : G) {s t : Set α} : c • s ≤ᵐ[μ] c • t ↔ s ≤ᵐ[μ] t := by
  simp only [ae_subset, ← smul_set_sdiff, measure_smul_eq_zero_iff]

@[to_additive (attr := simp)]
theorem smul_set_ae_eq (c : G) {s t : Set α} : c • s =ᵐ[μ] c • t ↔ s =ᵐ[μ] t := by
  simp only [Filter.eventuallySubset_antisymm_iff, smul_set_ae_le]

end AE

/-- See also `measurePreserving_smul`. -/
@[to_additive (attr := simp) /-- See also `measurePreserving_vadd`. -/]
protected theorem map_smul {m : MeasurableSpace α} [SMul M α] (c : M) (μ : Measure α)
    [SMulInvariantMeasure M α μ] : map (c • ·) μ = μ :=
  SMulInvariantMeasure.map_smul_eq_self c

/-- If `μ` is invariant under an action and one of the maps `(c • ·)` is not a.e. measurable,
then `μ` is a Dirac measure, because of the junk value of `MeasureTheory.Measure.map`. -/
@[to_additive
/-- If `μ` is invariant under an additive action and one of the maps `(c +ᵥ ·)`
is not a.e. measurable, then `μ` is a Dirac measure,
because of the junk value of `MeasureTheory.Measure.map`. -/]
theorem exists_eq_dirac_of_not_aemeasurable_smul {m : MeasurableSpace α} [SMul M α] {c : M}
    {μ : Measure α} [SMulInvariantMeasure M α μ] (hc : ¬AEMeasurable (c • ·) μ) :
    ∃ x, μ = dirac x := by
  have hμ : μ ≠ 0 := by rintro rfl; exact hc aemeasurable_zero_measure
  exact ⟨_, (MeasureTheory.map_smul c μ).symm.trans (map_of_not_aemeasurable_of_ne_zero hc hμ)⟩

@[to_additive (attr := simp)]
theorem measurePreserving_smul {m : MeasurableSpace α} [SMul M α] [MeasurableConstSMul M α] (c : M)
    (μ : Measure α) [SMulInvariantMeasure M α μ] : MeasurePreserving (c • ·) μ μ :=
  ⟨measurable_const_smul c, MeasureTheory.map_smul c μ⟩

@[to_additive]
theorem MeasurePreserving.smulInvariantMeasure_iterateMulAct
    {f : α → α} {_ : MeasurableSpace α} {μ : Measure α} (hf : MeasurePreserving f μ μ) :
    SMulInvariantMeasure (IterateMulAct f) α μ :=
  ⟨fun n ↦ (hf.iterate n.val).map_eq⟩

@[to_additive]
theorem smulInvariantMeasure_iterateMulAct
    {f : α → α} {_ : MeasurableSpace α} {μ : Measure α} (hf : Measurable f) :
    SMulInvariantMeasure (IterateMulAct f) α μ ↔ MeasurePreserving f μ μ :=
  ⟨fun _ ↦
    have := hf.measurableSMul₂_iterateMulAct
    measurePreserving_smul (IterateMulAct.mk (f := f) 1) μ,
    MeasurePreserving.smulInvariantMeasure_iterateMulAct⟩

section SMulHomClass

universe uM uN uα uβ
variable {M : Type uM} {N : Type uN} {α : Type uα} {β : Type uβ}
  [MeasurableSpace α] [MeasurableSpace β]

@[to_additive]
theorem smulInvariantMeasure_map [SMul M α] [SMul M β]
    [MeasurableConstSMul M α] [MeasurableConstSMul M β]
    (μ : Measure α) [SMulInvariantMeasure M α μ] (f : α → β)
    (hsmul : ∀ (m : M) a, f (m • a) = m • f a) (hf : Measurable f) :
    SMulInvariantMeasure M β (map f μ) where
  map_smul_eq_self m := calc
    map (m • ·) (map f μ) = map (fun a ↦ m • f a) μ := map_map (measurable_const_smul m) hf
    _ = map (fun a ↦ f (m • a)) μ := by simp_rw [hsmul]
    _ = map f (map (m • ·) μ) := (map_map hf (measurable_const_smul m)).symm
    _ = map f μ := by rw [MeasureTheory.map_smul]

@[to_additive]
instance smulInvariantMeasure_map_smul [SMul M α] [SMul N α] [SMulCommClass N M α]
    [MeasurableConstSMul M α] [MeasurableConstSMul N α]
    (μ : Measure α) [SMulInvariantMeasure M α μ] (n : N) :
    SMulInvariantMeasure M α (map (n • ·) μ) :=
  smulInvariantMeasure_map μ _ (smul_comm n) <| measurable_const_smul _

end SMulHomClass

variable (G) {m : MeasurableSpace α} [Group G] [MulAction G α] (μ : Measure α)

variable [MeasurableConstSMul G α] in
/-- Equivalent definitions of a measure invariant under a multiplicative action of a group.

1. `SMulInvariantMeasure G α μ`;

2. for every `c : G` and a measurable set `s`, the measure of the preimage of `s` under scalar
  multiplication by `c` is equal to the measure of `s`;

3. for every `c : G` and a measurable set `s`, the measure of the image `c • s` of `s` under
  scalar multiplication by `c` is equal to the measure of `s`;

4. property 1 for any set, including non-measurable ones;

5. property 2 for any set, including non-measurable ones;

6. for any `c : G`, scalar multiplication by `c` maps `μ` to `μ`;

7. for any `c : G`, scalar multiplication by `c` is a measure-preserving map. -/
@[to_additive
/-- Equivalent definitions of a measure invariant under an additive action of a group.

1. `VAddInvariantMeasure G α μ`;

2. for every `c : G` and a measurable set `s`, the measure of the preimage of `s` under
   vector addition `(c +ᵥ ·)` is equal to the measure of `s`;

3. for every `c : G` and a measurable set `s`, the measure of the image `c +ᵥ s` of `s` under
   vector addition `(c +ᵥ ·)` is equal to the measure of `s`;

4. property 2 for any set, including non-measurable ones;

5. property 3 for any set, including non-measurable ones;

6. for any `c : G`, vector addition of `c` maps `μ` to `μ`;

7. for any `c : G`, vector addition of `c` is a measure-preserving map. -/]
theorem smulInvariantMeasure_tfae :
    List.TFAE
      [SMulInvariantMeasure G α μ,
        ∀ (c : G) (s), MeasurableSet s → μ ((c • ·) ⁻¹' s) = μ s,
        ∀ (c : G) (s), MeasurableSet s → μ (c • s) = μ s,
        ∀ (c : G) (s), μ ((c • ·) ⁻¹' s) = μ s,
        ∀ (c : G) (s), μ (c • s) = μ s,
        ∀ c : G, Measure.map (c • ·) μ = μ,
        ∀ c : G, MeasurePreserving (c • ·) μ μ] := by
  tfae_have 1 ↔ 2 := forall_measure_preimage_smul_iff.symm
  tfae_have 1 ↔ 6 := smulInvariantMeasure_iff ..
  tfae_have 6 → 7 := fun H c => ⟨measurable_const_smul c, H c⟩
  tfae_have 7 → 4 := fun H c => (H c).measure_preimage_emb (measurableEmbedding_const_smul c)
  tfae_have 4 → 5
  | H, c, s => by
    rw [← preimage_smul_inv]
    apply H
  tfae_have 5 → 3 := fun H c s _ => H c s
  tfae_have 3 → 2
  | H, c, s, hs => by
    rw [preimage_smul]
    exact H c⁻¹ s hs
  tfae_finish

variable {G}
variable [SMulInvariantMeasure G α μ]

variable {μ}
variable [MeasurableConstSMul G α] in
@[to_additive]
theorem NullMeasurableSet.smul {s} (hs : NullMeasurableSet s μ) (c : G) :
    NullMeasurableSet (c • s) μ := by
  simpa only [← preimage_smul_inv] using
    hs.preimage (measurePreserving_smul _ _).quasiMeasurePreserving

section IsMinimal

variable (G)
variable [TopologicalSpace α] [ContinuousConstSMul G α] [MulAction.IsMinimal G α] {K U : Set α}

include G in
/-- If measure `μ` is invariant under a group action and is nonzero on a compact set `K`, then it is
positive on any nonempty open set. In case of a regular measure, one can assume `μ ≠ 0` instead of
`μ K ≠ 0`, see `MeasureTheory.measure_isOpen_pos_of_smulInvariant_of_ne_zero`. -/
@[to_additive
/-- If measure `μ` is invariant under an additive group action and is nonzero on a compact set `K`,
then it is positive on any nonempty open set. In case of a regular measure, one can assume `μ ≠ 0`
instead of `μ K ≠ 0`, see `MeasureTheory.measure_isOpen_pos_of_vaddInvariant_of_ne_zero`. -/]
theorem measure_isOpen_pos_of_smulInvariant_of_compact_ne_zero [MeasurableConstSMul G α]
    (hK : IsCompact K) (hμK : μ K ≠ 0) (hU : IsOpen U) (hne : U.Nonempty) : 0 < μ U :=
  let ⟨t, ht⟩ := hK.exists_finite_cover_smul G hU hne
  pos_iff_ne_zero.2 fun hμU =>
    hμK <|
      measure_mono_null ht <|
        (measure_biUnion_null_iff t.countable_toSet).2 fun _ _ => by rwa [measure_smul]

include G

@[to_additive]
theorem isLocallyFiniteMeasure_of_smulInvariant (hU : IsOpen U) (hne : U.Nonempty) (hμU : μ U ≠ ∞) :
    IsLocallyFiniteMeasure μ := by
  refine ⟨fun x ↦ ?_⟩
  obtain ⟨g, hg⟩ := hU.exists_smul_mem G x hne
  by_cases hgm : AEMeasurable (g • · : α → α) μ
  · refine ⟨(g • ·) ⁻¹' U, (hU.preimage (continuous_const_smul g)).mem_nhds hg, ?_⟩
    calc
      μ ((g • ·) ⁻¹' U) ≤ μ.map (g • ·) U := le_map_apply hgm U
      _ = μ U := by rw [MeasureTheory.map_smul]
      _ < ∞ := hμU.lt_top
  · -- In this case, `μ` is a Dirac measure, hence it is finite.
    obtain ⟨y, rfl⟩ := exists_eq_dirac_of_not_aemeasurable_smul hgm
    exact ⟨univ, univ_mem, isFiniteMeasure_dirac.measure_univ_lt_top⟩

variable [MeasurableConstSMul G α] [Measure.Regular μ]

@[to_additive]
theorem measure_isOpen_pos_of_smulInvariant_of_ne_zero (hμ : μ ≠ 0) (hU : IsOpen U)
    (hne : U.Nonempty) : 0 < μ U :=
  let ⟨_K, hK, hμK⟩ := Regular.exists_isCompact_not_null.mpr hμ
  measure_isOpen_pos_of_smulInvariant_of_compact_ne_zero G hK hμK hU hne

@[to_additive]
theorem measure_pos_iff_nonempty_of_smulInvariant (hμ : μ ≠ 0) (hU : IsOpen U) :
    0 < μ U ↔ U.Nonempty :=
  ⟨fun h => nonempty_of_measure_ne_zero h.ne',
    measure_isOpen_pos_of_smulInvariant_of_ne_zero G hμ hU⟩

@[to_additive]
theorem measure_eq_zero_iff_eq_empty_of_smulInvariant (hμ : μ ≠ 0) (hU : IsOpen U) :
    μ U = 0 ↔ U = ∅ := by
  rw [← not_iff_not, ← Ne, ← pos_iff_ne_zero,
    measure_pos_iff_nonempty_of_smulInvariant G hμ hU, ← ne_empty_iff_nonempty]

end IsMinimal

end MeasureTheory
