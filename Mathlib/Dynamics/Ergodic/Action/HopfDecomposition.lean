/-
Copyright (c) 2025 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Dynamics.Ergodic.Conservative
public import Mathlib.MeasureTheory.Group.FundamentalDomain

/-!
# Hopf decomposition

Consider an action of a countable group `G` on a space `α` with an s-finite measure `μ`.
In this file we prove that `α` can be decomposed into two measurable `G`-invariant sets such that

- the action on the first set is *dissipative*, i.e., it admits a measurable fundamental domain;
- the action on the second set is *conservative*, i.e., for every measurable set `s`
  of positive measure, there exist a point `x ∈ s` and `g ≠ 1` such that `g • x ∈ s`.

The first set is given as the saturation `⋃ g : G, g • s` of its fundamental domain `s`.
Neither the definitions nor the proof need the action to be (quasi) measure preserving.

We also deduce the classical version of this theorem about iterations of a single map.

## Main definitions

- `MeasureTheory.ConservativeSMul`: a typeclass saying that a group action is conservative.

## Main results

- `MeasureTheory.exists_hopf_decomposition_smul`: Hopf decomposition for a group action;
- `MeasureTheory.exists_isFundamentalDomain_conservativeSMul`: a version of the same theorem
  formulated in terms of `MeasureTheory.IsFundamentalDomain`;
- `MeasureTheory.exists_hopf_decomposition`: Hopf decomposition for a single invertible map.

## Implementation notes

We require `g ≠ 1`, not `g • x ≠ x`, in the definition of a conservative action.
In particular, if some `g ≠ 1` acts trivially, then the action is conservative.
This agrees with `MeasureTheory.IsFundamentalDomain`,
which requires `g • s` and `s` to be a.e. disjoint for all `g ≠ 1`,
and with `MeasureTheory.Conservative`, for which the identity map is conservative.
-/

public section

open Set Function Filter MeasureTheory Measure
open scoped Pointwise Topology

namespace MeasureTheory

/-- An additive action of `G` on a space `α` with measure `μ` is called *conservative*,
if for any measurable set `s` of positive measure,
there exist a point `x ∈ s` and `g ≠ 0` such that `g +ᵥ x ∈ s`. -/
class ConservativeVAdd (G α : Type*) [Zero G] [VAdd G α] {_ : MeasurableSpace α}
    (μ : Measure α) : Prop where
  /-- Use `MeasureTheory.exists_mem_vadd_mem` instead. -/
  exists_mem_vadd_mem' : ∀ ⦃s : Set α⦄, MeasurableSet s → μ s ≠ 0 →
    ∃ x ∈ s, ∃ g ≠ (0 : G), g +ᵥ x ∈ s

/-- An action of `G` on a space `α` with measure `μ` is called *conservative*,
if for any measurable set `s` of positive measure,
there exist a point `x ∈ s` and `g ≠ 1` such that `g • x ∈ s`. -/
@[to_additive]
class ConservativeSMul (G α : Type*) [One G] [SMul G α] {_ : MeasurableSpace α}
    (μ : Measure α) : Prop where
  /-- Use `MeasureTheory.exists_mem_smul_mem` instead. -/
  exists_mem_smul_mem' : ∀ ⦃s : Set α⦄, MeasurableSet s → μ s ≠ 0 →
    ∃ x ∈ s, ∃ g ≠ (1 : G), g • x ∈ s

variable {G α : Type*} {_ : MeasurableSpace α} {μ ν : Measure α} {s : Set α}

section SMul

variable [One G] [SMul G α]

variable (G) in
@[to_additive]
theorem exists_mem_smul_mem [ConservativeSMul G α μ] (hs : NullMeasurableSet s μ) (h₀ : μ s ≠ 0) :
    ∃ x ∈ s, ∃ g ≠ (1 : G), g • x ∈ s := by
  rcases hs.exists_measurable_subset_ae_eq with ⟨t, hts, htm, hst⟩
  rcases ConservativeSMul.exists_mem_smul_mem' (G := G) htm (by rwa [measure_congr hst])
    with ⟨x, hx, g, hg, hgx⟩
  exact ⟨x, hts hx, g, hg, hts hgx⟩

@[to_additive]
theorem ConservativeSMul.of_absolutelyContinuous [ConservativeSMul G α μ] (h : ν ≪ μ) :
    ConservativeSMul G α ν :=
  ⟨fun _ hsm hs₀ ↦ exists_mem_smul_mem G hsm.nullMeasurableSet (mt (@h _) hs₀)⟩

/-- **Poincaré recurrence theorem** for conservative actions of countable groups:
a.e. point of a measurable set `s` returns to `s` under the action of some `g ≠ 1`. -/
@[to_additive /-- **Poincaré recurrence theorem** for conservative actions of countable groups:
a.e. point of a measurable set `s` returns to `s` under the action of some `g ≠ 0`. -/]
theorem ae_mem_imp_exists_smul_mem [Countable G] [MeasurableConstSMul G α]
    [ConservativeSMul G α μ] (hs : MeasurableSet s) :
    ∀ᵐ x ∂μ, x ∈ s → ∃ g ≠ (1 : G), g • x ∈ s := by
  have hm : MeasurableSet (s \ ⋃ (g : G) (_ : g ≠ 1), (g • ·) ⁻¹' s) :=
    hs.diff <| .iUnion fun g ↦ .iUnion fun _ ↦ measurable_const_smul g hs
  have h₀ : μ (s \ ⋃ (g : G) (_ : g ≠ 1), (g • ·) ⁻¹' s) = 0 := by
    by_contra h
    rcases exists_mem_smul_mem G hm.nullMeasurableSet h with ⟨x, hx, g, hg, hgx⟩
    exact hx.2 <| mem_iUnion₂.2 ⟨g, hg, hgx.1⟩
  filter_upwards [measure_eq_zero_iff_ae_notMem.1 h₀] with x hx hxs
  simpa [hxs] using hx

end SMul

variable [Group G] [MulAction G α]

/-- The translates of a set are pairwise disjoint iff no point of the set returns to it. -/
@[to_additive
/-- The translates of a set are pairwise disjoint iff no point of the set returns to it. -/]
theorem pairwise_disjoint_smul_iff :
    Pairwise (Disjoint on fun g : G ↦ g • s) ↔ ∀ x ∈ s, ∀ g : G, g • x ∈ s → g = 1 := by
  refine ⟨fun h x hx g hgx ↦ ?_, fun h g₁ g₂ hne ↦ disjoint_left.2 ?_⟩
  · by_contra hg
    exact disjoint_left.1 (h hg) (smul_mem_smul_set hx) (by simpa using hgx)
  · rintro _ ⟨x, hx, rfl⟩ hx₂
    rw [mem_smul_set_iff_inv_smul_mem, smul_smul] at hx₂
    exact hne (inv_mul_eq_one.1 (h x hx _ hx₂)).symm

variable [Countable G] [MeasurableConstSMul G α]

/-- Given countably many measurable sets with pairwise disjoint translates,
there exists a measurable set with pairwise disjoint translates
whose saturation is the union of the saturations of the original sets. -/
@[to_additive /-- Given countably many measurable sets with pairwise disjoint translates,
there exists a measurable set with pairwise disjoint translates
whose saturation is the union of the saturations of the original sets. -/]
theorem exists_iUnion_smul_eq_iUnion {ι : Type*} [Countable ι] {s : ι → Set α}
    (hsm : ∀ i, MeasurableSet (s i))
    (hsd : ∀ i, Pairwise (Disjoint on fun g : G ↦ g • s i)) :
    ∃ t : Set α, MeasurableSet t ∧ Pairwise (Disjoint on fun g : G ↦ g • t) ∧
      ⋃ g : G, g • t = ⋃ i, ⋃ g : G, g • s i := by
  cases isEmpty_or_nonempty ι
  · exact ⟨∅, .empty, pairwise_disjoint_smul_iff.2 (by simp), by simp⟩
  rcases exists_surjective_nat ι with ⟨f, hf⟩
  rw [← hf.iUnion_comp fun i ↦ ⋃ g : G, g • s i]
  simp only [pairwise_disjoint_smul_iff] at hsd ⊢
  refine ⟨⋃ i, s (f i) \ ⋃ j < i, ⋃ g : G, g • s (f j), ?_, ?_, ?_⟩
  · exact .iUnion fun i ↦ (hsm (f i)).diff <| .iUnion fun j ↦ .iUnion fun _ ↦ .iUnion fun g ↦
      (hsm (f j)).const_smul g
  · simp only [iUnion_smul_eq_ofPred_exists, mem_iUnion, Set.mem_sdiff, mem_ofPred, not_exists]
    rintro x ⟨i, hxi, hi⟩ g ⟨j, hxj, hj⟩
    rcases lt_trichotomy i j with hlt | rfl | hlt
    · exact absurd (by simpa using hxi) (hj i hlt g⁻¹)
    · exact hsd (f i) x hxi g hxj
    · exact absurd hxj (hi j hlt g)
  · ext x
    simp only [iUnion_smul_eq_ofPred_exists, mem_iUnion, Set.mem_sdiff, mem_ofPred, not_exists]
    refine ⟨fun ⟨g, i, h, _⟩ ↦ ⟨i, g, h⟩, fun h ↦ ?_⟩
    classical
    rcases Nat.find_spec h with ⟨g, hg⟩
    refine ⟨g, _, hg, fun j hj g' hg' ↦ Nat.find_min h hj ⟨g' * g, ?_⟩⟩
    rwa [mul_smul]

variable (G μ)

/-- **Hopf decomposition** for an action of a countable group:
there exists a measurable set `s` such that its translates are pairwise disjoint
and the action is conservative on the complement of the saturation of `s`. -/
@[to_additive /-- **Hopf decomposition** for an action of a countable group:
there exists a measurable set `s` such that its translates are pairwise disjoint
and the action is conservative on the complement of the saturation of `s`. -/]
theorem exists_hopf_decomposition_smul [SFinite μ] :
    ∃ s : Set α, MeasurableSet s ∧ Pairwise (Disjoint on fun g : G ↦ g • s) ∧
      ConservativeSMul G α (μ.restrict (⋃ g : G, g • s)ᶜ) := by
  -- Without loss of generality, the measure is finite.
  wlog hμ : IsFiniteMeasure μ generalizing μ
  · rcases exists_isFiniteMeasure_absolutelyContinuous μ with ⟨ν, hfin, hμν, -⟩
    rcases this ν hfin with ⟨s, hsm, hsd, hsc⟩
    exact ⟨s, hsm, hsd, .of_absolutelyContinuous (hμν.restrict _)⟩
  -- Choose `s` with the maximal possible measure of the saturation.
  obtain ⟨s, ⟨hsm, hsd⟩, hmax⟩ : ∃ s : Set α,
      (MeasurableSet s ∧ Pairwise (Disjoint on fun g : G ↦ g • s)) ∧
      ∀ t : Set α, MeasurableSet t → Pairwise (Disjoint on fun g : G ↦ g • t) →
        μ (⋃ g : G, g • t) ≤ μ (⋃ g : G, g • s) := by
    set S : Set (Set α) := {s | MeasurableSet s ∧ Pairwise (Disjoint on fun g : G ↦ g • s)}
    have hS : S.Nonempty := ⟨∅, .empty, pairwise_disjoint_smul_iff.2 (by simp)⟩
    rcases exists_seq_tendsto_sSup (hS.image fun s ↦ μ (⋃ g : G, g • s)) (OrderTop.bddAbove _)
      with ⟨u, -, hu, huS⟩
    choose s hsS hsu using huS
    rcases exists_iUnion_smul_eq_iUnion (fun i ↦ (hsS i).1) (fun i ↦ (hsS i).2)
      with ⟨t, htm, htd, ht⟩
    refine ⟨t, ⟨htm, htd⟩, fun t' htm' htd' ↦ ?_⟩
    refine (le_sSup (mem_image_of_mem (fun s ↦ μ (⋃ g : G, g • s))
      (show t' ∈ S from ⟨htm', htd'⟩))).trans ?_
    refine le_of_tendsto' hu fun i ↦ ?_
    rw [← hsu, ht]
    exact measure_mono <| subset_iUnion (fun i ↦ ⋃ g : G, g • s i) i
  have hsatm : MeasurableSet (⋃ g : G, g • s) := .iUnion hsm.const_smul
  refine ⟨s, hsm, hsd, ⟨fun t htm ht₀ ↦ ?_⟩⟩
  rw [restrict_apply htm] at ht₀
  -- If no point of `t` returns to `t`, then we can add `t \ ⋃ g, g • s` to `s`,
  -- which contradicts maximality.
  by_contra! H
  set t' := t ∩ (⋃ g : G, g • s)ᶜ
  have htm' : MeasurableSet t' := htm.inter hsatm.compl
  have htd' : Pairwise (Disjoint on fun g : G ↦ g • t') :=
    pairwise_disjoint_smul_iff.2 fun x hx g hgx ↦ by_contra fun hg ↦ H x hx.1 g hg hgx.1
  rcases exists_iUnion_smul_eq_iUnion (G := G) (s := fun n ↦ if n = 0 then s else t')
    (fun i ↦ by split_ifs <;> assumption)
    (fun i ↦ by split_ifs <;> assumption) with ⟨u, hum, hud, hu⟩
  have hsub : (⋃ g : G, g • s) ∪ t' ⊆ ⋃ g : G, g • u := by
    rw [hu]
    refine union_subset (subset_iUnion_of_subset 0 (by simp)) (subset_iUnion_of_subset 1 ?_)
    exact subset_iUnion_of_subset 1 (by simp)
  have hle := (measure_mono hsub).trans (hmax u hum hud)
  rw [measure_union (disjoint_compl_right.mono_right inter_subset_right) htm'] at hle
  exact hle.not_gt <| ENNReal.lt_add_right (measure_ne_top _ _) ht₀

/-- **Hopf decomposition** for an action of a countable group,
formulated in terms of `MeasureTheory.IsFundamentalDomain`:
there exists a measurable `G`-invariant set `D` such that the action on `D`
has a measurable fundamental domain and the action on `Dᶜ` is conservative. -/
@[to_additive exists_isAddFundamentalDomain_conservativeVAdd
/-- **Hopf decomposition** for an action of a countable group,
formulated in terms of `MeasureTheory.IsAddFundamentalDomain`:
there exists a measurable `G`-invariant set `D` such that the action on `D`
has a measurable fundamental domain and the action on `Dᶜ` is conservative. -/]
theorem exists_isFundamentalDomain_conservativeSMul [SFinite μ] :
    ∃ D : Set α, MeasurableSet D ∧ (∀ g : G, g • D = D) ∧
      (∃ s ⊆ D, MeasurableSet s ∧ IsFundamentalDomain G s (μ.restrict D)) ∧
      ConservativeSMul G α (μ.restrict Dᶜ) := by
  rcases exists_hopf_decomposition_smul G μ with ⟨s, hsm, hsd, hsc⟩
  have hD : MeasurableSet (⋃ g : G, g • s) := .iUnion hsm.const_smul
  refine ⟨⋃ g : G, g • s, hD, fun g ↦ ?_, ⟨s, ?_, hsm, hsm.nullMeasurableSet, ?_, ?_⟩, hsc⟩
  · simp only [smul_set_iUnion, smul_smul]
    exact (Equiv.mulLeft g).surjective.iUnion_comp fun g ↦ g • s
  · exact subset_iUnion_of_subset 1 (by simp)
  · filter_upwards [ae_restrict_mem hD] with x hx
    simpa only [iUnion_smul_eq_ofPred_exists, mem_ofPred] using hx
  · exact hsd.mono fun _ _ h ↦ h.aedisjoint

omit [Group G] [MulAction G α] [Countable G] [MeasurableConstSMul G α] in
variable {μ} in
/-- **Hopf decomposition** for a single map: if `e` is an invertible bimeasurable non-singular map,
then there exists a measurable set `s` such that its images under the integer powers of `e`
are pairwise disjoint and `e` is conservative on the complement of the union of these images. -/
theorem exists_hopf_decomposition [SFinite μ] {e : Equiv.Perm α}
    (he : QuasiMeasurePreserving e μ μ) (hem : Measurable e) (hem' : Measurable e.symm) :
    ∃ s : Set α, MeasurableSet s ∧ Pairwise (Disjoint on fun n : ℤ ↦ (e ^ n) '' s) ∧
      Conservative e (μ.restrict (⋃ n : ℤ, (e ^ n) '' s)ᶜ) := by
  let _ : MulAction (Multiplicative ℤ) α := .compHom α (zpowersHom (Equiv.Perm α) e)
  have smul_def (n : Multiplicative ℤ) (x : α) : n • x = (e ^ n.toAdd) x := rfl
  have : Countable (Multiplicative ℤ) := inferInstanceAs (Countable ℤ)
  have : MeasurableConstSMul (Multiplicative ℤ) α := ⟨fun n ↦ hem.equivZPow hem' n.toAdd⟩
  rcases exists_hopf_decomposition_smul (Multiplicative ℤ) μ with ⟨s, hsm, hsd, hsc⟩
  refine ⟨s, hsm, hsd, he.restrict ?_, fun t htm ht₀ ↦ ?_⟩
  · intro x hx hx'
    rcases mem_iUnion.1 hx' with ⟨n, y, hy, hyx⟩
    refine hx <| mem_iUnion.2 ⟨n - 1, y, hy, e.injective ?_⟩
    rw [← hyx, ← Equiv.Perm.mul_apply, ← zpow_one_add, add_sub_cancel]
  · rcases hsc.exists_mem_smul_mem' htm ht₀ with ⟨x, hx, n, hn, hnx⟩
    rw [smul_def] at hnx
    replace hn : n.toAdd ≠ 0 := hn
    rcases Int.eq_nat_or_neg n.toAdd with ⟨m, hm | hm⟩ <;> rw [hm] at hn hnx
    · exact ⟨x, hx, m, by simpa using hn, by simpa [← Equiv.Perm.iterate_eq_pow] using hnx⟩
    · refine ⟨_, hnx, m, by simpa using hn, ?_⟩
      rw [← Equiv.Perm.coe_pow, ← Equiv.Perm.mul_apply, ← zpow_natCast, ← zpow_add]
      simpa using hx

end MeasureTheory
