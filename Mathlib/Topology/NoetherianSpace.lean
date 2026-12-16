/-
Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.Topology.Homeomorph.Lemmas
public import Mathlib.Topology.Sets.Closeds

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Noetherian space

A Noetherian space is a topological space that satisfies any of the following equivalent conditions:

* `WellFoundedGT (TopologicalSpace.Opens X)`
* `WellFoundedLT (TopologicalSpace.Closeds X)`
* `∀ s : Set X, IsCompact s`
* `∀ s : TopologicalSpace.Opens X, IsCompact s`

The first is chosen as the definition, and the equivalence is shown in
`TopologicalSpace.noetherianSpace_tfae`.

Many examples of Noetherian spaces come from algebraic topology. For example, the underlying space
of a Noetherian scheme (e.g., the spectrum of a Noetherian ring) is Noetherian.

## Main Results

* `TopologicalSpace.NoetherianSpace.set`: Every subspace of a Noetherian space is Noetherian.
* `TopologicalSpace.NoetherianSpace.isCompact`: Every set in a Noetherian space is a compact set.
* `TopologicalSpace.noetherianSpace_tfae`: Describes the equivalent definitions of Noetherian
  spaces.
* `TopologicalSpace.NoetherianSpace.range`: The image of a Noetherian space under a continuous map
  is Noetherian.
* `TopologicalSpace.NoetherianSpace.iUnion`: The finite union of Noetherian spaces is Noetherian.
* `TopologicalSpace.NoetherianSpace.discrete`: A Noetherian and Hausdorff space is discrete.
* `TopologicalSpace.NoetherianSpace.exists_finset_irreducible`: Every closed subset of a Noetherian
  space is a finite union of irreducible closed subsets.
* `TopologicalSpace.NoetherianSpace.finite_irreducibleComponents`: The number of irreducible
  components of a Noetherian space is finite.
-/

public section

open Topology

variable (X Y : Type*) [TopologicalSpace X] [TopologicalSpace Y]

namespace TopologicalSpace

/-- Type class for Noetherian spaces. It is defined to be spaces whose open sets satisfies ACC. -/
@[pibase topology P000208]
abbrev NoetherianSpace : Prop := WellFoundedGT (Opens X)

theorem noetherianSpace_iff_opens : NoetherianSpace X ↔ ∀ s : Opens X, IsCompact (s : Set X) := by
  rw [NoetherianSpace, wellFoundedGT_iff_isSupFiniteCompact,
    isSupFiniteCompact_iff_all_elements_compact]
  exact forall_congr' Opens.isCompactElement_iff

instance (priority := 100) NoetherianSpace.compactSpace [h : NoetherianSpace X] : CompactSpace X :=
  ⟨(noetherianSpace_iff_opens X).mp h ⊤⟩

variable {X Y}

/-- In a Noetherian space, all sets are compact. -/
protected theorem NoetherianSpace.isCompact [NoetherianSpace X] (s : Set X) : IsCompact s := by
  refine isCompact_iff_finite_subcover.2 fun U hUo hs => ?_
  rcases ((noetherianSpace_iff_opens X).mp ‹_› ⟨⋃ i, U i, isOpen_iUnion hUo⟩).elim_finite_subcover U
    hUo Set.Subset.rfl with ⟨t, ht⟩
  exact ⟨t, hs.trans ht⟩

protected theorem _root_.Topology.IsInducing.noetherianSpace [NoetherianSpace X] {i : Y → X}
    (hi : IsInducing i) : NoetherianSpace Y :=
  (noetherianSpace_iff_opens _).2 fun _ => hi.isCompact_iff.2 (NoetherianSpace.isCompact _)

@[stacks 0052 "(1)"]
instance NoetherianSpace.set [NoetherianSpace X] (s : Set X) : NoetherianSpace s :=
  IsInducing.subtypeVal.noetherianSpace

variable (X) in
open List in
theorem noetherianSpace_tfae :
    TFAE [NoetherianSpace X,
      WellFoundedLT (Closeds X),
      ∀ s : Set X, IsCompact s,
      ∀ s : Opens X, IsCompact (s : Set X)] := by
  tfae_have 1 ↔ 2 :=
    Opens.compl_bijective.2.wellFounded_iff (@OrderIso.compl (Set X)).lt_iff_lt.symm
  tfae_have 1 ↔ 4 := noetherianSpace_iff_opens X
  tfae_have 1 → 3 := @NoetherianSpace.isCompact X _
  tfae_have 3 → 4 := fun h s => h s
  tfae_finish

@[deprecated (since := "2026-10-27")] alias noetherianSpace_TFAE := noetherianSpace_tfae

theorem noetherianSpace_iff_isCompact : NoetherianSpace X ↔ ∀ s : Set X, IsCompact s :=
  (noetherianSpace_tfae X).out 1 3

instance [NoetherianSpace X] : WellFoundedLT (Closeds X) :=
  Iff.mp ((noetherianSpace_tfae X).out 1 2) ‹_›

instance {X} : NoetherianSpace (CofiniteTopology X) := by
  simp only [noetherianSpace_iff_isCompact, isCompact_iff_ultrafilter_le_nhds,
    CofiniteTopology.nhds_eq, Ultrafilter.le_sup_iff, Filter.le_principal_iff]
  intro s f hs
  rcases f.le_cofinite_or_eq_pure with (hf | ⟨a, rfl⟩)
  · rcases Filter.nonempty_of_mem hs with ⟨a, ha⟩
    exact ⟨a, ha, Or.inr hf⟩
  · exact ⟨a, hs, Or.inl le_rfl⟩

theorem noetherianSpace_of_surjective [NoetherianSpace X] (f : X → Y) (hf : Continuous f)
    (hf' : Function.Surjective f) : NoetherianSpace Y :=
  noetherianSpace_iff_isCompact.2 <| (Set.image_surjective.mpr hf').forall.2 fun s =>
    (NoetherianSpace.isCompact s).image hf

theorem noetherianSpace_iff_of_homeomorph (f : X ≃ₜ Y) : NoetherianSpace X ↔ NoetherianSpace Y :=
  ⟨fun _ => noetherianSpace_of_surjective f f.continuous f.surjective,
    fun _ => noetherianSpace_of_surjective f.symm f.symm.continuous f.symm.surjective⟩

theorem NoetherianSpace.range [NoetherianSpace X] (f : X → Y) (hf : Continuous f) :
    NoetherianSpace (Set.range f) :=
  noetherianSpace_of_surjective (Set.rangeFactorization f) (hf.subtype_mk _)
    Set.rangeFactorization_surjective

theorem noetherianSpace_set_iff (s : Set X) :
    NoetherianSpace s ↔ ∀ t, t ⊆ s → IsCompact t := by
  simp only [noetherianSpace_iff_isCompact, IsEmbedding.subtypeVal.isCompact_iff,
    Subtype.forall_set_subtype]

@[simp]
theorem noetherian_univ_iff : NoetherianSpace (Set.univ : Set X) ↔ NoetherianSpace X :=
  noetherianSpace_iff_of_homeomorph (Homeomorph.Set.univ X)

theorem NoetherianSpace.iUnion {ι : Type*} (f : ι → Set X) [Finite ι]
    [hf : ∀ i, NoetherianSpace (f i)] : NoetherianSpace (⋃ i, f i) := by
  simp_rw [noetherianSpace_set_iff] at hf ⊢
  intro t ht
  rw [← Set.inter_eq_left.mpr ht, Set.inter_iUnion]
  exact isCompact_iUnion fun i => hf i _ Set.inter_subset_right

-- This is not an instance since it makes a loop with `t2_space_discrete`.
theorem NoetherianSpace.discrete [NoetherianSpace X] [T2Space X] : DiscreteTopology X :=
  ⟨eq_bot_iff.mpr fun _ _ => isClosed_compl_iff.mp (NoetherianSpace.isCompact _).isClosed⟩

attribute [local instance] NoetherianSpace.discrete

/-- Spaces that are both Noetherian and Hausdorff are finite. -/
theorem NoetherianSpace.finite [NoetherianSpace X] [T2Space X] : Finite X :=
  Finite.of_finite_univ (NoetherianSpace.isCompact Set.univ).finite_of_discrete

instance (priority := 100) Finite.to_noetherianSpace [Finite X] : NoetherianSpace X :=
  Finite.wellFounded_of_trans_of_irrefl _

instance (priority := 100) [IndiscreteTopology X] : NoetherianSpace X :=
  noetherianSpace_of_surjective CofiniteTopology.of.symm continuous_of_indiscreteTopology
    CofiniteTopology.of.symm.surjective

/-- In a Noetherian space, every closed set is a finite union of irreducible closed sets. -/
theorem NoetherianSpace.exists_finite_set_closeds_irreducible [NoetherianSpace X] (s : Closeds X) :
    ∃ S : Set (Closeds X), S.Finite ∧ (∀ t ∈ S, IsIrreducible (t : Set X)) ∧ s = sSup S := by
  apply wellFounded_lt.induction s; clear s
  intro s H
  rcases eq_or_ne s ⊥ with rfl | h₀
  · use ∅; simp
  · by_cases h₁ : IsPreirreducible (s : Set X)
    · replace h₁ : IsIrreducible (s : Set X) := ⟨Closeds.coe_nonempty.2 h₀, h₁⟩
      use {s}; simp [h₁]
    · simp only [isPreirreducible_iff_isClosed_union_isClosed, not_forall, not_or] at h₁
      obtain ⟨z₁, z₂, hz₁, hz₂, h, hz₁', hz₂'⟩ := h₁
      lift z₁ to Closeds X using hz₁
      lift z₂ to Closeds X using hz₂
      rcases H (s ⊓ z₁) (inf_lt_left.2 hz₁') with ⟨S₁, hSf₁, hS₁, h₁⟩
      rcases H (s ⊓ z₂) (inf_lt_left.2 hz₂') with ⟨S₂, hSf₂, hS₂, h₂⟩
      refine ⟨S₁ ∪ S₂, hSf₁.union hSf₂, by grind, ?_⟩
      rwa [sSup_union, ← h₁, ← h₂, ← inf_sup_left, left_eq_inf]

/-- In a Noetherian space, every closed set is a finite union of irreducible closed sets. -/
theorem NoetherianSpace.exists_finite_set_isClosed_irreducible [NoetherianSpace X]
    {s : Set X} (hs : IsClosed s) : ∃ S : Set (Set X), S.Finite ∧
      (∀ t ∈ S, IsClosed t) ∧ (∀ t ∈ S, IsIrreducible t) ∧ s = ⋃₀ S := by
  lift s to Closeds X using hs
  rcases NoetherianSpace.exists_finite_set_closeds_irreducible s with ⟨S, hSf, hS, rfl⟩
  refine ⟨(↑) '' S, hSf.image _, Set.forall_mem_image.2 fun S _ ↦ S.isClosed',
    Set.forall_mem_image.2 hS, ?_⟩
  lift S to Finset (Closeds X) using hSf
  simp [← Finset.sup_id_eq_sSup, Closeds.coe_finset_sup]

/-- In a Noetherian space, every closed set is a finite union of irreducible closed sets. -/
theorem NoetherianSpace.exists_finset_irreducible [NoetherianSpace X] (s : Closeds X) :
    ∃ S : Finset (Closeds X), (∀ k : S, IsIrreducible (k : Set X)) ∧ s = S.sup id := by
  simpa [Set.exists_finite_iff_finset, Finset.sup_id_eq_sSup]
    using NoetherianSpace.exists_finite_set_closeds_irreducible s

@[stacks 0052 "(2)"]
theorem NoetherianSpace.finite_irreducibleComponents [NoetherianSpace X] :
    (irreducibleComponents X).Finite := by
  obtain ⟨S : Set (Set X), hSf, hSc, hSi, hSU⟩ :=
    NoetherianSpace.exists_finite_set_isClosed_irreducible isClosed_univ (X := X)
  refine hSf.subset fun s hs => ?_
  lift S to Finset (Set X) using hSf
  rcases isIrreducible_iff_sUnion_isClosed.1 hs.1 S hSc (hSU ▸ Set.subset_univ _) with ⟨t, htS, ht⟩
  rwa [ht.antisymm (hs.2 (hSi _ htS) ht)]

@[stacks 0052 "(3)"]
theorem NoetherianSpace.exists_isOpen_nonempty_subset_irreducibleComponent [NoetherianSpace X]
    (Z : Set X) (H : Z ∈ irreducibleComponents X) :
    ∃ o : Set X, IsOpen o ∧ o.Nonempty ∧ o ⊆ Z := by
  have hα : (irreducibleComponents X).Finite := finite_irreducibleComponents
  have hZ := closure_sUnion_irreducibleComponents_sdiff_singleton hα Z H
  refine ⟨(⋃₀ (irreducibleComponents X \ {Z}))ᶜ, ?_, ?_, subset_closure.trans hZ.le⟩
  · rw [Set.sUnion_eq_biUnion, isOpen_compl_iff]
    exact hα.sdiff.isClosed_biUnion fun W hW ↦ isClosed_of_mem_irreducibleComponents W hW.1
  · contrapose! hZ
    rw [hZ, closure_empty, Set.empty_ne_iff_nonempty]
    exact H.1.nonempty

lemma NoetherianSpace.of_subset {W V : Set X} [NoetherianSpace W]
    (h : V ⊆ W) : NoetherianSpace V :=
  Topology.IsInducing.noetherianSpace (Topology.IsEmbedding.inclusion h).isInducing

lemma NoetherianSpace.inter_of_left (W V : Set X) [NoetherianSpace W] :
    NoetherianSpace (W ∩ V : Set X) := .of_subset Set.inter_subset_left

lemma NoetherianSpace.inter_of_right (W V : Set X) [NoetherianSpace V] :
    NoetherianSpace (W ∩ V : Set X) := .of_subset Set.inter_subset_right

end TopologicalSpace
