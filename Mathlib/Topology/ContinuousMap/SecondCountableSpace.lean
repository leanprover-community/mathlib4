/-
Copyright (c) 2024 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Topology.CompactOpen

/-!
# Second countable topology on `C(X, Y)`

In this file we prove that `C(X, Y)` with compact-open topology has second countable topology, if

* both `X` and `Y` have second countable topology;
* `X` and `Y` form a locally compact pair.

More generally, it suffices that the evaluation map be continuous, see
`ContinuousMap.secondCountableTopology_of_continuousEval`.
-/

public section

open scoped Topology
open Set Function Filter TopologicalSpace

namespace ContinuousMap

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

theorem compactOpen_eq_generateFrom {S : Set (Set X)} {T : Set (Set Y)}
    (hS₁ : ∀ K ∈ S, IsCompact K) (hT : IsTopologicalBasis T)
    (hS₂ : ∀ f : C(X, Y), ∀ x, ∀ V ∈ T, f x ∈ V → ∃ K ∈ S, K ∈ 𝓝 x ∧ MapsTo f K V) :
    compactOpen = .generateFrom (.image2 (fun K t ↦
      {f : C(X, Y) | MapsTo f K (⋃₀ t)}) S {t : Set (Set Y) | t.Finite ∧ t ⊆ T}) := by
  apply le_antisymm
  · apply_rules [generateFrom_anti, image2_subset_iff.mpr]
    intro K hK t ht
    exact mem_image2_of_mem (hS₁ K hK) (isOpen_sUnion fun _ h ↦ hT.isOpen <| ht.2 h)
  · refine le_of_nhds_le_nhds fun f ↦ ?_
    simp only [nhds_compactOpen, le_iInf_iff, le_principal_iff]
    intro K (hK : IsCompact K) U (hU : IsOpen U) hfKU
    simp only [TopologicalSpace.nhds_generateFrom]
    obtain ⟨t, htT, htf, hTU, hKT⟩ : ∃ t ⊆ T, t.Finite ∧ (∀ V ∈ t, V ⊆ U) ∧ f '' K ⊆ ⋃₀ t := by
      rw [hT.open_eq_sUnion' hU, mapsTo_iff_image_subset, sUnion_eq_biUnion] at hfKU
      obtain ⟨t, ht, hfin, htK⟩ :=
        (hK.image (map_continuous f)).elim_finite_subcover_image
          (b := {V | V ∈ T ∧ V ⊆ U}) (fun V hV ↦ hT.isOpen hV.1) hfKU
      replace ht : ∀ V ∈ t, V ∈ T ∧ V ⊆ U := ht
      refine ⟨t, fun _ h ↦ (ht _ h).1, hfin, fun _ h ↦ (ht _ h).2, ?_⟩
      rwa [sUnion_eq_biUnion]
    rw [image_subset_iff] at hKT
    obtain ⟨s, hsS, hsf, hKs, hst⟩ : ∃ s ⊆ S, s.Finite ∧ K ⊆ ⋃₀ s ∧ MapsTo f (⋃₀ s) (⋃₀ t) := by
      have : ∀ x ∈ K, ∃ L ∈ S, L ∈ 𝓝 x ∧ MapsTo f L (⋃₀ t) := by
        intro x hx
        rcases hKT hx with ⟨V, hVt, hxV⟩
        rcases hS₂ f x V (htT hVt) hxV with ⟨L, hLS, hLx, hLV⟩
        exact ⟨L, hLS, hLx, hLV.mono_right <| subset_sUnion_of_mem hVt⟩
      choose! L hLS hLmem hLt using this
      rcases hK.elim_nhds_subcover L hLmem with ⟨s, hsK, hs⟩
      refine ⟨L '' s, image_subset_iff.2 fun x hx ↦ hLS x <| hsK x hx, s.finite_toSet.image _,
        by rwa [sUnion_image], ?_⟩
      rw [mapsTo_sUnion, forall_mem_image]
      exact fun x hx ↦ hLt x <| hsK x hx
    have hsub : (⋂ L ∈ s, {g : C(X, Y) | MapsTo g L (⋃₀ t)}) ⊆ {g | MapsTo g K U} := by
      simp only [← ofPred_forall, ← mapsTo_iUnion, ← sUnion_eq_biUnion]
      exact fun g hg ↦ hg.mono hKs (sUnion_subset hTU)
    refine mem_of_superset ((biInter_mem hsf).2 fun L hL ↦ ?_) hsub
    refine mem_iInf_of_mem _ <| mem_iInf_of_mem ?_ <| mem_principal_self _
    exact ⟨hst.mono_left (subset_sUnion_of_mem hL), mem_image2_of_mem (hsS hL) ⟨htf, htT⟩⟩

/-- A version of `instSecondCountableTopology` with a countable family
of compact sets as a sufficient condition. -/
theorem secondCountableTopology [SecondCountableTopology Y]
    (hX : ∃ S : Set (Set X), S.Countable ∧ (∀ K ∈ S, IsCompact K) ∧
      ∀ f : C(X, Y), ∀ V, IsOpen V → ∀ x ∈ f ⁻¹' V, ∃ K ∈ S, K ∈ 𝓝 x ∧ MapsTo f K V) :
    SecondCountableTopology C(X, Y) where
  is_open_generated_countable := by
    rcases hX with ⟨S, hScount, hScomp, hS⟩
    refine ⟨_, ?_, compactOpen_eq_generateFrom (S := S) hScomp (isBasis_countableBasis _) ?_⟩
    · exact .image2 hScount (countable_ofPred_finite_subset (countable_countableBasis Y)) _
    · intro f x V hV hx
      apply hS
      exacts [isOpen_of_mem_countableBasis hV, hx]

/-- If evaluation is continuous, bases on the source and target give a subbasis
for the compact-open topology by taking interiors of mapping conditions. -/
theorem compactOpen_eq_generateFrom_interior [ContinuousEval C(X, Y) X Y]
    {B : Set (Set X)} {D : Set (Set Y)}
    (hB : IsTopologicalBasis B) (hD : IsTopologicalBasis D) :
    compactOpen = generateFrom
      (image2 (fun U V ↦ interior {g : C(X, Y) | MapsTo g U V}) B D) := by
  apply le_antisymm
  · apply le_generateFrom
    rintro _ ⟨U, -, V, -, rfl⟩
    exact isOpen_interior
  refine le_of_nhds_le_nhds fun f ↦ ?_
  simp only [nhds_compactOpen, le_iInf_iff, le_principal_iff]
  intro K (hK : IsCompact K) W (hW : IsOpen W) hf
  simp only [TopologicalSpace.nhds_generateFrom]
  have cover : ∀ x ∈ K, ∃ U ∈ B, x ∈ U ∧ ∃ V ∈ D, V ⊆ W ∧
      f ∈ interior {g : C(X, Y) | MapsTo g U V} := by
    intro x hx
    obtain ⟨V, hV, hxV, hVW⟩ := hD.exists_subset_of_mem_open (hf hx) hW
    obtain ⟨N, hN, A, hA, hNA⟩ := mem_nhds_prod_iff.mp
      ((continuous_eval (F := C(X, Y))).continuousAt (x := (f, x))
        ((hD.isOpen hV).mem_nhds hxV))
    obtain ⟨U, hU, hxU, hUA⟩ := hB.mem_nhds_iff.mp hA
    refine ⟨U, hU, hxU, V, hV, hVW, mem_interior_iff_mem_nhds.mpr ?_⟩
    exact mem_of_superset hN fun g hg y hy ↦ hNA (show (g, y) ∈ N ×ˢ A from ⟨hg, hUA hy⟩)
  choose! U hU hxU V hV hVW hint using cover
  obtain ⟨s, hs, hcov⟩ := hK.elim_nhds_subcover U
    (fun x hx ↦ (hB.isOpen (hU x hx)).mem_nhds (hxU x hx))
  have sub : (⋂ x ∈ s, interior {g : C(X, Y) | MapsTo g (U x) (V x)}) ⊆
      {g : C(X, Y) | MapsTo g K W} := by
    intro g hg y hy
    obtain ⟨x, hxs, hyx⟩ := mem_iUnion₂.mp (hcov hy)
    have hmap : MapsTo g (U x) (V x) := interior_subset (mem_iInter₂.mp hg x hxs)
    exact hVW x (hs x hxs) (hmap hyx)
  refine mem_of_superset ((biInter_mem s.finite_toSet).mpr fun x hxs ↦ ?_) sub
  have hx := hs x hxs
  refine mem_iInf_of_mem _ <| mem_iInf_of_mem ?_ <| mem_principal_self _
  exact ⟨hint x hx, mem_image2_of_mem (hU x hx) (hV x hx)⟩

/-- No separation or local compactness assumption is needed when evaluation is continuous. -/
theorem secondCountableTopology_of_continuousEval [SecondCountableTopology X]
    [SecondCountableTopology Y] [ContinuousEval C(X, Y) X Y] :
    SecondCountableTopology C(X, Y) where
  is_open_generated_countable :=
    ⟨_, (countable_countableBasis X).image2 (countable_countableBasis Y) _,
      compactOpen_eq_generateFrom_interior (isBasis_countableBasis X) (isBasis_countableBasis Y)⟩

instance instSecondCountableTopology [SecondCountableTopology X] [LocallyCompactPair X Y]
    [SecondCountableTopology Y] : SecondCountableTopology C(X, Y) :=
  secondCountableTopology_of_continuousEval

instance instSeparableSpace [SecondCountableTopology X] [LocallyCompactPair X Y]
    [SecondCountableTopology Y] : SeparableSpace C(X, Y) :=
  inferInstance

end ContinuousMap
