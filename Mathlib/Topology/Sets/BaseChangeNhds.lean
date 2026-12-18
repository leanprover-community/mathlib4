/-
Copyright (c) 2026 Yannis Monbru-Carcelero. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yannis Monbru Carcelero
-/

module

public import Mathlib.CategoryTheory.Filtered.Final
public import Mathlib.Topology.Category.TopCat.Opens
public import Mathlib.Topology.Maps.Proper.Basic
public import Mathlib.Topology.Sets.Compacts

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Base changes among different families of neighbourhoods

This file builds base changes for `.compactsInside`, `openNhds`.

It also contains the evidences that `openRcNhds_to_openNhds`and
 `openRcNhds_to_compactNhds` are initials functors.
-/

@[expose] public section

namespace TopologicalSpace

open Set CategoryTheory Limits

variable {X : Type*} [TopologicalSpace X]

namespace Opens

/-- For `U` an open subset included in a open subset `V`, there is
a map sending compacts inside `U` to the ones inside `V` -/
@[implicit_reducible]
def baseChangeCompactsInside {U V : Opens X} (h : U ⟶ V) : U.compactsInside → V.compactsInside :=
  fun ⟨K, hK⟩ ↦ ⟨K, fun _ hx ↦ Set.mem_of_subset_of_mem (leOfHom h) (hK hx)⟩

lemma baseChangeCompactsInside_mono {U V : Opens X} (h : U ⟶ V) :
    Monotone <| baseChangeCompactsInside h :=
  fun _ _ hKL _ hx ↦ SetLike.mem_coe.mpr (hKL hx)

@[simp]
lemma baseChangeCompactsInside_comp {U V W : Opens X} (h : U ⟶ V) (k : V ⟶ W)
    (K : U.compactsInside) :
    baseChangeCompactsInside (h ≫ k) K = baseChangeCompactsInside k (baseChangeCompactsInside h K)
  := by rfl

@[simp]
lemma baseChangeCompactsInside_id {U : Opens X} (K : U.compactsInside) :
  baseChangeCompactsInside (𝟙 U) K = K := by rfl

@[deprecated (since := "2026-12-04")] alias baseChangeOpenNhds_id  :=
  baseChangeCompactsInside_id

end Opens

namespace Compacts

/-- For `K` a compact subset included in a compact subset `L`, there
is a map sending open neighbourhoods of `L` to the ones of `K` -/
@[implicit_reducible]
def baseChangeOpenNhds {K L : Compacts X} (h : K ⟶ L) : L.openNhds → K.openNhds :=
  fun ⟨U, hU⟩ ↦ ⟨U, fun _ hx ↦ Set.mem_of_subset_of_mem hU (leOfHom h hx)⟩

lemma baseChangeOpenNhds_mono {K L : Compacts X} (h : K ⟶ L) : Monotone <| baseChangeOpenNhds h :=
  fun _ _ hUV _ hx ↦ SetLike.mem_coe.mpr (hUV hx)

@[simp]
lemma baseChangeOpenNhds_comp {K L M : Compacts X} (h : K ⟶ L) (k : L ⟶ M) (U : M.openNhds) :
  baseChangeOpenNhds (h ≫ k) U = baseChangeOpenNhds h (baseChangeOpenNhds k U) := by rfl

@[simp]
lemma baseChangeOpenNhds_id {K : Compacts X} (U : K.openNhds) :
  baseChangeOpenNhds (𝟙 K) U = U := by rfl

/-- The evidence that `⊥` is initial among the compact open neighbourhoods of `⊥` -/
def isInitialBotOpensOpenNhdsBot : IsInitial (⊥ : (⊥ : Compacts X).openNhds) := .ofUniqueHom
  (fun _ ↦ homOfLE <| by tauto)
  (fun _ _ ↦ eq_of_comp_right_eq <| by tauto)

instance {K : Compacts X} [T2Space X] [LocallyCompactSpace X] :
    K.openRcNhdsToOpenNhds_mono.functor.Initial := by
  rw [Monotone.initial_functor_iff]
  intro U
  obtain ⟨L, h1, h2, h3⟩ := exists_compact_between K.isCompact U.val.isOpen U.property
  use ⟨⟨interior L, isOpen_interior⟩,
    ⟨IsCompact.of_isClosed_subset h1 isClosed_closure
      (closure_minimal interior_subset (IsCompact.isClosed h1)),
    h2⟩⟩
  exact Subset.trans interior_subset h3

instance {K : Compacts X} [T2Space X] : K.openRcNhdsToCompactNhds_mono.functor.Initial := by
  rw [Monotone.initial_functor_iff]
  intro L
  obtain ⟨U, h1, h2⟩ := exists_open_set_nhds_of_compactsNhds L
  have h3 : closure (U : Set X) ⊆ L := (IsClosed.closure_subset_iff
    (IsCompact.isClosed L.val.isCompact') ).2 h2
  exact ⟨⟨U, ⟨ IsCompact.of_isClosed_subset L.val.isCompact' isClosed_closure h3, h1⟩⟩, h3⟩

variable {Y : Type u_1} [TopologicalSpace Y] {f : X → Y} (proper_f : IsProperMap f)

/-- The preimage of a compact by a proper map as a compact -/
@[simps, implicit_reducible]
def properPreimage (K : Compacts Y) : Compacts X :=
  ⟨f ⁻¹' K.carrier, IsProperMap.isCompact_preimage proper_f K.isCompact'⟩

lemma properPreimage_mono : Monotone (properPreimage proper_f) :=
  fun _ _ ↦ preimage_mono

/-- The base change of compactNhds induced by `properPreimage` -/
@[simps, implicit_reducible]
def baseChangeCompactNhdsByProperPreimage (K : Compacts Y) (L : K.compactNhds) :
    (properPreimage proper_f K).compactNhds :=
  ⟨properPreimage proper_f L, by
    obtain ⟨U, hU1, hU2⟩ := exists_open_set_nhds_of_compactsNhds L
    exact (compactNhdsMkOfOpens _
      ((Opens.map (TopCat.ofHom ( ContinuousMap.mk f proper_f.toContinuous))).obj U)
      (preimage_mono hU1) (preimage_mono hU2)).property⟩

lemma baseChangeCompactNhdsByProperPreimage_mono (K : Compacts Y) :
    Monotone (baseChangeCompactNhdsByProperPreimage proper_f K) :=
  fun _ _ h ↦ properPreimage_mono proper_f h

instance [T2Space Y] [LocallyCompactSpace Y] (K : Compacts Y) :
    (baseChangeCompactNhdsByProperPreimage_mono proper_f K).functor.Initial := by
  rw [Monotone.initial_functor_iff]
  intro L
  obtain ⟨U, hU1, hU2⟩ := exists_open_set_nhds_of_compactsNhds L
  obtain ⟨M, hM1, hM2, hM3⟩ :=
    exists_compact_between K.isCompact'
    (isClosedMap_iff_kernImage.1 (IsProperMap.isClosedMap proper_f) U.isOpen)
    (Set.subset_kernImage_iff.2 hU1)
  use ⟨⟨M, hM1⟩,
    (compactNhdsMkOfOpens _ ⟨interior M, isOpen_interior⟩
    hM2 interior_subset).property⟩
  exact (Set.subset_kernImage_iff.1 hM3).trans hU2

end Compacts

end TopologicalSpace
