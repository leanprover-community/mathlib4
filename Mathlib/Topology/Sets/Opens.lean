/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Mario Carneiro, Floris van Doorn
-/
module

public import Mathlib.Order.CompactlyGenerated.Basic
public import Mathlib.Order.Copy
public import Mathlib.Order.Hom.CompleteLattice
public import Mathlib.Topology.Compactness.Bases
public import Mathlib.Topology.ContinuousMap.Basic

import Mathlib.Data.Fintype.Option

/-!
# Open sets

## Summary

We define the subtype of open sets in a topological space.

## Main Definitions

### Bundled open sets

* `TopologicalSpace.Opens X` is the type of open subsets of a topological space `X`.
* `TopologicalSpace.Opens.IsBasis` is a predicate saying that a set of `Opens`s form a topological
  basis.
* `TopologicalSpace.Opens.comap`: preimage of an open set under a continuous map as a `FrameHom`.
* `Homeomorph.opensCongr`: order-preserving equivalence between open sets in the domain and the
  codomain of a homeomorphism.

### Bundled open neighborhoods

* `TopologicalSpace.OpenNhdsOf x` is the type of open subsets of a topological space `X` containing
  `x : X`.
* `TopologicalSpace.OpenNhdsOf.comap f x U` is the preimage of open neighborhood `U` of `f x` under
  `f : C(X, Y)`.

## Main results

We define order structures on both `Opens X` (`CompleteLattice`, `Frame`) and `OpenNhdsOf x`
(`OrderTop`, `DistribLattice`).

## TODO

* Rename `TopologicalSpace.Opens` to `Open`?
* Port the `auto_cases` tactic version (as a plugin if the ported `auto_cases` will allow plugins).
-/

@[expose] public section

universe u

open Filter Function Order Set

open Topology

variable {ι X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace TopologicalSpace

variable (X) in
/-- The type of open subsets of a topological space. -/
structure Opens where
  /-- The underlying set of a bundled `TopologicalSpace.Opens` object. -/
  carrier : Set X
  /-- The `TopologicalSpace.Opens.carrier _` is an open set. -/
  is_open' : IsOpen carrier

namespace Opens

instance : SetLike (Opens X) X where
  coe := Opens.carrier
  coe_injective := fun ⟨_, _⟩ ⟨_, _⟩ _ => by congr

instance : PartialOrder (Opens X) := fast_instance% .ofSetLike (Opens X)

instance : CanLift (Set X) (Opens X) (↑) IsOpen :=
  ⟨fun s h => ⟨⟨s, h⟩, rfl⟩⟩

instance instSecondCountableOpens [SecondCountableTopology X] (U : Opens X) :
    SecondCountableTopology U := inferInstanceAs (SecondCountableTopology U.carrier)

theorem «forall» {p : Opens X → Prop} : (∀ U, p U) ↔ ∀ (U : Set X) (hU : IsOpen U), p ⟨U, hU⟩ :=
  ⟨fun h _ _ => h _, fun h _ => h _ _⟩

@[simp] theorem carrier_eq_coe (U : Opens X) : U.carrier = ↑U := rfl

/-- the coercion `Opens X → Set X` applied to a pair is the same as taking the first component -/
@[simp]
theorem coe_mk {U : Set X} {hU : IsOpen U} : ↑(⟨U, hU⟩ : Opens X) = U :=
  rfl

@[simp]
theorem mem_mk {x : X} {U : Set X} {h : IsOpen U} : x ∈ mk U h ↔ x ∈ U := Iff.rfl

protected theorem nonempty_coeSort {U : Opens X} : Nonempty U ↔ (U : Set X).Nonempty :=
  Set.nonempty_coe_sort

-- TODO: should this theorem be proved for a `SetLike`?
protected theorem nonempty_coe {U : Opens X} : (U : Set X).Nonempty ↔ ∃ x, x ∈ U :=
  Iff.rfl

@[ext] -- TODO: replace with `∀ x, x ∈ U ↔ x ∈ V`?
theorem ext {U V : Opens X} (h : (U : Set X) = V) : U = V :=
  SetLike.coe_injective h

theorem coe_inj {U V : Opens X} : (U : Set X) = V ↔ U = V :=
  SetLike.ext'_iff.symm

/-- A version of `Set.inclusion` not requiring definitional abuse -/
abbrev inclusion {U V : Opens X} (h : U ≤ V) : U → V := Set.inclusion h

protected theorem isOpen (U : Opens X) : IsOpen (U : Set X) :=
  U.is_open'

@[simp] theorem mk_coe (U : Opens X) : mk (↑U) U.isOpen = U := rfl

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (U : Opens X) : Set X := U

initialize_simps_projections Opens (carrier → coe, as_prefix coe)

/-- The interior of a set, as an element of `Opens`. -/
@[simps]
protected def interior (s : Set X) : Opens X :=
  ⟨interior s, isOpen_interior⟩

@[simp]
theorem mem_interior {s : Set X} {x : X} : x ∈ Opens.interior s ↔ x ∈ _root_.interior s := .rfl

theorem gc : GaloisConnection ((↑) : Opens X → Set X) Opens.interior := fun U _ =>
  ⟨fun h => interior_maximal h U.isOpen, fun h => le_trans h interior_subset⟩

/-- The Galois coinsertion between sets and opens. -/
def gi : GaloisCoinsertion (↑) (@Opens.interior X _) where
  choice s hs := ⟨s, interior_eq_iff_isOpen.mp <| le_antisymm interior_subset hs⟩
  gc := gc
  u_l_le _ := interior_subset
  choice_eq _s hs := le_antisymm hs interior_subset

instance : CompleteLattice (Opens X) :=
  fast_instance% CompleteLattice.copy (GaloisCoinsertion.liftCompleteLattice gi)
    -- le
    (fun U V => (U : Set X) ⊆ V) rfl
    -- top
    ⟨univ, isOpen_univ⟩ (ext interior_univ.symm)
    -- bot
    ⟨∅, isOpen_empty⟩ rfl
    -- sup
    (fun U V => ⟨↑U ∪ ↑V, U.is_open'.union V.is_open'⟩) rfl
    -- inf
    (fun U V => ⟨↑U ∩ ↑V, U.is_open'.inter V.is_open'⟩)
    (funext₂ fun U V => ext (U.is_open'.inter V.is_open').interior_eq.symm)
    -- sSup
    (fun S => ⟨⋃ s ∈ S, ↑s, isOpen_biUnion fun s _ => s.is_open'⟩)
    (funext fun _ => ext sSup_image.symm)
    -- sInf
    _ rfl

@[simp]
theorem mk_inf_mk {U V : Set X} {hU : IsOpen U} {hV : IsOpen V} :
    (⟨U, hU⟩ ⊓ ⟨V, hV⟩ : Opens X) = ⟨U ⊓ V, IsOpen.inter hU hV⟩ :=
  rfl

@[simp, norm_cast]
theorem coe_inf (s t : Opens X) : (↑(s ⊓ t) : Set X) = ↑s ∩ ↑t :=
  rfl

@[simp]
lemma mem_inf {s t : Opens X} {x : X} : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t := Iff.rfl

instance : IsMemInf (Opens X) X where

@[simp, norm_cast]
theorem coe_sup (s t : Opens X) : (↑(s ⊔ t) : Set X) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem mem_sup {s t : Opens X} {x : X} : x ∈ (s ⊔ t) ↔ x ∈ s ∨ x ∈ t :=
  .rfl

instance : IsMemSup (Opens X) X where

@[simp, norm_cast]
theorem coe_bot : ((⊥ : Opens X) : Set X) = ∅ :=
  rfl

@[simp]
lemma mem_bot {x : X} : x ∈ (⊥ : Opens X) ↔ False := Iff.rfl

@[simp] theorem mk_empty : (⟨∅, isOpen_empty⟩ : Opens X) = ⊥ := rfl

@[simp, norm_cast]
theorem coe_eq_empty {U : Opens X} : (U : Set X) = ∅ ↔ U = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

@[simp]
lemma mem_top (x : X) : x ∈ (⊤ : Opens X) := trivial

@[simp, norm_cast]
theorem coe_top : ((⊤ : Opens X) : Set X) = Set.univ :=
  rfl

@[simp] theorem mk_univ : (⟨univ, isOpen_univ⟩ : Opens X) = ⊤ := rfl

@[simp, norm_cast]
theorem coe_eq_univ {U : Opens X} : (U : Set X) = univ ↔ U = ⊤ :=
  SetLike.coe_injective.eq_iff' rfl

@[simp, norm_cast]
theorem coe_sSup {S : Set (Opens X)} : (↑(sSup S) : Set X) = ⋃ i ∈ S, ↑i :=
  rfl

@[simp, norm_cast]
theorem coe_finset_sup (f : ι → Opens X) (s : Finset ι) : (↑(s.sup f) : Set X) = s.sup ((↑) ∘ f) :=
  map_finset_sup (⟨⟨(↑), coe_sup⟩, coe_bot⟩ : SupBotHom (Opens X) (Set X)) _ _

@[simp, norm_cast]
theorem coe_finset_inf (f : ι → Opens X) (s : Finset ι) : (↑(s.inf f) : Set X) = s.inf ((↑) ∘ f) :=
  map_finset_inf (⟨⟨(↑), coe_inf⟩, coe_top⟩ : InfTopHom (Opens X) (Set X)) _ _

@[simp, norm_cast]
lemma coe_disjoint {s t : Opens X} : Disjoint (s : Set X) t ↔ Disjoint s t := by
  simp [disjoint_iff, ← SetLike.coe_set_eq]

instance : Inhabited (Opens X) := ⟨⊥⟩

instance [IsEmpty X] : Unique (Opens X) where
  uniq _ := ext <| Subsingleton.elim _ _

instance [Nonempty X] : Nontrivial (Opens X) where
  exists_pair_ne := ⟨⊥, ⊤, mt coe_inj.2 empty_ne_univ⟩

@[simp, norm_cast]
theorem coe_iSup {ι} (s : ι → Opens X) : ((⨆ i, s i : Opens X) : Set X) = ⋃ i, s i := by
  simp [iSup]

lemma coe_iInf {ι : Type*} [Finite ι] (U : ι → TopologicalSpace.Opens X) :
    (((⨅ i, U i) : Opens X) : Set X) = ⋂ i, U i := by
  induction ι using Finite.induction_empty_option with
  | of_equiv e ih => rw [← e.iInf_comp, ← e.surjective.iInter_comp, ih]
  | h_empty => simp
  | h_option ih => rw [iInf_option, Set.iInter_option, Opens.coe_inf, ih]

theorem iSup_def {ι} (s : ι → Opens X) :
    ⨆ i, s i = ⟨⋃ i, s i, isOpen_iUnion fun i => (s i).is_open'⟩ :=
  ext <| coe_iSup s

@[simp]
theorem iSup_mk {ι} (s : ι → Set X) (h : ∀ i, IsOpen (s i)) :
    (⨆ i, ⟨s i, h i⟩ : Opens X) = ⟨⋃ i, s i, isOpen_iUnion h⟩ :=
  iSup_def _

@[simp]
theorem mem_iSup {ι} {x : X} {s : ι → Opens X} : x ∈ iSup s ↔ ∃ i, x ∈ s i := by
  rw [← SetLike.mem_coe]
  simp

@[simp]
theorem mem_sSup {Us : Set (Opens X)} {x : X} : x ∈ sSup Us ↔ ∃ u ∈ Us, x ∈ u := by
  simp_rw [sSup_eq_iSup, mem_iSup, exists_prop]

instance instFrame : Frame (Opens X) := fast_instance% .ofMinimalAxioms {
  inf_sSup_le_iSup_inf a s :=
    (ext <| by simp only [coe_inf, coe_iSup, coe_sSup, Set.inter_iUnion₂]).le }

theorem mem_himp {U V : Opens X} {x : X} : x ∈ U ⇨ V ↔ ∃ W : Opens X, W ⊓ U ≤ V ∧ x ∈ W := by
  simp [himp_eq_sSup]

theorem himp_def {U V : Opens X} : U ⇨ V = Opens.interior ((U : Set X) ⇨ V) := by
  ext x
  simp_rw [BooleanAlgebra.himp_eq, coe_interior, _root_.mem_interior,
    SetLike.mem_coe, mem_himp, ← SetLike.coe_subset_coe, coe_inf, inter_subset]
  exact ⟨fun ⟨⟨W, hW⟩, hsub, hx⟩ => ⟨W, union_comm _ _ ▸ hsub, hW, hx⟩,
    fun ⟨W, hsub, hW, hx⟩ => ⟨⟨W, hW⟩, union_comm _ _ ▸ hsub, hx⟩⟩

theorem coe_himp {U V : Opens X} : ↑(U ⇨ V) = interior ((U : Set X) ⇨ V) := by
  rw [himp_def, coe_interior]

theorem mem_compl {U : Opens X} {x : X} : x ∈ Uᶜ ↔ ∃ V : Opens X, Disjoint V U ∧ x ∈ V := by
  simp [compl_eq_sSup_disjoint]

theorem interior_compl {U : Opens X} : Opens.interior (U : Set X)ᶜ = Uᶜ := by
  simp [← himp_bot, himp_def]

theorem coe_compl_eq_interior_compl {U : Opens X} : ↑(Uᶜ) = interior (U : Set X)ᶜ := by
  rw [← interior_compl, coe_interior]

/-- The coercion from open sets to sets as a `FrameHom`. -/
@[simps] protected def frameHom : FrameHom (Opens X) (Set X) where
  toFun := (·)
  map_inf' _ _ := rfl
  map_top' := rfl
  map_sSup' _ := by simp

theorem isOpenEmbedding' (U : Opens X) : IsOpenEmbedding (Subtype.val : U → X) :=
  U.isOpen.isOpenEmbedding_subtypeVal

theorem isOpenEmbedding_of_le {U V : Opens X} (i : U ≤ V) :
    IsOpenEmbedding (Set.inclusion <| SetLike.coe_subset_coe.2 i) where
  toIsEmbedding := .inclusion i
  isOpen_range := by
    rw [Set.range_inclusion i]
    exact U.isOpen.preimage continuous_subtypeVal

theorem not_nonempty_iff_eq_bot (U : Opens X) : ¬Set.Nonempty (U : Set X) ↔ U = ⊥ := by
  rw [← coe_inj, coe_bot, ← Set.not_nonempty_iff_eq_empty]

theorem ne_bot_iff_nonempty (U : Opens X) : U ≠ ⊥ ↔ Set.Nonempty (U : Set X) := by
  rw [Ne, ← not_nonempty_iff_eq_bot, not_not]

theorem eq_bot_or_top [IndiscreteTopology X] (U : Opens X) :
    U = ⊥ ∨ U = ⊤ := by
  rw [← coe_eq_empty, ← coe_eq_univ, ← IndiscreteTopology.isOpen_iff]
  exact U.is_open'

instance [Nonempty X] [IndiscreteTopology X] : IsSimpleOrder (Opens X) where
  eq_bot_or_eq_top := eq_bot_or_top

/-- A set of `opens X` is a basis if the set of corresponding sets is a topological basis. -/
def IsBasis (B : Set (Opens X)) : Prop :=
  IsTopologicalBasis (((↑) : _ → Set X) '' B)

theorem isBasis_iff_nbhd {B : Set (Opens X)} :
    IsBasis B ↔ ∀ {U : Opens X} {x}, x ∈ U → ∃ U' ∈ B, x ∈ U' ∧ U' ≤ U := by
  constructor <;> intro h
  · rintro ⟨sU, hU⟩ x hx
    rcases h.mem_nhds_iff.mp (IsOpen.mem_nhds hU hx) with ⟨sV, ⟨⟨V, H₁, H₂⟩, hsV⟩⟩
    refine ⟨V, H₁, ?_⟩
    cases V
    dsimp at H₂
    subst H₂
    exact hsV
  · refine isTopologicalBasis_of_isOpen_of_nhds ?_ ?_
    · rintro sU ⟨U, -, rfl⟩
      exact U.is_open'
    · intro x sU hx hsU
      rcases @h ⟨sU, hsU⟩ x hx with ⟨V, hV, H⟩
      exact ⟨V, ⟨V, hV, rfl⟩, H⟩

theorem isBasis_iff_cover {B : Set (Opens X)} :
    IsBasis B ↔ ∀ U : Opens X, ∃ Us, Us ⊆ B ∧ U = sSup Us := by
  constructor
  · intro hB U
    refine ⟨{ V : Opens X | V ∈ B ∧ V ≤ U }, fun U hU => hU.left, ext ?_⟩
    rw [coe_sSup, hB.open_eq_sUnion' U.isOpen]
    simp_rw [sUnion_eq_biUnion, iUnion, mem_ofPred_eq, iSup_and, iSup_image]
    rfl
  · intro h
    rw [isBasis_iff_nbhd]
    intro U x hx
    rcases h U with ⟨Us, hUs, rfl⟩
    rcases mem_sSup.1 hx with ⟨U, Us, xU⟩
    exact ⟨U, hUs Us, xU, le_sSup Us⟩

lemma IsBasis.exists_iSup_eq {X : Type u} [TopologicalSpace X] {ι : Type*}
    {U : ι → TopologicalSpace.Opens X} (hU : TopologicalSpace.Opens.IsBasis (Set.range U))
    (W : TopologicalSpace.Opens X) : ∃ (κ : Type u) (a : κ → ι), W = ⨆ (k : κ), U (a k) := by
  obtain ⟨Us, hsub, hUs⟩ := Opens.isBasis_iff_cover.mp hU W
  choose a ha using hsub
  use Us, fun i ↦ a i.property
  simp [hUs, ha, sSup_eq_iSup' Us]

lemma IsBasis.exists_iSup_eq_of_isCompact {X : Type u} [TopologicalSpace X] {ι : Type*}
    {U : ι → TopologicalSpace.Opens X} (hU : TopologicalSpace.Opens.IsBasis (Set.range U))
    (W : TopologicalSpace.Opens X) (hW : IsCompact W.carrier) :
    ∃ (κ : Type u) (_ : Finite κ) (a : κ → ι), W = ⨆ (k : κ), U (a k) := by
  obtain ⟨κ, a, heq⟩ := hU.exists_iSup_eq W
  obtain ⟨s, hs⟩ := hW.elim_finite_subcover _ (fun k : κ ↦ (U (a k)).is_open') (by simp [heq])
  use s, s.finite_toSet, a ∘ Subtype.val
  refine le_antisymm ?_ ?_
  · simpa [← SetLike.coe_subset_coe, Set.iUnion_subtype]
  · rw [heq, iSup_le_iff]
    intro i
    exact le_iSup_of_le _ le_rfl

/-- If `X` has a basis consisting of compact opens, then an open set in `X` is compact open iff
  it is a finite union of some elements in the basis -/
theorem IsBasis.isCompact_open_iff_eq_finite_iUnion {ι : Type*} (b : ι → Opens X)
    (hb : IsBasis (Set.range b)) (hb' : ∀ i, IsCompact (b i : Set X)) (U : Set X) :
    IsCompact U ∧ IsOpen U ↔ ∃ s : Set ι, s.Finite ∧ U = ⋃ i ∈ s, b i := by
  apply isCompact_open_iff_eq_finite_iUnion_of_isTopologicalBasis fun i : ι => (b i).carrier
  · convert (config := { transparency := .default }) hb
    ext
    simp
  · exact hb'

lemma IsBasis.exists_finite_of_isCompact {B : Set (Opens X)} (hB : IsBasis B) {U : Opens X}
    (hU : IsCompact U.carrier) : ∃ Us ⊆ B, Us.Finite ∧ U = sSup Us := by
  classical
  obtain ⟨Us', hsub, hsup⟩ := isBasis_iff_cover.mp hB U
  obtain ⟨t, ht⟩ := hU.elim_finite_subcover (fun s : Us' ↦ s.val) (fun s ↦ s.val.is_open')
    (by simp [hsup])
  refine ⟨Finset.image Subtype.val t, subset_trans (by simp) hsub, Finset.finite_toSet _, ?_⟩
  exact le_antisymm (subset_trans (a := U.carrier) ht (by simp))
    (le_trans (sSup_le_sSup (by simp)) hsup.ge)

lemma IsBasis.le_iff {X} {t₁ t₂ : TopologicalSpace X}
    {Us : Set (Opens X)} (hUs : @IsBasis X t₂ Us) :
    t₁ ≤ t₂ ↔ ∀ U ∈ Us, IsOpen[t₁] U := by
  conv_lhs => rw [hUs.eq_generateFrom]
  simp [Set.subset_def, le_generateFrom_iff_subset_isOpen]

lemma isBasis_sigma {ι : Type*} {X : ι → Type*} [∀ i, TopologicalSpace (X i)]
    {B : ∀ i, Set (Opens (X i))} (hB : ∀ i, IsBasis (B i)) :
    IsBasis (⋃ i : ι,
      (fun U ↦ ⟨Sigma.mk i '' U.carrier, isOpenMap_sigmaMk _ U.is_open'⟩) '' B i) := by
  convert TopologicalSpace.IsTopologicalBasis.sigma hB
  simp only [IsBasis, Set.image_iUnion, ← Set.image_comp]
  simp

lemma IsBasis.of_isInducing {B : Set (Opens Y)} (H : IsBasis B) {f : X → Y} (h : IsInducing f) :
    IsBasis { ⟨f ⁻¹' U, U.is_open'.preimage h.continuous⟩ | U ∈ B } := by
  simp only [IsBasis] at H ⊢
  convert h.isTopologicalBasis H
  ext; simp

@[simp]
theorem isCompactElement_iff (s : Opens X) :
    IsCompactElement s ↔ IsCompact (s : Set X) := by
  rw [isCompact_iff_finite_subcover, isCompactElement_iff_exists_le_iSup_of_le_iSup]
  refine ⟨?_, fun H ι U hU => ?_⟩
  · introv H hU hU'
    obtain ⟨t, ht⟩ := H ι (fun i => ⟨U i, hU i⟩) (by simpa)
    refine ⟨t, Set.Subset.trans ht ?_⟩
    rw [coe_finset_sup, Finset.sup_eq_iSup]
    rfl
  · obtain ⟨t, ht⟩ :=
      H (fun i => U i) (fun i => (U i).isOpen) (by simpa using show (s : Set X) ⊆ ↑(iSup U) from hU)
    refine ⟨t, Set.Subset.trans ht ?_⟩
    simp only [Set.iUnion_subset_iff]
    change ∀ i ∈ t, U i ≤ t.sup U
    exact fun i => Finset.le_sup

/-- The preimage of an open set, as an open set. -/
def comap (f : C(X, Y)) : FrameHom (Opens Y) (Opens X) where
  toFun s := ⟨f ⁻¹' s, s.is_open'.preimage f.continuous⟩
  map_sSup' s := ext <| by simp only [coe_sSup, preimage_iUnion, biUnion_image, coe_mk]
  map_inf' _ _ := rfl
  map_top' := rfl

@[simp]
theorem comap_id : comap (ContinuousMap.id X) = FrameHom.id _ :=
  FrameHom.ext fun _ => ext rfl

@[gcongr]
theorem comap_mono (f : C(X, Y)) {s t : Opens Y} (h : s ≤ t) : comap f s ≤ comap f t :=
  OrderHomClass.mono (comap f) h

@[simp]
theorem coe_comap (f : C(X, Y)) (U : Opens Y) : ↑(comap f U) = f ⁻¹' U :=
  rfl

@[simp]
theorem mem_comap {f : C(X, Y)} {U : Opens Y} {x : X} : x ∈ comap f U ↔ f x ∈ U := .rfl

protected theorem comap_comp (g : C(Y, Z)) (f : C(X, Y)) :
    comap (g.comp f) = (comap f).comp (comap g) :=
  rfl

protected theorem comap_comap (g : C(Y, Z)) (f : C(X, Y)) (U : Opens Z) :
    comap f (comap g U) = comap (g.comp f) U :=
  rfl

theorem comap_injective [T0Space Y] : Injective (comap : C(X, Y) → FrameHom (Opens Y) (Opens X)) :=
  fun f g h =>
  ContinuousMap.ext fun a =>
    Inseparable.eq <|
      inseparable_iff_forall_isOpen.2 fun s hs =>
        have : comap f ⟨s, hs⟩ = comap g ⟨s, hs⟩ := congr($h ⟨_, hs⟩)
        show a ∈ f ⁻¹' s ↔ a ∈ g ⁻¹' s from Set.ext_iff.1 (coe_inj.2 this) a

/-- A homeomorphism induces an order-preserving equivalence on open sets, by taking comaps. -/
@[simps -fullyApplied apply]
def _root_.Homeomorph.opensCongr (f : X ≃ₜ Y) : Opens X ≃o Opens Y where
  toFun := Opens.comap f.symm.toContinuousMap
  invFun := Opens.comap f.toContinuousMap
  left_inv _ := ext <| f.toEquiv.preimage_symm_preimage _
  right_inv _ := ext <| f.toEquiv.symm_preimage_preimage _
  map_rel_iff' := by
    simp only [← SetLike.coe_subset_coe]; exact f.symm.surjective.preimage_subset_preimage_iff

@[simp]
theorem _root_.Homeomorph.opensCongr_symm (f : X ≃ₜ Y) : f.opensCongr.symm = f.symm.opensCongr :=
  rfl

instance [Finite X] : Finite (Opens X) :=
  Finite.of_injective _ SetLike.coe_injective

end Opens

/-- The open neighborhoods of a point. See also `Opens` or `nhds`. -/
structure OpenNhdsOf (x : X) extends Opens X where
  /-- The point `x` belongs to every `U : TopologicalSpace.OpenNhdsOf x`. -/
  mem' : x ∈ carrier

namespace OpenNhdsOf

variable {x : X}

theorem toOpens_injective : Injective (toOpens : OpenNhdsOf x → Opens X)
  | ⟨_, _⟩, ⟨_, _⟩, rfl => rfl

instance : SetLike (OpenNhdsOf x) X where
  coe U := U.toOpens
  coe_injective := SetLike.coe_injective.comp toOpens_injective

instance : PartialOrder (OpenNhdsOf x) := fast_instance% .ofSetLike (OpenNhdsOf x)

instance canLiftSet : CanLift (Set X) (OpenNhdsOf x) (↑) fun s => IsOpen s ∧ x ∈ s :=
  ⟨fun s hs => ⟨⟨⟨s, hs.1⟩, hs.2⟩, rfl⟩⟩

protected theorem mem (U : OpenNhdsOf x) : x ∈ U :=
  U.mem'

protected theorem isOpen (U : OpenNhdsOf x) : IsOpen (U : Set X) :=
  U.is_open'

instance : OrderTop (OpenNhdsOf x) where
  top := ⟨⊤, Set.mem_univ _⟩
  le_top _ := subset_univ _

instance : Inhabited (OpenNhdsOf x) := ⟨⊤⟩
instance : Min (OpenNhdsOf x) := ⟨fun U V => ⟨U.toOpens ⊓ V.toOpens, U.mem', V.mem'⟩⟩
instance : Max (OpenNhdsOf x) := ⟨fun U V => ⟨U.toOpens ⊔ V.toOpens, Or.inl U.mem'⟩⟩

instance [Subsingleton X] : Unique (OpenNhdsOf x) where
  uniq U := SetLike.ext' <| Subsingleton.eq_univ_of_nonempty ⟨x, U.mem⟩

instance : DistribLattice (OpenNhdsOf x) := fast_instance%
  toOpens_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : IsMemInf (OpenNhdsOf x) X where

instance : IsMemSup (OpenNhdsOf x) X where

theorem basis_nhds : (𝓝 x).HasBasis (fun _ : OpenNhdsOf x => True) (↑) :=
  (nhds_basis_opens x).to_hasBasis (fun U hU => ⟨⟨⟨U, hU.2⟩, hU.1⟩, trivial, Subset.rfl⟩) fun U _ =>
    ⟨U, ⟨⟨U.mem, U.isOpen⟩, Subset.rfl⟩⟩

/-- Preimage of an open neighborhood of `f x` under a continuous map `f` as a `LatticeHom`. -/
def comap (f : C(X, Y)) (x : X) : LatticeHom (OpenNhdsOf (f x)) (OpenNhdsOf x) where
  toFun U := ⟨Opens.comap f U.toOpens, U.mem⟩
  map_sup' _ _ := rfl
  map_inf' _ _ := rfl

end OpenNhdsOf

end TopologicalSpace

-- Porting note (https://github.com/leanprover-community/mathlib4/issues/11215): TODO: once we port `auto_cases`, port this
-- namespace Tactic

-- namespace AutoCases

-- /-- Find an `auto_cases_tac` which matches `TopologicalSpace.Opens`. -/
-- unsafe def opens_find_tac : expr → Option auto_cases_tac
--   | q(TopologicalSpace.Opens _) => tac_cases
--   | _ => none

-- end AutoCases

-- /-- A version of `tactic.auto_cases` that works for `TopologicalSpace.Opens`. -/
-- @[hint_tactic]
-- unsafe def auto_cases_opens : tactic String :=
--   auto_cases tactic.auto_cases.opens_find_tac

-- end Tactic
