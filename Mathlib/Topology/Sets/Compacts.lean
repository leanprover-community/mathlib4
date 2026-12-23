/-
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yaël Dillies
-/
module

public import Mathlib.Topology.QuasiSeparated

/-!
# Compact sets

We define a few types of compact sets in a topological space.

## Main Definitions

For a topological space `X`,

* `TopologicalSpace.Compacts X`: The type of compact sets.
* `TopologicalSpace.NonemptyCompacts X`: The type of non-empty compact sets.
* `TopologicalSpace.PositiveCompacts X`: The type of compact sets with non-empty interior.
* `TopologicalSpace.CompactOpens X`: The type of compact open sets. This is a central object in the
  study of spectral spaces.
-/

@[expose] public section

open Set

variable {X Y Z : Type*} [TopologicalSpace X] [TopologicalSpace Y] [TopologicalSpace Z]

namespace TopologicalSpace

/-! ### Compact sets -/

/-- The type of compact sets of a topological space. -/
structure Compacts (X : Type*) [TopologicalSpace X] where
  /-- the carrier set, i.e. the points in this set -/
  carrier : Set X
  isCompact' : IsCompact carrier

namespace Compacts

instance : SetLike (Compacts X) X where
  coe := Compacts.carrier
  coe_injective s t h := by cases s; cases t; congr

instance : PartialOrder (Compacts X) := .ofSetLike (Compacts X)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : Compacts X) : Set X := s

initialize_simps_projections Compacts (carrier → coe, as_prefix coe)

protected theorem isCompact (s : Compacts X) : IsCompact (s : Set X) :=
  s.isCompact'

instance (K : Compacts X) : CompactSpace K :=
  isCompact_iff_compactSpace.1 K.isCompact

/-- Reinterpret a compact as a closed set. -/
@[simps]
def toCloseds [T2Space X] (s : Compacts X) : Closeds X :=
  ⟨s, s.isCompact.isClosed⟩

@[simp]
theorem mem_toCloseds [T2Space X] {x : X} {s : Compacts X} :
    x ∈ s.toCloseds ↔ x ∈ s :=
  Iff.rfl

theorem toCloseds_injective [T2Space X] : Function.Injective (toCloseds (X := X)) :=
  .of_comp (f := SetLike.coe) SetLike.coe_injective

instance : CanLift (Set X) (Compacts X) (↑) IsCompact where prf K hK := ⟨⟨K, hK⟩, rfl⟩

@[ext]
protected theorem ext {s t : Compacts X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Set X) (h) : (mk s h : Set X) = s :=
  rfl

@[simp]
theorem carrier_eq_coe (s : Compacts X) : s.carrier = s :=
  rfl

instance : Max (Compacts X) :=
  ⟨fun s t => ⟨s ∪ t, s.isCompact.union t.isCompact⟩⟩

instance : IsMemSup (Compacts X) X where

instance [T2Space X] : Min (Compacts X) :=
  ⟨fun s t => ⟨s ∩ t, s.isCompact.inter t.isCompact⟩⟩

instance [T2Space X] : IsMemInf (Compacts X) X where

instance [CompactSpace X] : Top (Compacts X) :=
  ⟨⟨univ, isCompact_univ⟩⟩

instance : Bot (Compacts X) :=
  ⟨⟨∅, isCompact_empty⟩⟩

instance : SemilatticeSup (Compacts X) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance [T2Space X] : DistribLattice (Compacts X) :=
  fast_instance% SetLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : OrderBot (Compacts X) :=
  fast_instance% OrderBot.lift ((↑) : _ → Set X) (fun _ _ => id) rfl

instance [CompactSpace X] : BoundedOrder (Compacts X) :=
  fast_instance% BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ => id) rfl rfl

/-- The type of compact sets is inhabited, with default element the empty set. -/
instance : Inhabited (Compacts X) := ⟨⊥⟩

instance [IsEmpty X] : Unique (Compacts X) where
  uniq _ := Compacts.ext (Subsingleton.elim _ _)

@[simp]
theorem coe_sup (s t : Compacts X) : (↑(s ⊔ t) : Set X) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem coe_inf [T2Space X] (s t : Compacts X) : (↑(s ⊓ t) : Set X) = ↑s ∩ ↑t :=
  rfl

@[simp]
theorem coe_top [CompactSpace X] : (↑(⊤ : Compacts X) : Set X) = univ :=
  rfl

@[simp]
theorem coe_bot : (↑(⊥ : Compacts X) : Set X) = ∅ :=
  rfl

@[simp, norm_cast]
theorem coe_eq_empty {s : Compacts X} : (s : Set X) = ∅ ↔ s = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

@[simp]
theorem coe_nonempty {s : Compacts X} : (s : Set X).Nonempty ↔ s ≠ ⊥ := by
  simp [← ne_empty_iff_nonempty]

@[simp]
theorem coe_finset_sup {ι : Type*} {s : Finset ι} {f : ι → Compacts X} :
    (↑(s.sup f) : Set X) = s.sup fun i => ↑(f i) := by
  refine Finset.cons_induction_on s rfl fun a s _ h => ?_
  simp_rw [Finset.sup_cons, coe_sup]
  congr

@[simps]
instance : Singleton X (Compacts X) where
  singleton x := ⟨{x}, isCompact_singleton⟩

@[simp]
theorem mem_singleton (x y : X) : x ∈ ({y} : Compacts X) ↔ x = y :=
  Iff.rfl

@[simp]
theorem toCloseds_singleton [T2Space X] (x : X) : toCloseds {x} = {x} :=
  rfl

theorem singleton_injective : Function.Injective ({·} : X → Compacts X) :=
  .of_comp (f := SetLike.coe) Set.singleton_injective

@[simp]
theorem singleton_inj {x y : X} : ({x} : Compacts X) = {y} ↔ x = y :=
  singleton_injective.eq_iff

@[simp]
theorem singleton_le_iff {x : X} {K : Compacts X} : {x} ≤ K ↔ x ∈ K :=
  Set.singleton_subset_iff

theorem disjoint_coe_iff (K L : Compacts X) : Disjoint (K : Set X) L ↔ Disjoint K L where
  mp h := .of_orderEmbedding (.ofMapLEIff SetLike.coe (fun _ _ => SetLike.coe_subset_coe)) h
  mpr h := by
    rw [Set.disjoint_iff]
    intro x ⟨hxK, hxL⟩
    specialize @h {x}
    simp_rw [← SetLike.coe_subset_coe, coe_singleton, singleton_subset_iff] at h
    exact h hxK hxL

instance [Nonempty X] : Nontrivial (Compacts X) := by
  constructor
  obtain ⟨x⟩ := ‹Nonempty X›
  exact ⟨⊥, {x}, ne_of_apply_ne SetLike.coe (by simp)⟩

@[simp]
theorem subsingleton_iff : Subsingleton (Compacts X) ↔ IsEmpty X := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  contrapose! h
  infer_instance

@[simp]
theorem nontrivial_iff : Nontrivial (Compacts X) ↔ Nonempty X := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_isEmpty_iff]

/-- The image of a compact set under a continuous function. -/
protected def map (f : X → Y) (hf : Continuous f) (K : Compacts X) : Compacts Y :=
  ⟨f '' K.carrier, K.isCompact'.image hf⟩

@[simp, norm_cast]
theorem coe_map {f : X → Y} (hf : Continuous f) (s : Compacts X) : (s.map f hf : Set Y) = f '' s :=
  rfl

@[simp]
theorem map_id (K : Compacts X) : K.map id continuous_id = K :=
  Compacts.ext <| Set.image_id _

theorem map_comp (f : Y → Z) (g : X → Y) (hf : Continuous f) (hg : Continuous g) (K : Compacts X) :
    K.map (f ∘ g) (hf.comp hg) = (K.map g hg).map f hf :=
  Compacts.ext <| Set.image_comp _ _ _

theorem map_injective {f : X → Y} (hf : Continuous f) (hf' : Function.Injective f) :
    Function.Injective (Compacts.map f hf) :=
  .of_comp (f := SetLike.coe) <| hf'.image_injective.comp SetLike.coe_injective

@[simp]
theorem map_singleton {f : X → Y} (hf : Continuous f) (x : X) : Compacts.map f hf {x} = {f x} :=
  Compacts.ext Set.image_singleton

@[simp]
theorem map_injective_iff {f : X → Y} (hf : Continuous f) :
    Function.Injective (Compacts.map f hf) ↔ Function.Injective f := by
  refine ⟨fun h => .of_comp (f := ({·} : Y → Compacts Y)) ?_, map_injective hf⟩
  simp_rw [Function.comp_def, ← map_singleton hf]
  exact h.comp singleton_injective

theorem range_map {f : X → Y} (hf : Topology.IsInducing f) :
    range (Compacts.map f hf.continuous) = {K : Compacts Y | ↑K ⊆ range f} :=
  subset_antisymm
    (range_subset_iff.mpr fun _ => image_subset_range _ _)
    (fun L hL => ⟨
      { carrier := f ⁻¹' L
        isCompact' := hf.isCompact_preimage' L.isCompact hL },
      Compacts.ext (image_preimage_eq_of_subset hL)⟩)

/-- A homeomorphism induces an equivalence on compact sets, by taking the image. -/
@[simps]
protected def equiv (f : X ≃ₜ Y) : Compacts X ≃ Compacts Y where
  toFun := Compacts.map f f.continuous
  invFun := Compacts.map _ f.symm.continuous
  left_inv s := by
    ext1
    simp only [coe_map, ← image_comp, f.symm_comp_self, image_id]
  right_inv s := by
    ext1
    simp only [coe_map, ← image_comp, f.self_comp_symm, image_id]

@[simp]
theorem equiv_refl : Compacts.equiv (Homeomorph.refl X) = Equiv.refl _ :=
  Equiv.ext map_id

@[simp]
theorem equiv_trans (f : X ≃ₜ Y) (g : Y ≃ₜ Z) :
    Compacts.equiv (f.trans g) = (Compacts.equiv f).trans (Compacts.equiv g) :=
  Equiv.ext <| map_comp g f g.continuous f.continuous

@[simp]
theorem equiv_symm (f : X ≃ₜ Y) : Compacts.equiv f.symm = (Compacts.equiv f).symm :=
  rfl

/-- The image of a compact set under a homeomorphism can also be expressed as a preimage. -/
theorem coe_equiv_apply_eq_preimage (f : X ≃ₜ Y) (K : Compacts X) :
    (Compacts.equiv f K : Set Y) = f.symm ⁻¹' (K : Set X) :=
  f.toEquiv.image_eq_preimage_symm K

/-- The product of two `TopologicalSpace.Compacts`, as a `TopologicalSpace.Compacts` in the product
space. -/
instance : SProd (Compacts X) (Compacts Y) (Compacts (X × Y)) where
  sprod K L := { carrier := K ×ˢ L, isCompact' := IsCompact.prod K.isCompact' L.isCompact' }

@[simp]
theorem coe_prod (K : Compacts X) (L : Compacts Y) :
    (K ×ˢ L : Compacts (X × Y)) = (K : Set X) ×ˢ (L : Set Y) :=
  rfl

@[simp]
theorem toCloseds_prod [T2Space X] [T2Space Y] (K : Compacts X) (L : Compacts Y) :
    (K ×ˢ L).toCloseds = K.toCloseds ×ˢ L.toCloseds := by
  rfl

@[simp]
theorem singleton_prod_singleton (x : X) (y : Y) :
    ({x} ×ˢ {y} : Compacts (X × Y)) = {(x, y)} :=
  Compacts.ext Set.singleton_prod_singleton

-- todo: add `pi`

open scoped Topology

/-- The compacts neighbourhoods of a compact -/
def compactNhds (K : Compacts X) : Set (Compacts X) :=
  {K' | ∀ (x : K), (K': Set X) ∈ 𝓝 x.val}

lemma subset_of_mem_compactNhds {K K' : Compacts X} (h : K' ∈ K.compactNhds) :
    (K : Set X) ⊆ K' :=
  fun x hx ↦ mem_of_mem_nhds (h ⟨x, hx⟩)

lemma exists_open_set_nhds_of_compactsNhds {K : Compacts X} (L : K.compactNhds) :
    ∃ U : Opens X, (K : Set X) ⊆ U ∧ (U : Set X) ⊆ L := by
  obtain ⟨U, KsubU, openU, UsubL⟩ := exists_open_set_nhds (fun x hx ↦ L.property ⟨x, hx⟩)
  exact ⟨⟨U, openU⟩, KsubU, UsubL⟩

lemma exists_open_set_nhds_of_mem_compactsNhds {K K' : Compacts X} (h : K' ∈ K.compactNhds) :
    ∃ U : Opens X, (K : Set X) ⊆ U ∧ (U : Set X) ⊆ K' :=
  exists_open_set_nhds_of_compactsNhds ⟨K', h⟩

/-- The compact neighbourhood induced by the existence of an open subset between two compacts -/
def compactNhdsMkOfOpens {K : Compacts X} (L : Compacts X) (U : Opens X)
    (h1 : (K : Set X) ⊆ U) (h2 : (U : Set X) ⊆ L) :
    K.compactNhds :=
  ⟨L, fun _ ↦ Filter.mem_of_superset (IsOpen.mem_nhds U.is_open' (h1 (Subtype.coe_prop _))) h2⟩

instance [T2Space X] (K : Compacts X) : SemilatticeInf (K.compactNhds) where
  inf L M := ⟨L.val ⊓ M.val, fun x ↦ Filter.inter_mem_iff.2 ⟨L.property x, M.property x⟩⟩
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  inf_le_left _ _:= Subtype.coe_le_coe.mp inf_le_left
  le_inf _ _ _ h k :=
    Subtype.coe_le_coe.mp (le_inf (Subtype.coe_le_coe.mpr h) (Subtype.coe_le_coe.mpr k))

/-- The set of opens neighbourhood of a compact subset -/
def openNhds (K : Compacts X) : Set (Opens X) := {U | (K : Set X) ⊆ U}

instance (K : Compacts X) : IsCodirectedOrder K.openNhds where
  directed U1 U2 := ⟨⟨U1.val ⊓ U2.val, Set.subset_inter U1.property U2.property⟩,
  ⟨Subtype.mk_le_mk.2 inf_le_left, Subtype.mk_le_mk.2 inf_le_right⟩⟩

instance (K : Compacts X) : OrderTop K.openNhds where
  top := ⟨⊤, Set.subset_univ _⟩
  le_top _ := Subtype.mk_le_mk.2 le_top

instance : OrderBot (⊥ : Compacts X).openNhds where
  bot := ⟨⊥, fun _ h ↦ h⟩
  bot_le _ := Subtype.mk_le_mk.2 bot_le

/-- The opens neighbourhood of a compact subset that are relatively compact -/
def openRcNhds (K : Compacts X) : Set (Opens X) :=
  {U | IsCompact (closure (U : Set X )) ∧ (K : Set X) ⊆ U}

lemma subset_of_mem_openRcNhds {K : Compacts X} {U : Opens X} (h : U ∈ K.openRcNhds) :
    (K : Set X) ⊆ U :=
  fun _ hx ↦ h.right hx

lemma isCompact_closure_of_mem_openRcNhds {K : Compacts X} {U : Opens X} (h : U ∈ K.openRcNhds) :
  IsCompact (closure (U : Set X)) := h.left

lemma closure_mem_compactNhds_of_mem_openRcNhds {K : Compacts X} {U : Opens X}
    (h : U ∈ K.openRcNhds) :
    ⟨closure (U : Set X), isCompact_closure_of_mem_openRcNhds h⟩ ∈ K.compactNhds := by
  intro x
  have H : (U : Set X) ∈ 𝓝 (x : X) :=
    U.isOpen.mem_nhds <| Compacts.subset_of_mem_openRcNhds h (by simp)
  exact Filter.mem_of_superset H subset_closure

/-- The converting map from relatively compact opens
neighbourhood of a compact subset to its opens neighbourhoods -/
@[implicit_reducible]
def openRcNhdsToOpenNhds (K : Compacts X) : K.openRcNhds → K.openNhds :=
  fun U ↦ ⟨_, U.property.2⟩

lemma openRcNhdsToOpenNhds_mono (K : Compacts X) :
    Monotone K.openRcNhdsToOpenNhds := fun _ _ h ↦ h

/-- An open relatively compact neighbourhood of `K` induces a compact neighbourhood by taking
the closure
-/
@[implicit_reducible]
def openRcNhdsToCompactNhds (K : Compacts X) : K.openRcNhds → K.compactNhds :=
  fun U ↦ ⟨_, closure_mem_compactNhds_of_mem_openRcNhds (Subtype.coe_prop U)⟩

lemma openRcNhdsToCompactNhds_mono (K : Compacts X) : Monotone K.openRcNhdsToCompactNhds :=
  fun _ _ h ↦ closure_mono h

instance [T2Space X] (K : Compacts X) : IsCodirectedOrder K.openRcNhds where
  directed U1 U2 := ⟨⟨U1 ⊓ U2, (isCompact_closure_of_mem_openRcNhds (Subtype.coe_prop U1) |>.inter
    <| isCompact_closure_of_mem_openRcNhds U2.coe_prop).of_isClosed_subset
      isClosed_closure <| closure_inter_subset_inter_closure ..,
      le_inf (subset_of_mem_openRcNhds (Subtype.coe_prop U1))
      <| subset_of_mem_openRcNhds (Subtype.coe_prop U2)⟩,
         Subtype.coe_le_coe.mp inf_le_left,
         Subtype.coe_le_coe.mp inf_le_right⟩

end Compacts

namespace Opens

/-- The set of compacts inside an open subset -/
def compactsInside (U : Opens X) : Set (Compacts X) := {K | (K : Set X) ⊆ U}

instance (U : Opens X) : IsDirectedOrder U.compactsInside where
  directed K1 K2 := ⟨⟨K1.val ⊔ K2.val,Set.union_subset K1.property K2.property⟩,
    ⟨Subtype.mk_le_mk.2 le_sup_left, Subtype.mk_le_mk.2  le_sup_right⟩⟩

instance (U : Opens X) : OrderBot U.compactsInside where
  bot := ⟨⊥, Set.empty_subset _⟩
  bot_le _ := Subtype.mk_le_mk.2 bot_le

/-- For `K` a compact subset inside an open subset `U`, `U` has a structure of open neighbourhood
of `K` -/
@[implicit_reducible]
def openNhdsOfCompactsInside {U : Opens X} (K : U.compactsInside) : (K.val).openNhds :=
  ⟨U, K.property⟩

end Opens

/-- For `U` an open neighbourhood of `K`, `K` has a structure of compact inside `U` -/
@[implicit_reducible]
def Compacts.compactsInsideOfOpenNhds {K : Compacts X} (U : K.openNhds) : (U.val).compactsInside :=
  ⟨K, U.property⟩

/-! ### Nonempty compact sets -/

/-- The type of nonempty compact sets of a topological space. -/
structure NonemptyCompacts (X : Type*) [TopologicalSpace X] extends Compacts X where
  nonempty' : carrier.Nonempty

namespace NonemptyCompacts

instance : SetLike (NonemptyCompacts X) X where
  coe s := s.carrier
  coe_injective s t h := by
    obtain ⟨⟨_, _⟩, _⟩ := s
    obtain ⟨⟨_, _⟩, _⟩ := t
    congr

instance : PartialOrder (NonemptyCompacts X) := .ofSetLike (NonemptyCompacts X)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : NonemptyCompacts X) : Set X := s

initialize_simps_projections NonemptyCompacts (carrier → coe, as_prefix coe, as_prefix toCompacts)

protected theorem isCompact (s : NonemptyCompacts X) : IsCompact (s : Set X) :=
  s.isCompact'

protected theorem nonempty (s : NonemptyCompacts X) : (s : Set X).Nonempty :=
  s.nonempty'

/-- Reinterpret a nonempty compact as a closed set. -/
@[simps]
def toCloseds [T2Space X] (s : NonemptyCompacts X) : Closeds X :=
  ⟨s, s.isCompact.isClosed⟩

@[simp]
theorem toCloseds_toCompacts [T2Space X] (s : NonemptyCompacts X) :
    s.toCompacts.toCloseds = s.toCloseds :=
  rfl

@[simp]
theorem mem_toCloseds [T2Space X] {x : X} {s : NonemptyCompacts X} :
    x ∈ s.toCloseds ↔ x ∈ s :=
  Iff.rfl

theorem toCloseds_injective [T2Space X] : Function.Injective (toCloseds (X := X)) :=
  .of_comp (f := SetLike.coe) SetLike.coe_injective

@[ext]
protected theorem ext {s t : NonemptyCompacts X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Compacts X) (h) : (mk s h : Set X) = s :=
  rfl

theorem carrier_eq_coe (s : NonemptyCompacts X) : s.carrier = s :=
  rfl

@[simp]
theorem coe_toCompacts (s : NonemptyCompacts X) : (s.toCompacts : Set X) = s := rfl

@[simp]
theorem mem_toCompacts {x : X} {s : NonemptyCompacts X} :
    x ∈ s.toCompacts ↔ x ∈ s :=
  Iff.rfl

theorem toCompacts_injective : Function.Injective (toCompacts (X := X)) :=
  .of_comp (f := SetLike.coe) SetLike.coe_injective

@[simp]
theorem range_toCompacts : range (toCompacts (X := X)) = {⊥}ᶜ := by
  ext K
  rw [mem_compl_singleton_iff, ← Compacts.coe_nonempty]
  refine ⟨?_, fun h => ⟨⟨K, h⟩, rfl⟩⟩
  rintro ⟨K, rfl⟩
  exact K.nonempty

instance : Max (NonemptyCompacts X) :=
  ⟨fun s t => ⟨s.toCompacts ⊔ t.toCompacts, s.nonempty.mono subset_union_left⟩⟩

instance : IsMemSup (NonemptyCompacts X) X where

instance [CompactSpace X] [Nonempty X] : Top (NonemptyCompacts X) :=
  ⟨⟨⊤, univ_nonempty⟩⟩

instance : SemilatticeSup (NonemptyCompacts X) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance [CompactSpace X] [Nonempty X] : OrderTop (NonemptyCompacts X) :=
  fast_instance% OrderTop.lift ((↑) : _ → Set X) (fun _ _ => id) rfl

@[simp]
theorem coe_sup (s t : NonemptyCompacts X) : (↑(s ⊔ t) : Set X) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem toCompacts_sup (s t : NonemptyCompacts X) :
    (s ⊔ t).toCompacts = s.toCompacts ⊔ t.toCompacts :=
  rfl

@[simp]
theorem coe_top [CompactSpace X] [Nonempty X] : (↑(⊤ : NonemptyCompacts X) : Set X) = univ :=
  rfl

@[simps! singleton_coe singleton_toCompacts]
instance : Singleton X (NonemptyCompacts X) where
  singleton x := ⟨{x}, singleton_nonempty x⟩

@[simp]
theorem mem_singleton (x y : X) : x ∈ ({y} : NonemptyCompacts X) ↔ x = y :=
  Iff.rfl

@[simp]
theorem toCloseds_singleton [T2Space X] (x : X) : toCloseds {x} = {x} :=
  rfl

theorem singleton_injective : Function.Injective ({·} : X → NonemptyCompacts X) :=
  .of_comp (f := SetLike.coe) Set.singleton_injective

@[simp]
theorem singleton_inj {x y : X} : ({x} : NonemptyCompacts X) = {y} ↔ x = y :=
  singleton_injective.eq_iff

@[simp]
theorem singleton_le_iff {x : X} {K : NonemptyCompacts X} : {x} ≤ K ↔ x ∈ K :=
  Set.singleton_subset_iff

/-- In an inhabited space, the type of nonempty compact subsets is also inhabited, with
default element the singleton set containing the default element. -/
instance [Inhabited X] : Inhabited (NonemptyCompacts X) :=
  ⟨{default}⟩

instance [IsEmpty X] : IsEmpty (NonemptyCompacts X) :=
  ⟨fun K => not_isEmpty_iff.mpr K.nonempty.to_type ‹_›⟩

@[simp]
theorem isEmpty_iff : IsEmpty (NonemptyCompacts X) ↔ IsEmpty X :=
  ⟨fun _ => Function.isEmpty ({·} : X → NonemptyCompacts X), fun _ => inferInstance⟩

instance [Nonempty X] : Nonempty (NonemptyCompacts X) :=
  .map ({·}) ‹_›

@[simp]
theorem nonempty_iff : Nonempty (NonemptyCompacts X) ↔ Nonempty X := by
  simp_rw [← not_isEmpty_iff, isEmpty_iff]

instance [Subsingleton X] : Subsingleton (NonemptyCompacts X) := by
  refine ⟨fun K L => NonemptyCompacts.ext ?_⟩
  rw [Subsingleton.eq_univ_of_nonempty K.nonempty, Subsingleton.eq_univ_of_nonempty L.nonempty]

@[simp]
theorem subsingleton_iff : Subsingleton (NonemptyCompacts X) ↔ Subsingleton X :=
  ⟨fun _ => singleton_injective.subsingleton, fun _ => inferInstance⟩

instance [Unique X] : Unique (NonemptyCompacts X) :=
  .mk' _

instance [Nontrivial X] : Nontrivial (NonemptyCompacts X) :=
  singleton_injective.nontrivial

@[simp]
theorem nontrivial_iff : Nontrivial (NonemptyCompacts X) ↔ Nontrivial X := by
  simp_rw [← not_subsingleton_iff_nontrivial, subsingleton_iff]

/-- The image of a nonempty compact set under a continuous function. -/
@[simps! toCompacts]
protected def map (f : X → Y) (hf : Continuous f) (K : NonemptyCompacts X) : NonemptyCompacts Y :=
  ⟨K.toCompacts.map f hf, K.nonempty.image f⟩

@[simp, norm_cast]
theorem coe_map {f : X → Y} (hf : Continuous f) (s : NonemptyCompacts X) :
    (s.map f hf : Set Y) = f '' s :=
  rfl

@[simp]
theorem map_id (K : NonemptyCompacts X) : K.map id continuous_id = K := by
  ext
  simp

theorem map_comp (f : Y → Z) (g : X → Y) (hf : Continuous f) (hg : Continuous g)
    (K : NonemptyCompacts X) : K.map (f ∘ g) (hf.comp hg) = (K.map g hg).map f hf := by
  ext
  simp

@[simp]
theorem map_singleton {f : X → Y} (hf : Continuous f) (x : X) :
    NonemptyCompacts.map f hf {x} = {f x} := by
  ext
  simp

theorem map_injective {f : X → Y} (hf : Continuous f) (hf' : Function.Injective f) :
    Function.Injective (NonemptyCompacts.map f hf) :=
  .of_comp (f := SetLike.coe) <| hf'.image_injective.comp SetLike.coe_injective

@[simp]
theorem map_injective_iff {f : X → Y} (hf : Continuous f) :
    Function.Injective (NonemptyCompacts.map f hf) ↔ Function.Injective f :=
  ⟨fun h => .of_comp (f := ({·} : Y → NonemptyCompacts Y)) fun _ _ _ ↦
    singleton_injective (h (by simp_all)), map_injective hf⟩

theorem range_map {f : X → Y} (hf : Topology.IsInducing f) :
    range (NonemptyCompacts.map f hf.continuous) = {K : NonemptyCompacts Y | ↑K ⊆ range f} :=
  subset_antisymm
    (range_subset_iff.mpr fun _ => image_subset_range _ _)
    (fun L hL => ⟨
      { carrier := f ⁻¹' L
        isCompact' := hf.isCompact_preimage' L.isCompact hL
        nonempty' := L.nonempty.preimage' hL },
      NonemptyCompacts.ext (image_preimage_eq_of_subset hL)⟩)

instance toCompactSpace {s : NonemptyCompacts X} : CompactSpace s :=
  isCompact_iff_compactSpace.1 s.isCompact

instance toNonempty {s : NonemptyCompacts X} : Nonempty s :=
  s.nonempty.to_subtype

/-- The product of two `TopologicalSpace.NonemptyCompacts`, as a `TopologicalSpace.NonemptyCompacts`
in the product space. -/
instance : SProd (NonemptyCompacts X) (NonemptyCompacts Y) (NonemptyCompacts (X × Y)) where
  sprod K L := { K.toCompacts ×ˢ L.toCompacts with nonempty' := K.nonempty.prod L.nonempty }

@[simp]
theorem coe_prod (K : NonemptyCompacts X) (L : NonemptyCompacts Y) :
    (K ×ˢ L : NonemptyCompacts (X × Y)) = (K : Set X) ×ˢ (L : Set Y) :=
  rfl

@[simp]
theorem toCompacts_prod (K : NonemptyCompacts X) (L : NonemptyCompacts Y) :
    (K ×ˢ L).toCompacts = K.toCompacts ×ˢ L.toCompacts :=
  rfl

@[simp]
theorem toCloseds_prod [T2Space X] [T2Space Y] (K : NonemptyCompacts X) (L : NonemptyCompacts Y) :
    (K ×ˢ L).toCloseds = K.toCloseds ×ˢ L.toCloseds := by
  rfl

@[simp]
theorem singleton_prod_singleton (x : X) (y : Y) :
    ({x} ×ˢ {y} : NonemptyCompacts (X × Y)) = {(x, y)} :=
  NonemptyCompacts.ext Set.singleton_prod_singleton

/-- `TopologicalSpace.NonemptyCompacts.toCompacts` as an order embedding. -/
def toCompactsOrderEmbedding : NonemptyCompacts X ↪o Compacts X :=
  .ofMapLEIff toCompacts fun _ _ => .rfl

@[simp]
theorem coe_toCompactsOrderEmbedding : ⇑(toCompactsOrderEmbedding (X := X)) = toCompacts :=
  rfl

end NonemptyCompacts

/-! ### Positive compact sets -/

/-- The type of compact sets with nonempty interior of a topological space.
See also `TopologicalSpace.Compacts` and `TopologicalSpace.NonemptyCompacts`. -/
structure PositiveCompacts (X : Type*) [TopologicalSpace X] extends Compacts X where
  interior_nonempty' : (interior carrier).Nonempty

namespace PositiveCompacts

instance : SetLike (PositiveCompacts X) X where
  coe s := s.carrier
  coe_injective s t h := by
    obtain ⟨⟨_, _⟩, _⟩ := s
    obtain ⟨⟨_, _⟩, _⟩ := t
    congr

instance : PartialOrder (PositiveCompacts X) := .ofSetLike (PositiveCompacts X)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : PositiveCompacts X) : Set X := s

initialize_simps_projections PositiveCompacts (carrier → coe, as_prefix coe, as_prefix toCompacts)

protected theorem isCompact (s : PositiveCompacts X) : IsCompact (s : Set X) :=
  s.isCompact'

theorem interior_nonempty (s : PositiveCompacts X) : (interior (s : Set X)).Nonempty :=
  s.interior_nonempty'

protected theorem nonempty (s : PositiveCompacts X) : (s : Set X).Nonempty :=
  s.interior_nonempty.mono interior_subset

/-- Reinterpret a positive compact as a nonempty compact. -/
def toNonemptyCompacts (s : PositiveCompacts X) : NonemptyCompacts X :=
  ⟨s.toCompacts, s.nonempty⟩

@[ext]
protected theorem ext {s t : PositiveCompacts X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Compacts X) (h) : (mk s h : Set X) = s :=
  rfl

theorem carrier_eq_coe (s : PositiveCompacts X) : s.carrier = s :=
  rfl

@[simp]
theorem coe_toCompacts (s : PositiveCompacts X) : (s.toCompacts : Set X) = s :=
  rfl

instance : Max (PositiveCompacts X) :=
  ⟨fun s t =>
    ⟨s.toCompacts ⊔ t.toCompacts,
      s.interior_nonempty.mono <| interior_mono subset_union_left⟩⟩

instance : IsMemSup (PositiveCompacts X) X where

instance [CompactSpace X] [Nonempty X] : Top (PositiveCompacts X) :=
  ⟨⟨⊤, interior_univ.symm.subst univ_nonempty⟩⟩

instance : SemilatticeSup (PositiveCompacts X) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance [CompactSpace X] [Nonempty X] : OrderTop (PositiveCompacts X) :=
  fast_instance% OrderTop.lift ((↑) : _ → Set X) (fun _ _ => id) rfl

@[simp]
theorem coe_sup (s t : PositiveCompacts X) : (↑(s ⊔ t) : Set X) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem coe_top [CompactSpace X] [Nonempty X] : (↑(⊤ : PositiveCompacts X) : Set X) = univ :=
  rfl

/-- The image of a positive compact set under a continuous open map. -/
protected def map (f : X → Y) (hf : Continuous f) (hf' : IsOpenMap f) (K : PositiveCompacts X) :
    PositiveCompacts Y :=
  { Compacts.map f hf K.toCompacts with
    interior_nonempty' :=
      (K.interior_nonempty'.image _).mono (hf'.image_interior_subset K.toCompacts) }

@[simp, norm_cast]
theorem coe_map {f : X → Y} (hf : Continuous f) (hf' : IsOpenMap f) (s : PositiveCompacts X) :
    (s.map f hf hf' : Set Y) = f '' s :=
  rfl

@[simp]
theorem map_id (K : PositiveCompacts X) : K.map id continuous_id IsOpenMap.id = K :=
  PositiveCompacts.ext <| Set.image_id _

theorem map_comp (f : Y → Z) (g : X → Y) (hf : Continuous f) (hg : Continuous g) (hf' : IsOpenMap f)
    (hg' : IsOpenMap g) (K : PositiveCompacts X) :
    K.map (f ∘ g) (hf.comp hg) (hf'.comp hg') = (K.map g hg hg').map f hf hf' :=
  PositiveCompacts.ext <| Set.image_comp _ _ _

theorem _root_.exists_positiveCompacts_subset [LocallyCompactSpace X] {U : Set X} (ho : IsOpen U)
    (hn : U.Nonempty) : ∃ K : PositiveCompacts X, ↑K ⊆ U :=
  let ⟨x, hx⟩ := hn
  let ⟨K, hKc, hxK, hKU⟩ := exists_compact_subset ho hx
  ⟨⟨⟨K, hKc⟩, ⟨x, hxK⟩⟩, hKU⟩

theorem _root_.IsOpen.exists_positiveCompacts_closure_subset [R1Space X] [LocallyCompactSpace X]
    {U : Set X} (ho : IsOpen U) (hn : U.Nonempty) : ∃ K : PositiveCompacts X, closure ↑K ⊆ U :=
  let ⟨K, hKU⟩ := exists_positiveCompacts_subset ho hn
  ⟨K, K.isCompact.closure_subset_of_isOpen ho hKU⟩

instance [CompactSpace X] [Nonempty X] : Inhabited (PositiveCompacts X) :=
  ⟨⊤⟩

/-- In a nonempty locally compact space, there exists a compact set with nonempty interior. -/
instance nonempty' [WeaklyLocallyCompactSpace X] [Nonempty X] : Nonempty (PositiveCompacts X) := by
  inhabit X
  rcases exists_compact_mem_nhds (default : X) with ⟨K, hKc, hK⟩
  exact ⟨⟨K, hKc⟩, _, mem_interior_iff_mem_nhds.2 hK⟩

/-- The product of two `TopologicalSpace.PositiveCompacts`, as a `TopologicalSpace.PositiveCompacts`
in the product space. -/
instance : SProd (PositiveCompacts X) (PositiveCompacts Y) (PositiveCompacts (X × Y)) where
  sprod K L :=
    { toCompacts := K.toCompacts ×ˢ L.toCompacts
      interior_nonempty' := by
        simp only [Compacts.carrier_eq_coe, Compacts.coe_prod, interior_prod_eq]
        exact K.interior_nonempty.prod L.interior_nonempty }

@[simp]
theorem coe_prod (K : PositiveCompacts X) (L : PositiveCompacts Y) :
    (K ×ˢ L : PositiveCompacts (X × Y)) = (K : Set X) ×ˢ (L : Set Y) :=
  rfl

end PositiveCompacts

/-! ### Compact open sets -/

/-- The type of compact open sets of a topological space. This is useful in non-Hausdorff contexts,
in particular spectral spaces. -/
structure CompactOpens (X : Type*) [TopologicalSpace X] extends Compacts X where
  isOpen' : IsOpen carrier

namespace CompactOpens

instance : SetLike (CompactOpens X) X where
  coe s := s.carrier
  coe_injective s t h := by
    obtain ⟨⟨_, _⟩, _⟩ := s
    obtain ⟨⟨_, _⟩, _⟩ := t
    congr

instance : PartialOrder (CompactOpens X) := .ofSetLike (CompactOpens X)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : CompactOpens X) : Set X := s

initialize_simps_projections CompactOpens (carrier → coe, as_prefix coe, as_prefix toCompacts)

protected theorem isCompact (s : CompactOpens X) : IsCompact (s : Set X) :=
  s.isCompact'

protected theorem isOpen (s : CompactOpens X) : IsOpen (s : Set X) :=
  s.isOpen'

/-- Reinterpret a compact open as an open. -/
@[simps]
def toOpens (s : CompactOpens X) : Opens X := ⟨s, s.isOpen⟩

/-- Reinterpret a compact open as a clopen. -/
@[simps]
def toClopens [T2Space X] (s : CompactOpens X) : Clopens X :=
  ⟨s, s.isCompact.isClosed, s.isOpen⟩

@[ext]
protected theorem ext {s t : CompactOpens X} (h : (s : Set X) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Compacts X) (h) : (mk s h : Set X) = s :=
  rfl

instance : Max (CompactOpens X) :=
  ⟨fun s t => ⟨s.toCompacts ⊔ t.toCompacts, s.isOpen.union t.isOpen⟩⟩

instance : IsMemSup (CompactOpens X) X where

instance : Bot (CompactOpens X) where bot := ⟨⊥, isOpen_empty⟩

@[simp, norm_cast] lemma coe_sup (s t : CompactOpens X) : ↑(s ⊔ t) = (s ∪ t : Set X) := rfl
@[simp, norm_cast] lemma coe_bot : ↑(⊥ : CompactOpens X) = (∅ : Set X) := rfl

instance : SemilatticeSup (CompactOpens X) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl coe_sup

instance : OrderBot (CompactOpens X) :=
  fast_instance% OrderBot.lift ((↑) : _ → Set X) (fun _ _ => id) coe_bot

@[simp]
lemma coe_finsetSup {ι : Type*} {f : ι → CompactOpens X} {s : Finset ι} :
    (↑(s.sup f) : Set X) = ⋃ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on <;> simp [*]

instance : Inhabited (CompactOpens X) :=
  ⟨⊥⟩

section Inf
variable [QuasiSeparatedSpace X]

instance instInf : Min (CompactOpens X) where
  min U V :=
    ⟨⟨U ∩ V, QuasiSeparatedSpace.inter_isCompact U.toCompacts.carrier V.toCompacts.carrier
        U.isOpen' U.toCompacts.isCompact' V.isOpen' V.toCompacts.isCompact'⟩,
      U.isOpen'.inter V.isOpen'⟩

instance : IsMemInf (CompactOpens X) X where

@[simp, norm_cast] lemma coe_inf (s t : CompactOpens X) : ↑(s ⊓ t) = (s ∩ t : Set X) := rfl

instance instSemilatticeInf : SemilatticeInf (CompactOpens X) :=
  fast_instance% SetLike.coe_injective.semilatticeInf _ .rfl .rfl coe_inf

end Inf

section SDiff
variable [T2Space X]

instance instSDiff : SDiff (CompactOpens X) where
  sdiff s t := ⟨⟨s \ t, s.isCompact.diff t.isOpen⟩, s.isOpen.sdiff t.isCompact.isClosed⟩

@[simp, norm_cast] lemma coe_sdiff (s t : CompactOpens X) : ↑(s \ t) = (s \ t : Set X) := rfl

instance instGeneralizedBooleanAlgebra : GeneralizedBooleanAlgebra (CompactOpens X) :=
  fast_instance% SetLike.coe_injective.generalizedBooleanAlgebra _
    .rfl .rfl coe_sup coe_inf coe_bot coe_sdiff

end SDiff

section Top
variable [CompactSpace X]

instance instTop : Top (CompactOpens X) where top := ⟨⊤, isOpen_univ⟩

@[simp, norm_cast] lemma coe_top : ↑(⊤ : CompactOpens X) = (univ : Set X) := rfl

instance instBoundedOrder : BoundedOrder (CompactOpens X) :=
  fast_instance% BoundedOrder.lift ((↑) : _ → Set X) (fun _ _ => id) coe_top coe_bot

section Compl
variable [T2Space X]

instance instCompl : Compl (CompactOpens X) where
  compl s := ⟨⟨sᶜ, s.isOpen.isClosed_compl.isCompact⟩, s.isCompact.isClosed.isOpen_compl⟩

instance instHImp : HImp (CompactOpens X) where
  himp s t := ⟨⟨s ⇨ t, IsClosed.isCompact
    (by simpa [himp_eq] using t.isCompact.isClosed.union s.isOpen.isClosed_compl)⟩,
    by simpa [himp_eq] using t.isOpen.union s.isCompact.isClosed.isOpen_compl⟩

@[simp, norm_cast] lemma coe_compl (s : CompactOpens X) : ↑sᶜ = (sᶜ : Set X) := rfl
@[simp, norm_cast] lemma coe_himp (s t : CompactOpens X) : ↑(s ⇨ t) = (s ⇨ t : Set X) := rfl

instance instBooleanAlgebra : BooleanAlgebra (CompactOpens X) :=
  fast_instance% SetLike.coe_injective.booleanAlgebra _
    .rfl .rfl coe_sup coe_inf coe_top coe_bot coe_compl coe_sdiff coe_himp

end Top.Compl

/-- The image of a compact open under a continuous open map. -/
@[simps toCompacts]
def map (f : X → Y) (hf : Continuous f) (hf' : IsOpenMap f) (s : CompactOpens X) : CompactOpens Y :=
  ⟨s.toCompacts.map f hf, hf' _ s.isOpen⟩

@[simp, norm_cast]
theorem coe_map {f : X → Y} (hf : Continuous f) (hf' : IsOpenMap f) (s : CompactOpens X) :
    (s.map f hf hf' : Set Y) = f '' s :=
  rfl

@[simp]
theorem map_id (K : CompactOpens X) : K.map id continuous_id IsOpenMap.id = K :=
  CompactOpens.ext <| Set.image_id _

theorem map_comp (f : Y → Z) (g : X → Y) (hf : Continuous f) (hg : Continuous g) (hf' : IsOpenMap f)
    (hg' : IsOpenMap g) (K : CompactOpens X) :
    K.map (f ∘ g) (hf.comp hg) (hf'.comp hg') = (K.map g hg hg').map f hf hf' :=
  CompactOpens.ext <| Set.image_comp _ _ _

/-- The product of two `TopologicalSpace.CompactOpens`, as a `TopologicalSpace.CompactOpens` in the
product space. -/
instance : SProd (CompactOpens X) (CompactOpens Y) (CompactOpens (X × Y)) where
  sprod K L := { K.toCompacts ×ˢ L.toCompacts with isOpen' := K.isOpen.prod L.isOpen }

@[simp]
theorem coe_prod (K : CompactOpens X) (L : CompactOpens Y) :
    (K ×ˢ L : CompactOpens (X × Y)) = (K : Set X) ×ˢ (L : Set Y) :=
  rfl

end CompactOpens

end TopologicalSpace
