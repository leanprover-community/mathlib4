/-
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yaël Dillies
-/
module

public import Mathlib.Topology.QuasiSeparated

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Compact sets

We define a few types of compact sets in a topological space.

## Main Definitions

For a topological space `α`,

* `TopologicalSpace.Compacts α`: The type of compact sets.
* `TopologicalSpace.NonemptyCompacts α`: The type of non-empty compact sets.
* `TopologicalSpace.PositiveCompacts α`: The type of compact sets with non-empty interior.
* `TopologicalSpace.CompactOpens α`: The type of compact open sets. This is a central object in the
  study of spectral spaces.
-/

@[expose] public section

open Set

variable {α β γ : Type*} [TopologicalSpace α] [TopologicalSpace β] [TopologicalSpace γ]

namespace TopologicalSpace

/-! ### Compact sets -/

/-- The type of compact sets of a topological space. -/
structure Compacts (α : Type*) [TopologicalSpace α] where
  /-- the carrier set, i.e. the points in this set -/
  carrier : Set α
  isCompact' : IsCompact carrier

namespace Compacts

instance : SetLike (Compacts α) α where
  coe := Compacts.carrier
  coe_injective s t h := by cases s; cases t; congr

instance : PartialOrder (Compacts α) := .ofSetLike (Compacts α)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : Compacts α) : Set α := s

initialize_simps_projections Compacts (carrier → coe, as_prefix coe)

protected theorem isCompact (s : Compacts α) : IsCompact (s : Set α) :=
  s.isCompact'

instance (K : Compacts α) : CompactSpace K :=
  isCompact_iff_compactSpace.1 K.isCompact

/-- Reinterpret a compact as a closed set. -/
@[simps]
def toCloseds [T2Space α] (s : Compacts α) : Closeds α :=
  ⟨s, s.isCompact.isClosed⟩

@[simp]
theorem mem_toCloseds [T2Space α] {x : α} {s : Compacts α} :
    x ∈ s.toCloseds ↔ x ∈ s :=
  Iff.rfl

theorem toCloseds_injective [T2Space α] : Function.Injective (toCloseds (α := α)) :=
  .of_comp (f := SetLike.coe) SetLike.coe_injective

instance : CanLift (Set α) (Compacts α) (↑) IsCompact where prf K hK := ⟨⟨K, hK⟩, rfl⟩

@[ext]
protected theorem ext {s t : Compacts α} (h : (s : Set α) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Set α) (h) : (mk s h : Set α) = s :=
  rfl

@[simp]
theorem carrier_eq_coe (s : Compacts α) : s.carrier = s :=
  rfl

instance : Max (Compacts α) :=
  ⟨fun s t => ⟨s ∪ t, s.isCompact.union t.isCompact⟩⟩

instance [T2Space α] : Min (Compacts α) :=
  ⟨fun s t => ⟨s ∩ t, s.isCompact.inter t.isCompact⟩⟩

instance [CompactSpace α] : Top (Compacts α) :=
  ⟨⟨univ, isCompact_univ⟩⟩

instance : Bot (Compacts α) :=
  ⟨⟨∅, isCompact_empty⟩⟩

instance : SemilatticeSup (Compacts α) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance [T2Space α] : DistribLattice (Compacts α) :=
  fast_instance% SetLike.coe_injective.distribLattice _ .rfl .rfl (fun _ _ ↦ rfl) fun _ _ ↦ rfl

instance : OrderBot (Compacts α) :=
  fast_instance% OrderBot.lift ((↑) : _ → Set α) (fun _ _ => id) rfl

instance [CompactSpace α] : BoundedOrder (Compacts α) :=
  fast_instance% BoundedOrder.lift ((↑) : _ → Set α) (fun _ _ => id) rfl rfl

/-- The type of compact sets is inhabited, with default element the empty set. -/
instance : Inhabited (Compacts α) := ⟨⊥⟩

instance [IsEmpty α] : Unique (Compacts α) where
  uniq _ := Compacts.ext (Subsingleton.elim _ _)

@[simp]
theorem coe_sup (s t : Compacts α) : (↑(s ⊔ t) : Set α) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem coe_inf [T2Space α] (s t : Compacts α) : (↑(s ⊓ t) : Set α) = ↑s ∩ ↑t :=
  rfl

@[simp]
theorem coe_top [CompactSpace α] : (↑(⊤ : Compacts α) : Set α) = univ :=
  rfl

@[simp]
theorem coe_bot : (↑(⊥ : Compacts α) : Set α) = ∅ :=
  rfl

@[simp, norm_cast]
theorem coe_eq_empty {s : Compacts α} : (s : Set α) = ∅ ↔ s = ⊥ :=
  SetLike.coe_injective.eq_iff' rfl

@[simp]
theorem coe_nonempty {s : Compacts α} : (s : Set α).Nonempty ↔ s ≠ ⊥ := by
  simp [← ne_empty_iff_nonempty]

@[simp]
theorem coe_finset_sup {ι : Type*} {s : Finset ι} {f : ι → Compacts α} :
    (↑(s.sup f) : Set α) = s.sup fun i => ↑(f i) := by
  refine Finset.cons_induction_on s rfl fun a s _ h => ?_
  simp_rw [Finset.sup_cons, coe_sup]
  congr

@[simps]
instance : Singleton α (Compacts α) where
  singleton x := ⟨{x}, isCompact_singleton⟩

@[simp]
theorem mem_singleton (x y : α) : x ∈ ({y} : Compacts α) ↔ x = y :=
  Iff.rfl

@[simp]
theorem toCloseds_singleton [T2Space α] (x : α) : toCloseds {x} = {x} :=
  rfl

theorem singleton_injective : Function.Injective ({·} : α → Compacts α) :=
  .of_comp (f := SetLike.coe) Set.singleton_injective

@[simp]
theorem singleton_inj {x y : α} : ({x} : Compacts α) = {y} ↔ x = y :=
  singleton_injective.eq_iff

@[simp]
theorem singleton_le_iff {x : α} {K : Compacts α} : {x} ≤ K ↔ x ∈ K :=
  Set.singleton_subset_iff

theorem disjoint_coe_iff (K L : Compacts α) : Disjoint (K : Set α) L ↔ Disjoint K L where
  mp h := .of_orderEmbedding (.ofMapLEIff SetLike.coe (fun _ _ => SetLike.coe_subset_coe)) h
  mpr h := by
    rw [Set.disjoint_iff]
    intro x ⟨hxK, hxL⟩
    specialize @h {x}
    simp_rw [← SetLike.coe_subset_coe, coe_singleton, singleton_subset_iff] at h
    exact h hxK hxL

instance [Nonempty α] : Nontrivial (Compacts α) := by
  constructor
  obtain ⟨x⟩ := ‹Nonempty α›
  exact ⟨⊥, {x}, ne_of_apply_ne SetLike.coe (by simp)⟩

@[simp]
theorem subsingleton_iff : Subsingleton (Compacts α) ↔ IsEmpty α := by
  refine ⟨fun h => ?_, fun _ => inferInstance⟩
  contrapose! h
  infer_instance

@[simp]
theorem nontrivial_iff : Nontrivial (Compacts α) ↔ Nonempty α := by
  rw [← not_subsingleton_iff_nontrivial, subsingleton_iff, not_isEmpty_iff]

/-- The image of a compact set under a continuous function. -/
protected def map (f : α → β) (hf : Continuous f) (K : Compacts α) : Compacts β :=
  ⟨f '' K.carrier, K.isCompact'.image hf⟩

@[simp, norm_cast]
theorem coe_map {f : α → β} (hf : Continuous f) (s : Compacts α) : (s.map f hf : Set β) = f '' s :=
  rfl

@[simp]
theorem map_id (K : Compacts α) : K.map id continuous_id = K :=
  Compacts.ext <| Set.image_id _

theorem map_comp (f : β → γ) (g : α → β) (hf : Continuous f) (hg : Continuous g) (K : Compacts α) :
    K.map (f ∘ g) (hf.comp hg) = (K.map g hg).map f hf :=
  Compacts.ext <| Set.image_comp _ _ _

theorem map_injective {f : α → β} (hf : Continuous f) (hf' : Function.Injective f) :
    Function.Injective (Compacts.map f hf) :=
  .of_comp (f := SetLike.coe) <| hf'.image_injective.comp SetLike.coe_injective

@[simp]
theorem map_singleton {f : α → β} (hf : Continuous f) (x : α) : Compacts.map f hf {x} = {f x} :=
  Compacts.ext Set.image_singleton

@[simp]
theorem map_injective_iff {f : α → β} (hf : Continuous f) :
    Function.Injective (Compacts.map f hf) ↔ Function.Injective f := by
  refine ⟨fun h => .of_comp (f := ({·} : β → Compacts β)) ?_, map_injective hf⟩
  simp_rw [Function.comp_def, ← map_singleton hf]
  exact h.comp singleton_injective

theorem range_map {f : α → β} (hf : Topology.IsInducing f) :
    range (Compacts.map f hf.continuous) = {K : Compacts β | ↑K ⊆ range f} :=
  subset_antisymm
    (range_subset_iff.mpr fun _ => image_subset_range _ _)
    (fun L hL => ⟨
      { carrier := f ⁻¹' L
        isCompact' := hf.isCompact_preimage' L.isCompact hL },
      Compacts.ext (image_preimage_eq_of_subset hL)⟩)

/-- A homeomorphism induces an equivalence on compact sets, by taking the image. -/
@[simps]
protected def equiv (f : α ≃ₜ β) : Compacts α ≃ Compacts β where
  toFun := Compacts.map f f.continuous
  invFun := Compacts.map _ f.symm.continuous
  left_inv s := by
    ext1
    simp only [coe_map, ← image_comp, f.symm_comp_self, image_id]
  right_inv s := by
    ext1
    simp only [coe_map, ← image_comp, f.self_comp_symm, image_id]

@[simp]
theorem equiv_refl : Compacts.equiv (Homeomorph.refl α) = Equiv.refl _ :=
  Equiv.ext map_id

@[simp]
theorem equiv_trans (f : α ≃ₜ β) (g : β ≃ₜ γ) :
    Compacts.equiv (f.trans g) = (Compacts.equiv f).trans (Compacts.equiv g) :=
  Equiv.ext <| map_comp g f g.continuous f.continuous

@[simp]
theorem equiv_symm (f : α ≃ₜ β) : Compacts.equiv f.symm = (Compacts.equiv f).symm :=
  rfl

/-- The image of a compact set under a homeomorphism can also be expressed as a preimage. -/
theorem coe_equiv_apply_eq_preimage (f : α ≃ₜ β) (K : Compacts α) :
    (Compacts.equiv f K : Set β) = f.symm ⁻¹' (K : Set α) :=
  f.toEquiv.image_eq_preimage_symm K

/-- The product of two `TopologicalSpace.Compacts`, as a `TopologicalSpace.Compacts` in the product
space. -/
instance : SProd (Compacts α) (Compacts β) (Compacts (α × β)) where
  sprod K L := { carrier := K ×ˢ L, isCompact' := IsCompact.prod K.isCompact' L.isCompact' }

@[simp]
theorem coe_prod (K : Compacts α) (L : Compacts β) :
    (K ×ˢ L : Compacts (α × β)) = (K : Set α) ×ˢ (L : Set β) :=
  rfl

@[simp]
theorem toCloseds_prod [T2Space α] [T2Space β] (K : Compacts α) (L : Compacts β) :
    (K ×ˢ L).toCloseds = K.toCloseds ×ˢ L.toCloseds := by
  rfl

@[simp]
theorem singleton_prod_singleton (x : α) (y : β) :
    ({x} ×ˢ {y} : Compacts (α × β)) = {(x, y)} :=
  Compacts.ext Set.singleton_prod_singleton

-- todo: add `pi`

open scoped Topology

/-- The compacts neighbourhoods of a compact -/
def compactNhds (K : Compacts α) : Set (Compacts α) :=
  {K' | ∀ (x : K), (K': Set α) ∈ 𝓝 x.val}

lemma subset_of_mem_compactNhds {K K' : Compacts α} (h : K' ∈ K.compactNhds) :
    (K : Set α) ⊆ K' :=
  fun x hx ↦ mem_of_mem_nhds (h ⟨x, hx⟩)

lemma exists_open_set_nhds_of_compactsNhds {K : Compacts α} (L : K.compactNhds) :
    ∃ U : Opens α, (K : Set α) ⊆ U ∧ (U : Set α) ⊆ L := by
  obtain ⟨U, KsubU, openU, UsubL⟩ := exists_open_set_nhds (fun x hx ↦ L.property ⟨x, hx⟩)
  exact ⟨⟨U, openU⟩, KsubU, UsubL⟩

lemma exists_open_set_nhds_of_mem_compactsNhds {K K' : Compacts α} (h : K' ∈ K.compactNhds) :
    ∃ U : Opens α, (K : Set α) ⊆ U ∧ (U : Set α) ⊆ K' :=
  exists_open_set_nhds_of_compactsNhds ⟨K', h⟩

/-- The compact neighbourhood induced by the existence of an open subset between two compacts -/
def compactNhdsMkOfOpens {K : Compacts α} (L : Compacts α) (U : Opens α)
    (h1 : (K : Set α) ⊆ U) (h2 : (U : Set α) ⊆ L) :
    K.compactNhds :=
  ⟨L, fun _ ↦ Filter.mem_of_superset (IsOpen.mem_nhds U.is_open' (h1 (Subtype.coe_prop _))) h2⟩

instance [T2Space α] (K : Compacts α) : SemilatticeInf (K.compactNhds) where
  inf L M := ⟨L.val ⊓ M.val, fun x ↦ Filter.inter_mem_iff.2 ⟨L.property x, M.property x⟩⟩
  inf_le_right _ _ := Subtype.coe_le_coe.mp inf_le_right
  inf_le_left _ _:= Subtype.coe_le_coe.mp inf_le_left
  le_inf _ _ _ h k :=
    Subtype.coe_le_coe.mp (le_inf (Subtype.coe_le_coe.mpr h) (Subtype.coe_le_coe.mpr k))

/-- The set of opens neighbourhood of a compact subset -/
def openNhds (K : Compacts α) : Set (Opens α) := {U | (K : Set α) ⊆ U}

instance (K : Compacts α) : IsCodirectedOrder K.openNhds where
  directed U1 U2 := ⟨⟨U1.val ⊓ U2.val, Set.subset_inter U1.property U2.property⟩,
  ⟨Subtype.mk_le_mk.2 inf_le_left, Subtype.mk_le_mk.2 inf_le_right⟩⟩

instance (K : Compacts α) : OrderTop K.openNhds where
  top := ⟨⊤, Set.subset_univ _⟩
  le_top _ := Subtype.mk_le_mk.2 le_top

instance : OrderBot (⊥ : Compacts α).openNhds where
  bot := ⟨⊥, fun _ h ↦ h⟩
  bot_le _ := Subtype.mk_le_mk.2 bot_le

/-- The opens neighbourhood of a compact subset that are relatively compact -/
def openRcNhds (K : Compacts α) : Set (Opens α) :=
  {U | IsCompact (closure (U : Set α )) ∧ (K : Set α) ⊆ U}

lemma subset_of_mem_openRcNhds {K : Compacts α} {U : Opens α} (h : U ∈ K.openRcNhds) :
    (K : Set α) ⊆ U :=
  fun _ hx ↦ h.right hx

lemma isCompact_closure_of_mem_openRcNhds {K : Compacts α} {U : Opens α} (h : U ∈ K.openRcNhds) :
  IsCompact (closure (U : Set α)) := h.left

lemma closure_mem_compactNhds_of_mem_openRcNhds {K : Compacts α} {U : Opens α}
    (h : U ∈ K.openRcNhds) :
    ⟨closure (U : Set α), isCompact_closure_of_mem_openRcNhds h⟩ ∈ K.compactNhds := by
  intro x
  have H : (U : Set α) ∈ 𝓝 (x : α) :=
    U.isOpen.mem_nhds <| Compacts.subset_of_mem_openRcNhds h (by simp)
  exact Filter.mem_of_superset H subset_closure

/-- The converting map from relatively compact opens
neighbourhood of a compact subset to its opens neighbourhoods -/
@[implicit_reducible]
def openRcNhdsToOpenNhds (K : Compacts α) : K.openRcNhds → K.openNhds :=
  fun U ↦ ⟨_, U.property.2⟩

lemma openRcNhdsToOpenNhds_mono (K : Compacts α) :
    Monotone K.openRcNhdsToOpenNhds := fun _ _ h ↦ h

/-- An open relatively compact neighbourhood of `K` induces a compact neighbourhood by taking
the closure
-/
@[implicit_reducible]
def openRcNhdsToCompactNhds (K : Compacts α) : K.openRcNhds → K.compactNhds :=
  fun U ↦ ⟨_, closure_mem_compactNhds_of_mem_openRcNhds (Subtype.coe_prop U)⟩

lemma openRcNhdsToCompactNhds_mono (K : Compacts α) : Monotone K.openRcNhdsToCompactNhds :=
  fun _ _ h ↦ closure_mono h

instance [T2Space α] (K : Compacts α) : IsCodirectedOrder K.openRcNhds where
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
def compactsInside (U : Opens α) : Set (Compacts α) := {K | (K : Set α) ⊆ U}

instance (U : Opens α) : IsDirectedOrder U.compactsInside where
  directed K1 K2 := ⟨⟨K1.val ⊔ K2.val,Set.union_subset K1.property K2.property⟩,
    ⟨Subtype.mk_le_mk.2 le_sup_left, Subtype.mk_le_mk.2  le_sup_right⟩⟩

instance (U : Opens α) : OrderBot U.compactsInside where
  bot := ⟨⊥, Set.empty_subset _⟩
  bot_le _ := Subtype.mk_le_mk.2 bot_le

/-- For `K` a compact subset inside an open subset `U`, `U` has a structure of open neighbourhood
of `K` -/
@[implicit_reducible]
def openNhdsOfCompactsInside {U : Opens α} (K : U.compactsInside) : (K.val).openNhds :=
  ⟨U, K.property⟩

end Opens

/-- For `U` an open neighbourhood of `K`, `K` has a structure of compact inside `U` -/
@[implicit_reducible]
def Compacts.compactsInsideOfOpenNhds {K : Compacts α} (U : K.openNhds) : (U.val).compactsInside :=
  ⟨K, U.property⟩

/-! ### Nonempty compact sets -/

/-- The type of nonempty compact sets of a topological space. -/
structure NonemptyCompacts (α : Type*) [TopologicalSpace α] extends Compacts α where
  nonempty' : carrier.Nonempty

namespace NonemptyCompacts

instance : SetLike (NonemptyCompacts α) α where
  coe s := s.carrier
  coe_injective s t h := by
    obtain ⟨⟨_, _⟩, _⟩ := s
    obtain ⟨⟨_, _⟩, _⟩ := t
    congr

instance : PartialOrder (NonemptyCompacts α) := .ofSetLike (NonemptyCompacts α)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : NonemptyCompacts α) : Set α := s

initialize_simps_projections NonemptyCompacts (carrier → coe, as_prefix coe, as_prefix toCompacts)

protected theorem isCompact (s : NonemptyCompacts α) : IsCompact (s : Set α) :=
  s.isCompact'

protected theorem nonempty (s : NonemptyCompacts α) : (s : Set α).Nonempty :=
  s.nonempty'

/-- Reinterpret a nonempty compact as a closed set. -/
@[simps]
def toCloseds [T2Space α] (s : NonemptyCompacts α) : Closeds α :=
  ⟨s, s.isCompact.isClosed⟩

@[simp]
theorem toCloseds_toCompacts [T2Space α] (s : NonemptyCompacts α) :
    s.toCompacts.toCloseds = s.toCloseds :=
  rfl

@[simp]
theorem mem_toCloseds [T2Space α] {x : α} {s : NonemptyCompacts α} :
    x ∈ s.toCloseds ↔ x ∈ s :=
  Iff.rfl

theorem toCloseds_injective [T2Space α] : Function.Injective (toCloseds (α := α)) :=
  .of_comp (f := SetLike.coe) SetLike.coe_injective

@[ext]
protected theorem ext {s t : NonemptyCompacts α} (h : (s : Set α) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Compacts α) (h) : (mk s h : Set α) = s :=
  rfl

theorem carrier_eq_coe (s : NonemptyCompacts α) : s.carrier = s :=
  rfl

@[simp]
theorem coe_toCompacts (s : NonemptyCompacts α) : (s.toCompacts : Set α) = s := rfl

@[simp]
theorem mem_toCompacts {x : α} {s : NonemptyCompacts α} :
    x ∈ s.toCompacts ↔ x ∈ s :=
  Iff.rfl

theorem toCompacts_injective : Function.Injective (toCompacts (α := α)) :=
  .of_comp (f := SetLike.coe) SetLike.coe_injective

@[simp]
theorem range_toCompacts : range (toCompacts (α := α)) = {⊥}ᶜ := by
  ext K
  rw [mem_compl_singleton_iff, ← Compacts.coe_nonempty]
  refine ⟨?_, fun h => ⟨⟨K, h⟩, rfl⟩⟩
  rintro ⟨K, rfl⟩
  exact K.nonempty

instance : Max (NonemptyCompacts α) :=
  ⟨fun s t => ⟨s.toCompacts ⊔ t.toCompacts, s.nonempty.mono subset_union_left⟩⟩

instance [CompactSpace α] [Nonempty α] : Top (NonemptyCompacts α) :=
  ⟨⟨⊤, univ_nonempty⟩⟩

instance : SemilatticeSup (NonemptyCompacts α) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance [CompactSpace α] [Nonempty α] : OrderTop (NonemptyCompacts α) :=
  fast_instance% OrderTop.lift ((↑) : _ → Set α) (fun _ _ => id) rfl

@[simp]
theorem coe_sup (s t : NonemptyCompacts α) : (↑(s ⊔ t) : Set α) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem toCompacts_sup (s t : NonemptyCompacts α) :
    (s ⊔ t).toCompacts = s.toCompacts ⊔ t.toCompacts :=
  rfl

@[simp]
theorem coe_top [CompactSpace α] [Nonempty α] : (↑(⊤ : NonemptyCompacts α) : Set α) = univ :=
  rfl

@[simps! singleton_coe singleton_toCompacts]
instance : Singleton α (NonemptyCompacts α) where
  singleton x := ⟨{x}, singleton_nonempty x⟩

@[simp]
theorem mem_singleton (x y : α) : x ∈ ({y} : NonemptyCompacts α) ↔ x = y :=
  Iff.rfl

@[simp]
theorem toCloseds_singleton [T2Space α] (x : α) : toCloseds {x} = {x} :=
  rfl

theorem singleton_injective : Function.Injective ({·} : α → NonemptyCompacts α) :=
  .of_comp (f := SetLike.coe) Set.singleton_injective

@[simp]
theorem singleton_inj {x y : α} : ({x} : NonemptyCompacts α) = {y} ↔ x = y :=
  singleton_injective.eq_iff

@[simp]
theorem singleton_le_iff {x : α} {K : NonemptyCompacts α} : {x} ≤ K ↔ x ∈ K :=
  Set.singleton_subset_iff

/-- In an inhabited space, the type of nonempty compact subsets is also inhabited, with
default element the singleton set containing the default element. -/
instance [Inhabited α] : Inhabited (NonemptyCompacts α) :=
  ⟨{default}⟩

instance [IsEmpty α] : IsEmpty (NonemptyCompacts α) :=
  ⟨fun K => not_isEmpty_iff.mpr K.nonempty.to_type ‹_›⟩

@[simp]
theorem isEmpty_iff : IsEmpty (NonemptyCompacts α) ↔ IsEmpty α :=
  ⟨fun _ => Function.isEmpty ({·} : α → NonemptyCompacts α), fun _ => inferInstance⟩

instance [Nonempty α] : Nonempty (NonemptyCompacts α) :=
  .map ({·}) ‹_›

@[simp]
theorem nonempty_iff : Nonempty (NonemptyCompacts α) ↔ Nonempty α := by
  simp_rw [← not_isEmpty_iff, isEmpty_iff]

instance [Subsingleton α] : Subsingleton (NonemptyCompacts α) := by
  refine ⟨fun K L => NonemptyCompacts.ext ?_⟩
  rw [Subsingleton.eq_univ_of_nonempty K.nonempty, Subsingleton.eq_univ_of_nonempty L.nonempty]

@[simp]
theorem subsingleton_iff : Subsingleton (NonemptyCompacts α) ↔ Subsingleton α :=
  ⟨fun _ => singleton_injective.subsingleton, fun _ => inferInstance⟩

instance [Unique α] : Unique (NonemptyCompacts α) :=
  .mk' _

instance [Nontrivial α] : Nontrivial (NonemptyCompacts α) :=
  singleton_injective.nontrivial

@[simp]
theorem nontrivial_iff : Nontrivial (NonemptyCompacts α) ↔ Nontrivial α := by
  simp_rw [← not_subsingleton_iff_nontrivial, subsingleton_iff]

/-- The image of a nonempty compact set under a continuous function. -/
@[simps! toCompacts]
protected def map (f : α → β) (hf : Continuous f) (K : NonemptyCompacts α) : NonemptyCompacts β :=
  ⟨K.toCompacts.map f hf, K.nonempty.image f⟩

@[simp, norm_cast]
theorem coe_map {f : α → β} (hf : Continuous f) (s : NonemptyCompacts α) :
    (s.map f hf : Set β) = f '' s :=
  rfl

@[simp]
theorem map_id (K : NonemptyCompacts α) : K.map id continuous_id = K := by
  ext
  simp

theorem map_comp (f : β → γ) (g : α → β) (hf : Continuous f) (hg : Continuous g)
    (K : NonemptyCompacts α) : K.map (f ∘ g) (hf.comp hg) = (K.map g hg).map f hf := by
  ext
  simp

@[simp]
theorem map_singleton {f : α → β} (hf : Continuous f) (x : α) :
    NonemptyCompacts.map f hf {x} = {f x} := by
  ext
  simp

theorem map_injective {f : α → β} (hf : Continuous f) (hf' : Function.Injective f) :
    Function.Injective (NonemptyCompacts.map f hf) :=
  .of_comp (f := SetLike.coe) <| hf'.image_injective.comp SetLike.coe_injective

@[simp]
theorem map_injective_iff {f : α → β} (hf : Continuous f) :
    Function.Injective (NonemptyCompacts.map f hf) ↔ Function.Injective f :=
  ⟨fun h => .of_comp (f := ({·} : β → NonemptyCompacts β)) fun _ _ _ ↦
    singleton_injective (h (by simp_all)), map_injective hf⟩

theorem range_map {f : α → β} (hf : Topology.IsInducing f) :
    range (NonemptyCompacts.map f hf.continuous) = {K : NonemptyCompacts β | ↑K ⊆ range f} :=
  subset_antisymm
    (range_subset_iff.mpr fun _ => image_subset_range _ _)
    (fun L hL => ⟨
      { carrier := f ⁻¹' L
        isCompact' := hf.isCompact_preimage' L.isCompact hL
        nonempty' := L.nonempty.preimage' hL },
      NonemptyCompacts.ext (image_preimage_eq_of_subset hL)⟩)

instance toCompactSpace {s : NonemptyCompacts α} : CompactSpace s :=
  isCompact_iff_compactSpace.1 s.isCompact

instance toNonempty {s : NonemptyCompacts α} : Nonempty s :=
  s.nonempty.to_subtype

/-- The product of two `TopologicalSpace.NonemptyCompacts`, as a `TopologicalSpace.NonemptyCompacts`
in the product space. -/
instance : SProd (NonemptyCompacts α) (NonemptyCompacts β) (NonemptyCompacts (α × β)) where
  sprod K L := { K.toCompacts ×ˢ L.toCompacts with nonempty' := K.nonempty.prod L.nonempty }

@[simp]
theorem coe_prod (K : NonemptyCompacts α) (L : NonemptyCompacts β) :
    (K ×ˢ L : NonemptyCompacts (α × β)) = (K : Set α) ×ˢ (L : Set β) :=
  rfl

@[simp]
theorem toCompacts_prod (K : NonemptyCompacts α) (L : NonemptyCompacts β) :
    (K ×ˢ L).toCompacts = K.toCompacts ×ˢ L.toCompacts :=
  rfl

@[simp]
theorem toCloseds_prod [T2Space α] [T2Space β] (K : NonemptyCompacts α) (L : NonemptyCompacts β) :
    (K ×ˢ L).toCloseds = K.toCloseds ×ˢ L.toCloseds := by
  rfl

@[simp]
theorem singleton_prod_singleton (x : α) (y : β) :
    ({x} ×ˢ {y} : NonemptyCompacts (α × β)) = {(x, y)} :=
  NonemptyCompacts.ext Set.singleton_prod_singleton

/-- `TopologicalSpace.NonemptyCompacts.toCompacts` as an order embedding. -/
def toCompactsOrderEmbedding : NonemptyCompacts α ↪o Compacts α :=
  .ofMapLEIff toCompacts fun _ _ => .rfl

@[simp]
theorem coe_toCompactsOrderEmbedding : ⇑(toCompactsOrderEmbedding (α := α)) = toCompacts :=
  rfl

end NonemptyCompacts

/-! ### Positive compact sets -/

/-- The type of compact sets with nonempty interior of a topological space.
See also `TopologicalSpace.Compacts` and `TopologicalSpace.NonemptyCompacts`. -/
structure PositiveCompacts (α : Type*) [TopologicalSpace α] extends Compacts α where
  interior_nonempty' : (interior carrier).Nonempty

namespace PositiveCompacts

instance : SetLike (PositiveCompacts α) α where
  coe s := s.carrier
  coe_injective s t h := by
    obtain ⟨⟨_, _⟩, _⟩ := s
    obtain ⟨⟨_, _⟩, _⟩ := t
    congr

instance : PartialOrder (PositiveCompacts α) := .ofSetLike (PositiveCompacts α)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : PositiveCompacts α) : Set α := s

initialize_simps_projections PositiveCompacts (carrier → coe, as_prefix coe, as_prefix toCompacts)

protected theorem isCompact (s : PositiveCompacts α) : IsCompact (s : Set α) :=
  s.isCompact'

theorem interior_nonempty (s : PositiveCompacts α) : (interior (s : Set α)).Nonempty :=
  s.interior_nonempty'

protected theorem nonempty (s : PositiveCompacts α) : (s : Set α).Nonempty :=
  s.interior_nonempty.mono interior_subset

/-- Reinterpret a positive compact as a nonempty compact. -/
def toNonemptyCompacts (s : PositiveCompacts α) : NonemptyCompacts α :=
  ⟨s.toCompacts, s.nonempty⟩

@[ext]
protected theorem ext {s t : PositiveCompacts α} (h : (s : Set α) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Compacts α) (h) : (mk s h : Set α) = s :=
  rfl

theorem carrier_eq_coe (s : PositiveCompacts α) : s.carrier = s :=
  rfl

@[simp]
theorem coe_toCompacts (s : PositiveCompacts α) : (s.toCompacts : Set α) = s :=
  rfl

instance : Max (PositiveCompacts α) :=
  ⟨fun s t =>
    ⟨s.toCompacts ⊔ t.toCompacts,
      s.interior_nonempty.mono <| interior_mono subset_union_left⟩⟩

instance [CompactSpace α] [Nonempty α] : Top (PositiveCompacts α) :=
  ⟨⟨⊤, interior_univ.symm.subst univ_nonempty⟩⟩

instance : SemilatticeSup (PositiveCompacts α) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl fun _ _ ↦ rfl

instance [CompactSpace α] [Nonempty α] : OrderTop (PositiveCompacts α) :=
  fast_instance% OrderTop.lift ((↑) : _ → Set α) (fun _ _ => id) rfl

@[simp]
theorem coe_sup (s t : PositiveCompacts α) : (↑(s ⊔ t) : Set α) = ↑s ∪ ↑t :=
  rfl

@[simp]
theorem coe_top [CompactSpace α] [Nonempty α] : (↑(⊤ : PositiveCompacts α) : Set α) = univ :=
  rfl

/-- The image of a positive compact set under a continuous open map. -/
protected def map (f : α → β) (hf : Continuous f) (hf' : IsOpenMap f) (K : PositiveCompacts α) :
    PositiveCompacts β :=
  { Compacts.map f hf K.toCompacts with
    interior_nonempty' :=
      (K.interior_nonempty'.image _).mono (hf'.image_interior_subset K.toCompacts) }

@[simp, norm_cast]
theorem coe_map {f : α → β} (hf : Continuous f) (hf' : IsOpenMap f) (s : PositiveCompacts α) :
    (s.map f hf hf' : Set β) = f '' s :=
  rfl

@[simp]
theorem map_id (K : PositiveCompacts α) : K.map id continuous_id IsOpenMap.id = K :=
  PositiveCompacts.ext <| Set.image_id _

theorem map_comp (f : β → γ) (g : α → β) (hf : Continuous f) (hg : Continuous g) (hf' : IsOpenMap f)
    (hg' : IsOpenMap g) (K : PositiveCompacts α) :
    K.map (f ∘ g) (hf.comp hg) (hf'.comp hg') = (K.map g hg hg').map f hf hf' :=
  PositiveCompacts.ext <| Set.image_comp _ _ _

theorem _root_.exists_positiveCompacts_subset [LocallyCompactSpace α] {U : Set α} (ho : IsOpen U)
    (hn : U.Nonempty) : ∃ K : PositiveCompacts α, ↑K ⊆ U :=
  let ⟨x, hx⟩ := hn
  let ⟨K, hKc, hxK, hKU⟩ := exists_compact_subset ho hx
  ⟨⟨⟨K, hKc⟩, ⟨x, hxK⟩⟩, hKU⟩

theorem _root_.IsOpen.exists_positiveCompacts_closure_subset [R1Space α] [LocallyCompactSpace α]
    {U : Set α} (ho : IsOpen U) (hn : U.Nonempty) : ∃ K : PositiveCompacts α, closure ↑K ⊆ U :=
  let ⟨K, hKU⟩ := exists_positiveCompacts_subset ho hn
  ⟨K, K.isCompact.closure_subset_of_isOpen ho hKU⟩

instance [CompactSpace α] [Nonempty α] : Inhabited (PositiveCompacts α) :=
  ⟨⊤⟩

/-- In a nonempty locally compact space, there exists a compact set with nonempty interior. -/
instance nonempty' [WeaklyLocallyCompactSpace α] [Nonempty α] : Nonempty (PositiveCompacts α) := by
  inhabit α
  rcases exists_compact_mem_nhds (default : α) with ⟨K, hKc, hK⟩
  exact ⟨⟨K, hKc⟩, _, mem_interior_iff_mem_nhds.2 hK⟩

/-- The product of two `TopologicalSpace.PositiveCompacts`, as a `TopologicalSpace.PositiveCompacts`
in the product space. -/
instance : SProd (PositiveCompacts α) (PositiveCompacts β) (PositiveCompacts (α × β)) where
  sprod K L :=
    { toCompacts := K.toCompacts ×ˢ L.toCompacts
      interior_nonempty' := by
        simp only [Compacts.carrier_eq_coe, Compacts.coe_prod, interior_prod_eq]
        exact K.interior_nonempty.prod L.interior_nonempty }

@[simp]
theorem coe_prod (K : PositiveCompacts α) (L : PositiveCompacts β) :
    (K ×ˢ L : PositiveCompacts (α × β)) = (K : Set α) ×ˢ (L : Set β) :=
  rfl

end PositiveCompacts

/-! ### Compact open sets -/

/-- The type of compact open sets of a topological space. This is useful in non-Hausdorff contexts,
in particular spectral spaces. -/
structure CompactOpens (α : Type*) [TopologicalSpace α] extends Compacts α where
  isOpen' : IsOpen carrier

namespace CompactOpens

instance : SetLike (CompactOpens α) α where
  coe s := s.carrier
  coe_injective s t h := by
    obtain ⟨⟨_, _⟩, _⟩ := s
    obtain ⟨⟨_, _⟩, _⟩ := t
    congr

instance : PartialOrder (CompactOpens α) := .ofSetLike (CompactOpens α)

/-- See {library_note}`custom simps projection`. -/
def Simps.coe (s : CompactOpens α) : Set α := s

initialize_simps_projections CompactOpens (carrier → coe, as_prefix coe, as_prefix toCompacts)

protected theorem isCompact (s : CompactOpens α) : IsCompact (s : Set α) :=
  s.isCompact'

protected theorem isOpen (s : CompactOpens α) : IsOpen (s : Set α) :=
  s.isOpen'

/-- Reinterpret a compact open as an open. -/
@[simps]
def toOpens (s : CompactOpens α) : Opens α := ⟨s, s.isOpen⟩

/-- Reinterpret a compact open as a clopen. -/
@[simps]
def toClopens [T2Space α] (s : CompactOpens α) : Clopens α :=
  ⟨s, s.isCompact.isClosed, s.isOpen⟩

@[ext]
protected theorem ext {s t : CompactOpens α} (h : (s : Set α) = t) : s = t :=
  SetLike.ext' h

@[simp]
theorem coe_mk (s : Compacts α) (h) : (mk s h : Set α) = s :=
  rfl

instance : Max (CompactOpens α) :=
  ⟨fun s t => ⟨s.toCompacts ⊔ t.toCompacts, s.isOpen.union t.isOpen⟩⟩

instance : Bot (CompactOpens α) where bot := ⟨⊥, isOpen_empty⟩

@[simp, norm_cast] lemma coe_sup (s t : CompactOpens α) : ↑(s ⊔ t) = (s ∪ t : Set α) := rfl
@[simp, norm_cast] lemma coe_bot : ↑(⊥ : CompactOpens α) = (∅ : Set α) := rfl

instance : SemilatticeSup (CompactOpens α) :=
  fast_instance% SetLike.coe_injective.semilatticeSup _ .rfl .rfl coe_sup

instance : OrderBot (CompactOpens α) :=
  fast_instance% OrderBot.lift ((↑) : _ → Set α) (fun _ _ => id) coe_bot

@[simp]
lemma coe_finsetSup {ι : Type*} {f : ι → CompactOpens α} {s : Finset ι} :
    (↑(s.sup f) : Set α) = ⋃ i ∈ s, f i := by
  classical
  induction s using Finset.induction_on <;> simp [*]

instance : Inhabited (CompactOpens α) :=
  ⟨⊥⟩

section Inf
variable [QuasiSeparatedSpace α]

instance instInf : Min (CompactOpens α) where
  min U V :=
    ⟨⟨U ∩ V, QuasiSeparatedSpace.inter_isCompact U.toCompacts.carrier V.toCompacts.carrier
        U.isOpen' U.toCompacts.isCompact' V.isOpen' V.toCompacts.isCompact'⟩,
      U.isOpen'.inter V.isOpen'⟩

@[simp, norm_cast] lemma coe_inf (s t : CompactOpens α) : ↑(s ⊓ t) = (s ∩ t : Set α) := rfl

instance instSemilatticeInf : SemilatticeInf (CompactOpens α) :=
  fast_instance% SetLike.coe_injective.semilatticeInf _ .rfl .rfl coe_inf

end Inf

section SDiff
variable [T2Space α]

instance instSDiff : SDiff (CompactOpens α) where
  sdiff s t := ⟨⟨s \ t, s.isCompact.diff t.isOpen⟩, s.isOpen.sdiff t.isCompact.isClosed⟩

@[simp, norm_cast] lemma coe_sdiff (s t : CompactOpens α) : ↑(s \ t) = (s \ t : Set α) := rfl

instance instGeneralizedBooleanAlgebra : GeneralizedBooleanAlgebra (CompactOpens α) :=
  fast_instance% SetLike.coe_injective.generalizedBooleanAlgebra _
    .rfl .rfl coe_sup coe_inf coe_bot coe_sdiff

end SDiff

section Top
variable [CompactSpace α]

instance instTop : Top (CompactOpens α) where top := ⟨⊤, isOpen_univ⟩

@[simp, norm_cast] lemma coe_top : ↑(⊤ : CompactOpens α) = (univ : Set α) := rfl

instance instBoundedOrder : BoundedOrder (CompactOpens α) :=
  fast_instance% BoundedOrder.lift ((↑) : _ → Set α) (fun _ _ => id) coe_top coe_bot

section Compl
variable [T2Space α]

instance instCompl : Compl (CompactOpens α) where
  compl s := ⟨⟨sᶜ, s.isOpen.isClosed_compl.isCompact⟩, s.isCompact.isClosed.isOpen_compl⟩

instance instHImp : HImp (CompactOpens α) where
  himp s t := ⟨⟨s ⇨ t, IsClosed.isCompact
    (by simpa [himp_eq] using t.isCompact.isClosed.union s.isOpen.isClosed_compl)⟩,
    by simpa [himp_eq] using t.isOpen.union s.isCompact.isClosed.isOpen_compl⟩

@[simp, norm_cast] lemma coe_compl (s : CompactOpens α) : ↑sᶜ = (sᶜ : Set α) := rfl
@[simp, norm_cast] lemma coe_himp (s t : CompactOpens α) : ↑(s ⇨ t) = (s ⇨ t : Set α) := rfl

instance instBooleanAlgebra : BooleanAlgebra (CompactOpens α) :=
  fast_instance% SetLike.coe_injective.booleanAlgebra _
    .rfl .rfl coe_sup coe_inf coe_top coe_bot coe_compl coe_sdiff coe_himp

end Top.Compl

/-- The image of a compact open under a continuous open map. -/
@[simps toCompacts]
def map (f : α → β) (hf : Continuous f) (hf' : IsOpenMap f) (s : CompactOpens α) : CompactOpens β :=
  ⟨s.toCompacts.map f hf, hf' _ s.isOpen⟩

@[simp, norm_cast]
theorem coe_map {f : α → β} (hf : Continuous f) (hf' : IsOpenMap f) (s : CompactOpens α) :
    (s.map f hf hf' : Set β) = f '' s :=
  rfl

@[simp]
theorem map_id (K : CompactOpens α) : K.map id continuous_id IsOpenMap.id = K :=
  CompactOpens.ext <| Set.image_id _

theorem map_comp (f : β → γ) (g : α → β) (hf : Continuous f) (hg : Continuous g) (hf' : IsOpenMap f)
    (hg' : IsOpenMap g) (K : CompactOpens α) :
    K.map (f ∘ g) (hf.comp hg) (hf'.comp hg') = (K.map g hg hg').map f hf hf' :=
  CompactOpens.ext <| Set.image_comp _ _ _

/-- The product of two `TopologicalSpace.CompactOpens`, as a `TopologicalSpace.CompactOpens` in the
product space. -/
instance : SProd (CompactOpens α) (CompactOpens β) (CompactOpens (α × β)) where
  sprod K L := { K.toCompacts ×ˢ L.toCompacts with isOpen' := K.isOpen.prod L.isOpen }

@[simp]
theorem coe_prod (K : CompactOpens α) (L : CompactOpens β) :
    (K ×ˢ L : CompactOpens (α × β)) = (K : Set α) ×ˢ (L : Set β) :=
  rfl

end CompactOpens

end TopologicalSpace
