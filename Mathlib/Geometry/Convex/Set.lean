/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Geometry.Convex.ConvexSpace.Prod

import Mathlib.Data.Set.Finite.Lattice
import Mathlib.Order.ConditionallyCompleteLattice.Basic

/-!
# Convex sets

This file defines convex sets in a convex space and the pullback of a convex space structure along
an injective map with convex range.

## Implementation notes

To support non-field coefficients, for `s` to be convex we require that all finitary convex
combinations of points of `s` lie in `s`, instead of merely binary ones as is customary.

Since its body is an implementation detail, the predicate `IsConvexSet` is unexposed.
-/

open Finsupp Set

public noncomputable section

namespace Convexity
variable {ι I R K X Y : Type*}

section Semiring
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R X] [ConvexSpace R Y]
  {f : X → Y} {w : StdSimplex R X} {s t : Set X} {x y : X}

variable (R s) in
/-- A set `s` in a convex space is convex if all convex combinations of points in `s` lie themselves
in `s`.

When the scalars form a field, this is equivalent to the definition in terms of binary combinations.
See `IsConvexSet.of_convexCombPair_mem`. -/
def IsConvexSet : Prop := ∀ ⦃w : StdSimplex R X⦄, ↑w.weights.support ⊆ s → w.sConvexComb ∈ s

lemma IsConvexSet.of_sConvexComb_mem
    (hs : ∀ w : StdSimplex R X, ↑w.weights.support ⊆ s → w.sConvexComb ∈ s) : IsConvexSet R s :=
  hs

lemma IsConvexSet.sConvexComb_mem (hs : IsConvexSet R s) (hw : ↑w.weights.support ⊆ s) :
    w.sConvexComb ∈ s := hs hw

lemma IsConvexSet.iConvexComb_mem (hs : IsConvexSet R s) {w : StdSimplex R ι} {f : ι → X}
    (hf : ∀ i, w.weights i ≠ 0 → f i ∈ s) : w.iConvexComb f ∈ s := by
  classical
  refine hs ?_
  grw [StdSimplex.weights_map, mapDomain_support]
  simpa [subset_def]

lemma IsConvexSet.convexCombPair_mem (hs : IsConvexSet R s) (hx : x ∈ s) (hy : y ∈ s)
    {a b : R} (ha hb hab) : convexCombPair a b ha hb hab x y ∈ s := by
  classical
  refine hs.sConvexComb_mem ?_
  grw [StdSimplex.weights_duple, support_add, support_single_subset, support_single_subset]
  simp [*, insert_subset_iff]

@[simp] protected lemma IsConvexSet.empty : IsConvexSet R (∅ : Set X) := by simp [IsConvexSet]
@[simp] protected lemma IsConvexSet.univ : IsConvexSet R (.univ : Set X) := by simp [IsConvexSet]

@[simp] protected lemma IsConvexSet.singleton : IsConvexSet R {x} := by
  simp [IsConvexSet, -subset_singleton_iff, Finset.coe_subset_singleton]

lemma IsConvexSet.of_subsingleton (hs : s.Subsingleton) : IsConvexSet R s := by
  obtain rfl | ⟨x, rfl⟩ := hs.eq_empty_or_singleton <;> simp

protected lemma IsConvexSet.inter (hs : IsConvexSet R s) (ht : IsConvexSet R t) :
    IsConvexSet R (s ∩ t) := by
  simp +contextual [IsConvexSet, hs.sConvexComb_mem, ht.sConvexComb_mem]

protected lemma IsConvexSet.sInter {S : Set (Set X)} (hS : ∀ s ∈ S, IsConvexSet R s) :
    IsConvexSet R (⋂₀ S) := by simp +contextual [IsConvexSet, (hS _ _).sConvexComb_mem]

protected lemma IsConvexSet.iInter {ι : Sort*} {s : ι → Set X} (hs : ∀ i, IsConvexSet R (s i)) :
    IsConvexSet R (⋂ i, s i) := by simp +contextual [IsConvexSet, (hs _).sConvexComb_mem]

lemma IsConvexSet.iInter₂ {ι : Sort*} {κ : ι → Sort*} {s : ∀ i, κ i → Set X}
    (h : ∀ i j, IsConvexSet R (s i j)) : IsConvexSet R (⋂ (i) (j), s i j) :=
  .iInter fun i ↦ .iInter <| h i

protected lemma IsConvexSet.sUnion {S : Set (Set X)} (hS : DirectedOn (· ⊆ ·) S)
    (hS' : ∀ s ∈ S, IsConvexSet R s) : IsConvexSet R (⋃₀ S) := by
  obtain rfl | hS'' := S.eq_empty_or_nonempty
  · simp
  rintro w hw
  obtain ⟨s, hsS, hws⟩ :=
    hS.exists_mem_subset_of_finite_of_subset_sUnion hS'' w.weights.support.finite_toSet hw
  exact mem_sUnion_of_mem (hS' s hsS hws) hsS

protected lemma IsConvexSet.iUnion {ι : Sort*} {s : ι → Set X} (hs : Directed (· ⊆ ·) s)
    (hs' : ∀ i, IsConvexSet R (s i)) : IsConvexSet R (⋃ i, s i) :=
  .sUnion hs.directedOn_range <| by simpa

protected lemma IsConvexSet.preimage {s : Set Y} (hf : IsAffineMap R f) (hs : IsConvexSet R s) :
    IsConvexSet R (f ⁻¹' s) := by
  rintro w hw
  simp only [mem_preimage, hf.map_sConvexComb, sConvexComb_map]
  exact hs.iConvexComb_mem fun x hx ↦ hw <| by simpa

protected lemma IsConvexSet.image (hf : IsAffineMap R f) (hs : IsConvexSet R s) :
    IsConvexSet R (f '' s) := by
  classical
  rintro w hw
  obtain ⟨u, hus, hfu, huw⟩ := Finset.exists_subset_injOn_image_eq_of_surjOn _ _ hw
  refine ⟨sConvexComb {
      weights := .onFinset u (fun x ↦ if x ∈ u then w.weights (f x) else 0) <| by simp +contextual
      nonneg x := by simp; split <;> simp
      total := by
        simp only [implies_true, sum_onFinset, Finset.sum_ite_mem, Finset.inter_self,
        ← Finset.sum_image hfu, huw]
        exact w.total
    }, hs.sConvexComb_mem <| by grw [support_onFinset_subset, hus], ?_⟩
  rw [hf.map_sConvexComb]
  congr
  ext y
  rw [StdSimplex.weights_map]
  by_cases hy : y ∈ w.weights.support
  · rw [← huw, Finset.mem_image] at hy
    obtain ⟨x, hx, rfl⟩ := hy
    convert mapDomain_apply' _ _ support_onFinset_subset hfu hx
    exact (ite_eq_left hx).symm
  · rw [mapDomain_of_notMem_image_support (by simp [← huw] at ⊢ hy; tauto)]
    simp_all

/-- Pull back a convex space structure along an injective map whose range is convex, given a
section of the map.

This is the same as `ConvexSpace.ofInjective`, but avoids choice. -/
abbrev ConvexSpace.ofInjectiveSection (f : X → Y) (hf : f.Injective) (g : range f → X)
    (hg : ∀ y, f (g y) = y) (hfrange : IsConvexSet R (range f)) : ConvexSpace R X := by
  letI c (w : StdSimplex R X) : X := g ⟨sConvexComb (w.map f), hfrange.iConvexComb_mem (by simp)⟩
  have hc (w : StdSimplex R X) : f (c w) = sConvexComb (w.map f) := hg _
  refine .mk c (fun x ↦ hf ?_) fun g ↦ hf ?_
  · rw [hc, StdSimplex.map_single, sConvexComb_single]
  · have : (g.map c).map f = g.map (fun w ↦ sConvexComb (w.map f)) := by
      rw [StdSimplex.map_map]; congr 1; ext w; exact hc w
    rw [hc, hc, this]
    change _ = sConvexComb (g.sConvexComb.map f)
    rw [StdSimplex.map_sConvexComb, sConvexComb_sConvexComb, StdSimplex.map_map]

omit [ConvexSpace R X] in
protected lemma IsAffineMap.ofInjectiveSection (f : X → Y) (hf : f.Injective) (g : range f → X)
    (hg : ∀ y, f (g y) = y) (hfrange : IsConvexSet R (range f)) :
    letI := ConvexSpace.ofInjectiveSection f hf g hg hfrange
    IsAffineMap R f :=
  let := ConvexSpace.ofInjectiveSection f hf g hg hfrange
  ⟨fun _ ↦ hg _⟩

-- We hide the definition as it is just choice.
set_option warn.classDefReducibility false in
/-- Pull back a convex space structure along an injective map whose range is convex.

If your map has a nice section and you care about definitional equality of the resulting operations,
use `ConvexSpace.ofInjectiveSection` instead. -/
noncomputable def ConvexSpace.ofInjective (f : X → Y) (hf : f.Injective)
    (hfrange : IsConvexSet R (range f)) : ConvexSpace R X :=
  .ofInjectiveSection f hf (fun y ↦ y.property.choose) (fun y ↦ y.property.choose_spec) hfrange

omit [ConvexSpace R X] in
lemma isAffineMap_ofInjective (f : X → Y) (hf : f.Injective) (hfrange : IsConvexSet R (range f)) :
    letI := ConvexSpace.ofInjective f hf hfrange
    IsAffineMap R f := by
  unfold ConvexSpace.ofInjective; exact .ofInjectiveSection f hf _ _ hfrange

/-- A convex subset of a convex space is a convex space. -/
@[expose, implicit_reducible]
def ConvexSpace.subtype (s : Set X) (hs : IsConvexSet R s) : ConvexSpace R s :=
  .ofInjectiveSection _ Subtype.val_injective (fun y ↦ ⟨y.val, by simpa using y.property⟩)
    (by simp) <| by simpa

lemma isAffineMap_subtypeVal (s : Set X) (hs : IsConvexSet R s) :
    letI : ConvexSpace R s := .subtype s hs
    IsAffineMap R ((↑) : s → X) :=
  let : ConvexSpace R s := .subtype s hs
  ⟨fun _ ↦ rfl⟩

@[simp]
lemma subtypeVal_sConvexComb (s : Set X) (hs : IsConvexSet R s) (w : StdSimplex R s) :
    letI : ConvexSpace R s := .subtype s hs
    (w.sConvexComb : X) = w.iConvexComb (↑) := rfl

@[simp]
lemma subtypeVal_iConvexComb (s : Set X) (hs : IsConvexSet R s) (w : StdSimplex R I) (f : I → s) :
    letI : ConvexSpace R s := .subtype s hs
    (↑(w.iConvexComb f) : X) = w.iConvexComb (fun i ↦ (f i).val) :=
  let : ConvexSpace R s := .subtype s hs
  (isAffineMap_subtypeVal ..).map_iConvexComb ..

@[simp]
lemma subtypeVal_convexCombPair (s : Set X) (hs : IsConvexSet R s) (a b : R) (ha hb hab) (x y : s) :
    letI : ConvexSpace R s := .subtype s hs
    (↑(convexCombPair a b ha hb hab x y) : X) = convexCombPair a b ha hb hab x.val y.val :=
  let : ConvexSpace R s := .subtype s hs
  (isAffineMap_subtypeVal ..).map_convexCombPair ..

/-- A convex subset of a cancellative convex space is a cancellative convex space. -/
lemma IsCancelConvexSpace.subtype [IsCancelConvexSpace R X] (s : Set X) (hs : IsConvexSet R s) :
    letI : ConvexSpace R s := .subtype s hs
    IsCancelConvexSpace R s :=
  let : ConvexSpace R s := .subtype s hs
  .of_injective (isAffineMap_subtypeVal s hs) Subtype.val_injective

protected lemma IsConvexSet.prod {Y : Type*} [ConvexSpace R Y] {t : Set Y}
    (hs : IsConvexSet R s) (ht : IsConvexSet R t) : IsConvexSet R (s ×ˢ t) := by
  classical
  rintro w hw
  refine ⟨hs ?_, ht ?_⟩
  · grw [StdSimplex.weights_map, mapDomain_support, Finset.coe_image, hw, fst_image_prod_subset]
  · grw [StdSimplex.weights_map, mapDomain_support, Finset.coe_image, hw, snd_image_prod_subset]

protected lemma IsConvexSet.pi {X : ι → Type*} [∀ i, ConvexSpace R (X i)] {s : Set ι}
    {t : ∀ i, Set (X i)} (ht : ∀ i ∈ s, IsConvexSet R (t i)) : IsConvexSet R (s.pi t) := by
  classical
  refine fun w hw i hi ↦ ht i hi ?_
  grw [StdSimplex.weights_map, mapDomain_support, Finset.coe_image, hw, eval_image_pi_subset hi]

end Semiring

section DivisionSemiring
variable [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] [ConvexSpace K X]
  {s : Set X}

set_option backward.isDefEq.respectTransparency.types false in
/-- Convexity of a set can be checked via binary combinations if the scalars form a division
semiring. -/
lemma IsConvexSet.of_convexCombPair_mem
    (hs : ∀ a b : K, ∀ ha hb hab, ∀ x ∈ s, ∀ y ∈ s, convexCombPair a b ha hb hab x y ∈ s) :
    IsConvexSet K s := by
  classical
  rintro w hw
  set t := w.weights.support with hsw
  have ht : t.Nonempty := w.support_weights_nonempty
  clear_value t
  induction ht using Finset.Nonempty.cons_induction generalizing w with
  | singleton x => simp_all [eq_comm]
  | cons x t hx ht ih =>
  have hwx : w.weights x ≠ 0 := by simpa using congr(x ∈ $hsw)
  have hwx' : ∃ y ≠ x, w.weights y ≠ 0 := by
    obtain ⟨y, hy⟩ := ht
    exact ⟨y, ne_of_mem_of_not_mem hy hx, by simpa [hy] using congr(y ∈ $hsw)⟩
  rw [← w.convexCombPair_restrict_restrict_compl {x} (by simpa) hwx']
  simp only [mem_singleton_iff, StdSimplex.restrict_singleton, sConvexComb_convexCombPair,
    sConvexComb_single]
  exact hs _ _ _ _ _ _ (hw <| by simp) _ <| ih (by grw [← hw, ← Finset.subset_cons])
    (by simp [← hsw]; grind)

end DivisionSemiring
end Convexity
