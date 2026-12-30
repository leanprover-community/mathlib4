/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Geometry.Convex.Set
public import Mathlib.Order.Closure

import Mathlib.Data.Finsupp.Order

/-!
# Convex hull

This file defines the convex hull of a set in a convex space. `convexHull R s` is the smallest
convex set containing `s`. In order theory speak, this is a closure operator.
-/

public section

open Set

namespace Convexity
variable {R X Y : Type*} [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R X]
  [ConvexSpace R Y] {C s t : Set X} {x y : X}

variable (R) in
/-- The convex hull of a set `s` is the minimal convex set that includes `s`. -/
def convexHull : ClosureOperator (Set X) :=
  .ofCompletePred (IsConvexSet R) (fun _ ↦ .sInter)

set_option backward.isDefEq.respectTransparency.types false in
lemma subset_convexHull_iff : t ⊆ convexHull R s ↔ ∀ C, s ⊆ C → IsConvexSet R C → t ⊆ C := by
  simp [convexHull, iInter_subtype, iInter_and]

@[simp] lemma subset_convexHull_self : s ⊆ convexHull R s := ClosureOperator.le_closure _ s

protected lemma IsConvexSet.convexHull : IsConvexSet R (convexHull R s) :=
  ClosureOperator.isClosed_closure (.ofCompletePred (IsConvexSet R) _) s

set_option backward.isDefEq.respectTransparency.types false in
lemma convexHull_eq_iInter :
    convexHull R s = ⋂ (t : Set X) (_ : s ⊆ t) (_ : IsConvexSet R t), t := by
  simp [convexHull, iInter_subtype, iInter_and]

lemma mem_convexHull_iff : x ∈ convexHull R s ↔ ∀ t, s ⊆ t → IsConvexSet R t → x ∈ t := by
  simp_rw [convexHull_eq_iInter, mem_iInter]

lemma convexHull_min : s ⊆ C → IsConvexSet R C → convexHull R s ⊆ C :=
  (ClosureOperator.ofCompletePred (IsConvexSet R) _).closure_min

lemma IsConvexSet.convexHull_subset_iff (hC : IsConvexSet R C) : convexHull R s ⊆ C ↔ s ⊆ C :=
  ClosureOperator.IsClosed.closure_le_iff hC

@[gcongr]
lemma convexHull_mono (hst : s ⊆ t) : convexHull R s ⊆ convexHull R t :=
  ClosureOperator.monotone _ hst

lemma convexHull_eq_self : convexHull R C = C ↔ IsConvexSet R C :=
  (ClosureOperator.isClosed_iff _).symm

lemma convexHull_subset_self : convexHull R C ⊆ C ↔ IsConvexSet R C := by
  simp [← convexHull_eq_self, subset_antisymm_iff]

protected alias ⟨_, IsConvexSet.convexHull_eq_self⟩ := convexHull_eq_self

variable (R) in
@[simp] lemma convexHull_empty : convexHull R (∅ : Set X) = ∅ :=
  IsConvexSet.empty.convexHull_eq_self

@[simp] lemma convexHull_eq_empty : convexHull R s = ∅ ↔ s = ∅ := by
  simp [← subset_empty_iff, IsConvexSet.empty.convexHull_subset_iff]

@[simp] lemma convexHull_nonempty : (convexHull R s).Nonempty ↔ s.Nonempty := by
  simp [← ne_empty_iff_nonempty]

protected alias ⟨_, Set.Nonempty.convexHull'⟩ := convexHull_nonempty

variable (R x) in
@[simp] lemma convexHull_singleton : convexHull R {x} = {x} :=
  IsConvexSet.singleton.convexHull_eq_self

@[simp] lemma convexHull_univ : convexHull R (univ : Set X) = univ :=
  IsConvexSet.univ.convexHull_eq_self

@[simp] lemma convexHull_eq_singleton : convexHull R s = {x} ↔ s = {x} where
  mp hs := by
    rw [← Set.Nonempty.subset_singleton_iff, ← hs]
    · exact subset_convexHull_self
    · by_contra! hs
      simp_all [eq_comm (a := ∅)]
  mpr hs := by simp [hs]

variable (R s t) in
@[simp]
lemma convexHull_convexHull_union :
    convexHull R (convexHull R s ∪ t) = convexHull R (s ∪ t) :=
  ClosureOperator.closure_sup_closure_left ..

variable (R s t) in
@[simp]
lemma convexHull_union_convexHull :
    convexHull R (s ∪ convexHull R t) = convexHull R (s ∪ t) :=
  ClosureOperator.closure_sup_closure_right ..

lemma IsConvexSet.sdiff_singleton_iff_notMem_convexHull (hs : IsConvexSet R s) :
    IsConvexSet R (s \ {x}) ↔ x ∉ convexHull R (s \ {x}) where
  mp hsx hx := by
    rw [hsx.convexHull_eq_self] at hx
    exact hx.2 (mem_singleton_self _)
  mpr hx := by
    rw [← convexHull_subset_self]
    rintro y hy
    exact ⟨convexHull_min sdiff_subset hs hy, by rintro rfl; exact hx hy⟩

/-- The support of a convex combination of weight distributions is contained in `s` iff the supports
of all distributions with nonzero weight are. -/
lemma StdSimplex.support_weights_iConvexComb_subset {I J : Type*} {w : StdSimplex R I}
    {f : I → StdSimplex R J} {s : Set J} :
    ↑(w.iConvexComb f).weights.support ⊆ s ↔
      ∀ i, w.weights i ≠ 0 → ↑(f i).weights.support ⊆ s := by
  have key j : (w.iConvexComb f).weights j = 0 ↔ ∀ i, w.weights i ≠ 0 → (f i).weights j = 0 := by
    have : (w.iConvexComb f).weights j =
        ∑ i ∈ w.weights.support, w.weights i * (f i).weights j := by
      rw [iConvexComb, weights_sConvexComb, weights_map,
        Finsupp.sum_mapDomain_index (by simp) (by simp [add_smul])]
      simp [Finsupp.sum]
    rw [this, Finset.sum_eq_zero_iff_of_nonneg
      fun i _ ↦ mul_nonneg (w.weights_nonneg i) ((f i).weights_nonneg j)]
    simp only [Finsupp.mem_support_iff]
    refine forall₂_congr fun i hi ↦ ⟨fun h ↦ ?_, fun h ↦ by simp [h]⟩
    by_contra hj
    exact (mul_pos ((w.weights_nonneg i).lt_of_ne' hi)
      (((f i).weights_nonneg j).lt_of_ne' hj)).ne' h
  simp only [subset_def, SetLike.mem_coe, Finsupp.mem_support_iff, ne_eq, key]
  grind

/-- The convex hull of `s` is the set of convex combinations of points of `s`. -/
lemma mem_convexHull_iff_exists_sConvexComb :
    x ∈ convexHull R s ↔ ∃ w : StdSimplex R X, ↑w.weights.support ⊆ s ∧ w.sConvexComb = x where
  mp hx := by
    have : Nonempty X := ⟨x⟩
    refine convexHull_min
      (C := {x | ∃ w : StdSimplex R X, ↑w.weights.support ⊆ s ∧ w.sConvexComb = x})
      (fun x hx ↦ ⟨.single x, by simpa using hx, by simp⟩) (.of_sConvexComb_mem fun w hw ↦ ?_) hx
    choose! u hus hu using fun x (hx : w.weights x ≠ 0) ↦ hw (by simpa using hx)
    refine ⟨w.iConvexComb u, StdSimplex.support_weights_iConvexComb_subset.2 hus, ?_⟩
    simp_rw [← iConvexComb_id, ← iConvexComb_assoc]
    simp +contextual [hu]
  mpr := by
    rintro ⟨w, hw, rfl⟩
    exact IsConvexSet.convexHull.sConvexComb_mem (hw.trans subset_convexHull_self)

lemma IsAffineMap.image_convexHull {f : X → Y} (hf : IsAffineMap R f) (s : Set X) :
    f '' convexHull R s = convexHull R (f '' s) := by
  rw [subset_antisymm_iff,
    image_subset_iff, (IsConvexSet.convexHull.preimage hf).convexHull_subset_iff,
    ← image_subset_iff, (IsConvexSet.convexHull.image hf).convexHull_subset_iff]
  exact ⟨subset_convexHull_self, image_mono subset_convexHull_self⟩

end Convexity
