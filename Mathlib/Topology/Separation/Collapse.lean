/-
Copyright (c) 2026 Felix Pernegger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Pernegger
-/
module

public import Mathlib.Topology.Separation.Regular

/-!
# Topology of collapsing a set to a point

For a set `s` in a topological space `X`, the quotient `Quotient (Setoid.collapse s)` is the space
obtained from `X` by collapsing `s` to a single point. This file develops basics of its topology.

## Main results

* `Setoid.isOpenMap_mk_collapse`, `Setoid.isClosedMap_mk_collapse`: the collapsing map is open
  (closed) if `s` is open (closed).
* `IsCompact.t2Space_quotient_collapse`: collapsing a compact set in a Hausdorff space gives a
  Hausdorff space.
* `IsClosed.t2Space_quotient_collapse`: collapsing a closed set in a `T₃` space gives a Hausdorff
  space.
-/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

namespace Setoid

theorem isQuotientMap_mk_collapse : IsQuotientMap (Quotient.mk (collapse s)) :=
  isQuotientMap_quotient_mk'

theorem isOpen_image_mk_collapse_iff_of_disjoint (h : Disjoint s t) :
    IsOpen (Quotient.mk (collapse s) '' t) ↔ IsOpen t := by
  grind [isQuotientMap_mk_collapse.isOpen_preimage, preimage_image_mk_collapse]

theorem isOpen_image_mk_collapse_iff_of_not_disjoint (h : ¬ Disjoint s t) :
    IsOpen (Quotient.mk (collapse s) '' t) ↔ IsOpen (s ∪ t) := by
  grind [isQuotientMap_mk_collapse.isOpen_preimage, preimage_image_mk_collapse]

theorem isClosed_image_mk_collapse_iff_of_disjoint (h : Disjoint s t) :
    IsClosed (Quotient.mk (collapse s) '' t) ↔ IsClosed t := by
  grind [isQuotientMap_mk_collapse.isClosed_preimage, preimage_image_mk_collapse]

theorem isClosed_image_mk_collapse_iff_of_not_disjoint (h : ¬ Disjoint s t) :
    IsClosed (Quotient.mk (collapse s) '' t) ↔ IsClosed (s ∪ t) := by
  grind [isQuotientMap_mk_collapse.isClosed_preimage, preimage_image_mk_collapse]

theorem isOpenMap_mk_collapse (hs : IsOpen s) : IsOpenMap (Quotient.mk (collapse s)) := by
  intro t ht
  rw [← isQuotientMap_mk_collapse.isOpen_preimage, preimage_image_mk_collapse]
  grind [hs.union ht]

theorem isClosedMap_mk_collapse (hs : IsClosed s) : IsClosedMap (Quotient.mk (collapse s)) := by
  intro t ht
  rw [← isQuotientMap_mk_collapse.isClosed_preimage, preimage_image_mk_collapse]
  grind [hs.union ht]

/-- If `u t : Set X` have separated neighborhoods and `s ⊆ u`, then the respective images obtained
from collapsing `s` have separated neighborhoods. -/
theorem _root_.SeparatedNhds.image_mk_collapse {u : Set X} (h : SeparatedNhds t u) (hsu : s ⊆ u) :
    SeparatedNhds (Quotient.mk (Setoid.collapse s) '' t) (.mk (Setoid.collapse s) '' u) := by
  obtain ⟨U, V, hU, hV, htU, huV, hUV⟩ := h
  have hsV : s ⊆ V := hsu.trans huV
  have hU' := Setoid.preimage_image_mk_collapse_of_disjoint (hUV.mono_right hsV).symm
  have hV' := Setoid.preimage_image_mk_collapse_of_subset hsV
  refine ⟨_, _, ?_, ?_, image_mono htU, image_mono huV, ?_⟩
  · rwa [← Setoid.isQuotientMap_mk_collapse.isOpen_preimage, hU']
  · rwa [← Setoid.isQuotientMap_mk_collapse.isOpen_preimage, hV']
  · rwa [← disjoint_preimage_iff Quotient.mk_surjective, hU', hV']

/-- The quotient collapsing `s` is Hausdorff if every point `a ∉ s` can be
separated from `insert b s` for every `b ≠ a`. -/
theorem t2Space_quotient_collapse_of_separatedNhds
    (h : ∀ x ∉ s, ∀ y ≠ x, SeparatedNhds {x} (insert y s)) :
    T2Space (Quotient (collapse s)) := by
  refine t2Space_iff_disjoint_nhds.mpr ?_
  intro x y hab
  obtain ⟨a, rfl⟩ := Quotient.mk_surjective x
  obtain ⟨b, rfl⟩ := Quotient.mk_surjective y
  wlog! ha : a ∉ s
  · exact Disjoint.symm <| this h b a hab.symm (by grind [Quotient.eq, collapse_iff])
  refine ((h a ha b (by grind)).image_mk_collapse (subset_insert b s)).disjoint_nhdsSet.mono ?_ ?_
  · exact (nhds_le_nhdsSet (mem_image_of_mem _ (mem_singleton_of_eq rfl)))
  · exact (nhds_le_nhdsSet (mem_image_of_mem _ (mem_insert_self b s)))

end Setoid

/-- Collapsing a compact subset of a Hausdorff space to a point gives a Hausdorff space. -/
theorem IsCompact.t2Space_quotient_collapse [T2Space X] (hs : IsCompact s) :
    T2Space (Quotient (Setoid.collapse s)) := by
  refine Setoid.t2Space_quotient_collapse_of_separatedNhds fun a _ b _ ↦ ?_
  exact .of_isCompact_isCompact isCompact_singleton (hs.insert b) (by grind)

/-- Collapsing a closed subset of a `T₃` space to a point gives a Hausdorff space. -/
theorem IsClosed.t2Space_quotient_collapse [T3Space X] (hs : IsClosed s) :
    T2Space (Quotient (Setoid.collapse s)) := by
  refine Setoid.t2Space_quotient_collapse_of_separatedNhds fun a as b ab ↦ ?_
  exact .of_isCompact_isClosed isCompact_singleton (hs.insert b) (by simp [ab.symm, as])
