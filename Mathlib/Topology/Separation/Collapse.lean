/-
Copyright (c) 2026 Felix Pernegger. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Felix Pernegger
-/
module

public import Mathlib.Topology.Separation.Regular

/-!
# Collapsing a set to a point

For a set `s` in a topological space `X`, the quotient `Quotient (Setoid.collapse s)` is the space
obtained from `X` by collapsing `s` to a single point. This file develops its basic topology.

## Main results

* `Setoid.isOpenMap_mk_collapse`, `Setoid.isClosedMap_mk_collapse`: the quotient map is open
  (resp. closed) if `s` is open (resp. closed).
* `Setoid.isOpenEmbedding_domRestrict_mk_collapse`: if `s` is closed, then `sᶜ` embeds into the
  quotient as an open subset.
* `Setoid.t1Space_quotient_collapse`: collapsing a closed set in a T₁ space gives a T₁ space.
* `IsCompact.t2Space_quotient_collapse`: collapsing a compact set in a Hausdorff space gives a
  Hausdorff space.
* `IsClosed.t2Space_quotient_collapse`: collapsing a closed set in a T₃ space gives a Hausdorff
  space.
* `Setoid.normalSpace_quotient_collapse`: collapsing a closed set in a normal space gives a normal
  space.
-/

public section

open Set Topology

variable {X : Type*} [TopologicalSpace X] {s t : Set X}

namespace Setoid

private theorem isQuotientMap_mk_collapse : IsQuotientMap (Quotient.mk (collapse s)) :=
  isQuotientMap_quotient_mk'

theorem isOpen_image_mk_collapse_iff (h : Disjoint s t ∨ s ⊆ t) :
    IsOpen (Quotient.mk (collapse s) '' t) ↔ IsOpen t := by
  rw [← isQuotientMap_mk_collapse.isOpen_preimage, preimage_image_mk_collapse_eq_iff.2 h]

theorem isClosed_image_mk_collapse_iff (h : Disjoint s t ∨ s ⊆ t) :
    IsClosed (Quotient.mk (collapse s) '' t) ↔ IsClosed t := by
  rw [← isQuotientMap_mk_collapse.isClosed_preimage, preimage_image_mk_collapse_eq_iff.2 h]

theorem isOpenMap_mk_collapse (hs : IsOpen s) : IsOpenMap (Quotient.mk (collapse s)) := by
  intro t ht
  rw [← isQuotientMap_mk_collapse.isOpen_preimage, preimage_image_mk_collapse]
  split_ifs
  exacts [ht, hs.union ht]

theorem isClosedMap_mk_collapse (hs : IsClosed s) : IsClosedMap (Quotient.mk (collapse s)) := by
  intro t ht
  rw [← isQuotientMap_mk_collapse.isClosed_preimage, preimage_image_mk_collapse]
  split_ifs
  exacts [ht, hs.union ht]

theorem isOpenQuotientMap_mk_collapse (hs : IsOpen s) :
    IsOpenQuotientMap (Quotient.mk (collapse s)) :=
  .of_isOpenMap_isQuotientMap (isOpenMap_mk_collapse hs) isQuotientMap_mk_collapse

/-- If `s` is closed, then the complement of `s` embeds into `X` with `s` collapsed to a point
as an open subset. -/
theorem isOpenEmbedding_domRestrict_mk_collapse (hs : IsClosed s) :
    IsOpenEmbedding (sᶜ.domRestrict (Quotient.mk (collapse s))) := by
  refine .of_continuous_injective_isOpenMap
    (isQuotientMap_mk_collapse.continuous.comp continuous_subtypeVal)
    (injOn_mk_collapse s).injective fun t ht ↦ ?_
  rw [domRestrict_eq, image_comp, isOpen_image_mk_collapse_iff
    (.inl (disjoint_compl_right.mono_right (Subtype.coe_image_subset _ t)))]
  exact hs.isOpen_compl.isOpenMap_subtypeVal _ ht

/-- Collapsing a closed set in a T₁ space gives a T₁ space. -/
theorem t1Space_quotient_collapse [T1Space X] (hs : IsClosed s) :
    T1Space (Quotient (collapse s)) := by
  refine ⟨Quotient.ind fun a ↦ ?_⟩
  rw [← image_singleton, ← isQuotientMap_mk_collapse.isClosed_preimage,
    preimage_image_mk_collapse]
  split_ifs
  exacts [isClosed_singleton, hs.union isClosed_singleton]

end Setoid

/-- Separating neighbourhoods of `t` and of a superset `u` of `s` give separating neighbourhoods
in the quotient collapsing `s` to a point. -/
theorem SeparatedNhds.image_mk_collapse {u : Set X} (h : SeparatedNhds t u) (hsu : s ⊆ u) :
    SeparatedNhds (Quotient.mk (Setoid.collapse s) '' t)
      (Quotient.mk (Setoid.collapse s) '' u) := by
  obtain ⟨U, V, hU, hV, htU, huV, hUV⟩ := h
  have hsV : s ⊆ V := hsu.trans huV
  have hsU : Disjoint s U := (hUV.mono_right hsV).symm
  refine ⟨_ '' U, _ '' V, (Setoid.isOpen_image_mk_collapse_iff (.inl hsU)).2 hU,
    (Setoid.isOpen_image_mk_collapse_iff (.inr hsV)).2 hV, image_mono htU, image_mono huV, ?_⟩
  rw [← disjoint_preimage_iff Quotient.mk_surjective,
    Setoid.preimage_image_mk_collapse_of_disjoint hsU,
    Setoid.preimage_image_mk_collapse_of_subset hsV]
  exact hUV

namespace Setoid

/-- The quotient collapsing `s` to a point is Hausdorff as soon as every point `a ∉ s` can be
separated from `insert b s` for every `b ≠ a`. -/
theorem t2Space_quotient_collapse_of_separatedNhds
    (h : ∀ a ∉ s, ∀ b ≠ a, SeparatedNhds {a} (insert b s)) :
    T2Space (Quotient (collapse s)) := by
  have key {a b : X} (ha : a ∉ s) (hab : b ≠ a) : ∃ u v : Set (Quotient (collapse s)),
      IsOpen u ∧ IsOpen v ∧ Quotient.mk _ a ∈ u ∧ Quotient.mk _ b ∈ v ∧ Disjoint u v := by
    obtain ⟨u, v, hu, hv, hau, hbv, huv⟩ := (h a ha b hab).image_mk_collapse (subset_insert b s)
    exact ⟨u, v, hu, hv, hau (mem_image_of_mem _ (mem_singleton a)),
      hbv (mem_image_of_mem _ (mem_insert b s)), huv⟩
  refine ⟨?_⟩
  rintro ⟨a⟩ ⟨b⟩ hab
  have hab' : ¬collapse s a b := fun h ↦ hab (Quotient.sound h)
  simp only [collapse_iff, not_or, not_and] at hab'
  by_cases ha : a ∈ s
  · obtain ⟨u, v, hu, hv, hbu, hav, huv⟩ := key (hab'.2 ha) hab'.1
    exact ⟨v, u, hv, hu, hav, hbu, huv.symm⟩
  · exact key ha (Ne.symm hab'.1)

/-- Collapsing a closed set in a normal space gives a normal space. -/
theorem normalSpace_quotient_collapse [NormalSpace X] (hs : IsClosed s) :
    NormalSpace (Quotient (collapse s)) := by
  -- If the preimage of `A` misses `s`, separate it from the preimage of `B` together with `s`.
  have key {A B : Set (Quotient (collapse s))} (hA : IsClosed A) (hB : IsClosed B)
      (hAB : Disjoint A B) (hsA : Disjoint s (Quotient.mk _ ⁻¹' A)) : SeparatedNhds A B := by
    have := (NormalSpace.normal _ _ (hA.preimage isQuotientMap_mk_collapse.continuous)
      ((hB.preimage isQuotientMap_mk_collapse.continuous).union hs)
      (disjoint_union_right.2 ⟨hAB.preimage _, hsA.symm⟩)).image_mk_collapse subset_union_right
    rw [image_union, image_preimage_eq _ Quotient.mk_surjective,
      image_preimage_eq _ Quotient.mk_surjective] at this
    exact this.mono subset_rfl subset_union_left
  refine ⟨fun A B hA hB hAB ↦ ?_⟩
  by_cases hsA : Disjoint s (Quotient.mk _ ⁻¹' A)
  · exact key hA hB hAB hsA
  · -- Otherwise `s` lies in the preimage of `A`, hence misses the preimage of `B`.
    obtain ⟨a, has, haA⟩ := not_disjoint_iff.1 hsA
    refine (key hB hA hAB.symm (disjoint_left.2 fun b hbs hbB ↦ ?_)).symm
    exact hAB.ne_of_mem haA hbB (Quotient.sound (.inr ⟨has, hbs⟩))

end Setoid

/-- Collapsing a compact subset of a Hausdorff space to a point gives a Hausdorff space. -/
theorem IsCompact.t2Space_quotient_collapse [T2Space X] (hs : IsCompact s) :
    T2Space (Quotient (Setoid.collapse s)) :=
  Setoid.t2Space_quotient_collapse_of_separatedNhds fun a ha b hb ↦
    .of_isCompact_isCompact isCompact_singleton (hs.insert b) (by simp [ha, Ne.symm hb])

/-- Collapsing a closed subset of a T₃ space to a point gives a Hausdorff space. -/
theorem IsClosed.t2Space_quotient_collapse [T3Space X] (hs : IsClosed s) :
    T2Space (Quotient (Setoid.collapse s)) :=
  Setoid.t2Space_quotient_collapse_of_separatedNhds fun a ha b hb ↦
    .of_isCompact_isClosed isCompact_singleton
      (by rw [insert_eq]; exact isClosed_singleton.union hs) (by simp [ha, Ne.symm hb])
