/-
Copyright (c) 2026 Yongxi Lin. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yongxi Lin
-/
module

public import Mathlib.Topology.Order.T5

/-!
# Generalized ordered spaces and hereditary separability

A generalized ordered space (GO-space) has a closed order relation and a topological basis of
open order connected sets. In a linear order, the order relation is closed if and only if the
rays `Set.Iio a` and `Set.Ioi a` are open for every `a`. Under this condition, the interior of an
order connected set is order connected, so the basis condition can also be stated using
order connected neighbourhoods.

## Main definitions

* `GeneralizedOrderTopology`: the class of GO-spaces for a given linear order and topology.

## Main results

* `OrderTopology.to_generalizedOrderTopology`: a linear order with the order topology is a GO-space.
* `isTopologicalBasis_isOpen_ordConnected`: the open order connected sets form a topological basis.
* `exists_isOpen_ordConnected_mem_subset`: every point of an open set has an open order connected
  neighbourhood contained in that set.
* `nhds_basis_isOpen_ordConnected`: the open order connected neighbourhoods of a point form a basis
  of its neighbourhood filter.
* `countable_ofPred_isolated_subtype`: in a separable GO-space, the points of a subset that are
  isolated in the subspace topology form a countable set.
* `countable_ofPred_isolated_within`: the same statement for the points `x ∈ s` with
  `𝓝[s \ {x}] x = ⊥`, as a set in `X`.
* `Set.separableSpace`: a separable GO-space is hereditarily separable.
-/

public section

open Filter Set TopologicalSpace
open scoped Topology

variable {X : Type*} [LinearOrder X] [TopologicalSpace X]

/-- A linear order `X` with a topology is a generalized ordered space (GO-space) if its order
relation is closed and its open order connected sets form a topological basis. -/
class GeneralizedOrderTopology (X : Type*) [TopologicalSpace X] [LinearOrder X] : Prop
    extends OrderClosedTopology X where
  /-- The open order connected sets form a topological basis. -/
  isTopologicalBasis : IsTopologicalBasis {V : Set X | IsOpen V ∧ V.OrdConnected}

section OrdConnected

-- Use the interior of the order connected component to obtain a basic neighbourhood.
private theorem exists_isOpen_ordConnected_mem_subset_of_orderTopology [OrderTopology X]
    {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ V.OrdConnected ∧ x ∈ V ∧ V ⊆ U := by
  refine ⟨interior (ordConnectedComponent U x), isOpen_interior, ⟨fun y hy z hz w hw ↦ ?_⟩,
    mem_interior_iff_mem_nhds.2 (ordConnectedComponent_mem_nhds.2 (hU.mem_nhds hx)),
    interior_subset.trans ordConnectedComponent_subset⟩
  rcases hw.1.eq_or_lt with rfl | hyw
  · exact hy
  rcases hw.2.eq_or_lt with rfl | hwz
  · exact hz
  exact mem_interior.2 ⟨Ioo y z, fun v hv ↦ OrdConnected.out inferInstance
    (interior_subset hy) (interior_subset hz) ⟨hv.1.le, hv.2.le⟩, isOpen_Ioo, hyw, hwz⟩

-- see Note [lower instance priority]
instance (priority := 100) OrderTopology.to_generalizedOrderTopology [OrderTopology X] :
    GeneralizedOrderTopology X where
  toOrderClosedTopology := OrderTopology.to_orderClosedTopology
  isTopologicalBasis :=
    isTopologicalBasis_of_isOpen_of_nhds (fun _ hu ↦ hu.1) fun _ _ ha hu ↦
      let ⟨V, hVo, hVc, haV, hVu⟩ := exists_isOpen_ordConnected_mem_subset_of_orderTopology hu ha
      ⟨V, ⟨hVo, hVc⟩, haV, hVu⟩

variable [GeneralizedOrderTopology X]

/-- The open order connected sets form a topological basis of a GO-space. -/
theorem isTopologicalBasis_isOpen_ordConnected :
    IsTopologicalBasis {V : Set X | IsOpen V ∧ V.OrdConnected} :=
  GeneralizedOrderTopology.isTopologicalBasis

/-- Every point `x` of an open set `U` in a GO-space has an open order connected neighbourhood
contained in `U`. -/
theorem exists_isOpen_ordConnected_mem_subset {U : Set X} (hU : IsOpen U) {x : X} (hx : x ∈ U) :
    ∃ V, IsOpen V ∧ V.OrdConnected ∧ x ∈ V ∧ V ⊆ U := by
  obtain ⟨V, hV, hxV, hVU⟩ :=
    isTopologicalBasis_isOpen_ordConnected.exists_subset_of_mem_open hx hU
  exact ⟨V, hV.1, hV.2, hxV, hVU⟩

/-- The open order connected sets containing a point form a basis of its neighbourhood filter. -/
theorem nhds_basis_isOpen_ordConnected (x : X) :
    (𝓝 x).HasBasis (fun V : Set X ↦ (IsOpen V ∧ V.OrdConnected) ∧ x ∈ V) id :=
  isTopologicalBasis_isOpen_ordConnected.nhds_hasBasis

end OrdConnected

section Separable

private lemma countable_isolated_inter_Ioi_aux [ClosedIicTopology X] [SeparableSpace X]
    {s : Set X} {W : s → Set X}
    (hWo : ∀ x, IsOpen {x} → IsOpen (W x)) (hWc : ∀ x, IsOpen {x} → (W x).OrdConnected)
    (hWx : ∀ x, IsOpen {x} → {x.val} = W x ∩ s) :
    {x : s | IsOpen {x} ∧ (W x ∩ Ioi x).Nonempty}.Countable := by
  refine PairwiseDisjoint.countable_of_isOpen ?_ ?_ fun _ hx ↦ hx.2
  · rintro x ⟨hx, -⟩ y ⟨hy, -⟩ hxy
    refine disjoint_left.2 fun z hzx hzy ↦ ?_
    rcases lt_or_gt_of_ne (Subtype.coe_injective.ne hxy) with h | h
    · exact h.ne' ((hWx x hx).ge
        ⟨(hWc x hx).out ((hWx x hx).le rfl).1 hzx.1 ⟨h.le, hzy.2.le⟩, y.property⟩)
    · exact h.ne' ((hWx y hy).ge
        ⟨(hWc y hy).out ((hWx y hy).le rfl).1 hzy.1 ⟨h.le, hzx.2.le⟩, x.property⟩)
  · exact fun x hx ↦ (hWo x hx.1).inter isOpen_Ioi

variable [GeneralizedOrderTopology X]

/-- In a separable GO-space, the points of a subset `s` that are isolated in the subspace `s`
form a countable set. -/
theorem countable_ofPred_isolated_subtype [SeparableSpace X] (s : Set X) :
    {x : s | IsOpen {x}}.Countable := by
  obtain ⟨D, hDc, hDd⟩ := exists_countable_dense X
  -- Each such point `x` has an open order connected neighbourhood `W x` meeting `s` only in `x`.
  have key (x : s) (hx : IsOpen {x}) : ∃ W, IsOpen W ∧ W.OrdConnected ∧ {x.val} = W ∩ s := by
    obtain ⟨U, hU, hUx⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hx
    obtain ⟨W, hWo, hWc, hxW, hWU⟩ := exists_isOpen_ordConnected_mem_subset hU (hUx.ge rfl)
    refine ⟨W, hWo, hWc, Subset.antisymm (fun _ h ↦ h ▸ ⟨hxW, x.property⟩) fun y hy ↦ ?_⟩
    exact congrArg Subtype.val <|
      hUx.le (show (⟨y, hy.2⟩ : s) ∈ Subtype.val ⁻¹' U from hWU hy.1)
  choose! W hWo hWc hWx using key
  -- The sets `W x ∩ Ioi x` are then pairwise disjoint, as are the sets `W x ∩ Iio x`.
  have hcr : {x : s | IsOpen {x} ∧ (W x ∩ Ioi x).Nonempty}.Countable :=
    countable_isolated_inter_Ioi_aux hWo hWc hWx
  have hcl : {x : s | IsOpen {x} ∧ (W x ∩ Iio x).Nonempty}.Countable :=
    countable_isolated_inter_Ioi_aux (X := Xᵒᵈ) hWo (fun x hx ↦ (hWc x hx).dual) hWx
  -- An isolated point with nothing of `W x` on either side is isolated in `X`, hence lies in `D`.
  refine ((hcr.union hcl).union (hDc.preimage Subtype.val_injective)).mono fun x hx ↦ ?_
  rcases (W x ∩ Ioi x).eq_empty_or_nonempty with h₁ | h₁
  · rcases (W x ∩ Iio x).eq_empty_or_nonempty with h₂ | h₂
    · have hsing : W x = {x.val} := calc
        _ = W x ∩ Iio x ∪ W x ∩ {x.val} ∪ W x ∩ Ioi x := by grind
        _ = {x.val} := by grind
      exact .inr (hDd.mem_of_isOpen_singleton (hsing ▸ hWo x hx))
    · exact .inl (.inr ⟨hx, h₂⟩)
  · exact .inl (.inl ⟨hx, h₁⟩)

/-- In a separable GO-space, the points of a subset `s` that are isolated within `s` form a
countable set. -/
theorem countable_ofPred_isolated_within [SeparableSpace X] {s : Set X} :
    {x ∈ s | 𝓝[s \ {x}] x = ⊥}.Countable := by
  refine ((countable_ofPred_isolated_subtype s).image Subtype.val).mono ?_
  rintro x ⟨hxs, hx⟩
  refine ⟨⟨x, hxs⟩, ?_, rfl⟩
  rwa [mem_ofPred_eq, isOpen_singleton_iff_punctured_nhds, nhds_ne_subtype_eq_bot_iff,
    ← nhdsWithin_inter', ← sdiff_eq_compl_inter]

/-- A separable GO-space is hereditarily separable: every subset, equipped with the subspace
topology, is a separable space. -/
instance Set.separableSpace [SeparableSpace X] (s : Set X) : SeparableSpace s := by
  obtain ⟨D, hc, hd⟩ := exists_countable_dense X
  -- A point of `s` strictly between `p` and `q`, whenever there is one.
  have hchoice (p q) : ∃ z : X, (s ∩ Ioo p q).Nonempty → z ∈ s ∩ Ioo p q := by
    by_cases h : (s ∩ Ioo p q).Nonempty
    · exact ⟨h.choose, fun _ ↦ h.choose_spec⟩
    · exact ⟨p, fun h' ↦ absurd h' h⟩
  choose a ha using hchoice
  refine ⟨⟨{x : s | IsOpen {x}} ∪ Subtype.val ⁻¹' image2 a D D,
    (countable_ofPred_isolated_subtype s).union
    ((hc.image2 hc a).preimage Subtype.val_injective), ?_⟩⟩
  refine dense_iff_inter_open.2 fun O hO ⟨x, hxO⟩ ↦ ?_
  by_cases hxiso : IsOpen {x}
  · exact ⟨x, hxO, .inl hxiso⟩
  obtain ⟨U, hU, hUO⟩ := Topology.IsInducing.subtypeVal.isOpen_iff.1 hO
  obtain ⟨W, hWo, hWc, hWx, hWU⟩ := exists_isOpen_ordConnected_mem_subset hU (hUO.ge hxO)
  -- A point `b` of `s` in `W` with points of `W` strictly on either side of it.
  obtain ⟨b, hbs, hlo, hhi⟩ :
      ∃ b ∈ s, (W ∩ Iio b).Nonempty ∧ (W ∩ Ioi b).Nonempty := by
    rw [isOpen_singleton_iff_punctured_nhds] at hxiso
    have : NeBot (𝓝[≠] x) := ⟨hxiso⟩
    have hWinf : (Subtype.val ⁻¹' W).Infinite :=
      infinite_of_mem_nhds x ((hWo.preimage continuous_subtypeVal).mem_nhds hWx)
    by_contra! h
    exact hWinf (finite_of_forall_not_lt_lt fun a ha b hb c hc hab hbc ↦
      (h b b.property ⟨a, ha, hab⟩).subset ⟨hc, hbc⟩)
  obtain ⟨p, hpD, hpW⟩ := hd.exists_mem_open (hWo.inter isOpen_Iio) hlo
  obtain ⟨q, hqD, hqW⟩ := hd.exists_mem_open (hWo.inter isOpen_Ioi) hhi
  obtain ⟨hasq, hapq⟩ := ha p q ⟨b, hbs, hpW.2, hqW.2⟩
  exact ⟨⟨a p q, hasq⟩, hUO.le (hWU (hWc.out hpW.1 hqW.1 (Ioo_subset_Icc_self hapq))),
    .inr ⟨p, hpD, q, hqD, rfl⟩⟩

end Separable
