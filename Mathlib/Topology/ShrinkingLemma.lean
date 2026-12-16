/-
Copyright (c) 2021 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Reid Barton, Zhenhua Wu
-/
module

public import Mathlib.Topology.Separation.Regular

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The shrinking lemma

In this file we prove a few versions of the shrinking lemma. The lemma says that in a normal
topological space a point finite open covering can be “shrunk”: for a point finite open covering
`u : ι → Set X` there exists a refinement `v : ι → Set X` such that `closure (v i) ⊆ u i`.

For finite or countable coverings this lemma can be proved without the axiom of choice, see
[ncatlab](https://ncatlab.org/nlab/show/shrinking+lemma) for details. We only formalize the most
general result that works for any covering but needs the axiom of choice.

We prove two versions of the lemma:

* `exists_subset_iUnion_closure_subset` deals with a covering of a closed set in a normal space;
* `exists_iUnion_eq_closure_subset` deals with a covering of the whole space.

## Tags

normal space, shrinking lemma
-/

@[expose] public section

open Set Function

noncomputable section

variable {ι X : Type*} [TopologicalSpace X]

namespace ShrinkingLemma

-- the trivial refinement needs `u` to be a covering
/--
Auxiliary definition for the proof of the shrinking lemma. A partial refinement of a covering
`⋃ i, u i` of a set `s` is a map `v : ι → Set X` and a set `carrier : Set ι` such that

* `s ⊆ ⋃ i, v i`;
* all `v i` are open;
* if `i ∈ carrier v`, then `closure (v i) ⊆ u i`;
* if `i ∉ carrier`, then `v i = u i`.

This type is equipped with the following partial order: `v ≤ v'` if `v.carrier ⊆ v'.carrier`
and `v i = v' i` for `i ∈ v.carrier`. We will use Zorn's lemma to prove that this type has
a maximal element, then show that the maximal element must have `carrier = univ`.
-/
@[ext] structure PartialRefinement (u : ι → Set X) (s : Set X) (p : Set X → Prop) where
  /-- A family of sets that form a partial refinement of `u`. -/
  toFun : ι → Set X
  /-- The set of indexes `i` such that `i`-th set is already shrunk. -/
  carrier : Set ι
  /-- Each set from the partially refined family is open. -/
  protected isOpen : ∀ i, IsOpen (toFun i)
  /-- The partially refined family still covers the set. -/
  subset_iUnion : s ⊆ ⋃ i, toFun i
  /-- For each `i ∈ carrier`, the original set includes the closure of the refined set. -/
  closure_subset : ∀ {i}, i ∈ carrier → closure (toFun i) ⊆ u i
  /-- For each `i ∈ carrier`, the refined set satisfies `p`. -/
  pred_of_mem {i} (hi : i ∈ carrier) : p (toFun i)
  /-- Sets that correspond to `i ∉ carrier` are not modified. -/
  apply_eq : ∀ {i}, i ∉ carrier → toFun i = u i

namespace PartialRefinement

variable {u : ι → Set X} {s : Set X} {p : Set X → Prop}

instance : CoeFun (PartialRefinement u s p) fun _ => ι → Set X := ⟨toFun⟩

protected theorem subset (v : PartialRefinement u s p) (i : ι) : v i ⊆ u i := by
  classical
  exact if h : i ∈ v.carrier then subset_closure.trans (v.closure_subset h) else (v.apply_eq h).le

open scoped Classical in
instance : PartialOrder (PartialRefinement u s p) where
  le v₁ v₂ := v₁.carrier ⊆ v₂.carrier ∧ ∀ i ∈ v₁.carrier, v₁ i = v₂ i
  le_refl _ := ⟨Subset.refl _, fun _ _ => rfl⟩
  le_trans _ _ _ h₁₂ h₂₃ :=
    ⟨Subset.trans h₁₂.1 h₂₃.1, fun i hi => (h₁₂.2 i hi).trans (h₂₃.2 i <| h₁₂.1 hi)⟩
  le_antisymm v₁ v₂ h₁₂ h₂₁ :=
    have hc : v₁.carrier = v₂.carrier := Subset.antisymm h₁₂.1 h₂₁.1
    PartialRefinement.ext
      (funext fun x =>
        if hx : x ∈ v₁.carrier then h₁₂.2 _ hx
        else (v₁.apply_eq hx).trans (Eq.symm <| v₂.apply_eq <| hc ▸ hx))
      hc

/-- If two partial refinements `v₁`, `v₂` belong to a chain (hence, they are comparable)
and `i` belongs to the carriers of both partial refinements, then `v₁ i = v₂ i`. -/
theorem apply_eq_of_chain {c : Set (PartialRefinement u s p)} (hc : IsChain (· ≤ ·) c) {v₁ v₂}
    (h₁ : v₁ ∈ c) (h₂ : v₂ ∈ c) {i} (hi₁ : i ∈ v₁.carrier) (hi₂ : i ∈ v₂.carrier) :
    v₁ i = v₂ i :=
  (hc.total h₁ h₂).elim (fun hle => hle.2 _ hi₁) (fun hle => (hle.2 _ hi₂).symm)

/-- The carrier of the least upper bound of a non-empty chain of partial refinements is the union of
their carriers. -/
def chainSupCarrier (c : Set (PartialRefinement u s p)) : Set ι :=
  ⋃ v ∈ c, carrier v

open scoped Classical in
/-- Choice of an element of a nonempty chain of partial refinements. If `i` belongs to one of
`carrier v`, `v ∈ c`, then `find c ne i` is one of these partial refinements. -/
def find (c : Set (PartialRefinement u s p)) (ne : c.Nonempty) (i : ι) : PartialRefinement u s p :=
  if hi : ∃ v ∈ c, i ∈ carrier v then hi.choose else ne.some

theorem find_mem {c : Set (PartialRefinement u s p)} (i : ι) (ne : c.Nonempty) :
    find c ne i ∈ c := by
  rw [find]
  split_ifs with h
  exacts [h.choose_spec.1, ne.some_mem]

theorem mem_find_carrier_iff {c : Set (PartialRefinement u s p)} {i : ι} (ne : c.Nonempty) :
    i ∈ (find c ne i).carrier ↔ i ∈ chainSupCarrier c := by
  rw [find]
  split_ifs with h
  · have := h.choose_spec
    exact iff_of_true this.2 (mem_iUnion₂.2 ⟨_, this.1, this.2⟩)
  · push Not at h
    refine iff_of_false (h _ ne.some_mem) ?_
    simpa only [chainSupCarrier, mem_iUnion₂, not_exists]

theorem find_apply_of_mem {c : Set (PartialRefinement u s p)} (hc : IsChain (· ≤ ·) c)
    (ne : c.Nonempty) {i v} (hv : v ∈ c) (hi : i ∈ carrier v) : find c ne i i = v i :=
  apply_eq_of_chain hc (find_mem _ _) hv ((mem_find_carrier_iff _).2 <| mem_iUnion₂.2 ⟨v, hv, hi⟩)
    hi

/-- Least upper bound of a nonempty chain of partial refinements. -/
def chainSup (c : Set (PartialRefinement u s p)) (hc : IsChain (· ≤ ·) c) (ne : c.Nonempty)
    (hfin : ∀ x ∈ s, { i | x ∈ u i }.Finite) (hU : s ⊆ ⋃ i, u i) : PartialRefinement u s p where
  toFun i := find c ne i i
  carrier := chainSupCarrier c
  isOpen i := (find _ _ _).isOpen i
  subset_iUnion x hxs := mem_iUnion.2 <| by
    rcases em (∃ i, i ∉ chainSupCarrier c ∧ x ∈ u i) with (⟨i, hi, hxi⟩ | hx)
    · use i
      simpa only [(find c ne i).apply_eq (mt (mem_find_carrier_iff _).1 hi)]
    · simp_rw [not_exists, not_and, not_imp_not, chainSupCarrier, mem_iUnion₂] at hx
      have : Nonempty (PartialRefinement u s p) := ⟨ne.some⟩
      choose! v hvc hiv using hx
      rcases (hfin x hxs).exists_maximalFor v _ (mem_iUnion.1 (hU hxs)) with
        ⟨i, hxi : x ∈ u i, hmax : ∀ j, x ∈ u j → v i ≤ v j → v j ≤ v i⟩
      rcases mem_iUnion.1 ((v i).subset_iUnion hxs) with ⟨j, hj⟩
      use j
      have hj' : x ∈ u j := (v i).subset _ hj
      have : v j ≤ v i := (hc.total (hvc _ hxi) (hvc _ hj')).elim (hmax j hj') id
      simpa only [find_apply_of_mem hc ne (hvc _ hxi) (this.1 <| hiv _ hj')]
  closure_subset hi := (find c ne _).closure_subset ((mem_find_carrier_iff _).2 hi)
  pred_of_mem {i} hi := by
    obtain ⟨v, hv⟩ := Set.mem_iUnion.mp hi
    simp only [mem_iUnion, exists_prop] at hv
    rw [find_apply_of_mem hc ne hv.1 hv.2]
    exact v.pred_of_mem hv.2
  apply_eq hi := (find c ne _).apply_eq (mt (mem_find_carrier_iff _).1 hi)

/-- `chainSup hu c hc ne hfin hU` is an upper bound of the chain `c`. -/
theorem le_chainSup {c : Set (PartialRefinement u s p)} (hc : IsChain (· ≤ ·) c) (ne : c.Nonempty)
    (hfin : ∀ x ∈ s, { i | x ∈ u i }.Finite) (hU : s ⊆ ⋃ i, u i) {v} (hv : v ∈ c) :
    v ≤ chainSup c hc ne hfin hU :=
  ⟨fun _ hi => mem_biUnion hv hi, fun _ hi => (find_apply_of_mem hc _ hv hi).symm⟩

/-- If `vi` is an open set containing `s ∩ ⋂ j ≠ i, (v j)ᶜ`, with `closure vi ⊆ v i`
and satisfying `p`, then updating `v` at `i` and inserting `i` into the carrier gives a strictly
greater partial refinement. -/
theorem exists_gt_of_subset_closure_subset {v : PartialRefinement u s p} {i : ι}
    (hi : i ∉ v.carrier)
    {vi : Set X} (hvo : IsOpen vi) (hsub : s ∩ ⋂ j ≠ i, (v j)ᶜ ⊆ vi)
    (hcl : closure vi ⊆ v i) (hp : p vi) :
    ∃ v' : PartialRefinement u s p, v < v' ∧ v' i = vi := by
  classical
  refine ⟨⟨update v i vi, insert i v.carrier, ?_, ?_, ?_, ?_, ?_⟩, ?_⟩
  · intro j
    rcases eq_or_ne j i with (rfl | hne) <;> simp [*, v.isOpen]
  · refine fun x hx => mem_iUnion.2 ?_
    by_cases! h : ∃ j ≠ i, x ∈ v j
    · rcases h with ⟨j, hji, hj⟩
      exact ⟨j, by rwa [update_of_ne hji]⟩
    · refine ⟨i, ?_⟩
      rw [update_self]
      exact hsub ⟨hx, mem_biInter (s := {j | j ≠ i}) h⟩
  · rintro j (rfl | hj)
    · rw [update_self]
      exact hcl.trans (v.subset j)
    · rw [update_of_ne (ne_of_mem_of_not_mem hj hi)]
      exact v.closure_subset hj
  · intro j hj
    rw [mem_insert_iff] at hj
    rcases eq_or_ne j i with rfl | h
    · simpa only [update_self] using hp
    · rw [update_of_ne h]
      exact v.pred_of_mem (hj.resolve_left h)
  · intro j hj
    rw [mem_insert_iff, not_or] at hj
    rw [update_of_ne hj.1, v.apply_eq hj.2]
  · refine ⟨?_, ?_⟩
    · refine ⟨?_, ?_⟩
      · refine ⟨subset_insert _ _, ?_⟩
        intro j hj
        exact (update_of_ne (ne_of_mem_of_not_mem hj hi) _ _).symm
      · exact fun hle => hi (hle.1 <| mem_insert _ _)
    · simp only [update_self]

/-- If `s` is a closed set, `v` is a partial refinement, and `i` is an index such that
`i ∉ v.carrier`, then there exists a partial refinement that is strictly greater than `v`. -/
theorem exists_gt [NormalSpace X] (v : PartialRefinement u s ⊤) (hs : IsClosed s)
    (i : ι) (hi : i ∉ v.carrier) :
    ∃ v' : PartialRefinement u s ⊤, v < v' := by
  have I : (s ∩ ⋂ j ≠ i, (v j)ᶜ) ⊆ v i := by
    simp only [subset_def, mem_inter_iff, mem_iInter, and_imp]
    intro x hxs H
    rcases mem_iUnion.1 (v.subset_iUnion hxs) with ⟨j, hj⟩
    exact (em (j = i)).elim (fun h => h ▸ hj) fun h => (H j h hj).elim
  have C : IsClosed (s ∩ ⋂ j ≠ i, (v j)ᶜ) :=
    IsClosed.inter hs
      (isClosed_biInter (s := {j | j ≠ i}) fun _ _ => isClosed_compl_iff.2 <| v.isOpen _)
  obtain ⟨vi, hvo, hsub, hcl⟩ := normal_exists_closure_subset C (v.isOpen i) I
  obtain ⟨v', hv', -⟩ := exists_gt_of_subset_closure_subset hi hvo hsub hcl trivial
  exact ⟨v', hv'⟩

end PartialRefinement

end ShrinkingLemma

section NormalSpace

open ShrinkingLemma

variable {u : ι → Set X} {s : Set X} [NormalSpace X]

/-- **Shrinking lemma**. A point-finite open cover of a closed subset of a normal space can be
"shrunk" to a new open cover so that the closure of each new open set is contained in the
corresponding original open set. -/
theorem exists_subset_iUnion_closure_subset (hs : IsClosed s) (uo : ∀ i, IsOpen (u i))
    (uf : ∀ x ∈ s, { i | x ∈ u i }.Finite) (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X, s ⊆ iUnion v ∧ (∀ i, IsOpen (v i)) ∧ ∀ i, closure (v i) ⊆ u i := by
  have : Nonempty (PartialRefinement u s ⊤) :=
    ⟨⟨u, ∅, uo, us, False.elim, False.elim, fun _ => rfl⟩⟩
  have : ∀ c : Set (PartialRefinement u s ⊤),
      IsChain (· ≤ ·) c → c.Nonempty → ∃ ub, ∀ v ∈ c, v ≤ ub :=
    fun c hc ne => ⟨.chainSup c hc ne uf us, fun v hv => PartialRefinement.le_chainSup _ _ _ _ hv⟩
  rcases zorn_le_nonempty this with ⟨v, hv⟩
  suffices ∀ i, i ∈ v.carrier from
    ⟨v, v.subset_iUnion, fun i => v.isOpen _, fun i => v.closure_subset (this i)⟩
  intro i; by_contra hi
  rcases v.exists_gt hs i hi with ⟨v', hlt⟩
  exact hv.not_lt hlt

/-- **Shrinking lemma**. A point-finite open cover of a closed subset of a normal space can be
"shrunk" to a new closed cover so that each new closed set is contained in the corresponding
original open set. See also `exists_subset_iUnion_closure_subset` for a stronger statement. -/
theorem exists_subset_iUnion_closed_subset (hs : IsClosed s) (uo : ∀ i, IsOpen (u i))
    (uf : ∀ x ∈ s, { i | x ∈ u i }.Finite) (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X, s ⊆ iUnion v ∧ (∀ i, IsClosed (v i)) ∧ ∀ i, v i ⊆ u i :=
  let ⟨v, hsv, _, hv⟩ := exists_subset_iUnion_closure_subset hs uo uf us
  ⟨fun i => closure (v i), Subset.trans hsv (iUnion_mono fun _ => subset_closure),
    fun _ => isClosed_closure, hv⟩

/-- Shrinking lemma. A point-finite open cover of a closed subset of a normal space can be "shrunk"
to a new open cover so that the closure of each new open set is contained in the corresponding
original open set. -/
theorem exists_iUnion_eq_closure_subset (uo : ∀ i, IsOpen (u i)) (uf : ∀ x, { i | x ∈ u i }.Finite)
    (uU : ⋃ i, u i = univ) :
    ∃ v : ι → Set X, iUnion v = univ ∧ (∀ i, IsOpen (v i)) ∧ ∀ i, closure (v i) ⊆ u i :=
  let ⟨v, vU, hv⟩ := exists_subset_iUnion_closure_subset isClosed_univ uo (fun x _ => uf x) uU.ge
  ⟨v, univ_subset_iff.1 vU, hv⟩

/-- Shrinking lemma. A point-finite open cover of a closed subset of a normal space can be "shrunk"
to a new closed cover so that each of the new closed sets is contained in the corresponding
original open set. See also `exists_iUnion_eq_closure_subset` for a stronger statement. -/
theorem exists_iUnion_eq_closed_subset (uo : ∀ i, IsOpen (u i)) (uf : ∀ x, { i | x ∈ u i }.Finite)
    (uU : ⋃ i, u i = univ) :
    ∃ v : ι → Set X, iUnion v = univ ∧ (∀ i, IsClosed (v i)) ∧ ∀ i, v i ⊆ u i :=
  let ⟨v, vU, hv⟩ := exists_subset_iUnion_closed_subset isClosed_univ uo (fun x _ => uf x) uU.ge
  ⟨v, univ_subset_iff.1 vU, hv⟩

end NormalSpace

section R1WeaklyLocallyCompactSpace

open scoped Topology

variable [R1Space X] [WeaklyLocallyCompactSpace X]

/-- If a compact set `s` is covered by open sets `U i`, then there exist closed compact sets
`C i ⊆ U i` whose interiors still cover `s`. This is a compact version of the shrinking lemma,
valid in a weakly locally compact R₁ space. -/
theorem exists_isCompact_subset_iUnion_interior {s : Set X} {U : ι → Set X}
    (hs : IsCompact s) (ho : ∀ i, IsOpen (U i)) (hU : s ⊆ ⋃ i, U i) :
    ∃ C : ι → Set X, (∀ i, IsCompact (C i)) ∧ (∀ i, IsClosed (C i)) ∧
      (∀ i, C i ⊆ U i) ∧ ∀ x ∈ s, ∃ i, x ∈ interior (C i) := by
  classical
  have key : ∀ x ∈ s, ∃ i : ι, ∃ K : Set X,
      IsCompact K ∧ IsClosed K ∧ x ∈ interior K ∧ K ⊆ U i := by
    intro x hx
    obtain ⟨i, hi⟩ := mem_iUnion.mp (hU hx)
    obtain ⟨K, ⟨hKnh, hKc, hKcl⟩, hKU⟩ :=
      (isCompact_isClosed_basis_nhds (X := X) x).mem_iff.mp ((ho i).mem_nhds hi)
    exact ⟨i, K, hKc, hKcl, mem_interior_iff_mem_nhds.mpr hKnh, hKU⟩
  choose idx K hKc hKcl hxK hKU using key
  obtain ⟨F, hF⟩ := hs.elim_nhds_subcover' (fun x hx => interior (K x hx))
    fun x hx => isOpen_interior.mem_nhds (hxK x hx)
  let jf : s → ι := fun x => idx x.val x.property
  let Kf : s → Set X := fun x => K x.val x.property
  refine ⟨fun i => ⋃ x ∈ F.filter (fun x => jf x = i), Kf x, ?_, ?_, ?_, ?_⟩
  · exact fun i => Finset.isCompact_biUnion _ fun x _ => hKc x.val x.property
  · exact fun i => isClosed_biUnion_finset fun x _ => hKcl x.val x.property
  · intro i y hy
    obtain ⟨x, hxF, hyK⟩ := mem_iUnion₂.mp hy
    exact (Finset.mem_filter.mp hxF).2 ▸ hKU x.val x.property hyK
  · intro y hy
    obtain ⟨a, haF, hyK⟩ := mem_iUnion₂.mp (hF hy)
    refine ⟨jf a, ?_⟩
    have hsub : Kf a ⊆ ⋃ b ∈ F.filter (fun b => jf b = jf a), Kf b :=
      fun z hz => mem_biUnion (Finset.mem_filter.mpr ⟨haF, rfl⟩) hz
    exact interior_mono hsub hyK

variable {u : ι → Set X} {s : Set X}

/-- **Shrinking lemma**. An open cover of a compact subset of a weakly locally compact R₁ space
can be "shrunk" to a new open cover so that the closure of each new open set is contained in the
corresponding original open set. -/
theorem exists_subset_iUnion_closure_subset_r1Space (hs : IsCompact s) (uo : ∀ i, IsOpen (u i))
    (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X, s ⊆ iUnion v ∧ (∀ i, IsOpen (v i)) ∧ (∀ i, closure (v i) ⊆ u i)
      ∧ (∀ i, IsCompact (closure (v i))) := by
  obtain ⟨C, hCc, -, hCu, hCcov⟩ := exists_isCompact_subset_iUnion_interior hs uo us
  choose v hvo hCv hvu hvc using fun i =>
    exists_open_between_and_isCompact_closure (hCc i) (uo i) (hCu i)
  refine ⟨v, ?_, hvo, hvu, hvc⟩
  intro x hx
  obtain ⟨i, hi⟩ := hCcov x hx
  exact mem_iUnion.mpr ⟨i, hCv i (interior_subset hi)⟩

/-- **Shrinking lemma**. An open cover of a compact subset of a weakly locally compact R₁ space
can be "shrunk" to a new closed cover so that each new closed set is contained in the corresponding
original open set. See also `exists_subset_iUnion_closure_subset_r1Space` for a stronger
statement. -/
theorem exists_subset_iUnion_compact_subset_r1Space (hs : IsCompact s) (uo : ∀ i, IsOpen (u i))
    (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X, s ⊆ iUnion v ∧ (∀ i, IsClosed (v i)) ∧ (∀ i, v i ⊆ u i)
      ∧ ∀ i, IsCompact (v i) := by
  obtain ⟨C, hCc, hCcl, hCu, hCcov⟩ := exists_isCompact_subset_iUnion_interior hs uo us
  refine ⟨C, ?_, hCcl, hCu, hCc⟩
  intro x hx
  obtain ⟨i, hi⟩ := hCcov x hx
  exact mem_iUnion.mpr ⟨i, interior_subset hi⟩

end R1WeaklyLocallyCompactSpace

section T2LocallyCompactSpace

open ShrinkingLemma PartialRefinement

variable {u : ι → Set X} {s : Set X} [T2Space X] [LocallyCompactSpace X]

/-- Deprecated: this lemma is no longer used internally. -/
@[deprecated "No longer used internally; kept for compatibility." (since := "2026-12-11")]
theorem exists_gt_t2space (v : PartialRefinement u s (fun w => IsCompact (closure w)))
    (hs : IsCompact s) (i : ι) (hi : i ∉ v.carrier) :
    ∃ v' : PartialRefinement u s (fun w => IsCompact (closure w)),
      v < v' ∧ IsCompact (closure (v' i)) := by
  -- Take `vi` whose closure is compact and is contained in `v i`.
  let si := s ∩ ⋂ j ≠ i, (v j)ᶜ
  have hsic : IsCompact si :=
    hs.of_isClosed_subset
      (hs.isClosed.inter (isClosed_biInter (s := {j | j ≠ i}) fun _ _ =>
        isClosed_compl_iff.2 (v.isOpen _)))
      inter_subset_left
  have hsi : si ⊆ v i := by
    intro x hx
    obtain ⟨j, hj⟩ := mem_iUnion.mp (v.subset_iUnion hx.1)
    obtain rfl : j = i := by
      by_contra hji
      exact mem_iInter₂.mp hx.2 j hji hj
    exact hj
  obtain ⟨vi, hvo, hsub, hcl, hcvi⟩ :=
    exists_open_between_and_isCompact_closure hsic (v.isOpen i) hsi
  obtain ⟨v', hv', hvi'⟩ := exists_gt_of_subset_closure_subset hi hvo hsub hcl hcvi
  exact ⟨v', hv', hvi'.symm ▸ hcvi⟩

/-- Deprecated: use `exists_subset_iUnion_closure_subset_r1Space` instead. -/
@[deprecated exists_subset_iUnion_closure_subset_r1Space +typeChanged (since := "2026-12-11")]
theorem exists_subset_iUnion_closure_subset_t2space (hs : IsCompact s) (uo : ∀ i, IsOpen (u i))
    (_uf : ∀ x ∈ s, { i | x ∈ u i }.Finite) (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X, s ⊆ iUnion v ∧ (∀ i, IsOpen (v i)) ∧ (∀ i, closure (v i) ⊆ u i)
      ∧ (∀ i, IsCompact (closure (v i))) :=
  exists_subset_iUnion_closure_subset_r1Space hs uo us

/-- Deprecated: use `exists_subset_iUnion_compact_subset_r1Space` instead. -/
@[deprecated exists_subset_iUnion_compact_subset_r1Space +typeChanged (since := "2026-12-11")]
theorem exists_subset_iUnion_compact_subset_t2space (hs : IsCompact s) (uo : ∀ i, IsOpen (u i))
    (_uf : ∀ x ∈ s, { i | x ∈ u i }.Finite) (us : s ⊆ ⋃ i, u i) :
    ∃ v : ι → Set X, s ⊆ iUnion v ∧ (∀ i, IsClosed (v i)) ∧ (∀ i, v i ⊆ u i)
      ∧ ∀ i, IsCompact (v i) :=
  exists_subset_iUnion_compact_subset_r1Space hs uo us

end T2LocallyCompactSpace
