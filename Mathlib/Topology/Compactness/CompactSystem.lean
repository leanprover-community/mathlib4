/-
Copyright (c) 2025 Peter Pfaffelhuber. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Rémy Degenne, Peter Pfaffelhuber
-/
module

public import Mathlib.MeasureTheory.Constructions.Cylinders
public import Mathlib.Order.CountableSupClosed
public import Mathlib.Topology.Separation.Hausdorff

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Compact systems

This file defines compact systems of sets.

## Main definitions

* `IsCompactSystem`: A set of sets is a compact system if, whenever a countable subfamily has empty
  intersection, then finitely many of them already have empty intersection.

## Main results

* `isCompactSystem_insert_univ_iff`: A set system is a compact system iff inserting `univ`
  gives a compact system.
* `isCompactSystem_isCompact_isClosed`: The set of closed and compact sets is a compact system.
* `isCompactSystem_isCompact`: In a `T2Space`, the set of compact sets is a compact system.
* `IsCompactSystem.supClosure`: If `S` is a compact system, then the set of finite unions of sets
  in `S` is also a compact system.
* `IsCompactSystem.countableInfClosure`, `IsCompactSystem.infClosure`: If `S` is a compact system,
  then the set of countable (or finite) intersections of sets in `S` is a compact system.
* `IsCompactSystem.prod`, `IsCompactSystem.pi`: Products of sets from compact systems form a
  compact system.
* `IsCompactSystem.sum`, `IsCompactSystem.sigma`: Compact systems on the summands of a sum type or
  of a sigma type give a compact system on that type.
* `isCompactSystem_compactClosedSquareCylinders`: Compact and closed square cylinders form a
  compact system.

## References

* [S. He, J. Wang and J. Yan, *Semimartingale theory and stochastic calculus*][hewangyan1992]
-/

@[expose] public section

open Set Nat

variable {α : Type*} {S : Set (Set α)} {C : ℕ → Set α}

section definition

/-- A set of sets is a compact system if, whenever a countable subfamily has empty intersection,
then finitely many of them already have empty intersection. -/
def IsCompactSystem (S : Set (Set α)) : Prop :=
  ∀ C : ℕ → Set α, (∀ i, C i ∈ S) → ⋂ i, C i = ∅ → ∃ (n : ℕ), dissipate C n = ∅

end definition

namespace IsCompactSystem

lemma of_nonempty_iInter
    (h : ∀ C : ℕ → Set α, (∀ i, C i ∈ S) → (∀ n, (dissipate C n).Nonempty) → (⋂ i, C i).Nonempty) :
    IsCompactSystem S := by
  intro C hC
  contrapose!
  exact h C hC

lemma nonempty_iInter (hp : IsCompactSystem S) {C : ℕ → Set α} (hC : ∀ i, C i ∈ S)
    (h_nonempty : ∀ n, (dissipate C n).Nonempty) :
    (⋂ i, C i).Nonempty := by
  revert h_nonempty
  contrapose!
  exact hp C hC

theorem iff_nonempty_iInter (S : Set (Set α)) :
    IsCompactSystem S ↔
      ∀ C : ℕ → Set α, (∀ i, C i ∈ S) → (∀ n, (dissipate C n).Nonempty) → (⋂ i, C i).Nonempty :=
  ⟨nonempty_iInter, of_nonempty_iInter⟩

@[simp]
lemma of_IsEmpty [IsEmpty α] (S : Set (Set α)) : IsCompactSystem S :=
  fun s _ _ ↦ ⟨0, Set.eq_empty_of_isEmpty (dissipate s 0)⟩

/-- Any subset of a compact system is a compact system. -/
protected theorem mono {T : Set (Set α)} (hT : IsCompactSystem T) (hST : S ⊆ T) :
    IsCompactSystem S := fun C hC1 hC2 ↦ hT C (fun i ↦ hST (hC1 i)) hC2

/-- The image of a compact system by a map `f` is a compact system if each of its sets is the
preimage by `f` of its image. -/
protected theorem image {β : Type*} {f : α → β} (hS : IsCompactSystem S)
    (hf : ∀ K ∈ S, f ⁻¹' (f '' K) = K) :
    IsCompactSystem ((f '' ·) '' S) := by
  intro C hC h_empty
  choose K hK hKC using hC
  obtain rfl : C = fun i ↦ f '' K i := funext fun i ↦ (hKC i).symm
  have h_eq : ⋂ i, K i = f ⁻¹' ⋂ i, f '' K i := by
    rw [preimage_iInter]
    exact iInter_congr fun i ↦ (hf _ (hK i)).symm
  obtain ⟨n, hn⟩ := hS K hK (by rw [h_eq, h_empty, preimage_empty])
  refine ⟨n, eq_empty_of_forall_notMem fun y hy ↦ ?_⟩
  obtain ⟨k, -, rfl⟩ := mem_dissipate.mp hy 0 (Nat.zero_le n)
  have hk : k ∈ dissipate K n := mem_dissipate.mpr fun i hi ↦ by
    rw [← hf _ (hK i)]
    exact mem_dissipate.mp hy i hi
  simp [hn] at hk

/-- Inserting `∅` into a compact system gives a compact system. -/
lemma insert_empty (h : IsCompactSystem S) : IsCompactSystem (insert ∅ S) := by
  intro s h' hd
  by_cases! g : ∃ n, s n = ∅
  · use g.choose
    rw [← subset_empty_iff] at hd ⊢
    exact (dissipate_subset le_rfl).trans g.choose_spec.le
  · exact h s (fun i ↦ (mem_of_mem_insert_of_ne (h' i) (g i).ne_empty)) hd

/-- Inserting `univ` into a compact system gives a compact system. -/
lemma insert_univ (h : IsCompactSystem S) : IsCompactSystem (insert univ S) := by
  rcases isEmpty_or_nonempty α with hα | _
  · simp
  rw [IsCompactSystem.iff_nonempty_iInter] at h ⊢
  intro s h' hd
  by_cases! h₀ : ∀ n, s n ∉ S
  · simp_all
  classical
  let n := Nat.find h₀
  let s' := fun i ↦ if s i ∈ S then s i else s n
  have h₁ : ∀ i, s' i ∈ S := by grind
  have h₂ : ⋂ i, s i = ⋂ i, s' i := by ext; simp; grind
  apply h₂ ▸ h s' h₁
  by_contra! ⟨j, hj⟩
  have h₃ (v : ℕ) (hv : n ≤ v) : dissipate s v = dissipate s' v := by ext; simp; grind
  have h₇ : dissipate s' (max j n) = ∅ := by
    rw [← subset_empty_iff] at hj ⊢
    exact (antitone_dissipate (Nat.le_max_left j n)).trans hj
  specialize h₃ (max j n) (Nat.le_max_right j n)
  specialize hd (max j n)
  simp [h₃, h₇] at hd

end IsCompactSystem

lemma isCompactSystem_singleton_empty : IsCompactSystem {(∅ : Set α)} :=
  fun C hC _ ↦ ⟨0, by simpa using hC 0⟩

/-- In this equivalent formulation for a compact system,
note that we use `⋂ k < n, C k` rather than `⋂ k ≤ n, C k`. -/
lemma isCompactSystem_iff_nonempty_iInter_of_lt (S : Set (Set α)) :
    IsCompactSystem S ↔
      ∀ C : ℕ → Set α, (∀ i, C i ∈ S) → (∀ n, (⋂ k < n, C k).Nonempty) → (⋂ i, C i).Nonempty := by
  simp_rw [IsCompactSystem.iff_nonempty_iInter]
  refine ⟨fun h C hi h'↦ h C hi (fun n ↦ dissipate_eq_biInter_lt ▸ (h' (n + 1))),
    fun h C hi h' ↦ h C hi ?_⟩
  simp_rw [← Set.ne_empty_iff_nonempty] at h' ⊢
  refine fun n g ↦ h' n ?_
  simp_rw [← subset_empty_iff, dissipate] at g ⊢
  exact le_trans (fun x ↦ by simp; grind) g

/-- A set system is a compact system iff adding `∅` gives a compact system. -/
lemma isCompactSystem_insert_empty_iff :
    IsCompactSystem (insert ∅ S) ↔ IsCompactSystem S :=
  ⟨fun h ↦ h.mono (subset_insert _ _), .insert_empty⟩

/-- A set system is a compact system iff adding `univ` gives a compact system. -/
lemma isCompactSystem_insert_univ_iff : IsCompactSystem (insert univ S) ↔ IsCompactSystem S :=
  ⟨fun h ↦ h.mono (subset_insert _ _), .insert_univ⟩

/-- To prove that a set of sets is a compact system, it suffices to consider directed families of
sets. -/
theorem isCompactSystem_iff_of_directed (hpi : IsPiSystem S) :
    IsCompactSystem S ↔
      ∀ (C : ℕ → Set α), Directed (· ⊇ ·) C → (∀ i, C i ∈ S) → ⋂ i, C i = ∅ → ∃ n, C n = ∅ := by
  rw [← isCompactSystem_insert_empty_iff]
  refine ⟨fun h ↦ fun C hdi hi ↦ ?_, fun h C h1 h2 ↦ ?_⟩
  · rw [← exists_dissipate_eq_empty_iff_of_directed hdi]
    exact h C (by simp [hi])
  rw [← biInter_le_eq_iInter] at h2
  suffices (∀ n, dissipate C n ∈ S ∨ dissipate C n = ∅) ∧ (⋂ n, dissipate C n = ∅) by
    by_cases! f : ∀ n, dissipate C n ∈ S
    · exact h (dissipate C) directed_dissipate f this.2
    · obtain ⟨n, hn⟩ := f
      exact ⟨n, by simpa [hn] using this.1 n⟩
  refine ⟨fun n ↦ ?_, h2⟩
  by_cases g : (dissipate C n).Nonempty
  · simpa [or_comm] using hpi.insert_empty.dissipate_mem h1 n g
  · exact .inr (Set.not_nonempty_iff_eq_empty.mp g)

/-- To prove that a set of sets is a compact system, it suffices to consider directed families of
sets. -/
theorem isCompactSystem_iff_nonempty_iInter_of_directed (hpi : IsPiSystem S) :
    IsCompactSystem S ↔
    ∀ (C : ℕ → Set α), (Directed (· ⊇ ·) C) → (∀ i, C i ∈ S) → (∀ n, (C n).Nonempty) →
      (⋂ i, C i).Nonempty := by
  rw [isCompactSystem_iff_of_directed hpi]
  refine ⟨fun h1 C h3 h4 ↦ ?_, fun h1 C h3 s ↦ ?_⟩ <;> contrapose!
  · exact h1 C h3 h4
  · exact h1 C h3 s

section IsCompactIsClosed

/-- The set of compact and closed sets is a compact system. -/
theorem isCompactSystem_isCompact_isClosed (α : Type*) [TopologicalSpace α] :
    IsCompactSystem {s : Set α | IsCompact s ∧ IsClosed s} := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC_cc h_nonempty ↦ ?_
  rw [← iInter_dissipate]
  refine IsCompact.nonempty_iInter_of_sequence_nonempty_isCompact_isClosed (Set.dissipate C)
    (fun n ↦ ?_) h_nonempty ?_
    (fun n ↦ isClosed_biInter (s := {i | i ≤ n}) (fun i _ ↦ (hC_cc i).2))
  · exact Set.antitone_dissipate (by lia)
  · simpa using (hC_cc 0).1

/-- In a `T2Space` the set of compact sets is a compact system. -/
theorem isCompactSystem_isCompact (α : Type*) [TopologicalSpace α] [T2Space α] :
    IsCompactSystem {s : Set α | IsCompact s} := by
  convert! isCompactSystem_isCompact_isClosed α with s
  simpa using IsCompact.isClosed

/-- The set of sets which are either compact and closed, or `univ`, is a compact system. -/
theorem isCompactSystem_insert_univ_isCompact_isClosed (α : Type*) [TopologicalSpace α] :
    IsCompactSystem (insert univ {s : Set α | IsCompact s ∧ IsClosed s}) :=
  (isCompactSystem_isCompact_isClosed α).insert_univ

end IsCompactIsClosed

namespace IsCompactSystem

open Filter in
/-- If `S` is a compact system, then so is the set of finite unions of sets in `S`. -/
protected theorem supClosure (hS : IsCompactSystem S) :
    IsCompactSystem (supClosure S) := by
  refine IsCompactSystem.of_nonempty_iInter fun C hC hne ↦ ?_
  -- write each `C i` as a finite union `⋃₀ L i` of sets in `S`
  have : ∀ i, ∃ L : Finset (Set α), ↑L ⊆ S ∧ C i = ⋃₀ ↑L := fun i ↦ by
    obtain ⟨L, hL, hLS, hCL⟩ := hC i
    exact ⟨L, hLS, by rw [← hCL, Finset.sup'_eq_sup, Finset.sup_id_set_eq_sUnion]⟩
  choose L hLS hCL using this
  -- the filter generated by the sets `C n`; it has basis `dissipate C`
  set F : Filter α := ⨅ n, 𝓟 (dissipate C n)
  have hFb : F.HasBasis (fun _ ↦ True) (dissipate C) :=
    hasBasis_iInf_principal antitone_dissipate.directed_ge
  have hFC (n : ℕ) : C n ∈ F :=
    mem_of_superset (hFb.mem_of_mem (i := n) trivial) (dissipate_subset le_rfl)
  -- if `A` is `F`-frequent, then so is `A ∩ a` for some `a ∈ L n`
  have step (n : ℕ) (A : Set α) (hA : ∃ᶠ x in F, x ∈ A) :
      ∃ a ∈ L n, ∃ᶠ x in F, x ∈ A ∩ a := by
    refine (frequently_exists_finset (L n)).1 <| (hA.and_eventually (hFC n)).mono fun x hx ↦ ?_
    obtain ⟨a, ha, hxa⟩ : x ∈ ⋃₀ ↑(L n) := hCL n ▸ hx.2
    exact ⟨a, ha, hx.1, hxa⟩
  choose! f hfL hf using step
  -- build the sequence `K n = f n (A n)`, where `A n = ⋂ k < n, K k` is the running intersection
  let A : ℕ → Set α := fun n ↦ Nat.rec univ (fun n A ↦ A ∩ f n A) n
  let K : ℕ → Set α := fun n ↦ f n (A n)
  have hA : ∀ n, ∃ᶠ x in F, x ∈ A n := fun n ↦ by
    induction n with
    | zero =>
      have : F.NeBot := hFb.neBot_iff.2 fun _ ↦ hne _
      exact (frequently_true_iff_neBot F).2 this
    | succ n ih => exact hf n (A n) ih
  have hAK n : A (n + 1) = dissipate K n := by
    induction n with
    | zero => simp [A, K]
    | succ n ih => rw [dissipate_succ, ← ih]
  refine (hS.nonempty_iInter (C := K) (fun n ↦ hLS n (hfL n (A n) (hA n))) fun n ↦ ?_).mono
    (iInter_mono fun n ↦ ?_)
  · exact hAK n ▸ (hA (n + 1)).exists
  · exact hCL n ▸ subset_sUnion_of_mem (hfL n (A n) (hA n))

/-- If `T` is a compact system, then the projection on the first coordinate commutes with the
intersection of a decreasing sequence of finite unions of products `s ×ˢ t` with `t ∈ T`.

This is equation (35.1) in the proof of Theorem 1.35 of [hewangyan1992]. -/
theorem fst_image_iInter {β : Type*} {T : Set (Set β)} (hT : IsCompactSystem T)
    {B : ℕ → Set (α × β)} (hB_anti : Antitone B)
    (hB : ∀ n, B n ∈ supClosure (image2 (· ×ˢ ·) S T)) :
    Prod.fst '' ⋂ n, B n = ⋂ n, Prod.fst '' B n := by
  refine subset_antisymm (image_iInter_subset _ _) fun x hx ↦ ?_
  -- the fibers of the sets `B n` over `x` are finite unions of sets of `insert ∅ T`
  have h_fiber n : {y | (x, y) ∈ B n} ∈ supClosure (insert ∅ T) := by
    refine supClosure_min (t := {u | {y | (x, y) ∈ u} ∈ supClosure (insert ∅ T)}) ?_
      (fun u hu v hv ↦ supClosed_supClosure hu hv) (hB n)
    rintro _ ⟨s, -, t, ht, rfl⟩
    refine subset_supClosure ?_
    by_cases hxs : x ∈ s <;> simp [hxs]; grind
  -- the fibers are nonempty and decreasing, and `supClosure (insert ∅ T)` is a compact system
  have h_nonempty n : (dissipate (fun n ↦ {y | (x, y) ∈ B n}) n).Nonempty := by
    obtain ⟨⟨x', y⟩, hy, rfl⟩ := mem_iInter.mp hx n
    exact ⟨y, mem_dissipate.mpr fun i hi ↦ hB_anti hi hy⟩
  obtain ⟨y, hy⟩ := hT.insert_empty.supClosure.nonempty_iInter h_fiber h_nonempty
  exact ⟨(x, y), mem_iInter.mpr fun n ↦ mem_iInter.mp hy n, rfl⟩

/-- If `S` is a compact system, then the set of countable intersections of sets in `S` is also a
compact system. -/
protected theorem countableInfClosure (hS : IsCompactSystem S) :
    IsCompactSystem (countableInfClosure S) := by
  intro D hD hD_empty
  simp only [mem_countableInfClosure_iff_iInf, iInf_eq_iInter] at hD
  choose t ht hDt using hD
  obtain rfl : D = fun i ↦ ⋂ n, t i n := funext fun i ↦ (hDt i).symm
  gconvert hS (fun k ↦ t k.unpair.1 k.unpair.2) (fun k ↦ ht _ _) (by rwa [iInter_unpair])
  intro x hx
  simp only [mem_dissipate, mem_iInter] at hx ⊢
  exact fun k hk ↦ hx _ ((unpair_left_le k).trans hk) _

/-- If `S` is a compact system, then so is the set of finite intersections of sets in `S`. -/
protected theorem infClosure (hS : IsCompactSystem S) : IsCompactSystem (infClosure S) :=
  hS.countableInfClosure.mono infClosure_subset_countableInfClosure

/-- Products of sets from two compact systems form a compact system. -/
protected theorem prod {β : Type*} {T : Set (Set β)}
    (hS : IsCompactSystem S) (hT : IsCompactSystem T) :
    IsCompactSystem (image2 (· ×ˢ ·) S T) := by
  intro u hu h_empty
  choose s hs t ht hst using hu
  obtain rfl : u = fun n ↦ s n ×ˢ t n := funext fun n ↦ (hst n).symm
  rw [← iInter_prod_iInter, prod_eq_empty_iff] at h_empty
  simp_rw [dissipate, ← iInter_prod_iInter, prod_eq_empty_iff]
  obtain h | h := h_empty
  · obtain ⟨n, hn⟩ := hS s hs h
    exact ⟨n, .inl hn⟩
  · obtain ⟨n, hn⟩ := hT t ht h
    exact ⟨n, .inr hn⟩

/-- If `S` and `T` are compact systems on `α` and `β`, then the sets of `α ⊕ β` whose parts in `α`
and `β` belong to `S` and `T` form a compact system. -/
protected theorem sum {β : Type*} {T : Set (Set β)}
    (hS : IsCompactSystem S) (hT : IsCompactSystem T) :
    IsCompactSystem {u | Sum.inl ⁻¹' u ∈ S ∧ Sum.inr ⁻¹' u ∈ T} := by
  intro u hu h_empty
  -- the parts of `u n` in `α` and in `β` have finite subintersections that are empty
  obtain ⟨n, hn⟩ := hS (fun k ↦ Sum.inl ⁻¹' u k) (fun k ↦ (hu k).1)
    (by rw [← preimage_iInter, h_empty, preimage_empty])
  obtain ⟨m, hm⟩ := hT (fun k ↦ Sum.inr ⁻¹' u k) (fun k ↦ (hu k).2)
    (by rw [← preimage_iInter, h_empty, preimage_empty])
  refine ⟨max n m, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro (x | x) hx <;> simp only [mem_dissipate] at hx
  · refine eq_empty_iff_forall_notMem.mp hn x ?_
    simp only [mem_dissipate, mem_preimage]
    exact fun i hi ↦ hx i (hi.trans (le_max_left _ _))
  · refine eq_empty_iff_forall_notMem.mp hm x ?_
    simp only [mem_dissipate, mem_preimage]
    exact fun i hi ↦ hx i (hi.trans (le_max_right _ _))

variable {ι : Type*} {α : ι → Type*}

/-- Boxes formed by compact systems form a compact system. -/
protected theorem pi {C : ∀ i, Set (Set (α i))} (hC : ∀ i, IsCompactSystem (C i)) :
    IsCompactSystem (univ.pi '' univ.pi C) := by
  intro S hS h_empty
  choose x hx hxS using hS
  obtain rfl : S = fun n ↦ univ.pi (x n) := funext fun n ↦ (hxS n).symm
  obtain ⟨i, hi⟩ := iInter_univ_pi_eq_empty_iff.mp h_empty
  obtain ⟨n, hn⟩ := hC i (fun n ↦ x n i) (fun n ↦ hx n i (mem_univ i)) hi
  exact ⟨n, biInter_univ_pi_eq_empty_iff.mpr ⟨i, hn⟩⟩

/-- If `C i` is a compact system on `α i` for all `i`, then the sets of `Σ i, α i` of the form
`(s : Set ι).sigma t` with `s` finite and `t i ∈ C i` for all `i` form a compact system. -/
protected theorem sigma {C : ∀ i, Set (Set (α i))} (hC : ∀ i, IsCompactSystem (C i)) :
    IsCompactSystem {S : Set (Σ i, α i) | ∃ s : Finset ι, S ∈ (s : Set ι).sigma '' univ.pi C} := by
  classical
  intro S hS h_empty
  simp only [mem_ofPred_eq, mem_image, mem_pi, mem_univ, forall_const] at hS
  choose s x hx hxS using hS
  obtain rfl : S = fun n ↦ (s n : Set ι).sigma (x n) := funext fun n ↦ (hxS n).symm
  -- for each `i`, the fibers over `i` of the first sets have empty intersection
  have key (i : ι) : ∃ N, ∀ y, ⟨i, y⟩ ∉ dissipate (fun n ↦ (s n : Set ι).sigma (x n)) N := by
    by_cases! hi : ∀ n, i ∈ s n
    · -- `C i` is a compact system and the intersection of the fibers over `i` is empty
      obtain ⟨N, hN⟩ := hC i (fun n ↦ x n i) (fun n ↦ hx n i) <| by
        refine eq_empty_iff_forall_notMem.mpr fun y hy ↦ ?_
        refine eq_empty_iff_forall_notMem.mp h_empty ⟨i, y⟩ ?_
        simp only [mem_iInter, mem_sigma_iff] at hy ⊢
        exact fun n ↦ ⟨hi n, hy n⟩
      refine ⟨N, fun y hy ↦ eq_empty_iff_forall_notMem.mp hN y ?_⟩
      simp only [mem_dissipate, mem_sigma_iff] at hy ⊢
      exact fun n hn ↦ (hy n hn).2
    · -- `i ∉ s n` for some `n`
      obtain ⟨n, hn⟩ := hi
      refine ⟨n, fun y hy ↦ hn ?_⟩
      simp only [mem_dissipate, mem_sigma_iff] at hy
      exact (hy n le_rfl).1
  -- only the finitely many `i ∈ s 0` matter
  choose N hN using key
  refine ⟨(s 0).sup N, eq_empty_iff_forall_notMem.mpr ?_⟩
  rintro ⟨i, y⟩ hiy
  have hi0 : i ∈ s 0 := by
    simp only [mem_dissipate, mem_sigma_iff] at hiy
    exact (hiy 0 (Nat.zero_le _)).1
  exact hN i y (antitone_dissipate (Finset.le_sup hi0) hiy)

end IsCompactSystem
