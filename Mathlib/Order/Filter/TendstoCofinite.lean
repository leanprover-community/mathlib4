/-
Copyright (c) 2026 Bingyu Xia. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Riccardo Brasca, Bingyu Xia
-/
module

public import Mathlib.Algebra.Order.Antidiag.Prod
public import Mathlib.Data.Finsupp.Weight
public import Mathlib.Order.Filter.Cofinite

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Functions tending to the cofinite filter

This file introduces the typeclass `Filter.TendstoCofinite`, which represents functions
`f : α → β` that tend to the cofinite filter along the cofinite filter. Functions of this class
are precisely the valid index transformations for renaming variables in multivariate power series.

## Main definitions

* `Filter.TendstoCofinite`: A typeclass for functions `f` satisfying
  `Filter.Tendsto f cofinite cofinite`. By `Filter.tendstoCofinite_iff_finite_preimage_singleton`,
  this is equivalent to `f` having finite fibers.
* `Filter.TendstoCofinite.mapDomain`: Given a function `v : α → M` into an `AddCommMonoid`,
  this is the pushforward function `β → M` defined by summing the values of `v` over the
  finite fibers of `f`.

## Main results

* `Filter.tendstoCofinite_iff_finite_preimage_singleton`: Characterizes `TendstoCofinite`
  as exactly those functions with finite fibers.
* Basic instances of `TendstoCofinite`.
* `Finsupp.mapDomain_tendstoCofinite`: Pushing forward finitely supported functions along
  a `TendstoCofinite` function preserves the `TendstoCofinite` property.
-/

@[expose] public section

variable {α β ι R M : Type*} (f : α → β) (g : β → ι) [AddCommMonoid M]

open Set Filter

namespace Filter

/-- The class of functions `f` such that `Tendsto f cofinite cofinite`, it is equivalent to
`f` having finite fibers, see `Filter.tendstoCofinite_iff_finite_preimage_singleton`. -/
@[mk_iff] class TendstoCofinite (f : α → β) : Prop where
  tendsto_cofinite (f) : Tendsto f cofinite cofinite

lemma TendstoCofinite.finite_preimage [TendstoCofinite f] {s : Set β} (hs : s.Finite) :
    Set.Finite (f ⁻¹' s) := by
  simpa [compl_eq_univ_sdiff] using TendstoCofinite.tendsto_cofinite f
    (show univ \ s ∈ cofinite by simpa [compl_eq_univ_sdiff])

lemma TendstoCofinite.finite_preimage_singleton [TendstoCofinite f] (b : β) :
    Set.Finite (f ⁻¹' {b}) := by simpa using TendstoCofinite.finite_preimage f (by simp)

theorem tendstoCofinite_iff_finite_preimage_singleton : TendstoCofinite f ↔
    ∀ b : β, Set.Finite (f ⁻¹' {b}) := ⟨fun _ ↦ TendstoCofinite.finite_preimage_singleton f,
  fun h ↦ ⟨Tendsto.cofinite_of_finite_preimage_singleton h⟩⟩

variable {f} in
lemma tendstoCofinite_of_injective (h : f.Injective) : TendstoCofinite f := ⟨h.tendsto_cofinite⟩

instance tendstoCofinite_of_finite [Finite α] : TendstoCofinite f :=
  (tendstoCofinite_iff_finite_preimage_singleton f).mpr fun b ↦ Set.toFinite (f ⁻¹' {b})

namespace TendstoCofinite

instance comp [TendstoCofinite g] [TendstoCofinite f] : TendstoCofinite (g ∘ f) :=
  (tendstoCofinite_iff_finite_preimage_singleton _).mpr (fun r ↦ by
    simpa using! TendstoCofinite.finite_preimage f
      (TendstoCofinite.finite_preimage g (finite_singleton r)))

instance id : TendstoCofinite (id : α → α) := by
  simp [tendstoCofinite_iff_finite_preimage_singleton]

instance embedding (e : α ↪ β) : TendstoCofinite e := ⟨e.injective.tendsto_cofinite⟩

instance equiv (e : α ≃ β) : TendstoCofinite e := ⟨e.injective.tendsto_cofinite⟩

open Finset in
/-- Noncomputably constructs `HasMulAntidiagonal` data from the assumption that
the multiplication map has finite fibers. -/
@[to_additive (attr := instance_reducible)
/-- Noncomputably constructs `HasAntidiagonal` data from the assumption that
the addition map has finite fibers. -/]
noncomputable def hasMulAntidiagonal {N : Type*} [Monoid N]
    [TendstoCofinite fun (p : N × N) ↦ p.1 * p.2] : HasMulAntidiagonal N where
  mulAntidiagonal a :=
    (finite_preimage_singleton (fun (p : N × N) ↦ p.1 * p.2) a).toFinset
  mem_mulAntidiagonal := by simp

variable [TendstoCofinite f]

/-- Given `f : α → β` with `Filter.TendstoCofinite f` and `v : α → M`,
`Filter.TendstoCofinite.mapDomain f v : β → M` is the function whose value at `b : β` is
the sum of `v x` over all `x` such that `f x = b`. -/
noncomputable def mapDomain (v : α → M) : β → M :=
  fun i ↦ (finite_preimage_singleton f i).toFinset.sum v

lemma mapDomain_apply (h : α → M) (b : β) :
    mapDomain f h b = ∑ a ∈ (finite_preimage_singleton f b).toFinset, h a := rfl

lemma mapDomain_add (u v : α → M) : mapDomain f (u + v) = mapDomain f u + mapDomain f v := by
  ext; simp [mapDomain_apply, Finset.sum_add_distrib]

lemma mapDomain_smul [DistribSMul R M] (r : R) (v : α → M) :
    mapDomain f (r • v) = r • (mapDomain f v) := by
  ext; simp [mapDomain_apply, Finset.smul_sum]

theorem mapDomain_eq_zero (v : α → M) {i : β} (h' : i ∉ Set.range f) : mapDomain f v i = 0 := by
  rw [← Set.preimage_singleton_eq_empty] at h'
  simp [mapDomain_apply, Set.Finite.toFinset, h']

@[simp]
lemma mapDomain_zero : mapDomain f (0 : α → M) = 0 := by ext; simp [mapDomain_apply]

@[simp]
lemma mapDomain_single [DecidableEq α] [DecidableEq β] {a : α} {m : M} :
    mapDomain f (Pi.single a m) = Pi.single (f a) m := by
  ext; simp [mapDomain_apply, Pi.single_apply, eq_comm]

@[simp]
lemma mapDomain_id {h : α → M} : mapDomain (_root_.id : α → α) h = h := by
  ext; simp [mapDomain_apply]

variable {f} in
lemma mapDomain_injective (hf : Function.Injective f) :
    Function.Injective (mapDomain (M := M) f) := by
  intro u v h
  ext a
  have : (finite_preimage_singleton f (f a)).toFinset = {a} := by ext; simp [hf.eq_iff]
  simpa [mapDomain_apply, this] using congrFun h (f a)

@[simp]
lemma mapDomain_comp [TendstoCofinite g] {h : α → M} :
    mapDomain (g ∘ f) h = mapDomain g (mapDomain f h) := by
  ext i
  simp only [mapDomain_apply, Finset.sum_sigma']
  refine Finset.sum_bij (fun a _ ↦ ⟨f a, a⟩) ?_ ?_ ?_ ?_
  all_goals intros; simp_all [Sigma.ext_iff]

lemma mapDomain_embedding_comp_self (e : α ↪ β) {x : β → M} (hh : x.support ⊆ Set.range e) :
    mapDomain e (x ∘ e) = x := by
  ext b
  by_cases hb : b ∈ Set.range e
  · obtain ⟨a, rfl⟩ := hb
    have h : (finite_preimage_singleton e (e a)).toFinset = {a} := by ext; simp
    simp [mapDomain_apply, h]
  · exact (mapDomain_eq_zero e _ hb).trans (by grind)

lemma mapDomain_equiv_apply (e : α ≃ β) {x : α → M} : mapDomain e x = x.comp e.symm := by
  ext b
  obtain ⟨a, rfl⟩ := e.surjective b
  have h : (finite_preimage_singleton e (e a)).toFinset = {a} := by
    simp [Finset.eq_singleton_iff_unique_mem]
  simp [mapDomain_apply, h]

end TendstoCofinite

end Filter

instance Finsupp.mapDomain_tendstoCofinite [TendstoCofinite f] :
    TendstoCofinite (mapDomain (M := ℕ) f) := by
  classical
  refine (tendstoCofinite_iff_finite_preimage_singleton _).mpr fun x ↦ ?_
  let s := Finset.sup x.support (fun t ↦ (TendstoCofinite.finite_preimage_singleton f t).toFinset)
  let e : s ↪ α := Function.Embedding.subtype (fun u ↦ u ∈ s)
  refine Set.Finite.subset (Set.Finite.image (embDomain e) <| finite_of_degree_le (degree x)) ?_
  simp only [Set.subset_def, Set.mem_preimage, Set.mem_singleton_iff, Set.mem_image,
    Set.mem_ofPred_eq]
  refine fun y hy ↦ ⟨y.comapDomain e e.injective.injOn, ?_, embDomain_comapDomain ?_⟩
  · rw [← hy, degree_mapDomain]
    exact degree_comapDomain_le_of_canonicallyOrderedAdd ..
  · suffices y.support ⊆ s by simpa [e]
    simpa [← hy, mapDomain_apply, sum, Finset.subset_iff, single_apply, s] using
      fun i hi ↦ ⟨i, by simp [hi]⟩

/-- When a magma satisfies the `HasMulAntidiagonal` property, its multiplication map has
finite fibers.

For the reverse implication, see `Filter.TendstoCofinite.hasMulAntidiagonal`. -/
@[to_additive /-- When an additive type satisfies the `HasAntidiagonal` property,
its addition map has finite fibers.

For the reverse implication, see `Filter.TendstoCofinite.hasAntidiagonal`-/]
instance Finset.HasMulAntidiagonal.tendstoCofinite_mul {N : Type*} [Mul N] [HasMulAntidiagonal N] :
    TendstoCofinite fun (p : N × N) ↦ p.1 * p.2 := by
  simp [tendstoCofinite_iff_finite_preimage_singleton, ← coe_mulAntidiagonal_eq_preimage_singleton]
