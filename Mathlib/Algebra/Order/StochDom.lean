/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.BigOperators.Finsupp.Basic
public import Mathlib.Data.Finsupp.Order
public import Mathlib.Order.UpperLower.Basic

import Mathlib.Order.UpperLower.Closure
import Mathlib.Tactic.Positivity.Basic

/-!
# Stochastic dominance of finitely supported functions

This file defines the mass that a finitely supported function `μ : X →₀ M` puts on a set, and
stochastic dominance of finitely supported functions on a partial order `X`: `μ` is stochastically
dominated by `ν` if `μ` and `ν` have the same total mass and `ν` puts at least as much mass as `μ`
on every upper set. For probability distributions, this is the usual (first-order) stochastic
dominance, aka the usual stochastic order.

Stochastic dominance is a partial order. Its key property is **Strassen's theorem**: if `μ` and `ν`
are nonnegative and valued in a linearly ordered cancellative monoid `M` where `a ≤ b` implies
`b = a + c` for some `c` (such as `ℕ`, `ℝ≥0` or any linearly ordered abelian group), then `μ` is
stochastically dominated by `ν` if and only if there is a monotone coupling of `μ` and `ν`, namely a
nonnegative `π : X × X →₀ M` supported on `{p | p.1 ≤ p.2}` whose marginals are `μ` and `ν`.
Taking `M = ℕ` gives integral couplings, so that Strassen's theorem generalises Hall's marriage
theorem.

The condition that `a ≤ b` implies `b = a + c` for some `c` cannot be dropped: In the monoid
`{0} ∪ [1, ∞)`, `single a 1.5 + single b 1` is dominated by `single a 1 + single b 1.5` when
`a < b`, but a coupling would need to move mass `0.5` from `a` to `b`.

## Main declarations

* `Finsupp.mass`: The mass that a finitely supported function puts on a set.
* `Finsupp.IsStochDomBy`: Stochastic dominance of finitely supported functions.
* `Finsupp.isStochDomBy_iff_exists_coupling`: **Strassen's theorem** for finitely supported
  functions. `μ` is stochastically dominated by `ν` iff there is a monotone coupling of `μ` and `ν`.
-/

public noncomputable section

open Set
open scoped Finset

namespace Finsupp
variable {X M : Type*}

/-! ### Mass of a set -/

section AddCommMonoid
variable [AddCommMonoid M] {μ ν : X →₀ M} {s t : Set X} {x : X}

/-- The mass that a finitely supported function `μ` puts on a set `s`, namely the sum of `μ x` over
`x ∈ s`. -/
def mass (μ : X →₀ M) (s : Set X) : M := μ.sum (s.indicator fun _ r ↦ r)

lemma mass_eq_sum (μ : X →₀ M) (s : Set X) [DecidablePred (· ∈ s)] :
    μ.mass s = ∑ x ∈ μ.support with x ∈ s, μ x := sum_indicator_eq_sum_filter ..

lemma mass_eq_sum_ite (μ : X →₀ M) (s : Set X) [DecidablePred (· ∈ s)] :
    μ.mass s = μ.sum fun x r ↦ if x ∈ s then r else 0 := by
  rw [mass_eq_sum, Finsupp.sum, Finset.sum_filter]

@[simp] lemma mass_univ (μ : X →₀ M) : μ.mass univ = μ.sum fun _ r ↦ r := by simp [mass]
@[simp] lemma mass_empty (μ : X →₀ M) : μ.mass ∅ = 0 := by simp [mass, Finsupp.sum]
@[simp] lemma mass_zero (s : Set X) : (0 : X →₀ M).mass s = 0 := sum_zero_index

lemma mass_add (μ ν : X →₀ M) (s : Set X) : (μ + ν).mass s = μ.mass s + ν.mass s :=
  sum_add_index' (fun x ↦ by by_cases hx : x ∈ s <;> simp [hx])
    fun x _ _ ↦ by by_cases hx : x ∈ s <;> simp [hx]

@[simp] lemma mass_single (x : X) (a : M) (s : Set X) :
    (single x a).mass s = s.indicator (fun _ ↦ a) x := by
  rw [mass, sum_single_index] <;> by_cases hx : x ∈ s <;> simp [hx]

@[simp] lemma mass_singleton (μ : X →₀ M) (x : X) : μ.mass {x} = μ x := by
  classical simp [mass_eq_sum, Finset.sum_filter, eq_comm]

lemma mass_union_of_disjoint (hst : Disjoint s t) (μ : X →₀ M) :
    μ.mass (s ∪ t) = μ.mass s + μ.mass t := by
  classical
  simp only [mass_eq_sum, mem_union, Finset.filter_or]
  grind [Finset.sum_union, Finset.disjoint_left]

lemma mass_add_mass_compl (μ : X →₀ M) (s : Set X) : μ.mass s + μ.mass sᶜ = μ.mass univ := by
  rw [← mass_union_of_disjoint disjoint_compl_right, union_compl_self]

lemma mass_inter_add_mass_diff (μ : X →₀ M) (s t : Set X) :
    μ.mass (s ∩ t) + μ.mass (s \ t) = μ.mass s := by
  rw [← mass_union_of_disjoint disjoint_sdiff_inter.symm, inter_union_sdiff]

lemma mass_eq_sum_filter (μ : X →₀ M) (s : Set X) [DecidablePred (· ∈ s)] :
    μ.mass s = (μ.filter (· ∈ s)).sum fun _ r ↦ r := by
  rw [mass_eq_sum, sum_filter_index, support_filter]

@[simp] lemma mass_mapDomain {Y : Type*} (μ : X →₀ M) (f : X → Y) (s : Set Y) :
    (μ.mapDomain f).mass s = μ.mass (f ⁻¹' s) := by
  classical simp [mass_eq_sum_filter, sum_mapDomain_index]

lemma mass_filter (μ : X →₀ M) (p : X → Prop) [DecidablePred p] (s : Set X) :
    (μ.filter p).mass s = μ.mass {x ∈ s | p x} := by
  classical
  simp [mass_eq_sum_ite, sum_filter_index, Finset.sum_filter, and_comm]
  simp [Finsupp.sum, ite_and]

lemma mass_filter_mem (μ : X →₀ M) (s t : Set X) [DecidablePred (· ∈ t)] :
    (μ.filter (· ∈ t)).mass s = μ.mass (s ∩ t) := mass_filter ..

lemma mass_filter_notMem (μ : X →₀ M) (s t : Set X) [DecidablePred (· ∈ t)] :
    (μ.filter (· ∉ t)).mass s = μ.mass (s \ t) := mass_filter ..

lemma mass_congr (h : ∀ ⦃x⦄, μ x ≠ 0 → (x ∈ s ↔ x ∈ t)) : μ.mass s = μ.mass t :=
  Finsupp.sum_congr fun x hx ↦ by by_cases hxs : x ∈ s <;> simp [hxs, ← h (mem_support_iff.1 hx)]

lemma exists_mem_ne_zero_of_mass_ne_zero (h : μ.mass s ≠ 0) : ∃ x ∈ s, μ x ≠ 0 := by
  classical
  by_contra! H
  exact h <| (mass_eq_sum ..).trans <| Finset.sum_eq_zero fun x hx ↦ H x (Finset.mem_filter.1 hx).2

lemma mass_Ici_eq_apply_add_mass_Ioi [PartialOrder X] (μ : X →₀ M) (x : X) :
    μ.mass (Ici x) = μ x + μ.mass (Ioi x) := by
  rw [← mass_singleton, ← mass_union_of_disjoint (by simp), singleton_union, insert_Ioi]

variable [PartialOrder M] [IsOrderedAddMonoid M]

lemma mass_nonneg (hμ : 0 ≤ μ) (s : Set X) : 0 ≤ μ.mass s := by
  classical rw [mass_eq_sum]; exact Finset.sum_nonneg fun x _ ↦ hμ x

@[gcongr] lemma mass_mono (hμ : 0 ≤ μ) (hst : s ⊆ t) : μ.mass s ≤ μ.mass t := by
  rw [← mass_inter_add_mass_diff μ t s, inter_eq_right.2 hst]
  exact le_add_of_nonneg_right (mass_nonneg hμ _)

lemma apply_le_mass (hμ : 0 ≤ μ) (hx : x ∈ s) : μ x ≤ μ.mass s := by
  simpa using mass_mono hμ (singleton_subset_iff.2 hx)

lemma mass_eq_zero_iff (hμ : 0 ≤ μ) : μ.mass s = 0 ↔ ∀ x, μ x ≠ 0 → x ∉ s := by
  classical
  rw [mass_eq_sum, Finset.sum_eq_zero_iff_of_nonneg fun x _ ↦ hμ x]
  simp +contextual [Finset.mem_filter, not_imp_not, eq_comm]

lemma mass_eq_zero_subset (hμ : 0 ≤ μ) (hst : s ⊆ t) (ht : μ.mass t = 0) : μ.mass s = 0 :=
  le_antisymm (ht ▸ mass_mono hμ hst) (mass_nonneg hμ _)

end AddCommMonoid

lemma mass_compl_le_mass_compl_iff [AddCommMonoid M] [PartialOrder M] [IsOrderedCancelAddMonoid M]
    {μ ν : X →₀ M} {s : Set X} (h : μ.mass univ = ν.mass univ) :
    μ.mass sᶜ ≤ ν.mass sᶜ ↔ ν.mass s ≤ μ.mass s :=
  le_iff_ge_of_add_eq_add <| by
    rw [add_comm, mass_add_mass_compl, add_comm, mass_add_mass_compl, h]

lemma mass_sub [AddCommGroup M] (μ ν : X →₀ M) (s : Set X) :
    (μ - ν).mass s = μ.mass s - ν.mass s :=
  eq_sub_of_add_eq <| by rw [← mass_add, sub_add_cancel]

/-! ### Stochastic dominance -/

/-- `μ` is stochastically dominated by `ν` if `μ` and `ν` have the same total mass, and `ν` puts at
least as much mass as `μ` on every upper set. -/
structure IsStochDomBy [AddCommMonoid M] [LE M] [LE X] (μ ν : X →₀ M) : Prop where
  mass_mono_of_isUpperSet ⦃U : Set X⦄ : IsUpperSet U → μ.mass U ≤ ν.mass U
  mass_univ : μ.mass univ = ν.mass univ

namespace IsStochDomBy
section AddCommMonoid
variable [AddCommMonoid M] {μ ν ρ : X →₀ M}

@[refl] protected lemma refl [Preorder M] [LE X] (μ : X →₀ M) : IsStochDomBy μ μ :=
  ⟨fun _ _ ↦ le_rfl, rfl⟩

protected lemma rfl [Preorder M] [LE X] : IsStochDomBy μ μ := .refl _

@[trans] protected lemma trans [Preorder M] [LE X] (h₁ : IsStochDomBy μ ν)
    (h₂ : IsStochDomBy ν ρ) : IsStochDomBy μ ρ :=
  ⟨fun _U hU ↦ (h₁.mass_mono_of_isUpperSet hU).trans (h₂.mass_mono_of_isUpperSet hU),
    h₁.mass_univ.trans h₂.mass_univ⟩

protected lemma antisymm [PartialOrder M] [IsRightCancelAdd M] [PartialOrder X]
    (h₁ : IsStochDomBy μ ν) (h₂ : IsStochDomBy ν μ) : μ = ν := by
  have key {s : Set X} (hs : IsUpperSet s) : μ.mass s = ν.mass s :=
    (h₁.mass_mono_of_isUpperSet hs).antisymm (h₂.mass_mono_of_isUpperSet hs)
  ext x
  have h := μ.mass_Ici_eq_apply_add_mass_Ioi x
  rw [key (.Ici x), key (.Ioi x), ν.mass_Ici_eq_apply_add_mass_Ioi x] at h
  exact (add_right_cancel h).symm

lemma mass_mono_of_isLowerSet [PartialOrder M] [IsOrderedCancelAddMonoid M] [LE X] {s : Set X}
    (h : IsStochDomBy μ ν) (hs : IsLowerSet s) : ν.mass s ≤ μ.mass s :=
  (mass_compl_le_mass_compl_iff h.mass_univ).1 (h.mass_mono_of_isUpperSet hs.compl)

/-- If `μ` is dominated by `ν` and `ν` puts no mass on an upper set `s`, then neither does `μ`. -/
lemma mass_eq_zero_anti [PartialOrder M] [IsOrderedAddMonoid M] [LE X] {s : Set X}
    (h : IsStochDomBy μ ν) (hμ : 0 ≤ μ) (hs : IsUpperSet s) (h₂ : ν.mass s = 0) : μ.mass s = 0 :=
  le_antisymm (h₂ ▸ h.mass_mono_of_isUpperSet hs) (mass_nonneg hμ _)

/-- If `μ` is dominated by `ν` and `μ` puts no mass on a lower set `s`, then neither does `ν`. -/
lemma mass_eq_zero_mono [PartialOrder M] [IsOrderedCancelAddMonoid M] [LE X] {s : Set X}
    (h : IsStochDomBy μ ν) (hν : 0 ≤ ν) (hs : IsLowerSet s) (h₁ : μ.mass s = 0) : ν.mass s = 0 :=
  le_antisymm (h₁ ▸ h.mass_mono_of_isLowerSet hs) (mass_nonneg hν _)

/-- The converse of **Strassen's theorem**: The marginals of a nonnegative function on pairs
`(x, y)` with `x ≤ y` are stochastically ordered. See `IsStochDomBy.exists_coupling`. -/
lemma of_coupling [PartialOrder M] [IsOrderedAddMonoid M] [Preorder X] {π : X × X →₀ M}
    (hπ : 0 ≤ π) (hle : ∀ p, π p ≠ 0 → p.1 ≤ p.2) :
    IsStochDomBy (π.mapDomain Prod.fst) (π.mapDomain Prod.snd) where
  mass_mono_of_isUpperSet U hU := by
    rw [mass_mapDomain, mass_mapDomain,
      mass_congr (t := Prod.fst ⁻¹' U ∩ Prod.snd ⁻¹' U) fun p hp ↦
        ⟨fun h ↦ ⟨h, hU (hle p hp) h⟩, And.left⟩]
    exact mass_mono hπ inter_subset_right
  mass_univ := by simp only [mass_mapDomain, preimage_univ]

end AddCommMonoid

variable [AddCommMonoid M] [LinearOrder M] [IsOrderedCancelAddMonoid M] [PartialOrder X]
  {μ ν μ' ν' : X →₀ M} {U : Set X} {x y : X} {a : M} [DecidablePred (· ∈ U)]

omit [IsOrderedCancelAddMonoid M] in
/-- A dominated pair restricts to a dominated pair on any upper set where it is tight. -/
private lemma filter_mem (h : IsStochDomBy μ ν) (hU : IsUpperSet U) (hUμν : μ.mass U = ν.mass U) :
    IsStochDomBy (μ.filter (· ∈ U)) (ν.filter (· ∈ U)) where
  mass_mono_of_isUpperSet V hV := by
    simpa only [mass_filter_mem] using h.mass_mono_of_isUpperSet (hV.inter hU)
  mass_univ := by simpa only [mass_filter_mem, univ_inter]

/-- A dominated pair restricts to a dominated pair off any upper set where it is tight. -/
private lemma filter_notMem (h : IsStochDomBy μ ν) (hU : IsUpperSet U)
    (hUμν : μ.mass U = ν.mass U) : IsStochDomBy (μ.filter (· ∉ U)) (ν.filter (· ∉ U)) where
  mass_mono_of_isUpperSet V hV := by
    have := h.mass_mono_of_isUpperSet (hV.union hU)
    rw [← mass_inter_add_mass_diff μ _ U, ← mass_inter_add_mass_diff ν _ U,
      union_inter_cancel_right, union_sdiff_right, hUμν] at this
    simpa only [mass_filter_notMem] using le_of_add_le_add_left this
  mass_univ := by
    have := h.mass_univ
    rw [← mass_inter_add_mass_diff μ _ U, ← mass_inter_add_mass_diff ν _ U, univ_inter,
      hUμν] at this
    simpa only [mass_filter_notMem] using add_left_cancel this

/-- Removing mass `a` from `μ` at `x` and from `ν` at `y ≥ x` preserves domination, as long as no
upper set separating `y` from `x` was tight with room `a` to spare. -/
private lemma of_add_single (hμ : μ = μ' + single x a) (hν : ν = ν' + single y a)
    (h : IsStochDomBy μ ν) (hxy : x ≤ y)
    (hU : ∀ U, IsUpperSet U → y ∈ U → x ∉ U → μ.mass U + a ≤ ν.mass U) :
    IsStochDomBy μ' ν' := by
  subst hμ hν
  refine ⟨fun V hV ↦ ?_, ?_⟩
  · have := h.mass_mono_of_isUpperSet hV
    rw [mass_add, mass_add, mass_single, mass_single] at this
    by_cases hxV : x ∈ V
    · simpa [hxV, hV hxy hxV] using this
    by_cases hyV : y ∈ V
    · simpa [mass_add, hxV, hyV] using hU V hV hyV hxV
    · simpa [hxV, hyV] using this
  · have := h.mass_univ
    rw [mass_add, mass_add, mass_single, mass_single] at this
    simpa using this

end IsStochDomBy

/-! ### Strassen's theorem -/

variable [AddCommMonoid M] {μ ν : X →₀ M} {x y : X} {a : M}

open Finset in
private lemma card_support_filter_lt {p : X → Prop} [DecidablePred p] (hx : μ x ≠ 0)
    (hpx : ¬ p x) : #(μ.filter p).support < #μ.support := by
  rw [support_filter]; exact card_lt_card <| filter_ssubset.2 ⟨x, mem_support_iff.2 hx, hpx⟩

open Finset in
private lemma card_support_filter_le (μ : X →₀ M) (p : X → Prop) [DecidablePred p] :
    #(μ.filter p).support ≤ #μ.support := by
  rw [support_filter]; exact card_filter_le ..

variable [LinearOrder M] [IsOrderedCancelAddMonoid M] [ExistsAddOfLE M]

omit [IsOrderedCancelAddMonoid M] [ExistsAddOfLE M] in
private lemma filter_nonneg (hμ : 0 ≤ μ) (p : X → Prop) [DecidablePred p] : 0 ≤ μ.filter p :=
  fun x ↦ by rw [Finsupp.filter_apply]; split_ifs; exacts [hμ x, le_rfl]

open Finset in
/-- If `a ≤ μ x`, then `μ` decomposes as `μ' + single x a` where `μ'` is nonnegative and has no
larger support than `μ`. -/
private lemma exists_eq_add_single (hμ : 0 ≤ μ) (hx : μ x ≠ 0) (ha : a ≤ μ x) :
    ∃ μ', 0 ≤ μ' ∧ μ = μ' + single x a ∧ #μ'.support ≤ #μ.support ∧
      (a = μ x → #μ'.support < #μ.support) ∧ (a ≠ μ x → μ' x ≠ 0) := by
  classical
  obtain ⟨c, hc₀, hc⟩ := exists_nonneg_add_of_le ha
  refine ⟨μ.update x c, fun z ↦ ?_, by grind, by
    grw [support_update_subset, Finset.insert_eq_of_mem]; simpa, ?_, by grind⟩
  · rw [update_apply]; split_ifs; exacts [hc₀, hμ z]
  · rintro rfl
    obtain rfl : c = 0 := by simpa using hc
    rw [support_update_zero]
    exact card_erase_lt_of_mem (mem_support_iff.2 hx)

variable [PartialOrder X]

/-- `π` is a monotone coupling of `μ` and `ν`: a nonnegative function on pairs `(x, y)` with
`x ≤ y` whose marginals are `μ` and `ν`. -/
private def IsMonoCoupling (π : X × X →₀ M) (μ ν : X →₀ M) : Prop :=
  0 ≤ π ∧ π.mapDomain Prod.fst = μ ∧ π.mapDomain Prod.snd = ν ∧ ∀ p, π p ≠ 0 → p.1 ≤ p.2

omit [IsOrderedCancelAddMonoid M] [ExistsAddOfLE M] in
private lemma IsMonoCoupling.zero : IsMonoCoupling (0 : X × X →₀ M) 0 0 :=
  ⟨le_rfl, by simp, by simp, by simp⟩

omit [IsOrderedCancelAddMonoid M] [ExistsAddOfLE M] in
private lemma IsMonoCoupling.single (hxy : x ≤ y) (ha : 0 ≤ a) :
    IsMonoCoupling (single (x, y) a) (single x a) (single y a) :=
  ⟨single_nonneg.2 ha, mapDomain_single, mapDomain_single, fun p hp ↦ by
    obtain ⟨rfl, -⟩ := single_apply_ne_zero.1 hp; exact hxy⟩

omit [ExistsAddOfLE M] in
private lemma IsMonoCoupling.add {π₁ π₂ : X × X →₀ M} {μ₁ μ₂ ν₁ ν₂ : X →₀ M}
    (h₁ : IsMonoCoupling π₁ μ₁ ν₁) (h₂ : IsMonoCoupling π₂ μ₂ ν₂) :
    IsMonoCoupling (π₁ + π₂) (μ₁ + μ₂) (ν₁ + ν₂) := by
  obtain ⟨hπ₁, rfl, rfl, hle₁⟩ := h₁
  obtain ⟨hπ₂, rfl, rfl, hle₂⟩ := h₂
  refine ⟨by positivity, mapDomain_add, mapDomain_add, fun p hp ↦ ?_⟩
  by_cases hp₁ : π₁ p = 0
  · exact hle₂ p (by simpa [hp₁] using hp)
  · exact hle₁ p hp₁

open Finset in
/-- There is a largest amount of mass `ε` that can be moved from `μ` at `m` to `ν` at `y` without
overloading an upper set separating `y` from `m`: either `ε` exhausts `μ` at `m`, or it exhausts `ν`
at `y`, or it makes some such upper set tight. -/
private lemma exists_max_transfer {m y : X} (hm : 0 < μ m) (hy : 0 < ν y)
    (hμν : ∀ U, IsUpperSet U → y ∈ U → m ∉ U → μ.mass U < ν.mass U) :
    ∃ ε, 0 < ε ∧ ε ≤ μ m ∧ ε ≤ ν y ∧
      (∀ U, IsUpperSet U → y ∈ U → m ∉ U → μ.mass U + ε ≤ ν.mass U) ∧
      (ε = μ m ∨ ε = ν y ∨ ∃ U, IsUpperSet U ∧ y ∈ U ∧ m ∉ U ∧ μ.mass U + ε = ν.mass U) := by
  classical
  -- The masses only depend on the finite set `F`, so finitely many upper sets are relevant.
  set F := μ.support ∪ ν.support
  set 𝒰 : Finset (Set X) :=
    (F.powerset.image fun T : Finset X ↦ (↑(upperClosure (T : Set X)) : Set X)).filter
      fun U ↦ y ∈ U ∧ m ∉ U
  have mem_𝒰 {U} (hU : U ∈ 𝒰) : IsUpperSet U ∧ y ∈ U ∧ m ∉ U := by
    obtain ⟨hU, hyU, hmU⟩ := mem_filter.1 hU
    obtain ⟨T, -, rfl⟩ := mem_image.1 hU
    exact ⟨(upperClosure _).upper, hyU, hmU⟩
  -- `d U` is the room left in `U`.
  have : ∀ U ∈ 𝒰, ∃ d, ν.mass U = μ.mass U + d := fun U hU ↦
    have ⟨hU, hyU, hmU⟩ := mem_𝒰 hU; exists_add_of_le (hμν U hU hyU hmU).le
  choose! d hd using this
  set E := insert (μ m) <| insert (ν y) <| 𝒰.image d
  obtain ⟨ε, hεE, hε⟩ : ∃ ε ∈ E, ∀ z ∈ E, ε ≤ z :=
    ⟨E.min' (insert_nonempty ..), min'_mem .., fun z hz ↦ min'_le _ _ hz⟩
  refine ⟨ε, ?_, hε _ (mem_insert_self ..), hε _ (mem_insert_of_mem (mem_insert_self ..)),
    fun U hU hyU hmU ↦ ?_, ?_⟩
  · obtain rfl | hεE := mem_insert.1 hεE
    · exact hm
    obtain rfl | hεE := mem_insert.1 hεE
    · exact hy
    obtain ⟨U, hU𝒰, rfl⟩ := mem_image.1 hεE
    obtain ⟨hU, hyU, hmU⟩ := mem_𝒰 hU𝒰
    have := hμν U hU hyU hmU
    rwa [hd U hU𝒰, lt_add_iff_pos_right] at this
  · set U' : Set X := ↑(upperClosure (F.filter (· ∈ U) : Set X))
    have hU'U : U' ⊆ U := upperClosure_min (fun x hx ↦ (mem_filter.1 hx).2) hU
    have hmass (μ : X →₀ M) (hμ : μ.support ⊆ F) : μ.mass U' = μ.mass U :=
      mass_congr fun x hx ↦ ⟨fun h ↦ hU'U h, fun h ↦ subset_upperClosure <| by
        simpa [h] using hμ (mem_support_iff.2 hx)⟩
    have hU' : U' ∈ 𝒰 := mem_filter.2 ⟨mem_image.2 ⟨_, mem_powerset.2 (filter_subset _ _), rfl⟩,
      subset_upperClosure (by simpa [hyU, F] using .inr hy.ne'), fun h ↦ hmU (hU'U h)⟩
    rw [← hmass μ subset_union_left, ← hmass ν subset_union_right, hd _ hU']
    gcongr
    exact hε _ <| mem_insert_of_mem <| mem_insert_of_mem <| mem_image_of_mem _ hU'
  · obtain h | hεE := mem_insert.1 hεE
    · exact .inl h
    obtain h | hεE := mem_insert.1 hεE
    · exact .inr <| .inl h
    obtain ⟨U, hU𝒰, rfl⟩ := mem_image.1 hεE
    obtain ⟨hU, hyU, hmU⟩ := mem_𝒰 hU𝒰
    exact .inr <| .inr ⟨U, hU, hyU, hmU, (hd U hU𝒰).symm⟩

/-- **Strassen's theorem** for finitely supported functions: If `μ ν : X →₀ M` are nonnegative and
`μ` is stochastically dominated by `ν`, then there is a nonnegative function `π` on pairs `(x, y)`
with `x ≤ y` whose marginals are `μ` and `ν`. -/
theorem IsStochDomBy.exists_coupling (h : IsStochDomBy μ ν) (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    ∃ π : X × X →₀ M, 0 ≤ π ∧ π.mapDomain Prod.fst = μ ∧ π.mapDomain Prod.snd = ν ∧
      ∀ p, π p ≠ 0 → p.1 ≤ p.2 := by
  classical
  suffices ∃ π, IsMonoCoupling π μ ν from this
  /- We do a Hall-type induction on the size of the supports of `μ` and `ν`:
  * if some upper set `U` has the same nontrivial mass under `μ` and `ν`, we split both functions
    along `U` and its complement;
  * else we move as much mass as possible from a point `m` of the support of `μ` to a point
    `y ≥ m` of the support of `ν`. Doing so either exhausts `μ` at `m`, or exhausts `ν` at `y`, or
    makes some upper set tight. -/
  induction hn : #μ.support + #ν.support using Nat.strong_induction_on generalizing μ ν with
  | _ n ih
  -- If some upper set `U` is tight, split along `U` and its complement.
  have tight (μ ν : X →₀ M) (hn : #μ.support + #ν.support ≤ n) (h : IsStochDomBy μ ν)
      (hμ : 0 ≤ μ) (hν : 0 ≤ ν) (U : Set X) (hU : IsUpperSet U) (hUμν : μ.mass U = ν.mass U)
      (hU₁ : ∃ x ∈ U, μ x ≠ 0) (hU₂ : ∃ x ∉ U, μ x ≠ 0) : ∃ π, IsMonoCoupling π μ ν := by
    obtain ⟨x₁, hx₁U, hx₁⟩ := hU₁
    obtain ⟨x₂, hx₂U, hx₂⟩ := hU₂
    have := card_support_filter_lt (p := (· ∈ U)) hx₂ hx₂U
    have := card_support_filter_lt (p := (· ∉ U)) hx₁ (not_not.2 hx₁U)
    have := card_support_filter_le ν (· ∈ U)
    have := card_support_filter_le ν (· ∉ U)
    obtain ⟨π₁, hπ₁⟩ := ih _ (by lia) (h.filter_mem hU hUμν) (filter_nonneg hμ _)
      (filter_nonneg hν _) rfl
    obtain ⟨π₂, hπ₂⟩ := ih _ (by lia) (h.filter_notMem hU hUμν) (filter_nonneg hμ _)
      (filter_nonneg hν _) rfl
    rw [← filter_add_filter_not μ (· ∈ U), ← filter_add_filter_not ν (· ∈ U)]
    exact ⟨_, hπ₁.add hπ₂⟩
  by_cases! hT : ∃ U, IsUpperSet U ∧ μ.mass U = ν.mass U ∧ (∃ x ∈ U, μ x ≠ 0) ∧ ∃ x ∉ U, μ x ≠ 0
  · obtain ⟨U, hU, hUμν, hU₁, hU₂⟩ := hT
    exact tight μ ν hn.le h hμ hν U hU hUμν hU₁ hU₂
  -- If `μ = 0`, then `ν = 0` and the zero coupling works.
  obtain hμ₀ | ⟨m, hm⟩ := μ.support.eq_empty_or_nonempty
  · obtain rfl := support_eq_empty.1 hμ₀
    obtain rfl : ν = 0 := by
      ext x
      refine le_antisymm ?_ (hν x)
      have := apply_le_mass hν (mem_univ x)
      rwa [← h.mass_univ, mass_zero] at this
    exact ⟨0, .zero⟩
  -- Else, pick `m` in the support of `μ` and `y ≥ m` in the support of `ν`, and move as much mass
  -- as possible from `m` to `y`.
  have hm' : 0 < μ m := (hμ m).lt_of_ne' (mem_support_iff.1 hm)
  obtain ⟨y, hmy, hy⟩ : ∃ y, m ≤ y ∧ ν y ≠ 0 := by
    simpa using exists_mem_ne_zero_of_mass_ne_zero <| ne_of_gt <| hm'.trans_le <|
      (apply_le_mass hμ self_mem_Ici).trans (h.mass_mono_of_isUpperSet <| .Ici m)
  have hy' : 0 < ν y := (hν y).lt_of_ne' hy
  obtain ⟨ε, hε₀, hεm, hεy, hεU, hε⟩ := exists_max_transfer hm' hy' fun U hU hyU hmU ↦
    (h.mass_mono_of_isUpperSet hU).lt_of_ne fun hUμν ↦ mem_support_iff.1 hm <| hT U hU hUμν
      (exists_mem_ne_zero_of_mass_ne_zero <| ne_of_gt <| hUμν ▸
        hy'.trans_le (apply_le_mass hν hyU)) m hmU
  obtain ⟨μ', hμ', hμμ', hμ'₁, hμ'₂, hμ'₃⟩ := exists_eq_add_single hμ (mem_support_iff.1 hm) hεm
  obtain ⟨ν', hν', hνν', hν'₁, hν'₂, -⟩ := exists_eq_add_single hν hy hεy
  have h' := h.of_add_single hμμ' hνν' hmy hεU
  rw [hμμ', hνν']
  suffices ∃ π, IsMonoCoupling π μ' ν' from
    let ⟨π, hπ⟩ := this; ⟨_, hπ.add (.single hmy hε₀.le)⟩
  -- Case 1: `μ` is exhausted at `m`.
  obtain hεm' | hεm' := eq_or_ne ε (μ m)
  · exact ih _ (by lia [hμ'₂ hεm']) h' hμ' hν' rfl
  -- Case 2: `ν` is exhausted at `y`.
  obtain hεy' | hεy' := eq_or_ne ε (ν y)
  · exact ih _ (by lia [hν'₂ hεy']) h' hμ' hν' rfl
  -- Case 3: some upper set `U` became tight.
  obtain ⟨U, hU, hyU, hmU, hUε⟩ := (hε.resolve_left hεm').resolve_left hεy'
  have hμU : μ.mass U = μ'.mass U := by simp [hμμ', mass_add, hmU]
  have hνU : ν.mass U = ν'.mass U + ε := by simp [hνν', mass_add, hyU]
  refine tight _ _ (by lia) h' hμ' hν' U hU (by rwa [hμU, hνU, add_left_inj] at hUε)
    (exists_mem_ne_zero_of_mass_ne_zero <| ne_of_gt ?_) ⟨m, hmU, hμ'₃ hεm'⟩
  rw [← hμU, ← lt_add_iff_pos_left ε, hUε]
  exact (hεy.lt_of_ne hεy').trans_le (apply_le_mass hν hyU)

/-- **Strassen's theorem** for finitely supported functions: Two nonnegative functions
`μ ν : X →₀ M` are stochastically ordered iff there is a nonnegative function `π` on pairs `(x, y)`
with `x ≤ y` whose marginals are `μ` and `ν`. -/
theorem isStochDomBy_iff_exists_coupling (hμ : 0 ≤ μ) (hν : 0 ≤ ν) :
    IsStochDomBy μ ν ↔ ∃ π : X × X →₀ M, 0 ≤ π ∧ π.mapDomain Prod.fst = μ ∧
      π.mapDomain Prod.snd = ν ∧ ∀ p, π p ≠ 0 → p.1 ≤ p.2 where
  mp h := h.exists_coupling hμ hν
  mpr := by rintro ⟨π, hπ, rfl, rfl, hle⟩; exact .of_coupling hπ hle

end Finsupp
