/-
Copyright (c) 2026 Marcin Bugaj. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Marcin Bugaj
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Defs
public import Mathlib.Algebra.Order.Monoid.Defs
public import Mathlib.Data.Fin.Tuple.Sort
public import Mathlib.Data.Finset.Powerset
public import Mathlib.Order.Interval.Finset.Fin

import Mathlib.Algebra.BigOperators.Group.Finset.Piecewise
import Mathlib.Algebra.Order.BigOperators.Group.Finset

/-!
# Majorization

The majorization preorder on `ι → M` for a finite type `ι` and an ordered additive commutative
monoid `M` (`AddCommMonoid`, `LinearOrder`, `IsOrderedAddMonoid`; e.g. `ℝ`, `ℚ`, `ℝ≥0`, `ℝ≥0∞`). We
say `a ≺ b` ("`a` is majorized by `b`") when the two tuples have equal total sum and, for every `k`,
the maximal sum over `k`-element subsets of the coordinates of `a` is at most that of `b`.

This is classical (Hardy–Littlewood–Pólya / Schur) majorization: the order lives on the *values* of
`a` and `b` (needed to form `maxSubsetSum`), while the index `ι` need only be finite. Hence `≺` is
permutation-invariant (`comp_perm_majorizes_iff`, `majorizes_comp_perm_iff`).

The same relation on `Fin n → M` can be phrased through sorted prefix sums: compare the sums of the
`i` largest coordinates, read off from the decreasing rearrangement. This is `MajorizesFin`, and
`majorizes_iff_majorizesFin_comp_symm` shows the two definitions agree.

## Main definitions

* `descPrefixSum i a`: the sum of the `i` largest coordinates of `a : Fin n → M`, as the `i`-th
  prefix sum of its decreasing rearrangement.
* `maxSubsetSum i a`: the maximal sum over `i`-element subsets of the coordinates of `a : ι → M`.
* `Majorizes a b` (notation `a ≺ b`): the majorization relation on `ι → M`, via `maxSubsetSum`.
* `MajorizesFin a b`: the majorization relation on `Fin n → M`, via `descPrefixSum`.

## Main statements

* `Majorizes.refl`, `Majorizes.trans`, the `Trans` instance: `≺` is a preorder; likewise for
  `MajorizesFin`.
* `comp_perm_majorizes_iff`, `majorizes_comp_perm_iff`: `≺` is invariant under permuting
  coordinates; likewise for `MajorizesFin`.
* `majorizes_iff_majorizesFin_comp_symm`: `a ≺ b` iff `a` and `b`, transported to
  `Fin (card ι)` along any `e : ι ≃ Fin (card ι)`, satisfy `MajorizesFin`.
* `descPrefixSum_eq_of_antitone`: for an antitone tuple, `descPrefixSum` is the plain prefix sum.

## Notation

* `a ≺ b` : `Majorizes a b`.

## See also

Majorization is permutation-invariant and must not be confused with first-order stochastic
dominance, the pointwise comparison of the cumulative sums `∑_{i ≤ t} a i` along a linearly ordered
index. That is a genuinely different order (it depends on the order of the index, not just the
multiset of values) and is not defined in this file.

## References

* [Marshall–Olkin–Arnold, *Inequalities: Theory of Majorization*][marshallOlkinArnold2011]
* [Hardy–Littlewood–Pólya, *Inequalities*][hardyLittlewoodPolya1952]

## Tags

majorization
-/

@[expose] public section

namespace Majorization

open Tuple Finset

variable {n : ℕ} {M : Type*} [AddCommMonoid M] [LinearOrder M] [IsOrderedAddMonoid M]

/-! ### Descending prefix sums and maximal subset sums -/

/-- The `i`-th descending prefix sum of `a`: the sum of its `i` largest coordinates, obtained as the
prefix sum of `a` after sorting into decreasing order. -/
noncomputable def descPrefixSum (i : Fin n) (a : Fin n → M) : M := ∑ x < i, (a ∘ sortDesc a) x

/-- The maximal sum over `i`-element subsets of the coordinates of `a` (equivalently, the sum of its
`i` largest coordinates). -/
noncomputable def maxSubsetSum {ι} [Fintype ι] (i : Fin (Fintype.card ι)) (a : ι → M) : M :=
  (Finset.univ.powersetCard i).sup'
    (Finset.powersetCard_nonempty.mpr (by rw [Finset.card_univ]; exact i.isLt.le))
    (fun s ↦ ∑ idx ∈ s, a idx)

/-! ### The majorization relations -/

/-- `a1` is majorized by `a2` (notation `a1 ≺ a2`): the two tuples have equal total sum, and for
every `i` the maximal sum over `i`-element subsets of `a1` is at most that of `a2`.

The order is on the values, not the index, so `≺` is permutation-invariant. -/
structure Majorizes {ι} [Fintype ι] (a1 a2 : ι → M) : Prop where
  /-- The two tuples have equal total sum. -/
  sum : ∑ x : ι, a1 x = ∑ x : ι, a2 x
  /-- For every `i`, the maximal sum over `i`-element subsets of `a1` is at most that of `a2`. -/
  sums : ∀ i : Fin (Fintype.card ι), maxSubsetSum i a1 ≤ maxSubsetSum i a2

@[inherit_doc] scoped infix:50 " ≺ " => Majorizes

/-- Majorization on `Fin n → M` phrased through sorted prefix sums: the two tuples have equal total
sum, and every prefix sum of the decreasing rearrangement of `a1` is at most the corresponding
prefix sum of `a2`. It agrees with `Majorizes` (`majorizes_iff_majorizesFin_comp_symm`). -/
structure MajorizesFin (a1 a2 : Fin n → M) : Prop where
  /-- The two tuples have equal total sum. -/
  sum : ∑ x : Fin n, a1 x = ∑ x : Fin n, a2 x
  /-- Every prefix sum of the decreasing rearrangement of `a1` is at most that of `a2`. -/
  sums : ∀ i : Fin n, descPrefixSum i a1 ≤ descPrefixSum i a2

/-! ### `Majorizes` is a permutation-invariant preorder -/

omit [IsOrderedAddMonoid M] in
lemma Majorizes.refl {ι} [Fintype ι] (a : ι → M) : Majorizes a a :=
  ⟨rfl, fun _ ↦ le_rfl⟩

omit [IsOrderedAddMonoid M] in
lemma Majorizes.trans {ι} [Fintype ι] {a b c : ι → M}
    (h1 : Majorizes a b) (h2 : Majorizes b c) : Majorizes a c :=
  ⟨h1.sum.trans h2.sum, fun i ↦ (h1.sums i).trans (h2.sums i)⟩

instance {ι} [Fintype ι] :
    Trans (Majorizes (ι := ι) (M := M)) (Majorizes (ι := ι) (M := M))
      (Majorizes (ι := ι) (M := M)) where
  trans := Majorizes.trans

omit [IsOrderedAddMonoid M] in
private lemma sup'_powersetCard_comp {ι κ} [Fintype ι] [Fintype κ]
    (f : ι → M) (e : ι ≃ κ) (k : ℕ)
    (hι : (Finset.univ.powersetCard k : Finset (Finset ι)).Nonempty)
    (hκ : (Finset.univ.powersetCard k : Finset (Finset κ)).Nonempty) :
    (Finset.univ.powersetCard k).sup' hι (fun s ↦ ∑ x ∈ s, f x)
      = (Finset.univ.powersetCard k).sup' hκ (fun s ↦ ∑ x ∈ s, f (e.symm x)) := by
  have hfin : (Finset.univ.powersetCard k : Finset (Finset κ))
      = (Finset.univ.powersetCard k : Finset (Finset ι)).map
          (Finset.mapEmbedding e.toEmbedding).toEmbedding := by
    rw [← Finset.map_univ_equiv e, Finset.powersetCard_map]
  rw [Finset.sup'_congr hκ hfin fun _ _ ↦ rfl, Finset.sup'_map]
  refine Finset.sup'_congr hι rfl fun s _ ↦ ?_
  simp [Finset.mapEmbedding_apply, Finset.sum_map]

omit [IsOrderedAddMonoid M] in
lemma maxSubsetSum_comp_equiv {ι} [Fintype ι] (σ : ι ≃ ι) (a : ι → M)
    (i : Fin (Fintype.card ι)) : maxSubsetSum i (a ∘ σ) = maxSubsetSum i a := by
  unfold maxSubsetSum
  exact (sup'_powersetCard_comp a σ.symm _ _ _).symm

omit [IsOrderedAddMonoid M] in
lemma comp_perm_majorizes_iff {ι} [Fintype ι] {a b : ι → M} {σ : Equiv.Perm ι} :
    Majorizes (a ∘ σ) b ↔ Majorizes a b := by
  constructor <;> rintro ⟨hsum, hsums⟩ <;>
    exact ⟨by simpa [Equiv.sum_comp] using hsum,
           fun i ↦ by simpa [maxSubsetSum_comp_equiv] using hsums i⟩

omit [IsOrderedAddMonoid M] in
lemma majorizes_comp_perm_iff {ι} [Fintype ι] {a b : ι → M} {σ : Equiv.Perm ι} :
    Majorizes a (b ∘ σ) ↔ Majorizes a b := by
  constructor <;> rintro ⟨hsum, hsums⟩ <;>
    exact ⟨by simpa [Equiv.sum_comp] using hsum,
           fun i ↦ by simpa [maxSubsetSum_comp_equiv] using hsums i⟩

/-! ### `MajorizesFin` is a permutation-invariant preorder -/

omit [IsOrderedAddMonoid M] in
lemma MajorizesFin.refl (a : Fin n → M) : MajorizesFin a a :=
  ⟨rfl, fun _ ↦ le_rfl⟩

omit [IsOrderedAddMonoid M] in
lemma MajorizesFin.trans {a b c : Fin n → M}
    (h1 : MajorizesFin a b) (h2 : MajorizesFin b c) : MajorizesFin a c :=
  ⟨h1.sum.trans h2.sum, fun i ↦ (h1.sums i).trans (h2.sums i)⟩

instance :
    Trans (MajorizesFin (n := n) (M := M)) (MajorizesFin (n := n) (M := M))
      (MajorizesFin (n := n) (M := M)) where
  trans := MajorizesFin.trans

omit [LinearOrder M] [IsOrderedAddMonoid M] in
private lemma sum_comp_perm {a : Fin n → M} {σ : Equiv.Perm (Fin n)} :
    ∑ x, (a ∘ σ) x = ∑ x, a x := Equiv.sum_comp σ a

omit [IsOrderedAddMonoid M] in
private lemma descPrefixSum_comp_perm {a : Fin n → M} {σ : Equiv.Perm (Fin n)} {i : Fin n} :
    descPrefixSum i (a ∘ σ) = descPrefixSum i a := by
  unfold descPrefixSum
  rw [Tuple.comp_perm_comp_sortDesc_eq_comp_sortDesc]

omit [IsOrderedAddMonoid M] in
lemma comp_perm_majorizesFin_iff {a b : Fin n → M} {σ : Equiv.Perm (Fin n)} :
    MajorizesFin (a ∘ σ) b ↔ MajorizesFin a b := by
  constructor <;> rintro ⟨hsum, hsums⟩ <;>
    exact ⟨by simpa only [sum_comp_perm] using hsum,
           fun i ↦ by simpa only [descPrefixSum_comp_perm] using hsums i⟩

omit [IsOrderedAddMonoid M] in
lemma majorizesFin_comp_perm_iff {a b : Fin n → M} {σ : Equiv.Perm (Fin n)} :
    MajorizesFin a (b ∘ σ) ↔ MajorizesFin a b := by
  constructor <;> rintro ⟨hsum, hsums⟩ <;>
    exact ⟨by simpa only [sum_comp_perm] using hsum,
           fun i ↦ by simpa only [descPrefixSum_comp_perm] using hsums i⟩

omit [IsOrderedAddMonoid M] in
private lemma sum_Iio_comp_congr_of_antitone
    {a : Fin n → M} {p1 p2 : Equiv.Perm (Fin n)}
    (h1 : Antitone (a ∘ p1)) (h2 : Antitone (a ∘ p2)) (i : Fin n) :
    ∑ x < i, (a ∘ p1) x = ∑ x < i, (a ∘ p2) x := by
  rw [Tuple.unique_antitone h1 h2]

omit [IsOrderedAddMonoid M] in
/-- For an antitone tuple, `descPrefixSum` (defined via `sortDesc`) is just the prefix sum. -/
lemma descPrefixSum_eq_of_antitone {g : Fin n → M} (hg : Antitone g) (j : Fin n) :
    descPrefixSum j g = ∑ x < j, g x := by
  rw [descPrefixSum,
      sum_Iio_comp_congr_of_antitone (Tuple.antitone_sortDesc g) (p2 := 1) (by simpa using hg) j]
  simp

/-! ### `Majorizes` and `MajorizesFin` agree -/

private lemma sum_le_sum_Iio_of_antitone {a : Fin n → M} {i : Fin n} {p : Finset (Fin n)}
    (antitone : Antitone a) (peqi : #p = i) : (∑ x ∈ p, a x) ≤ (∑ x < i, a x) := by
  let ai := a i
  rw [← Finset.sum_inter_add_sum_sdiff p (Iio i) (a ·),
      ← Finset.sum_inter_add_sum_sdiff (Iio i) p (a ·),
      Finset.inter_comm (Iio i) p]
  apply add_le_add_right
  have hextra_le : ∑ x ∈ p \ Iio i, a x ≤ #(p \ Iio i) • ai := by
    apply Finset.sum_le_card_nsmul
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_Iio, not_lt] at hx
    exact antitone hx.2
  have hmissing_ge : #(Iio i \ p) • ai ≤ ∑ x ∈ Iio i \ p, a x := by
    apply Finset.card_nsmul_le_sum
    intro x hx
    simp only [Finset.mem_sdiff, Finset.mem_Iio] at hx
    exact antitone (le_of_lt hx.1)
  have hsame_count : #(Iio i \ p) = #(p \ Iio i) := by
    rw [Finset.card_sdiff, Finset.card_sdiff, peqi, Fin.card_Iio i, inter_comm]
  rw [hsame_count] at hmissing_ge
  exact hextra_le.trans hmissing_ge

private lemma subset_sum_le_sum_greatest {n} {a : Fin n → M} {i : Fin n} {t : Finset (Fin n)}
    (hs : #t = (i : ℕ)) : (∑ x ∈ t, a x) ≤ (∑ x < i, (a ∘ sortDesc a) x) := by
  let preimg := image (sortDesc a).symm t
  have hcard : #preimg = #t := Finset.card_image_of_injective t (sortDesc a).symm.injective
  let sortA := sortDesc a
  have hinj : Set.InjOn sortA preimg := Set.injOn_of_injective sortA.injective
  have ht_image : t = image sortA preimg := by
    rw [Finset.image_image, Equiv.self_comp_symm, Finset.image_id]
  rw [ht_image, Finset.sum_image hinj]
  exact sum_le_sum_Iio_of_antitone (Tuple.antitone_sortDesc a) (hcard.trans hs)

omit [IsOrderedAddMonoid M] in
private lemma sum_image_sortDesc_Iio {n} {a : Fin n → M} {i : Fin n} {t : Finset (Fin n)}
    (ht : t = (Finset.Iio i).image (sortDesc a)) :
    (∑ x ∈ t, a x) = ∑ x < i, (a ∘ sortDesc a) x := by
  rw [ht]
  simp only [coe_Iio, EmbeddingLike.apply_eq_iff_eq, implies_true, Set.injOn_of_eq_iff_eq,
    sum_image, Function.comp_apply]

/-- The maximal sum over `i`-element subsets is attained by the `i` greatest coordinates: it equals
the sum over the image of `Iio i` under the decreasing sort. -/
private lemma sup'_powersetCard_eq_sum_image_sortDesc {n} (a : Fin n → M) (i : Fin n) :
    (Finset.univ.powersetCard i).sup'
        (Finset.powersetCard_nonempty.mpr
          (by rw [Finset.card_univ, Fintype.card_fin]; exact i.isLt.le))
        (fun s ↦ ∑ idx ∈ s, a idx)
      = ∑ x ∈ (Finset.Iio i).image (sortDesc a), a x := by
  set t₀ := (Finset.Iio i).image (sortDesc a) with ht₀
  have hcard : #t₀ = (i : ℕ) := by
    rw [ht₀, Finset.card_image_of_injective _ (sortDesc a).injective, Fin.card_Iio]
  apply le_antisymm
  · apply Finset.sup'_le
    intro u hu
    have hu_card : #u = (i : ℕ) := (Finset.mem_powersetCard.mp hu).2
    calc ∑ x ∈ u, a x
        ≤ ∑ x < i, (a ∘ sortDesc a) x := subset_sum_le_sum_greatest hu_card
      _ = ∑ x ∈ t₀, a x := (sum_image_sortDesc_Iio ht₀).symm
  · exact Finset.le_sup' (fun s ↦ ∑ idx ∈ s, a idx)
      (Finset.mem_powersetCard.mpr ⟨Finset.subset_univ _, hcard⟩)

omit [IsOrderedAddMonoid M] in
private lemma maxSubsetSum_comp_symm {ι} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (a : ι → M) (i : Fin (Fintype.card ι)) :
    maxSubsetSum i a = (Finset.univ.powersetCard i).sup'
        (Finset.powersetCard_nonempty.mpr
          (by rw [Finset.card_univ, Fintype.card_fin]; exact i.isLt.le))
        (fun s ↦ ∑ idx ∈ s, (a ∘ e.symm) idx) := by
  unfold maxSubsetSum
  exact sup'_powersetCard_comp a e _ _ _

private lemma maxSubsetSum_eq_descPrefixSum_comp_symm {ι} [Fintype ι]
    (i : Fin (Fintype.card ι)) (a : ι → M) (equiv : ι ≃ Fin (Fintype.card ι)) :
    maxSubsetSum i a = descPrefixSum i (a ∘ equiv.symm) := by
  rw [maxSubsetSum_comp_symm equiv a i, sup'_powersetCard_eq_sum_image_sortDesc]
  exact sum_image_sortDesc_Iio rfl

/-- `Majorizes a b` holds iff the two vectors, transported to `Fin (card ι)` along `e`, satisfy the
sorted-prefix-sum relation `MajorizesFin`. -/
lemma majorizes_iff_majorizesFin_comp_symm {ι} [Fintype ι] (e : ι ≃ Fin (Fintype.card ι))
    (a b : ι → M) : Majorizes a b ↔ MajorizesFin (a ∘ e.symm) (b ∘ e.symm) := by
  constructor
  · rintro ⟨hsum, hsums⟩
    refine ⟨by simpa only [Function.comp_apply, Equiv.sum_comp] using hsum, fun i ↦ ?_⟩
    rw [← maxSubsetSum_eq_descPrefixSum_comp_symm i a e,
        ← maxSubsetSum_eq_descPrefixSum_comp_symm i b e]
    exact hsums i
  · rintro ⟨hsum, hsums⟩
    refine ⟨by simpa only [Function.comp_apply, Equiv.sum_comp] using hsum, fun i ↦ ?_⟩
    rw [maxSubsetSum_eq_descPrefixSum_comp_symm i a e,
        maxSubsetSum_eq_descPrefixSum_comp_symm i b e]
    exact hsums i

end Majorization
