/-
Copyright (c) 2026 Vinicius D'Araujo. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Vinicius D'Araujo
-/
module

public import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

import Mathlib.Analysis.MeanInequalities
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.Topology.MetricSpace.Thickening

/-!
# The Brunn-Minkowski and isodiametric inequalities

In this file we prove the **Brunn-Minkowski inequality** for nonempty compact sets in a
finite-dimensional real normed space equipped with an additive Haar measure, and deduce the
**isodiametric inequality** for arbitrary sets.

## Main statements

* `MeasureTheory.Measure.addHaar_rpow_add_le_addHaar_add_rpow`: for nonempty compact sets `A, B`
  in a nontrivial finite-dimensional real normed space `E` with additive Haar measure `μ` and
  `d = Module.finrank ℝ E`,
  `μ A ^ (1 / d : ℝ) + μ B ^ (1 / d : ℝ) ≤ μ (A + B) ^ (1 / d : ℝ)`.
* `MeasureTheory.Measure.pow_addHaar_rpow_add_le_addHaar_add`: the equivalent form
  `(μ A ^ (1 / d : ℝ) + μ B ^ (1 / d : ℝ)) ^ d ≤ μ (A + B)`.
* `MeasureTheory.Measure.addHaar_le_ediam_div_two_pow_mul_ball`: the **isodiametric inequality**,
  stating that for any set `s : Set E`,
  `μ s ≤ (Metric.ediam s / 2) ^ (Module.finrank ℝ E) * μ (Metric.ball 0 1)`.

## Proof overview

We follow the elementary Hadwiger-Ohmann proof of the Brunn-Minkowski inequality:
1. For two single axis-aligned boxes in `Fin d → ℝ`, the inequality reduces to the weighted
   AM-GM inequality (`Real.geom_mean_le_arith_mean_weighted`).
2. For finite lists of pairwise interior-disjoint boxes, we induct on the total number of boxes by
   splitting one family with a coordinate hyperplane separating two boxes and slicing the other
   family in the same volume ratio using the intermediate value theorem.
3. For general nonempty compact sets in `Fin d → ℝ`, we approximate from the outside by finite
   unions of grid cubes of mesh `1 / (n + 1)` and pass to the limit using downward continuity of
   Lebesgue measure on closed thickenings.
4. We transfer the inequality to any finite-dimensional real normed space via a linear equivalence
   and uniqueness of Haar measure.
5. Applying Brunn-Minkowski to `closure s` and `-closure s` gives
   `2 ^ d * μ (closure s) ≤ μ (closure s + (-closure s)) ≤ μ (Metric.closedBall 0 (Metric.diam s))`,
   yielding the isodiametric inequality.

## Tags

Brunn-Minkowski inequality, isodiametric inequality, Haar measure, Lebesgue measure
-/

open MeasureTheory Measure Module Set Filter Topology
open scoped ENNReal NNReal Pointwise

namespace BrunnMinkowski

/-- A non-degenerate axis-aligned closed box `∏ i, [lower i, upper i]` in `Fin d → ℝ`. -/
private structure Box (d : ℕ) where
  lower : Fin d → ℝ
  upper : Fin d → ℝ
  lt : ∀ i, lower i < upper i

namespace Box

variable {d : ℕ}

/-- The closed box as a subset of `Fin d → ℝ`. -/
private def toSet (P : Box d) : Set (Fin d → ℝ) :=
  Icc P.lower P.upper

/-- The open interior of a box as a subset of `Fin d → ℝ`. -/
private def toOpenSet (P : Box d) : Set (Fin d → ℝ) :=
  Set.pi univ fun i => Ioo (P.lower i) (P.upper i)

/-- The `d`-dimensional volume of a box. -/
private def vol (P : Box d) : ℝ :=
  ∏ i, (P.upper i - P.lower i)

private lemma vol_pos (P : Box d) : 0 < P.vol :=
  Finset.prod_pos fun i _ => sub_pos.mpr (P.lt i)

private lemma toOpenSet_subset_toSet (P : Box d) : P.toOpenSet ⊆ P.toSet := fun _ hx =>
  ⟨fun i => (hx i (mem_univ i)).1.le, fun i => (hx i (mem_univ i)).2.le⟩

private lemma isCompact_toSet (P : Box d) : IsCompact P.toSet :=
  isCompact_Icc

private lemma measurableSet_toOpenSet (P : Box d) : MeasurableSet P.toOpenSet :=
  MeasurableSet.univ_pi fun _ => measurableSet_Ioo

private lemma volume_toSet (P : Box d) : volume P.toSet = ENNReal.ofReal P.vol := by
  rw [toSet, Real.volume_Icc_pi, vol, ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact (sub_pos.mpr (P.lt i)).le

private lemma volume_toOpenSet (P : Box d) : volume P.toOpenSet = ENNReal.ofReal P.vol := by
  rw [toOpenSet, Real.volume_pi_Ioo, vol, ENNReal.ofReal_prod_of_nonneg]
  intro i _
  exact (sub_pos.mpr (P.lt i)).le

/-- Two non-degenerate boxes have disjoint interiors if and only if they are separated along some
coordinate axis. -/
private lemma disjoint_toOpenSet_iff (P Q : Box d) :
    Disjoint P.toOpenSet Q.toOpenSet ↔ ∃ i, P.upper i ≤ Q.lower i ∨ Q.upper i ≤ P.lower i := by
  constructor
  · intro h
    by_contra! h'
    let x : Fin d → ℝ := fun i => (max (P.lower i) (Q.lower i) + min (P.upper i) (Q.upper i)) / 2
    have hlt : ∀ i, max (P.lower i) (Q.lower i) < min (P.upper i) (Q.upper i) := fun i => by
      simp only [max_lt_iff, lt_min_iff]
      exact ⟨⟨P.lt i, (h' i).1⟩, ⟨(h' i).2, Q.lt i⟩⟩
    have hxP : x ∈ P.toOpenSet := fun i _ => by
      have hi := hlt i
      dsimp only [x]
      exact ⟨by linarith [le_max_left (P.lower i) (Q.lower i)],
        by linarith [min_le_left (P.upper i) (Q.upper i)]⟩
    have hxQ : x ∈ Q.toOpenSet := fun i _ => by
      have hi := hlt i
      dsimp only [x]
      exact ⟨by linarith [le_max_right (P.lower i) (Q.lower i)],
        by linarith [min_le_right (P.upper i) (Q.upper i)]⟩
    exact Set.disjoint_left.mp h hxP hxQ
  · rintro ⟨i, hi | hi⟩
    · refine Set.disjoint_left.mpr fun x hxP hxQ => ?_
      have h1 := (hxP i (mem_univ i)).2
      have h2 := (hxQ i (mem_univ i)).1
      linarith
    · refine Set.disjoint_left.mpr fun x hxP hxQ => ?_
      have h1 := (hxP i (mem_univ i)).1
      have h2 := (hxQ i (mem_univ i)).2
      linarith

/-- The Minkowski sum of two closed boxes contains the box obtained by adding their bounds. -/
private lemma add_box_subset (P Q : Box d) :
    Icc (P.lower + Q.lower) (P.upper + Q.upper) ⊆ P.toSet + Q.toSet := by
  intro x hx
  have hcoord : ∀ i, ∃ a ∈ Icc (P.lower i) (P.upper i), ∃ b ∈ Icc (Q.lower i) (Q.upper i),
      a + b = x i := fun i => by
    have h1 : P.lower i + Q.lower i ≤ x i := hx.1 i
    have h2 : x i ≤ P.upper i + Q.upper i := hx.2 i
    refine ⟨min (P.upper i) (x i - Q.lower i), ⟨?_, min_le_left _ _⟩,
      x i - min (P.upper i) (x i - Q.lower i), ⟨?_, ?_⟩, add_sub_cancel _ _⟩
    · exact le_min (P.lt i).le (by linarith)
    · linarith [min_le_right (P.upper i) (x i - Q.lower i)]
    · rcases le_total (P.upper i) (x i - Q.lower i) with h | h
      · rw [min_eq_left h]; linarith
      · rw [min_eq_right h]; linarith [Q.lt i]
  choose a ha b hb hab using hcoord
  exact ⟨a, ⟨fun i => (ha i).1, fun i => (ha i).2⟩, b, ⟨fun i => (hb i).1, fun i => (hb i).2⟩,
    funext hab⟩

/-- Left slice of `P` by the half-space `{x | x i ≤ c}`, returning `none` if degenerate. -/
private noncomputable def sliceLeft? (i : Fin d) (c : ℝ) (P : Box d) : Option (Box d) :=
  if h : P.lower i < c then
    some
      { lower := P.lower
        upper := Function.update P.upper i (min (P.upper i) c)
        lt := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [lt_min_iff] using ⟨P.lt j, h⟩
          · simpa [hj] using P.lt j }
  else
    none

/-- Right slice of `P` by the half-space `{x | c ≤ x i}`, returning `none` if degenerate. -/
private noncomputable def sliceRight? (i : Fin d) (c : ℝ) (P : Box d) : Option (Box d) :=
  if h : c < P.upper i then
    some
      { lower := Function.update P.lower i (max (P.lower i) c)
        upper := P.upper
        lt := fun j => by
          by_cases hj : j = i
          · subst hj; simpa [max_lt_iff] using ⟨P.lt j, h⟩
          · simpa [hj] using P.lt j }
  else
    none

private lemma sliceLeft?_toOpenSet_subset {i : Fin d} {c : ℝ} {P Q : Box d}
    (h : P.sliceLeft? i c = some Q) : Q.toOpenSet ⊆ P.toOpenSet := by
  unfold sliceLeft? at h
  split_ifs at h with hlt
  · cases h
    intro x hx j _
    have hj := hx j (mem_univ j)
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hj
      exact ⟨hj.1, hj.2.trans_le (min_le_left _ _)⟩
    · simpa [hji] using hj

private lemma sliceRight?_toOpenSet_subset {i : Fin d} {c : ℝ} {P Q : Box d}
    (h : P.sliceRight? i c = some Q) : Q.toOpenSet ⊆ P.toOpenSet := by
  unfold sliceRight? at h
  split_ifs at h with hlt
  · cases h
    intro x hx j _
    have hj := hx j (mem_univ j)
    by_cases hji : j = i
    · subst hji
      simp only [Function.update_self] at hj
      exact ⟨(le_max_left _ _).trans_lt hj.1, hj.2⟩
    · simpa [hji] using hj

private lemma sliceLeft?_toSet_subset {i : Fin d} {c : ℝ} {P Q : Box d}
    (h : P.sliceLeft? i c = some Q) : Q.toSet ⊆ P.toSet ∩ {x | x i ≤ c} := by
  unfold sliceLeft? at h
  split_ifs at h with hlt
  · cases h
    intro x hx
    refine ⟨⟨hx.1, fun j => ?_⟩, ?_⟩
    · have hj := hx.2 j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj
        exact hj.trans (min_le_left _ _)
      · simpa [hji] using hj
    · have hi := hx.2 i
      simp only [Function.update_self] at hi
      exact hi.trans (min_le_right _ _)

private lemma sliceRight?_toSet_subset {i : Fin d} {c : ℝ} {P Q : Box d}
    (h : P.sliceRight? i c = some Q) : Q.toSet ⊆ P.toSet ∩ {x | c ≤ x i} := by
  unfold sliceRight? at h
  split_ifs at h with hlt
  · cases h
    intro x hx
    refine ⟨⟨fun j => ?_, hx.2⟩, ?_⟩
    · have hj := hx.1 j
      by_cases hji : j = i
      · subst hji
        simp only [Function.update_self] at hj
        exact (le_max_left _ _).trans hj
      · simpa [hji] using hj
    · have hi := hx.1 i
      simp only [Function.update_self] at hi
      exact (le_max_right _ _).trans hi

private lemma sliceLeft?_vol (i : Fin d) (c : ℝ) (P : Box d) :
    (P.sliceLeft? i c).elim 0 vol =
      (min (P.upper i) (max (P.lower i) c) - P.lower i) *
        ∏ j ∈ Finset.univ.erase i, (P.upper j - P.lower j) := by
  unfold sliceLeft?
  split_ifs with h
  · simp only [Option.elim_some, vol]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      max_eq_right h.le]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  · push Not at h
    simp only [Option.elim_none]
    rw [max_eq_left h, min_eq_right (P.lt i).le, sub_self, zero_mul]

private lemma sliceRight?_vol (i : Fin d) (c : ℝ) (P : Box d) :
    (P.sliceRight? i c).elim 0 vol =
      (P.upper i - max (P.lower i) (min (P.upper i) c)) *
        ∏ j ∈ Finset.univ.erase i, (P.upper j - P.lower j) := by
  unfold sliceRight?
  split_ifs with h
  · simp only [Option.elim_some, vol]
    rw [← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i), Function.update_self,
      min_eq_right h.le]
    congr 1
    refine Finset.prod_congr rfl fun j hj => ?_
    simp [Finset.ne_of_mem_erase hj]
  · push Not at h
    simp only [Option.elim_none]
    rw [min_eq_left h, max_eq_right (P.lt i).le, sub_self, zero_mul]

private lemma sliceLeft?_vol_add_sliceRight?_vol (i : Fin d) (c : ℝ) (P : Box d) :
    (P.sliceLeft? i c).elim 0 vol + (P.sliceRight? i c).elim 0 vol = P.vol := by
  rw [sliceLeft?_vol, sliceRight?_vol, ← add_mul, vol,
    ← Finset.mul_prod_erase Finset.univ _ (Finset.mem_univ i)]
  congr 1
  have hlt := P.lt i
  rcases le_total c (P.lower i) with h1 | h1
  · rw [max_eq_left h1, min_eq_right hlt.le, min_eq_right (h1.trans hlt.le), max_eq_left h1]
    ring
  · rcases le_total c (P.upper i) with h2 | h2
    · rw [max_eq_right h1, min_eq_right h2, max_eq_right h1]
      ring
    · rw [max_eq_right h1, min_eq_left h2, max_eq_right hlt.le]
      ring

end Box

section BoxList

variable {d : ℕ}

/-- The union of the closed boxes in a list. -/
private def unionSet (F : List (Box d)) : Set (Fin d → ℝ) :=
  ⋃ P ∈ F, P.toSet

/-- The sum of the volumes of the boxes in a list. -/
private def totalVol (F : List (Box d)) : ℝ :=
  (F.map Box.vol).sum

/-- Pairwise interior-disjointness for a list of boxes. -/
private def IsDisjointList (F : List (Box d)) : Prop :=
  F.Pairwise fun P Q => Disjoint P.toOpenSet Q.toOpenSet

private lemma totalVol_cons (P : Box d) (tl : List (Box d)) :
    totalVol (P :: tl) = P.vol + totalVol tl := by
  simp [totalVol]

private lemma totalVol_nonneg (F : List (Box d)) : 0 ≤ totalVol F :=
  List.sum_nonneg fun _ hx => by
    rcases List.mem_map.mp hx with ⟨P, _, rfl⟩
    exact P.vol_pos.le

private lemma totalVol_pos {F : List (Box d)} (hF : F ≠ []) : 0 < totalVol F := by
  cases F with
  | nil => exact absurd rfl hF
  | cons P tl =>
    rw [totalVol_cons]
    linarith [P.vol_pos, totalVol_nonneg tl]

private lemma isCompact_unionSet (F : List (Box d)) : IsCompact (unionSet F) := by
  induction F with
  | nil => simp [unionSet]
  | cons P tl ih =>
    simpa [unionSet] using P.isCompact_toSet.union ih

private lemma volume_unionSet {F : List (Box d)} (hF : IsDisjointList F) :
    volume (unionSet F) = ENNReal.ofReal (totalVol F) := by
  apply le_antisymm
  · induction F with
    | nil => simp [unionSet, totalVol]
    | cons P tl ih =>
      rw [totalVol_cons, ENNReal.ofReal_add P.vol_pos.le (totalVol_nonneg tl)]
      have hunion : unionSet (P :: tl) = P.toSet ∪ unionSet tl := by
        simp [unionSet]
      rw [hunion]
      refine (measure_union_le _ _).trans ?_
      rw [P.volume_toSet]
      exact add_le_add le_rfl (ih (List.pairwise_cons.mp hF).2)
  · have hsub : (⋃ P ∈ F, P.toOpenSet) ⊆ unionSet F :=
      iUnion₂_mono fun P _ => P.toOpenSet_subset_toSet
    refine le_trans ?_ (measure_mono hsub)
    induction F with
    | nil => simp [totalVol]
    | cons P tl ih =>
      obtain ⟨hP, htl⟩ := List.pairwise_cons.mp hF
      rw [totalVol_cons, ENNReal.ofReal_add P.vol_pos.le (totalVol_nonneg tl)]
      simp only [List.mem_cons, iUnion_iUnion_eq_or_left]
      have hdisj : Disjoint P.toOpenSet (⋃ Q ∈ tl, Q.toOpenSet) := by
        simp only [disjoint_iUnion_right]
        exact fun Q hQ => hP Q hQ
      have hmeas : MeasurableSet (⋃ Q ∈ tl, Q.toOpenSet) :=
        MeasurableSet.biUnion tl.finite_toSet.countable fun Q _ => Q.measurableSet_toOpenSet
      rw [measure_union hdisj hmeas, P.volume_toOpenSet]
      exact add_le_add le_rfl (ih htl (iUnion₂_mono fun Q _ => Q.toOpenSet_subset_toSet))

private noncomputable def sliceLeftList (F : List (Box d)) (i : Fin d) (c : ℝ) : List (Box d) :=
  F.filterMap (Box.sliceLeft? i c)

private noncomputable def sliceRightList (F : List (Box d)) (i : Fin d) (c : ℝ) : List (Box d) :=
  F.filterMap (Box.sliceRight? i c)

private lemma isDisjointList_sliceLeftList {F : List (Box d)} (hF : IsDisjointList F)
    (i : Fin d) (c : ℝ) : IsDisjointList (sliceLeftList F i c) := by
  induction F with
  | nil => simp [sliceLeftList, IsDisjointList]
  | cons P tl ih =>
    obtain ⟨hP, htl⟩ := List.pairwise_cons.mp hF
    unfold sliceLeftList
    rw [List.filterMap_cons]
    cases h : P.sliceLeft? i c with
    | none => exact ih htl
    | some P' =>
      refine List.pairwise_cons.mpr ⟨fun Q' hQ' => ?_, ih htl⟩
      rcases List.mem_filterMap.mp hQ' with ⟨Q, hQ, hQeq⟩
      exact (hP Q hQ).mono (Box.sliceLeft?_toOpenSet_subset h)
        (Box.sliceLeft?_toOpenSet_subset hQeq)

private lemma isDisjointList_sliceRightList {F : List (Box d)} (hF : IsDisjointList F)
    (i : Fin d) (c : ℝ) : IsDisjointList (sliceRightList F i c) := by
  induction F with
  | nil => simp [sliceRightList, IsDisjointList]
  | cons P tl ih =>
    obtain ⟨hP, htl⟩ := List.pairwise_cons.mp hF
    unfold sliceRightList
    rw [List.filterMap_cons]
    cases h : P.sliceRight? i c with
    | none => exact ih htl
    | some P' =>
      refine List.pairwise_cons.mpr ⟨fun Q' hQ' => ?_, ih htl⟩
      rcases List.mem_filterMap.mp hQ' with ⟨Q, hQ, hQeq⟩
      exact (hP Q hQ).mono (Box.sliceRight?_toOpenSet_subset h)
        (Box.sliceRight?_toOpenSet_subset hQeq)

private lemma sliceLeftList_length_le (F : List (Box d)) (i : Fin d) (c : ℝ) :
    (sliceLeftList F i c).length ≤ F.length :=
  List.length_filterMap_le _ _

private lemma sliceRightList_length_le (F : List (Box d)) (i : Fin d) (c : ℝ) :
    (sliceRightList F i c).length ≤ F.length :=
  List.length_filterMap_le _ _

private lemma sliceLeftList_length_lt {F : List (Box d)} {i : Fin d} {c : ℝ}
    {P : Box d} (hP : P ∈ F) (hc : c ≤ P.lower i) :
    (sliceLeftList F i c).length < F.length := by
  induction F with
  | nil => cases hP
  | cons Q tl ih =>
    unfold sliceLeftList
    rw [List.filterMap_cons, List.length_cons]
    rcases List.mem_cons.mp hP with rfl | hPtl
    · have hnone : P.sliceLeft? i c = none := by
        simp [Box.sliceLeft?, not_lt.mpr hc]
      rw [hnone]
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    · cases Q.sliceLeft? i c with
      | none => exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
      | some Q' =>
        rw [List.length_cons]
        exact Nat.succ_lt_succ (ih hPtl)

private lemma sliceRightList_length_lt {F : List (Box d)} {i : Fin d} {c : ℝ}
    {P : Box d} (hP : P ∈ F) (hc : P.upper i ≤ c) :
    (sliceRightList F i c).length < F.length := by
  induction F with
  | nil => cases hP
  | cons Q tl ih =>
    unfold sliceRightList
    rw [List.filterMap_cons, List.length_cons]
    rcases List.mem_cons.mp hP with rfl | hPtl
    · have hnone : P.sliceRight? i c = none := by
        simp [Box.sliceRight?, not_lt.mpr hc]
      rw [hnone]
      exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
    · cases Q.sliceRight? i c with
      | none => exact Nat.lt_succ_of_le (List.length_filterMap_le _ _)
      | some Q' =>
        rw [List.length_cons]
        exact Nat.succ_lt_succ (ih hPtl)

private lemma unionSet_sliceLeftList_subset (F : List (Box d)) (i : Fin d) (c : ℝ) :
    unionSet (sliceLeftList F i c) ⊆ unionSet F ∩ {x | x i ≤ c} := by
  intro x hx
  simp only [unionSet, mem_iUnion] at hx
  rcases hx with ⟨Q, hQ, hxQ⟩
  rcases List.mem_filterMap.mp hQ with ⟨P, hP, hPQ⟩
  have hsub := Box.sliceLeft?_toSet_subset hPQ hxQ
  exact ⟨mem_iUnion₂.mpr ⟨P, hP, hsub.1⟩, hsub.2⟩

private lemma unionSet_sliceRightList_subset (F : List (Box d)) (i : Fin d) (c : ℝ) :
    unionSet (sliceRightList F i c) ⊆ unionSet F ∩ {x | c ≤ x i} := by
  intro x hx
  simp only [unionSet, mem_iUnion] at hx
  rcases hx with ⟨Q, hQ, hxQ⟩
  rcases List.mem_filterMap.mp hQ with ⟨P, hP, hPQ⟩
  have hsub := Box.sliceRight?_toSet_subset hPQ hxQ
  exact ⟨mem_iUnion₂.mpr ⟨P, hP, hsub.1⟩, hsub.2⟩

private lemma totalVol_sliceLeftList_eq (F : List (Box d)) (i : Fin d) (c : ℝ) :
    totalVol (sliceLeftList F i c) = (F.map fun P => (P.sliceLeft? i c).elim 0 Box.vol).sum := by
  induction F with
  | nil => simp [sliceLeftList, totalVol]
  | cons P tl ih =>
    unfold sliceLeftList at ih ⊢
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases h : P.sliceLeft? i c with
    | none => simp [ih]
    | some P' => rw [totalVol_cons, ih]; simp

private lemma totalVol_sliceRightList_eq (F : List (Box d)) (i : Fin d) (c : ℝ) :
    totalVol (sliceRightList F i c) =
      (F.map fun P => (P.sliceRight? i c).elim 0 Box.vol).sum := by
  induction F with
  | nil => simp [sliceRightList, totalVol]
  | cons P tl ih =>
    unfold sliceRightList at ih ⊢
    rw [List.filterMap_cons, List.map_cons, List.sum_cons]
    cases h : P.sliceRight? i c with
    | none => simp [ih]
    | some P' => rw [totalVol_cons, ih]; simp

private lemma totalVol_sliceLeftList_add_sliceRightList (F : List (Box d)) (i : Fin d) (c : ℝ) :
    totalVol (sliceLeftList F i c) + totalVol (sliceRightList F i c) = totalVol F := by
  rw [totalVol_sliceLeftList_eq, totalVol_sliceRightList_eq]
  induction F with
  | nil => simp [totalVol]
  | cons P tl ih =>
    rw [totalVol_cons]
    simp only [List.map_cons, List.sum_cons] at ih ⊢
    linarith [P.sliceLeft?_vol_add_sliceRight?_vol i c]

private lemma continuous_totalVol_sliceLeftList (F : List (Box d)) (i : Fin d) :
    Continuous fun c : ℝ => totalVol (sliceLeftList F i c) := by
  simp_rw [totalVol_sliceLeftList_eq, Box.sliceLeft?_vol]
  induction F with
  | nil => simp only [List.map_nil, List.sum_nil]; exact continuous_const
  | cons P tl ih =>
    simp only [List.map_cons, List.sum_cons]
    refine Continuous.add ?_ ih
    refine Continuous.mul ?_ continuous_const
    exact (continuous_const.min (continuous_const.max continuous_id)).sub continuous_const

private lemma exists_cut_totalVol_sliceLeftList {G : List (Box d)} (i : Fin d)
    {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ totalVol G) :
    ∃ c : ℝ, totalVol (sliceLeftList G i c) = t := by
  have hbounds : ∀ H : List (Box d),
      ∃ a b : ℝ, a ≤ b ∧ (∀ P ∈ H, a ≤ P.lower i) ∧ (∀ P ∈ H, P.upper i ≤ b) := by
    intro H
    induction H with
    | nil => exact ⟨0, 0, le_rfl, by simp, by simp⟩
    | cons P tl ih =>
      rcases ih with ⟨a, b, hab, ha, hb⟩
      refine ⟨min a (P.lower i), max b (P.upper i),
        (min_le_left _ _).trans (hab.trans (le_max_left _ _)), ?_, ?_⟩
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact min_le_right _ _
        · exact (min_le_left _ _).trans (ha Q hQ)
      · intro Q hQ
        rcases List.mem_cons.mp hQ with rfl | hQ
        · exact le_max_right _ _
        · exact (hb Q hQ).trans (le_max_left _ _)
  rcases hbounds G with ⟨a, b, hab, ha, hb⟩
  have hfa : totalVol (sliceLeftList G i a) = 0 := by
    rw [totalVol_sliceLeftList_eq]
    refine List.sum_eq_zero fun x hx => ?_
    rcases List.mem_map.mp hx with ⟨P, hP, rfl⟩
    have hnone : P.sliceLeft? i a = none := by
      simp [Box.sliceLeft?, not_lt.mpr (ha P hP)]
    simp [hnone]
  have hfb : totalVol (sliceLeftList G i b) = totalVol G := by
    have hright : totalVol (sliceRightList G i b) = 0 := by
      rw [totalVol_sliceRightList_eq]
      refine List.sum_eq_zero fun x hx => ?_
      rcases List.mem_map.mp hx with ⟨P, hP, rfl⟩
      have hnone : P.sliceRight? i b = none := by
        simp [Box.sliceRight?, not_lt.mpr (hb P hP)]
      simp [hnone]
    linarith [totalVol_sliceLeftList_add_sliceRightList G i b]
  have hmem : t ∈ Icc (totalVol (sliceLeftList G i a)) (totalVol (sliceLeftList G i b)) := by
    rw [hfa, hfb]
    exact ⟨ht0, ht1⟩
  rcases intermediate_value_Icc hab (continuous_totalVol_sliceLeftList G i).continuousOn hmem with
    ⟨c, _, hc⟩
  exact ⟨c, hc⟩

private lemma volume_hyperplane_eq_zero (i : Fin d) (a : ℝ) :
    volume {x : Fin d → ℝ | x i = a} = 0 := by
  have heq : {x : Fin d → ℝ | x i = a} = Set.pi univ (fun j => if j = i then {a} else univ) := by
    ext x
    simp only [mem_ofPred_eq, mem_univ_pi]
    constructor
    · intro h j
      split_ifs with hj
      · subst hj; exact h
      · trivial
    · intro h
      simpa using h i
  rw [heq, MeasureTheory.volume_pi_pi]
  refine Finset.prod_eq_zero (Finset.mem_univ i) ?_
  simp

private lemma prod_rpow_of_nonneg {ι : Type*} (s : Finset ι) (f : ι → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (r : ℝ) :
    (∏ i ∈ s, f i) ^ r = ∏ i ∈ s, f i ^ r := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha,
      Real.mul_rpow (hf a (Finset.mem_insert_self a s))
        (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi)),
      ih fun i hi => hf i (Finset.mem_insert_of_mem hi)]

/-- Base case of Brunn-Minkowski: a single box plus a single box, proved via weighted AM-GM. -/
private lemma brunnMinkowski_single_box (hd : 0 < d) (P Q : Box d) :
    ENNReal.ofReal ((P.vol ^ (1 / (d : ℝ)) + Q.vol ^ (1 / (d : ℝ))) ^ d) ≤
      volume (P.toSet + Q.toSet) := by
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let u : Fin d → ℝ := fun i => P.upper i - P.lower i
  let v : Fin d → ℝ := fun i => Q.upper i - Q.lower i
  have hu : ∀ i, 0 < u i := fun i => sub_pos.mpr (P.lt i)
  have hv : ∀ i, 0 < v i := fun i => sub_pos.mpr (Q.lt i)
  have huv : ∀ i, 0 < u i + v i := fun i => add_pos (hu i) (hv i)
  have hprod_pos : 0 < ∏ i, (u i + v i) := Finset.prod_pos fun i _ => huv i
  have hvol_le : ENNReal.ofReal (∏ i, (u i + v i)) ≤ volume (P.toSet + Q.toSet) := by
    have hsub := Box.add_box_subset P Q
    refine le_trans ?_ (measure_mono hsub)
    rw [Real.volume_Icc_pi, ENNReal.ofReal_prod_of_nonneg (fun i _ => (huv i).le)]
    refine le_of_eq (Finset.prod_congr rfl fun i _ => ?_)
    simp only [Pi.add_apply, u, v]
    have : P.upper i + Q.upper i - (P.lower i + Q.lower i) =
        (P.upper i - P.lower i) + (Q.upper i - Q.lower i) := by ring
    rw [this]
  refine le_trans ?_ hvol_le
  apply ENNReal.ofReal_le_ofReal
  have hw_nonneg : ∀ i ∈ (Finset.univ : Finset (Fin d)), (0 : ℝ) ≤ 1 / (d : ℝ) :=
    fun _ _ => by positivity
  have hw_sum : ∑ _i : Fin d, (1 / (d : ℝ)) = 1 := by
    simp [hd_pos.ne']
  have ham1 := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => 1 / (d : ℝ)) (fun i => u i / (u i + v i)) hw_nonneg hw_sum
    (fun i _ => div_nonneg (hu i).le (huv i).le)
  have ham2 := Real.geom_mean_le_arith_mean_weighted Finset.univ
    (fun _ => 1 / (d : ℝ)) (fun i => v i / (u i + v i)) hw_nonneg hw_sum
    (fun i _ => div_nonneg (hv i).le (huv i).le)
  have hsum :
      (∑ i : Fin d, 1 / (d : ℝ) * (u i / (u i + v i))) +
        (∑ i : Fin d, 1 / (d : ℝ) * (v i / (u i + v i))) = 1 := by
    rw [← Finset.sum_add_distrib]
    have hterm : ∀ i : Fin d,
        1 / (d : ℝ) * (u i / (u i + v i)) + 1 / (d : ℝ) * (v i / (u i + v i)) = 1 / (d : ℝ) := by
      intro i
      rw [← mul_add, ← add_div, div_self (huv i).ne', mul_one]
    simp_rw [hterm]
    exact hw_sum
  have hprod1 : ∏ i : Fin d, (u i / (u i + v i)) ^ (1 / (d : ℝ)) =
      P.vol ^ (1 / (d : ℝ)) / (∏ i, (u i + v i)) ^ (1 / (d : ℝ)) := by
    rw [← prod_rpow_of_nonneg _ _ (fun i _ => div_nonneg (hu i).le (huv i).le),
      Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun i _ => (hu i).le)
        hprod_pos.le]
    rfl
  have hprod2 : ∏ i : Fin d, (v i / (u i + v i)) ^ (1 / (d : ℝ)) =
      Q.vol ^ (1 / (d : ℝ)) / (∏ i, (u i + v i)) ^ (1 / (d : ℝ)) := by
    rw [← prod_rpow_of_nonneg _ _ (fun i _ => div_nonneg (hv i).le (huv i).le),
      Finset.prod_div_distrib, Real.div_rpow (Finset.prod_nonneg fun i _ => (hv i).le)
        hprod_pos.le]
    rfl
  have hroot : P.vol ^ (1 / (d : ℝ)) + Q.vol ^ (1 / (d : ℝ)) ≤
      (∏ i, (u i + v i)) ^ (1 / (d : ℝ)) := by
    have hle1 : P.vol ^ (1 / (d : ℝ)) / (∏ i, (u i + v i)) ^ (1 / (d : ℝ)) +
        Q.vol ^ (1 / (d : ℝ)) / (∏ i, (u i + v i)) ^ (1 / (d : ℝ)) ≤ 1 := by
      rw [← hprod1, ← hprod2]
      linarith
    rw [← add_div, div_le_one (Real.rpow_pos_of_pos hprod_pos _)] at hle1
    exact hle1
  have hnonneg : 0 ≤ P.vol ^ (1 / (d : ℝ)) + Q.vol ^ (1 / (d : ℝ)) :=
    add_nonneg (Real.rpow_nonneg P.vol_pos.le _) (Real.rpow_nonneg Q.vol_pos.le _)
  calc
    (P.vol ^ (1 / (d : ℝ)) + Q.vol ^ (1 / (d : ℝ))) ^ d
        ≤ ((∏ i, (u i + v i)) ^ (1 / (d : ℝ))) ^ d := pow_le_pow_left₀ hnonneg hroot d
    _ = ∏ i, (u i + v i) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hprod_pos.le, one_div_mul_cancel hd_pos.ne',
        Real.rpow_one]

/-- Brunn-Minkowski inequality for finite lists of pairwise interior-disjoint boxes in `Fin d → ℝ`,
proved by strong induction on the total number of boxes (Hadwiger-Ohmann). -/
private lemma brunnMinkowski_boxList (hd : 0 < d) :
    ∀ n : ℕ, ∀ F G : List (Box d), F.length + G.length = n →
      F ≠ [] → G ≠ [] → IsDisjointList F → IsDisjointList G →
      ENNReal.ofReal ((totalVol F ^ (1 / (d : ℝ)) + totalVol G ^ (1 / (d : ℝ))) ^ d) ≤
        volume (unionSet F + unionSet G) := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro F G hlen hFne hGne hFdisj hGdisj
    have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
    have step : ∀ (A B : List (Box d)), A.length + B.length = n →
        2 ≤ A.length → B ≠ [] → IsDisjointList A → IsDisjointList B →
        ENNReal.ofReal ((totalVol A ^ (1 / (d : ℝ)) + totalVol B ^ (1 / (d : ℝ))) ^ d) ≤
          volume (unionSet A + unionSet B) := by
      intro A B hABlen hA2 hBne hAdisj hBdisj
      match A, hA2, hAdisj with
      | P₁ :: P₂ :: tl, _, hAdisj =>
        have h12 : Disjoint P₁.toOpenSet P₂.toOpenSet :=
          (List.pairwise_cons.mp hAdisj).1 P₂ (List.mem_cons_self ..)
        obtain ⟨i, hi⟩ := (Box.disjoint_toOpenSet_iff P₁ P₂).mp h12
        have hsep : ∃ Q₁ ∈ P₁ :: P₂ :: tl, ∃ Q₂ ∈ P₁ :: P₂ :: tl, Q₁.upper i ≤ Q₂.lower i := by
          rcases hi with h | h
          · exact ⟨P₁, by simp, P₂, by simp, h⟩
          · exact ⟨P₂, by simp, P₁, by simp, h⟩
        rcases hsep with ⟨Q₁, hQ₁, Q₂, hQ₂, hQ₁₂⟩
        let A : List (Box d) := P₁ :: P₂ :: tl
        let c : ℝ := Q₁.upper i
        let A_l := sliceLeftList A i c
        let A_r := sliceRightList A i c
        have hA_l_lt : A_l.length < A.length := sliceLeftList_length_lt hQ₂ hQ₁₂
        have hA_r_lt : A_r.length < A.length := sliceRightList_length_lt hQ₁ le_rfl
        have hA_l_ne : A_l ≠ [] := by
          intro hempty
          have hmem : Q₁.sliceLeft? i c = some Q₁ := by
            simp only [Box.sliceLeft?, Q₁.lt i, ↓reduceDIte, c, min_self, Option.some.injEq]
            cases Q₁
            simp [Function.update_eq_self]
          have : Q₁ ∈ A_l := List.mem_filterMap.mpr ⟨Q₁, hQ₁, hmem⟩
          simp [hempty] at this
        have hA_r_ne : A_r ≠ [] := by
          intro hempty
          have hlt : c < Q₂.upper i := hQ₁₂.trans_lt (Q₂.lt i)
          have hsome : (Q₂.sliceRight? i c).isSome := by
            simp [Box.sliceRight?, hlt]
          rcases Option.isSome_iff_exists.mp hsome with ⟨Q₂', hmem⟩
          have : Q₂' ∈ A_r := List.mem_filterMap.mpr ⟨Q₂, hQ₂, hmem⟩
          simp [hempty] at this
        have hvolA_pos : 0 < totalVol A := totalVol_pos (by simp [A])
        have hvolB_pos : 0 < totalVol B := totalVol_pos hBne
        have hvolA_l_pos : 0 < totalVol A_l := totalVol_pos hA_l_ne
        have hvolA_r_pos : 0 < totalVol A_r := totalVol_pos hA_r_ne
        have hvolA_sum : totalVol A_l + totalVol A_r = totalVol A :=
          totalVol_sliceLeftList_add_sliceRightList A i c
        let lam : ℝ := totalVol A_l / totalVol A
        have hlam_pos : 0 < lam := div_pos hvolA_l_pos hvolA_pos
        have hlam_lt_one : lam < 1 := by
          rw [div_lt_one hvolA_pos]
          linarith
        have h1mlam_pos : 0 < 1 - lam := sub_pos.mpr hlam_lt_one
        have hA_l_eq : totalVol A_l = lam * totalVol A := by
          simp [lam, div_mul_cancel₀ _ hvolA_pos.ne']
        have hA_r_eq : totalVol A_r = (1 - lam) * totalVol A := by
          linarith
        obtain ⟨c', hc'⟩ := exists_cut_totalVol_sliceLeftList (G := B) i
          (mul_nonneg hlam_pos.le hvolB_pos.le) (by nlinarith)
        let B_l := sliceLeftList B i c'
        let B_r := sliceRightList B i c'
        have hB_l_eq : totalVol B_l = lam * totalVol B := hc'
        have hB_r_eq : totalVol B_r = (1 - lam) * totalVol B := by
          have hsum := totalVol_sliceLeftList_add_sliceRightList B i c'
          linarith
        have hB_l_ne : B_l ≠ [] := by
          intro h
          have : totalVol B_l = 0 := by simp [h, totalVol]
          linarith [mul_pos hlam_pos hvolB_pos]
        have hB_r_ne : B_r ≠ [] := by
          intro h
          have : totalVol B_r = 0 := by simp [h, totalVol]
          linarith [mul_pos h1mlam_pos hvolB_pos]
        have hIH_l := ih (A_l.length + B_l.length)
          (by linarith [sliceLeftList_length_le B i c'])
          A_l B_l rfl hA_l_ne hB_l_ne
          (isDisjointList_sliceLeftList hAdisj i c)
          (isDisjointList_sliceLeftList hBdisj i c')
        have hIH_r := ih (A_r.length + B_r.length)
          (by linarith [sliceRightList_length_le B i c'])
          A_r B_r rfl hA_r_ne hB_r_ne
          (isDisjointList_sliceRightList hAdisj i c)
          (isDisjointList_sliceRightList hBdisj i c')
        let U_l := unionSet A_l + unionSet B_l
        let U_r := unionSet A_r + unionSet B_r
        have hU_l_sub : U_l ⊆ unionSet A + unionSet B :=
          add_subset_add
            ((unionSet_sliceLeftList_subset A i c).trans inter_subset_left)
            ((unionSet_sliceLeftList_subset B i c').trans inter_subset_left)
        have hU_r_sub : U_r ⊆ unionSet A + unionSet B :=
          add_subset_add
            ((unionSet_sliceRightList_subset A i c).trans inter_subset_left)
            ((unionSet_sliceRightList_subset B i c').trans inter_subset_left)
        have hU_inter : U_l ∩ U_r ⊆ {x : Fin d → ℝ | x i = c + c'} := by
          rintro x ⟨⟨a₁, ha₁, b₁, hb₁, rfl⟩, ⟨a₂, ha₂, b₂, hb₂, heq⟩⟩
          have h1 : a₁ i ≤ c := (unionSet_sliceLeftList_subset A i c ha₁).2
          have h2 : b₁ i ≤ c' := (unionSet_sliceLeftList_subset B i c' hb₁).2
          have h3 : c ≤ a₂ i := (unionSet_sliceRightList_subset A i c ha₂).2
          have h4 : c' ≤ b₂ i := (unionSet_sliceRightList_subset B i c' hb₂).2
          have h5 : a₂ i + b₂ i = a₁ i + b₁ i := congrFun heq i
          simp only [mem_ofPred_eq, Pi.add_apply]
          linarith
        have hU_aedisj : AEDisjoint volume U_l U_r :=
          measure_mono_null hU_inter (volume_hyperplane_eq_zero i (c + c'))
        have hU_r_meas : NullMeasurableSet U_r volume :=
          ((isCompact_unionSet A_r).add
            (isCompact_unionSet B_r)).isClosed.measurableSet.nullMeasurableSet
        have hvol_union : volume U_l + volume U_r ≤ volume (unionSet A + unionSet B) := by
          rw [← measure_union₀ hU_r_meas hU_aedisj]
          exact measure_mono (union_subset hU_l_sub hU_r_sub)
        have hscale : ∀ (t : ℝ), 0 ≤ t →
            ((t * totalVol A) ^ (1 / (d : ℝ)) + (t * totalVol B) ^ (1 / (d : ℝ))) ^ d =
              t * (totalVol A ^ (1 / (d : ℝ)) + totalVol B ^ (1 / (d : ℝ))) ^ d := by
          intro t ht
          rw [Real.mul_rpow ht hvolA_pos.le, Real.mul_rpow ht hvolB_pos.le, ← mul_add, mul_pow,
            ← Real.rpow_natCast (t ^ (1 / (d : ℝ))) d, ← Real.rpow_mul ht,
            one_div_mul_cancel hd_pos.ne', Real.rpow_one]
        have hsum_eq :
            ((totalVol A_l ^ (1 / (d : ℝ)) + totalVol B_l ^ (1 / (d : ℝ))) ^ d) +
              ((totalVol A_r ^ (1 / (d : ℝ)) + totalVol B_r ^ (1 / (d : ℝ))) ^ d) =
              (totalVol A ^ (1 / (d : ℝ)) + totalVol B ^ (1 / (d : ℝ))) ^ d := by
          rw [hA_l_eq, hB_l_eq, hA_r_eq, hB_r_eq, hscale lam hlam_pos.le,
            hscale (1 - lam) h1mlam_pos.le]
          ring
        have hnn_l : 0 ≤ (totalVol A_l ^ (1 / (d : ℝ)) + totalVol B_l ^ (1 / (d : ℝ))) ^ d :=
          pow_nonneg (add_nonneg (Real.rpow_nonneg hvolA_l_pos.le _)
            (Real.rpow_nonneg (totalVol_nonneg B_l) _)) d
        have hnn_r : 0 ≤ (totalVol A_r ^ (1 / (d : ℝ)) + totalVol B_r ^ (1 / (d : ℝ))) ^ d :=
          pow_nonneg (add_nonneg (Real.rpow_nonneg hvolA_r_pos.le _)
            (Real.rpow_nonneg (totalVol_nonneg B_r) _)) d
        calc
          ENNReal.ofReal ((totalVol A ^ (1 / (d : ℝ)) + totalVol B ^ (1 / (d : ℝ))) ^ d)
              = ENNReal.ofReal ((totalVol A_l ^ (1 / (d : ℝ)) +
                  totalVol B_l ^ (1 / (d : ℝ))) ^ d) +
                ENNReal.ofReal ((totalVol A_r ^ (1 / (d : ℝ)) +
                  totalVol B_r ^ (1 / (d : ℝ))) ^ d) := by
                rw [← ENNReal.ofReal_add hnn_l hnn_r, hsum_eq]
          _ ≤ volume U_l + volume U_r := add_le_add hIH_l hIH_r
          _ ≤ volume (unionSet A + unionSet B) := hvol_union
    by_cases hF2 : 2 ≤ F.length
    · exact step F G hlen hF2 hGne hFdisj hGdisj
    · by_cases hG2 : 2 ≤ G.length
      · have := step G F (by omega) hG2 hFne hGdisj hFdisj
        rwa [add_comm (totalVol G ^ _), add_comm (unionSet G)] at this
      · match F, G with
        | [P], [Q] =>
          simpa [unionSet, totalVol] using brunnMinkowski_single_box hd P Q
        | [], _ => exact absurd rfl hFne
        | _, [] => exact absurd rfl hGne
        | _ :: _ :: _, _ => exact absurd (Nat.le_add_left 2 _) hF2
        | _, _ :: _ :: _ => exact absurd (Nat.le_add_left 2 _) hG2

end BoxList

section CompactPi

variable {d : ℕ}

/-- The closed grid cube `∏ i, [z i / (n + 1), (z i + 1) / (n + 1)]`. -/
private noncomputable def gridBox (n : ℕ) (z : Fin d → ℤ) : Box d where
  lower i := (z i : ℝ) / (n + 1 : ℕ)
  upper i := ((z i : ℝ) + 1) / (n + 1 : ℕ)
  lt i := by
    have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
    exact div_lt_div_of_pos_right (by linarith) hn

private lemma gridBox_disjoint {n : ℕ} {z₁ z₂ : Fin d → ℤ} (hne : z₁ ≠ z₂) :
    Disjoint (gridBox n z₁).toOpenSet (gridBox n z₂).toOpenSet := by
  rw [Box.disjoint_toOpenSet_iff]
  have hne' : ∃ i, z₁ i ≠ z₂ i := by
    by_contra! h
    exact hne (funext h)
  rcases hne' with ⟨i, hi⟩
  have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  refine ⟨i, ?_⟩
  rcases lt_or_gt_of_ne hi with hlt | hgt
  · left
    have : (z₁ i : ℝ) + 1 ≤ (z₂ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hlt
    exact div_le_div_of_nonneg_right this hn.le
  · right
    have : (z₂ i : ℝ) + 1 ≤ (z₁ i : ℝ) := by exact_mod_cast Int.add_one_le_iff.mpr hgt
    exact div_le_div_of_nonneg_right this hn.le

/-- Any nonempty compact set in `Fin d → ℝ` can be covered by a nonempty finite list of pairwise
interior-disjoint boxes all within distance `1 / (n + 1)` of the set. -/
private lemma exists_grid_cover {K : Set (Fin d → ℝ)} (hK : IsCompact K) (hKne : K.Nonempty)
    (n : ℕ) :
    ∃ F : List (Box d), F ≠ [] ∧ IsDisjointList F ∧ K ⊆ unionSet F ∧
      ∀ x ∈ unionSet F, ∃ y ∈ K, dist x y ≤ 1 / (n + 1 : ℝ) := by
  classical
  have hn : (0 : ℝ) < (n + 1 : ℕ) := Nat.cast_pos.mpr (Nat.succ_pos n)
  obtain ⟨R, hR⟩ := hK.isBounded.subset_closedBall (0 : Fin d → ℝ)
  let M : ℤ := ⌈(|R| + 1) * (n + 1 : ℕ)⌉ + 1
  let allGrid : Finset (Fin d → ℤ) := Fintype.piFinset fun _ => Finset.Icc (-M) M
  let S : Finset (Fin d → ℤ) := allGrid.filter fun z => ((gridBox n z).toSet ∩ K).Nonempty
  let F : List (Box d) := S.toList.map (gridBox n)
  have hcover : K ⊆ unionSet F := by
    intro x hx
    let z : Fin d → ℤ := fun i => ⌊x i * (n + 1 : ℕ)⌋
    have hxz : x ∈ (gridBox n z).toSet := by
      refine ⟨fun i => ?_, fun i => ?_⟩
      · simp only [gridBox, z]
        rw [div_le_iff₀ hn]
        exact Int.floor_le _
      · simp only [gridBox, z]
        rw [le_div_iff₀ hn]
        exact (Int.lt_floor_add_one _).le
    have hz_all : z ∈ allGrid := by
      rw [Fintype.mem_piFinset]
      intro i
      rw [Finset.mem_Icc]
      have hxR : |x i| ≤ |R| := by
        have h1 : ‖x‖ ≤ R := by simpa [mem_closedBall_zero_iff] using hR hx
        exact ((norm_le_pi_norm x i).trans h1).trans (le_abs_self R)
      have hprod : |x i * (n + 1 : ℕ)| ≤ (|R| + 1) * (n + 1 : ℕ) := by
        rw [abs_mul, abs_of_pos hn]
        nlinarith
      have hceil : (|R| + 1) * (n + 1 : ℕ) ≤ (⌈(|R| + 1) * (n + 1 : ℕ)⌉ : ℝ) := Int.le_ceil _
      have hupper : z i ≤ M := by
        have h1 : (z i : ℝ) ≤ x i * (n + 1 : ℕ) := Int.floor_le _
        have h2 : x i * (n + 1 : ℕ) ≤ |x i * (n + 1 : ℕ)| := le_abs_self _
        have h3 : (z i : ℝ) ≤ (M : ℝ) := by
          simp only [M, Int.cast_add, Int.cast_one]
          linarith
        exact_mod_cast h3
      have hlower : -M ≤ z i := by
        have h1 : x i * (n + 1 : ℕ) - 1 < (z i : ℝ) := Int.sub_one_lt_floor _
        have h2 : -|x i * (n + 1 : ℕ)| ≤ x i * (n + 1 : ℕ) := neg_abs_le _
        have h3 : (-M : ℝ) ≤ (z i : ℝ) := by
          simp only [M, Int.cast_add, Int.cast_one]
          linarith
        exact_mod_cast h3
      exact ⟨hlower, hupper⟩
    have hzS : z ∈ S := Finset.mem_filter.mpr ⟨hz_all, ⟨x, hxz, hx⟩⟩
    exact mem_iUnion₂.mpr ⟨gridBox n z, List.mem_map.mpr ⟨z, Finset.mem_toList.mpr hzS, rfl⟩, hxz⟩
  have hFne : F ≠ [] := by
    rcases hKne with ⟨x, hx⟩
    intro hempty
    have := hcover hx
    simp [unionSet, hempty] at this
  have hFdisj : IsDisjointList F := by
    unfold IsDisjointList F
    rw [List.pairwise_map]
    exact S.nodup_toList.imp fun hne => gridBox_disjoint hne
  refine ⟨F, hFne, hFdisj, hcover, fun x hx => ?_⟩
  rcases mem_iUnion₂.mp hx with ⟨P, hP, hxP⟩
  rcases List.mem_map.mp hP with ⟨z, hz, rfl⟩
  rcases (Finset.mem_filter.mp (Finset.mem_toList.mp hz)).2 with ⟨y, hyz, hyK⟩
  refine ⟨y, hyK, ?_⟩
  rw [dist_pi_le_iff (by positivity)]
  intro i
  rw [Real.dist_eq, abs_le]
  have hx1 : (z i : ℝ) / (n + 1 : ℕ) ≤ x i := hxP.1 i
  have hx2 : x i ≤ ((z i : ℝ) + 1) / (n + 1 : ℕ) := hxP.2 i
  have hy1 : (z i : ℝ) / (n + 1 : ℕ) ≤ y i := hyz.1 i
  have hy2 : y i ≤ ((z i : ℝ) + 1) / (n + 1 : ℕ) := hyz.2 i
  have hdiff : ((z i : ℝ) + 1) / (n + 1 : ℕ) - (z i : ℝ) / (n + 1 : ℕ) = 1 / (n + 1 : ℝ) := by
    push_cast; ring
  constructor <;> linarith

/-- Brunn-Minkowski inequality for nonempty compact sets in `Fin d → ℝ`. -/
private lemma brunnMinkowski_isCompact_pi (hd : 0 < d) {A B : Set (Fin d → ℝ)}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (volume A ^ (1 / (d : ℝ)) + volume B ^ (1 / (d : ℝ))) ^ d ≤ volume (A + B) := by
  let t : ℕ → Set (Fin d → ℝ) := fun n => Metric.cthickening (2 / (n + 1 : ℝ)) (A + B)
  have ht_meas : ∀ n, NullMeasurableSet (t n) volume := fun n =>
    Metric.isClosed_cthickening.measurableSet.nullMeasurableSet
  have ht_anti : Antitone t := fun m n hmn =>
    Metric.cthickening_mono (by gcongr) (A + B)
  have ht_fin : ∃ n, volume (t n) ≠ ⊤ :=
    ⟨0, ((hA.add hB).isBounded.cthickening.measure_lt_top).ne⟩
  have ht_iInter : ⋂ n, t n = A + B := by
    apply subset_antisymm
    · intro x hx
      have hinf : Metric.infEDist x (A + B) = 0 := by
        apply le_antisymm _ bot_le
        refine le_of_forall_pos_le_add fun ε hε => ?_
        rw [bot_eq_zero, zero_add]
        by_cases htop : ε = ⊤
        · simp [htop]
        · have hε_pos : 0 < ε.toReal := ENNReal.toReal_pos hε.ne' htop
          obtain ⟨n, hn⟩ := exists_nat_gt (2 / ε.toReal)
          have hmem : x ∈ t n := mem_iInter.mp hx n
          rw [Metric.mem_cthickening_iff] at hmem
          refine hmem.trans ?_
          rw [← ENNReal.ofReal_toReal htop]
          apply ENNReal.ofReal_le_ofReal
          have hn1 : (0 : ℝ) < n + 1 := by positivity
          rw [div_le_iff₀ hn1]
          have hmul : 2 < n * ε.toReal := (div_lt_iff₀ hε_pos).mp hn
          nlinarith
      rw [← (hA.add hB).isClosed.closure_eq]
      exact Metric.mem_closure_iff_infEDist_zero.mpr hinf
    · exact subset_iInter fun _ => Metric.self_subset_cthickening (A + B)
  have ht_tendsto : Tendsto (fun n => volume (t n)) atTop (𝓝 (volume (A + B))) := by
    rw [← ht_iInter]
    exact tendsto_measure_iInter_atTop ht_meas ht_anti ht_fin
  refine ge_of_tendsto ht_tendsto (Eventually.of_forall fun n => ?_)
  obtain ⟨F, hFne, hFdisj, hAF, hFdist⟩ := exists_grid_cover hA hAne n
  obtain ⟨G, hGne, hGdisj, hBG, hGdist⟩ := exists_grid_cover hB hBne n
  have hFG_sub : unionSet F + unionSet G ⊆ t n := by
    rintro x ⟨a, ha, b, hb, rfl⟩
    obtain ⟨a', ha', hda⟩ := hFdist a ha
    obtain ⟨b', hb', hdb⟩ := hGdist b hb
    rw [Metric.mem_cthickening_iff]
    calc
      Metric.infEDist (a + b) (A + B)
          ≤ edist (a + b) (a' + b') := Metric.infEDist_le_edist_of_mem (add_mem_add ha' hb')
      _ = ENNReal.ofReal (dist (a + b) (a' + b')) := edist_dist _ _
      _ ≤ ENNReal.ofReal (2 / (n + 1 : ℝ)) := by
        apply ENNReal.ofReal_le_ofReal
        have htri : dist (a + b) (a' + b') ≤ dist a a' + dist b b' := dist_add_add_le a b a' b'
        have htwo : 1 / (n + 1 : ℝ) + 1 / (n + 1 : ℝ) = 2 / (n + 1 : ℝ) := by ring
        linarith
  have hA_le : volume A ≤ ENNReal.ofReal (totalVol F) := by
    rw [← volume_unionSet hFdisj]
    exact measure_mono hAF
  have hB_le : volume B ≤ ENNReal.ofReal (totalVol G) := by
    rw [← volume_unionSet hGdisj]
    exact measure_mono hBG
  have hvolF_nn : 0 ≤ totalVol F := totalVol_nonneg F
  have hvolG_nn : 0 ≤ totalVol G := totalVol_nonneg G
  have hrpow_nn : 0 ≤ 1 / (d : ℝ) := by positivity
  calc
    (volume A ^ (1 / (d : ℝ)) + volume B ^ (1 / (d : ℝ))) ^ d
        ≤ (ENNReal.ofReal (totalVol F) ^ (1 / (d : ℝ)) +
            ENNReal.ofReal (totalVol G) ^ (1 / (d : ℝ))) ^ d := by
          gcongr
    _ = ENNReal.ofReal ((totalVol F ^ (1 / (d : ℝ)) + totalVol G ^ (1 / (d : ℝ))) ^ d) := by
          rw [ENNReal.ofReal_pow (add_nonneg (Real.rpow_nonneg hvolF_nn _)
            (Real.rpow_nonneg hvolG_nn _)),
            ENNReal.ofReal_add (Real.rpow_nonneg hvolF_nn _) (Real.rpow_nonneg hvolG_nn _),
            ENNReal.ofReal_rpow_of_nonneg hvolF_nn hrpow_nn,
            ENNReal.ofReal_rpow_of_nonneg hvolG_nn hrpow_nn]
    _ ≤ volume (unionSet F + unionSet G) :=
          brunnMinkowski_boxList hd (F.length + G.length) F G rfl hFne hGne hFdisj hGdisj
    _ ≤ volume (t n) := measure_mono hFG_sub

end CompactPi

end BrunnMinkowski

namespace MeasureTheory.Measure

public section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [μ.IsAddHaarMeasure]

/-- **Brunn-Minkowski inequality** (power form): for nonempty compact sets `A, B` in a nontrivial
finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`,
`(μ A ^ (1 / d) + μ B ^ (1 / d)) ^ d ≤ μ (A + B)` where `d = Module.finrank ℝ E`. -/
theorem pow_addHaar_rpow_add_le_addHaar_add [Nontrivial E] {A B : Set E}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    (μ A ^ (1 / (finrank ℝ E : ℝ)) + μ B ^ (1 / (finrank ℝ E : ℝ))) ^ finrank ℝ E ≤
      μ (A + B) := by
  let d := finrank ℝ E
  have hd : 0 < d := finrank_pos
  have hd_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd
  let e : E ≃L[ℝ] (Fin d → ℝ) := ContinuousLinearEquiv.ofFinrankEq (by simp [d])
  have hmap : (μ.map e).IsAddHaarMeasure :=
    (e : E ≃+ (Fin d → ℝ)).isAddHaarMeasure_map μ e.continuous e.symm.continuous
  let c : ℝ≥0 := addHaarScalarFactor (μ.map e) volume
  have hμmap : μ.map e = c • volume := isAddLeftInvariant_eq_smul (μ.map e) volume
  have hmeasure : ∀ S : Set E, IsCompact S → μ S = (c : ℝ≥0∞) * volume (e '' S) := by
    intro S hS
    have h1 : μ S = (μ.map e) (e '' S) := by
      rw [Measure.map_apply e.continuous.measurable (hS.image e.continuous).isClosed.measurableSet,
        Set.preimage_image_eq _ e.injective]
    rw [h1, hμmap, smul_apply, ENNReal.smul_def, smul_eq_mul]
  have heAB : e '' (A + B) = e '' A + e '' B := Set.image_add e.toAddHom
  rw [hmeasure A hA, hmeasure B hB, hmeasure (A + B) (hA.add hB), heAB,
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ENNReal.mul_rpow_of_nonneg _ _ (by positivity),
    ← mul_add, mul_pow, ← ENNReal.rpow_natCast ((c : ℝ≥0∞) ^ (1 / (d : ℝ))) d,
    ← ENNReal.rpow_mul, one_div_mul_cancel hd_pos.ne', ENNReal.rpow_one]
  gcongr
  exact BrunnMinkowski.brunnMinkowski_isCompact_pi hd (hA.image e.continuous)
    (hB.image e.continuous) (hAne.image e) (hBne.image e)

/-- **Brunn-Minkowski inequality**: for nonempty compact sets `A, B` in a nontrivial
finite-dimensional real normed space `E` equipped with an additive Haar measure `μ`,
`μ A ^ (1 / d) + μ B ^ (1 / d) ≤ μ (A + B) ^ (1 / d)` where `d = Module.finrank ℝ E`. -/
theorem addHaar_rpow_add_le_addHaar_add_rpow [Nontrivial E] {A B : Set E}
    (hA : IsCompact A) (hB : IsCompact B) (hAne : A.Nonempty) (hBne : B.Nonempty) :
    μ A ^ (1 / (finrank ℝ E : ℝ)) + μ B ^ (1 / (finrank ℝ E : ℝ)) ≤
      μ (A + B) ^ (1 / (finrank ℝ E : ℝ)) := by
  have hd_pos : (0 : ℝ) < finrank ℝ E := Nat.cast_pos.mpr finrank_pos
  have h := pow_addHaar_rpow_add_le_addHaar_add μ hA hB hAne hBne
  calc
    μ A ^ (1 / (finrank ℝ E : ℝ)) + μ B ^ (1 / (finrank ℝ E : ℝ))
        = ((μ A ^ (1 / (finrank ℝ E : ℝ)) + μ B ^ (1 / (finrank ℝ E : ℝ))) ^
            finrank ℝ E) ^ (1 / (finrank ℝ E : ℝ)) := by
          rw [← ENNReal.rpow_natCast, ← ENNReal.rpow_mul, mul_one_div_cancel hd_pos.ne',
            ENNReal.rpow_one]
    _ ≤ μ (A + B) ^ (1 / (finrank ℝ E : ℝ)) :=
          ENNReal.rpow_le_rpow h (by positivity)

/-- **Isodiametric inequality**: for any set `s` in a finite-dimensional real normed space `E`
equipped with an additive Haar measure `μ`,
`μ s ≤ (Metric.ediam s / 2) ^ (Module.finrank ℝ E) * μ (Metric.ball 0 1)`. -/
theorem addHaar_le_ediam_div_two_pow_mul_ball (s : Set E) :
    μ s ≤ (Metric.ediam s / 2) ^ finrank ℝ E * μ (Metric.ball 0 1) := by
  rcases s.eq_empty_or_nonempty with rfl | hsne
  · simp
  by_cases hdim : finrank ℝ E = 0
  · have : Subsingleton E := finrank_zero_iff.mp hdim
    have hball : Metric.ball (0 : E) 1 = univ :=
      Set.eq_univ_of_forall fun x => by simp [Subsingleton.elim x 0]
    simp only [hdim, pow_zero, one_mul, hball]
    exact measure_mono (subset_univ s)
  have : Nontrivial E := nontrivial_of_finrank_pos (Nat.pos_of_ne_zero hdim)
  by_cases htop : Metric.ediam s = ⊤
  · rw [htop, ENNReal.top_div_of_ne_top (by norm_num), ENNReal.top_pow hdim,
      ENNReal.top_mul (Metric.measure_ball_pos μ (0 : E) zero_lt_one).ne']
    exact le_top
  have hbdd : Bornology.IsBounded s := Metric.isBounded_iff_ediam_ne_top.mpr htop
  let K : Set E := closure s
  have hKcomp : IsCompact K := Metric.isCompact_of_isClosed_isBounded isClosed_closure hbdd.closure
  have hKne : K.Nonempty := hsne.mono subset_closure
  have hneg_comp : IsCompact (-K) := hKcomp.neg
  have hneg_ne : (-K).Nonempty := hKne.neg
  have hμneg : μ (-K) = μ K := by
    have hsmul : (-1 : ℝ) • K = -K := by
      ext x
      simp
    rw [← hsmul, addHaar_smul]
    simp
  have hbm := pow_addHaar_rpow_add_le_addHaar_add μ hKcomp hneg_comp hKne hneg_ne
  rw [hμneg, ← two_mul, mul_pow, ← ENNReal.rpow_natCast (μ K ^ _), ← ENNReal.rpow_mul,
    one_div_mul_cancel (Nat.cast_ne_zero.mpr hdim), ENNReal.rpow_one] at hbm
  have hsub : K + (-K) ⊆ Metric.closedBall (0 : E) (Metric.diam K) := by
    rintro z ⟨x, hx, y, hy, rfl⟩
    rw [Metric.mem_closedBall, dist_zero_right]
    have hmy : -y ∈ K := Set.mem_neg.mp hy
    simpa [sub_eq_add_neg, dist_eq_norm] using
      Metric.dist_le_diam_of_mem hKcomp.isBounded hx hmy
  have hdiamK_ne_top : Metric.ediam K ≠ ⊤ := by
    rwa [Metric.ediam_closure]
  have hvol : 2 ^ finrank ℝ E * μ s ≤ Metric.ediam s ^ finrank ℝ E * μ (Metric.ball 0 1) := by
    calc
      2 ^ finrank ℝ E * μ s
          ≤ 2 ^ finrank ℝ E * μ K := by gcongr; exact subset_closure
      _ ≤ μ (K + (-K)) := hbm
      _ ≤ μ (Metric.closedBall (0 : E) (Metric.diam K)) := measure_mono hsub
      _ = ENNReal.ofReal (Metric.diam K ^ finrank ℝ E) * μ (Metric.ball 0 1) :=
            addHaar_closedBall μ 0 Metric.diam_nonneg
      _ = Metric.ediam s ^ finrank ℝ E * μ (Metric.ball 0 1) := by
            rw [ENNReal.ofReal_pow Metric.diam_nonneg, Metric.diam,
              ENNReal.ofReal_toReal hdiamK_ne_top, Metric.ediam_closure]
  rw [ENNReal.div_eq_inv_mul, mul_pow, ← ENNReal.inv_pow, mul_assoc, ← ENNReal.div_eq_inv_mul,
    ENNReal.le_div_iff_mul_le (Or.inl (by positivity)) (Or.inl (by finiteness)), mul_comm]
  exact hvol

end

end MeasureTheory.Measure
