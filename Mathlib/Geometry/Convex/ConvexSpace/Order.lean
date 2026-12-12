/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Order.StochDom
public import Mathlib.Geometry.Convex.ConvexSpace.Defs
public import Mathlib.Geometry.Convex.Set
public import Mathlib.Order.UpperLower.CompleteLattice

import Mathlib.Order.UpperLower.Closure
import Mathlib.Tactic.Positivity.Basic

/-!
# Ordered convex spaces

This file orders the standard simplex over a partial order by stochastic dominance and defines
ordered convex spaces, namely convex spaces over a partial order in which taking convex
combinations is monotone.

## Main declarations

* `Convexity.StdSimplex.instPartialOrder`: The stochastic dominance order on `StdSimplex R X`,
  namely `w₁ ≤ w₂` iff `w₁` puts less mass than `w₂` on every upper set.
* `Convexity.StdSimplex.exists_coupling_of_le`: **Strassen's theorem** for finitely supported
  distributions. If `w₁ ≤ w₂`, then there is a monotone coupling of `w₁` and `w₂`. See
  `Finsupp.isStochDomBy_iff_exists_coupling` for the general version.
* `Convexity.IsOrderedConvexSpace`: Typeclass for a convex space over a partial order in which
  `sConvexComb` is monotone for stochastic dominance.
* `Convexity.IsOrderedConvexSpace.of_iConvexComb`: A convex space is ordered as soon as indexed
  convex combinations are monotone in the points.
* `Convexity.IsOrderedConvexSpace.of_convexCombPair`: Over a field, a convex space is ordered as
  soon as binary convex combinations are monotone in the points.
-/

open Finsupp Set

public noncomputable section

universe u

namespace Convexity
variable {I R : Type*} {X : Type u}

section ConvexSpace
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R X]

instance : ConvexSpace R Xᵒᵈ :=
  .ofInjectiveSection OrderDual.ofDual OrderDual.ofDual.injective (fun y ↦ .toDual y.val)
    (by simp) (by simp)

@[simp]
lemma ofDual_sConvexComb (w : StdSimplex R Xᵒᵈ) :
    w.sConvexComb.ofDual = w.iConvexComb OrderDual.ofDual := rfl

@[simp]
lemma toDual_sConvexComb (w : StdSimplex R X) :
    .toDual w.sConvexComb = w.iConvexComb OrderDual.toDual :=
  OrderDual.ofDual.injective <| by simp [iConvexComb, StdSimplex.map_map]

@[fun_prop]
lemma isAffineMap_ofDual : IsAffineMap R (OrderDual.ofDual : Xᵒᵈ → X) := ⟨fun _ ↦ rfl⟩

@[fun_prop]
lemma isAffineMap_toDual : IsAffineMap R (.toDual : X → Xᵒᵈ) where
  map_sConvexComb := toDual_sConvexComb

@[simp]
lemma ofDual_iConvexComb (w : StdSimplex R I) (f : I → Xᵒᵈ) :
    (w.iConvexComb f).ofDual = w.iConvexComb (fun i ↦ (f i).ofDual) :=
  isAffineMap_ofDual.map_iConvexComb ..

@[simp]
lemma toDual_iConvexComb (w : StdSimplex R I) (f : I → X) :
    OrderDual.toDual (w.iConvexComb f) = w.iConvexComb (fun i ↦ OrderDual.toDual (f i)) :=
  isAffineMap_toDual.map_iConvexComb ..

@[simp]
lemma ofDual_convexCombPair (a b : R) (ha hb hab) (x y : Xᵒᵈ) :
    OrderDual.ofDual (convexCombPair a b ha hb hab x y) =
      convexCombPair a b ha hb hab (OrderDual.ofDual x) (OrderDual.ofDual y) :=
  isAffineMap_ofDual.map_convexCombPair ..

@[simp]
lemma toDual_convexCombPair (a b : R) (ha hb hab) (x y : X) :
    OrderDual.toDual (convexCombPair a b ha hb hab x y) =
      convexCombPair a b ha hb hab (OrderDual.toDual x) (OrderDual.toDual y) :=
  isAffineMap_toDual.map_convexCombPair ..

end ConvexSpace

namespace StdSimplex
section Mass
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] {w w₁ w₂ : StdSimplex R X}
  {s t : Set X}

@[simp] lemma mass_le_one : w.mass s ≤ 1 := by
  simpa using mass_mono w.nonneg (subset_univ s)

lemma mass_eq_one_iff : w.mass s = 1 ↔ ∀ x, w.weights x ≠ 0 → x ∈ s := by
  have := w.weights.mass_add_mass_compl s
  rw [mass_univ, w.total] at this
  rw [← this, left_eq_add, mass_eq_zero_iff w.nonneg]; simp

lemma mass_eq_one_superset (hst : s ⊆ t) (hs : w.mass s = 1) : w.mass t = 1 :=
  le_antisymm mass_le_one (hs ▸ mass_mono w.nonneg hst)

@[simp]
lemma mass_compl_le_mass_compl_iff :
    w₁.weights.mass sᶜ ≤ w₂.weights.mass sᶜ ↔ w₂.weights.mass s ≤ w₁.weights.mass s :=
  Finsupp.mass_compl_le_mass_compl_iff <| by simp

end Mass

section PartialOrder
variable [Semiring R] [PartialOrder R] [PartialOrder X] {w w₁ w₂ : StdSimplex R X} {s t : Set X}
  {x y : X}

variable [IsStrictOrderedRing R]

/-- If `X` is a partial order, then distributions on `X` are partially ordered by **stochastic
dominance**: `w₁ ≤ w₂` iff on each upper set the mass of `w₁` is at most that of `w₂`.

Equivalently, `w₁ ≤ w₂` iff `w₂` puts at most as much mass as `w₁` on each lower set
(`StdSimplex.le_iff_forall_isLowerSet`), which makes stochastic dominance self-dual. -/
instance instPartialOrder : PartialOrder (StdSimplex R X) where
  le w₁ w₂ := w₁.weights.IsStochDomBy w₂.weights
  le_refl w := .refl _
  le_trans _ _ _ := .trans
  le_antisymm _ _ h₁₂ h₂₁ := ext (h₁₂.antisymm h₂₁)

lemma le_iff_isStochDomBy : w₁ ≤ w₂ ↔ w₁.weights.IsStochDomBy w₂.weights := .rfl

lemma le_iff_forall_isUpperSet :
    w₁ ≤ w₂ ↔ ∀ ⦃s : Set X⦄, IsUpperSet s → w₁.weights.mass s ≤ w₂.weights.mass s :=
  ⟨fun h ↦ h.mass_mono_of_isUpperSet, fun h ↦ ⟨h, by simp⟩⟩

lemma le_iff_forall_isLowerSet :
    w₁ ≤ w₂ ↔ ∀ ⦃s : Set X⦄, IsLowerSet s → w₂.weights.mass s ≤ w₁.weights.mass s :=
  le_iff_forall_isUpperSet.trans <| compl_surjective.forall.trans <| by simp

lemma mass_mono_of_isUpperSet (hw : w₁ ≤ w₂) (hst : s ⊆ t) (ht : IsUpperSet t) :
    w₁.weights.mass s ≤ w₂.weights.mass t := by grw [hst, le_iff_forall_isUpperSet.1 hw ht]

lemma mass_mono_of_isLowerSet (hw : w₁ ≤ w₂) (hst : s ⊆ t) (ht : IsLowerSet t) :
    w₂.weights.mass s ≤ w₁.weights.mass t := by grw [hst, le_iff_forall_isLowerSet.1 hw ht]

lemma mass_Ici_mono (hw : w₁ ≤ w₂) : w₁.weights.mass (Ici x) ≤ w₂.weights.mass (Ici x) :=
  mass_mono_of_isUpperSet hw .rfl <| .Ici _

lemma mass_Iic_mono (hw : w₁ ≤ w₂) : w₂.weights.mass (Iic x) ≤ w₁.weights.mass (Iic x) :=
  mass_mono_of_isLowerSet hw .rfl <| .Iic _

lemma mass_strictMono : StrictMono fun (w : StdSimplex R X) (s : UpperSet X) ↦ w.mass s :=
  fun _w₁ _w₂ h ↦ lt_of_le_of_ne (fun s ↦ le_iff_forall_isUpperSet.1 h.le s.upper) fun hmass ↦
    h.not_ge <| le_iff_forall_isUpperSet.2 fun s hs ↦ congr($hmass ⟨s, hs⟩).ge

/-- If `w₁ ≤ w₂` and `w₁` puts all of its mass on an upper set `s`, then so does `w₂`. -/
lemma mass_eq_one_mono (hs : IsUpperSet s) (h : w₁ ≤ w₂) (h₁ : w₁.weights.mass s = 1) :
    w₂.weights.mass s = 1 :=
  le_antisymm (mass_le_one ..) (h₁ ▸ le_iff_forall_isUpperSet.1 h hs)

/-- If `w₁ ≤ w₂` and `w₂` puts all of its mass on a lower set `s`, then so does `w₁`. -/
lemma mass_eq_one_anti (hs : IsLowerSet s) (h : w₁ ≤ w₂) (h₂ : w₂.weights.mass s = 1) :
    w₁.weights.mass s = 1 :=
  le_antisymm (mass_le_one ..) (h₂ ▸ le_iff_forall_isLowerSet.1 h hs)

lemma monotone_map {w : StdSimplex R I} : Monotone (w.map : (I → X) → StdSimplex R X) := by
  refine fun f g hfg ↦ le_iff_forall_isUpperSet.2 fun s hs ↦ ?_
  simp only [weights_map, mass_mapDomain]
  gcongr
  exact fun i hi ↦ hs (hfg i) hi

@[gcongr, to_dual self]
lemma map_le_map {w : StdSimplex R I} {f g : I → X} (hfg : f ≤ g) : w.map f ≤ w.map g :=
  monotone_map hfg

@[simp, to_dual self]
lemma single_le_single_iff : (single x : StdSimplex R X) ≤ single y ↔ x ≤ y := by
  classical
  simpa [le_iff_forall_isUpperSet, Set.indicator_apply, apply_ite, ite_apply, zero_lt_one.not_ge,
    not_imp_not] using
    ⟨fun h ↦ by simpa [Set.indicator_apply] using h (.Ici x), fun hxy s hs ↦ hs hxy⟩

@[gcongr, to_dual self] alias ⟨_, single_mono⟩ := single_le_single_iff

end PartialOrder

section LinearOrder
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [LinearOrder X]
  {w₁ w₂ : StdSimplex R X}

/-- Over a linear order, stochastic dominance can be tested on the principal upper sets alone, i.e.
by comparing the (complementary) cumulative distribution functions. This is the usual definition of
stochastic dominance.

This fails over a general partial order. -/
lemma le_iff_forall_Ici : w₁ ≤ w₂ ↔ ∀ x, w₁.weights.mass (Ici x) ≤ w₂.weights.mass (Ici x) := by
  refine ⟨fun h _ ↦ mass_Ici_mono h, fun h ↦ le_iff_forall_isUpperSet.2 fun s hs ↦ ?_⟩
  set F : Finset X := w₁.weights.support ∪ w₂.weights.support
  have key {t : Set X} (hst : s ∩ F = t ∩ F) {w : StdSimplex R X}
      (hw : w.weights.support ⊆ F) : w.mass s = w.mass t :=
    mass_congr fun y hy ↦ by simpa [hw (mem_support_iff.2 hy)] using Set.ext_iff.1 hst y
  obtain hsF | ⟨x, hsF⟩ := hs.inter_eq_empty_or_Ici_inter F.finite_toSet
  · simp [key (t := ∅) (by simpa) Finset.subset_union_left, mass_nonneg w₂.nonneg]
  · rw [key hsF Finset.subset_union_left, key hsF Finset.subset_union_right]
    exact h _

end LinearOrder

section OrderDual
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [PartialOrder X]

@[simp] lemma ofDual_le_iff {w₁ w₂ : StdSimplex R Xᵒᵈ} :
    w₂ ≤ w₁ ↔ w₁.map OrderDual.ofDual ≤ w₂.map OrderDual.ofDual := by
  rw [le_iff_forall_isUpperSet, le_iff_forall_isLowerSet]
  simp [OrderDual.ofDual.setCongr.forall_congr_left, Equiv.image_eq_preimage_symm]

lemma map_toDual_le_map_toDual_iff {w₁ w₂ : StdSimplex R X} :
    w₁.map OrderDual.toDual ≤ w₂.map OrderDual.toDual ↔ w₂ ≤ w₁ := by
  simp [map_map]

variable (R X) in
/-- The stochastic dominance order on the standard simplex is self-dual. -/
noncomputable def toDualOrderIso : (StdSimplex R X)ᵒᵈ ≃o StdSimplex R Xᵒᵈ where
  toFun w := w.ofDual.map .toDual
  invFun w := .toDual <| w.map OrderDual.ofDual
  left_inv w := by ext; simp
  right_inv w := by ext; simp
  map_rel_iff' := map_toDual_le_map_toDual_iff

end OrderDual

variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] [PartialOrder X] in
/-- **Strassen's theorem** for finitely supported distributions: If `w₁ ≤ w₂` for stochastic
dominance, then there is a distribution `π` on pairs `(x, y)` with `x ≤ y` whose marginals are `w₁`
and `w₂`. -/
lemma exists_coupling_of_le {w₁ w₂ : StdSimplex R X} (h : w₁ ≤ w₂) :
    ∃ π : StdSimplex R (X × X), π.map Prod.fst = w₁ ∧ π.map Prod.snd = w₂ ∧
      ∀ p, π.weights p ≠ 0 → p.1 ≤ p.2 := by
  obtain ⟨π, hπ, h₁, h₂, hle⟩ := (le_iff_isStochDomBy.1 h).exists_coupling w₁.nonneg w₂.nonneg
  refine ⟨⟨π, hπ, ?_⟩, ext h₁, ext h₂, hle⟩
  have := w₁.total
  rwa [← h₁, sum_mapDomain_index (by simp) (by simp)] at this

end StdSimplex

section IsOrderedConvexSpace
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [PartialOrder X] [ConvexSpace R X]

variable (R X) in
/-- A convex space over a partial order is *ordered* if taking convex combinations is monotone for
the stochastic dominance order on the standard simplex.

Equivalently, replacing the points of a convex combination by larger points, or moving weight from
smaller points to larger ones, can only increase the combination. -/
class IsOrderedConvexSpace : Prop where
  /-- Taking convex combinations is monotone for stochastic dominance.

  In an ordered vector space, this is saying that $ax + by \le ax' + by'$ if $x \le x'$, $y \le y'$
  and $a, b \ge 0$, $a + b = 1$. See `IsOrderedConvexSpace.of_convexCombPair`. -/
  monotone_sConvexComb : Monotone (sConvexComb : StdSimplex R X → X)

export IsOrderedConvexSpace (monotone_sConvexComb)

variable [IsOrderedConvexSpace R X] {v : StdSimplex R I} {w₁ w₂ : StdSimplex R X} {f g : I → X}
  {x : X}

@[gcongr, to_dual self]
lemma sConvexComb_le_sConvexComb (h : w₁ ≤ w₂) : w₁.sConvexComb ≤ w₂.sConvexComb :=
  monotone_sConvexComb h

lemma monotone_iConvexComb (v : StdSimplex R I) : Monotone (v.iConvexComb : (I → X) → X) :=
  fun _f _g hfg ↦ monotone_sConvexComb <| StdSimplex.monotone_map hfg

@[to_dual self]
lemma iConvexComb_le_iConvexComb (hfg : f ≤ g) : v.iConvexComb f ≤ v.iConvexComb g :=
  monotone_iConvexComb _ hfg

/-- Convex combinations preserve inequalities on the support of the weights. -/
@[gcongr, to_dual self]
lemma iConvexComb_le_iConvexComb_of_support (hfg : ∀ i, v.weights i ≠ 0 → f i ≤ g i) :
    v.iConvexComb f ≤ v.iConvexComb g := by
  classical
  calc
    v.iConvexComb f = v.iConvexComb fun i ↦ if f i ≤ g i then f i else g i := by
      congr! with i hi; simp [hfg i hi]
    _ ≤ v.iConvexComb g := iConvexComb_le_iConvexComb fun i ↦ by split_ifs <;> simp [*]

@[gcongr, to_dual self (dont_translate := R)]
lemma convexCombPair_le_convexCombPair {a b : R} (ha hb hab) {x₁ x₂ y₁ y₂ : X} (hx : x₁ ≤ x₂)
    (hy : y₁ ≤ y₂) :
    convexCombPair a b ha hb hab x₁ y₁ ≤ convexCombPair a b ha hb hab x₂ y₂ := by
  simp only [convexCombPair_def]
  exact iConvexComb_le_iConvexComb (Fin.forall_fin_two.2 ⟨by simpa using hx, by simpa using hy⟩)

instance isOrderedConvexSpace_orderDual : IsOrderedConvexSpace R Xᵒᵈ where
  monotone_sConvexComb _w₁ _w₂ h := by
    rw [← OrderDual.ofDual_le_ofDual, ofDual_sConvexComb, ofDual_sConvexComb]
    exact sConvexComb_le_sConvexComb (StdSimplex.ofDual_le_iff.1 h)

@[to_dual (attr := simp)]
protected lemma IsConvexSet.Iic : IsConvexSet R (.Iic x) := by
  refine .of_sConvexComb_mem fun w hw ↦ ?_
  rw [Set.mem_Iic, ← iConvexComb_id' w, ← iConvexComb_const w x]
  gcongr with y hy
  exact hw (by simpa using hy)

@[to_dual self, simp]
protected lemma IsConvexSet.Icc (a b : X) : IsConvexSet R (Set.Icc a b) := by
  simpa [Ici_inter_Iic] using .inter .Ici .Iic

end IsOrderedConvexSpace

section LinearOrderedSemiring
variable [Semiring R] [LinearOrder R] [IsStrictOrderedRing R] [ExistsAddOfLE R] [PartialOrder X]
  [ConvexSpace R X]

open StdSimplex in
/-- A convex space is ordered as soon as indexed convex combinations are monotone in the points.

This relies on Strassen's theorem, `StdSimplex.exists_coupling_of_le`. -/
lemma IsOrderedConvexSpace.of_iConvexComb
    (h : ∀ ⦃I : Type u⦄ (v : StdSimplex R I), Monotone (v.iConvexComb : (I → X) → X)) :
    IsOrderedConvexSpace R X where
  monotone_sConvexComb w₁ w₂ hw := by
    classical
    obtain ⟨π, rfl, rfl, hπ⟩ := exists_coupling_of_le hw
    calc
      (π.map Prod.fst).sConvexComb = π.iConvexComb fun p ↦ if p.1 ≤ p.2 then p.1 else p.2 := by
        rw [sConvexComb_map]; congr! with p hp; simp [hπ p hp]
      _ ≤ (π.map Prod.snd).sConvexComb := h π fun p ↦ by split_ifs with hp; exacts [hp, le_rfl]

end LinearOrderedSemiring

section Field
variable {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [PartialOrder X]
  [ConvexSpace K X]

open StdSimplex in
/-- Over a field, a convex space is ordered as soon as binary convex combinations are monotone in
the points. -/
lemma IsOrderedConvexSpace.of_convexCombPair
    (h : ∀ (a b : K) (ha hb hab) ⦃x₁ x₂ y₁ y₂ : X⦄, x₁ ≤ x₂ → y₁ ≤ y₂ →
      convexCombPair a b ha hb hab x₁ y₁ ≤ convexCombPair a b ha hb hab x₂ y₂) :
    IsOrderedConvexSpace K X := by
  classical
  refine .of_iConvexComb fun I v f g hfg ↦ ?_
  set t := v.weights.support with hsv
  have ht : t.Nonempty := v.support_weights_nonempty
  clear_value t
  induction ht using Finset.Nonempty.cons_induction generalizing v with
  | singleton i =>
    obtain rfl := support_weights_eq_singleton.1 hsv.symm
    simpa using hfg i
  | cons i t hi ht ih =>
  have hvi' : ∃ j ∈ ({i} : Set I)ᶜ, v.weights j ≠ 0 := by
    obtain ⟨j, hj⟩ := ht
    exact ⟨j, ne_of_mem_of_not_mem hj hi, by simpa [hj] using congr(j ∈ $hsv)⟩
  rw [← v.convexCombPair_restrict_restrict_compl {i} (by simpa using congr(i ∈ $hsv)) hvi']
  simp only [iConvexComb, (isAffineMap_map K f).map_convexCombPair,
    (isAffineMap_map K g).map_convexCombPair, sConvexComb_convexCombPair, restrict_singleton,
    map_single, sConvexComb_single]
  exact h _ _ _ _ _ (hfg i) <| ih _ <| by simp [← hsv]; grind

end Field
end Convexity
