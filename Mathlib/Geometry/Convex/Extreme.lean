/-
Copyright (c) 2021 Yaël Dillies, Bhavik Mehta. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies, Bhavik Mehta, Valentina Taylor Cerra, Mara Gruß, Olivia Röhrig,
  Martin Winter
-/
module

public import Mathlib.Geometry.Convex.Hull

import Mathlib.Data.Finsupp.Order

/-!
# Extreme sets, faces and extreme points

This file defines extreme sets, faces and extreme points of a set in a convex space.

An extreme subset `t` of `s` is one that is as far as it can get in any outward direction: A
convex combination of points of `s` is in `t` only if all the points involved already lie in it.
This is an analytic notion of "being on the side of". It is weaker than being exposed.

## Main declarations

* `Convexity.IsExtremeIn R t s`: States that `t` is an extreme set of `s` (in the literature, `s`
  is often implicit).
* `Convexity.IsFaceOf R t s`: States that `t` is a face of `s`, namely a convex extreme set of `s`.
* `Convexity.extremePoints R s`: Set of extreme points of `s` (corresponding to extreme singletons).
* `Convexity.extremePoints_convexHull`: A set and its convex hull have the same extreme points.
* `Convexity.mem_extremePoints_iff_mem_sdiff_convexHull_sdiff`: `x ∈ s` is an extreme point of `s`
  iff it is not in the convex hull of `s \ {x}`. This needs the ambient convex space to be
  cancellative, see `Convexity.IsCancelConvexSpace`.
* `Convexity.isExtremeIn_iff_convexCombPair`: Over a division semiring, extremeness in
  a convex set can be checked on binary convex combinations.

## Implementation notes

To support non-field coefficients, extremeness is defined in terms of all finitary convex
combinations, instead of merely binary ones (equivalently, open segments) as is customary. This
mirrors the definition of `Convexity.IsConvexSet`.

When the scalars form a division semiring and `s` is convex, the two definitions agree. When `s`
isn't convex, the finitary definition is stronger. For example, the centroid of a triangle is not an
extreme point of the set made of itself and the three vertices, even though it lies on no segment
between two vertices. This is what makes `Convexity.extremePoints_convexHull` true without assuming
`s` convex.

Extreme sets are closed under union, hence do not form the expected face lattice. This is why
`Convexity.IsFaceOf` further requires the face to be convex. We do not require the ambient set to be
convex, but a set is a face of itself only if it is convex.

## References

See chapter 8 of {cite "simon2011"}[Barry Simon, _Convexity_]

## TODO

Replace `IsExtreme` and `Set.extremePoints` with `Convexity.IsExtremeIn` and
`Convexity.extremePoints`. Beware that the definitions disagree on non-convex sets.
-/

open Finsupp Function Set

public section

namespace Convexity
variable {ι R K X Y : Type*}

section Semiring
variable [Semiring R] [PartialOrder R] [IsStrictOrderedRing R] [ConvexSpace R X] [ConvexSpace R Y]

variable (R) in
/-- A set `t` is an extreme subset of `s` if `t ⊆ s` and a convex combination of points of `s` lies
in `t` only if all the points with nonzero weight already lie in `t`.

When the scalars form a division semiring and `s` is convex, this is equivalent to the definition in
terms of binary combinations. See `Convexity.isExtremeIn_iff_convexCombPair`. -/
@[mk_iff]
structure IsExtremeIn (t s : Set X) : Prop where
  subset : t ⊆ s
  support_subset_of_sConvexComb_mem : ∀ ⦃w : StdSimplex R X⦄, ↑w.weights.support ⊆ s →
    w.sConvexComb ∈ t → ↑w.weights.support ⊆ t

variable (R) in
/-- A set `t` is a face of `s` if it is a convex extreme subset of `s`, namely if `t ⊆ s` is convex
and a convex combination of points of `s` lies in `t` only if all the points with nonzero weight
already lie in `t`.

When the scalars form a division semiring and `s` is convex, this is equivalent to the definition in
terms of binary combinations. See `Convexity.isFaceOf_iff_convexCombPair`. -/
@[mk_iff]
structure IsFaceOf (t s : Set X) : Prop extends IsExtremeIn R t s where
  isConvexSet : IsConvexSet R t

variable (R) in
/-- A point `x` is an extreme point of a set `s` if the only way to write `x` as a convex
combination of points of `s` is the trivial one.

When the scalars form a division semiring and `s` is convex, this is equivalent to the definition in
terms of binary combinations. See `Convexity.IsConvexSet.mem_extremePoints_iff_convexCombPair`. -/
@[expose]
def extremePoints (s : Set X) : Set X :=
  {x ∈ s | ∀ ⦃w : StdSimplex R X⦄, ↑w.weights.support ⊆ s → w.sConvexComb = x → w = .single x}

variable {s t u : Set X} {x y : X}

omit [ConvexSpace R X] in
private lemma support_weights_subset_singleton {w : StdSimplex R X} :
    (w.weights.support : Set X) ⊆ {x} ↔ w = .single x := by
  rw [← Finset.coe_singleton, Finset.coe_subset,
    w.support_weights_nonempty.subset_singleton_iff, StdSimplex.support_weights_eq_singleton]

@[refl]
protected lemma IsExtremeIn.refl (s : Set X) : IsExtremeIn R s s := ⟨.rfl, fun _ hw _ ↦ hw⟩

@[simp] protected lemma IsExtremeIn.rfl : IsExtremeIn R s s := .refl s

@[simp] protected lemma IsExtremeIn.empty : IsExtremeIn R ∅ s := ⟨empty_subset _, by simp⟩

/-- If a convex combination of an indexed family of points of `s` lies in an extreme set `t`, then
so do all the points with nonzero weight. -/
lemma IsExtremeIn.mem_of_iConvexComb_mem (h : IsExtremeIn R t s) {w : StdSimplex R ι} {f : ι → X}
    (hf : ∀ i, w.weights i ≠ 0 → f i ∈ s) (hw : w.iConvexComb f ∈ t) {i : ι}
    (hi : w.weights i ≠ 0) : f i ∈ t := by
  classical
  have hsupp : ((w.map f).weights.support : Set X) = f '' w.weights.support := by
    simp
  refine h.support_subset_of_sConvexComb_mem (w := w.map f) ?_ hw ?_
  · rw [hsupp, image_subset_iff]
    exact fun i hi ↦ hf i (by simpa using hi)
  · rw [hsupp]
    exact mem_image_of_mem _ (by simpa using hi)

lemma IsExtremeIn.left_mem_of_convexCombPair_mem (h : IsExtremeIn R t s)
    (hx : x ∈ s) (hy : y ∈ s) {a b : R} (ha : 0 < a) (hb : 0 ≤ b) (hab : a + b = 1)
    (hmem : convexCombPair a b ha.le hb hab x y ∈ t) : x ∈ t := by
  rw [convexCombPair_def] at hmem
  exact h.mem_of_iConvexComb_mem (i := 0) (by simp [Fin.forall_fin_two, hx, hy]) hmem
    (by simp [ha.ne'])

lemma IsExtremeIn.right_mem_of_convexCombPair_mem (h : IsExtremeIn R t s)
    (hx : x ∈ s) (hy : y ∈ s) {a b : R} (ha : 0 ≤ a) (hb : 0 < b) (hab : a + b = 1)
    (hmem : convexCombPair a b ha hb.le hab x y ∈ t) : y ∈ t :=
  h.left_mem_of_convexCombPair_mem hy hx hb ha ((add_comm _ _).trans hab) <| by
    rwa [convexCombPair_symm]

@[trans]
protected lemma IsExtremeIn.trans (hut : IsExtremeIn R u t) (hts : IsExtremeIn R t s) :
    IsExtremeIn R u s where
  subset := hut.subset.trans hts.subset
  support_subset_of_sConvexComb_mem _ hw hmem := hut.support_subset_of_sConvexComb_mem
    (hts.support_subset_of_sConvexComb_mem hw <| hut.subset hmem) hmem

protected lemma IsExtremeIn.antisymm :
    Std.Antisymm (IsExtremeIn R : Set X → Set X → Prop) :=
  ⟨fun _ _ hst hts ↦ hst.subset.antisymm hts.subset⟩

instance : IsPartialOrder (Set X) (IsExtremeIn R) where
  refl := .refl
  trans _ _ _ := .trans
  __ := IsExtremeIn.antisymm

protected lemma IsExtremeIn.inter (hts : IsExtremeIn R t s) (hus : IsExtremeIn R u s) :
    IsExtremeIn R (t ∩ u) s where
  subset := inter_subset_left.trans hts.subset
  support_subset_of_sConvexComb_mem _ hw hmem := subset_inter
    (hts.support_subset_of_sConvexComb_mem hw hmem.1)
    (hus.support_subset_of_sConvexComb_mem hw hmem.2)

protected lemma IsExtremeIn.mono (hus : IsExtremeIn R u s) (hts : t ⊆ s) (hut : u ⊆ t) :
    IsExtremeIn R u t :=
  ⟨hut, fun _ hw ↦ hus.support_subset_of_sConvexComb_mem (hw.trans hts)⟩

protected lemma IsExtremeIn.iInter {ι : Sort*} [Nonempty ι] {F : ι → Set X}
    (hsF : ∀ i, IsExtremeIn R (F i) s) : IsExtremeIn R (⋂ i, F i) s := by
  inhabit ι
  refine ⟨iInter_subset_of_subset default (hsF default).subset, fun w hw hmem ↦ ?_⟩
  rw [mem_iInter] at hmem
  exact subset_iInter fun i ↦ (hsF i).support_subset_of_sConvexComb_mem hw (hmem i)

protected lemma IsExtremeIn.biInter {F : Set (Set X)} (hF : F.Nonempty)
    (hs : ∀ t ∈ F, IsExtremeIn R t s) : IsExtremeIn R (⋂ t ∈ F, t) s := by
  have := hF.to_subtype
  simpa only [iInter_subtype] using IsExtremeIn.iInter fun i : F ↦ hs _ i.property

protected lemma IsExtremeIn.sInter {F : Set (Set X)} (hF : F.Nonempty)
    (hsF : ∀ t ∈ F, IsExtremeIn R t s) : IsExtremeIn R (⋂₀ F) s := by
  simpa [sInter_eq_biInter] using IsExtremeIn.biInter hF hsF

/-- The preimage of an extreme set under an affine map is extreme in the preimage. -/
protected lemma IsExtremeIn.preimage {f : X → Y} {s t : Set Y} (hf : IsAffineMap R f)
    (hts : IsExtremeIn R t s) : IsExtremeIn R (f ⁻¹' t) (f ⁻¹' s) where
  subset := preimage_mono hts.subset
  support_subset_of_sConvexComb_mem w hw hmem x hx := by
    rw [mem_preimage, hf.map_sConvexComb] at hmem
    exact hts.mem_of_iConvexComb_mem (fun x hx ↦ hw (by simpa using hx)) hmem (by simpa using hx)

protected lemma IsExtremeIn.isConvexSet_sdiff (hs : IsConvexSet R s) (hts : IsExtremeIn R t s) :
    IsConvexSet R (s \ t) := by
  refine .of_sConvexComb_mem fun w hw ↦ ?_
  rw [subset_sdiff] at hw
  refine ⟨hs.sConvexComb_mem hw.1, fun hwt ↦ ?_⟩
  obtain ⟨x, hx⟩ := w.support_weights_nonempty
  exact disjoint_left.1 hw.2 hx (hts.support_subset_of_sConvexComb_mem hw.1 hwt hx)

/-- `x` is an extreme point of `s` iff `{x}` is an extreme set of `s`. -/
@[simp] lemma isExtremeIn_singleton : IsExtremeIn R {x} s ↔ x ∈ extremePoints R s := by
  simp only [isExtremeIn_iff, singleton_subset_iff, mem_singleton_iff,
    support_weights_subset_singleton, extremePoints, mem_ofPred_eq]

alias ⟨IsExtremeIn.mem_extremePoints, _⟩ := isExtremeIn_singleton

/-! ### Faces -/

/-- A set is a face of itself iff it is convex. -/
@[simp] lemma isFaceOf_self : IsFaceOf R s s ↔ IsConvexSet R s := by simp [isFaceOf_iff]

protected alias ⟨_, IsFaceOf.refl⟩ := isFaceOf_self

@[simp] protected lemma IsFaceOf.empty : IsFaceOf R ∅ s := ⟨.empty, .empty⟩

@[trans]
protected lemma IsFaceOf.trans (hut : IsFaceOf R u t) (hts : IsFaceOf R t s) : IsFaceOf R u s :=
  ⟨hut.toIsExtremeIn.trans hts.toIsExtremeIn, hut.isConvexSet⟩

protected lemma IsFaceOf.mono (hus : IsFaceOf R u s) (hts : t ⊆ s) (hut : u ⊆ t) :
    IsFaceOf R u t :=
  ⟨hus.toIsExtremeIn.mono hts hut, hus.isConvexSet⟩

/-- A face of a set is a face of another face iff it is contained in it. -/
lemma IsFaceOf.isFaceOf_iff_subset (hus : IsFaceOf R u s) (hts : IsFaceOf R t s) :
    IsFaceOf R u t ↔ u ⊆ t :=
  ⟨fun hut ↦ hut.subset, hus.mono hts.subset⟩

protected lemma IsFaceOf.inter (hts : IsFaceOf R t s) (hus : IsFaceOf R u s) :
    IsFaceOf R (t ∩ u) s :=
  ⟨hts.toIsExtremeIn.inter hus.toIsExtremeIn, hts.isConvexSet.inter hus.isConvexSet⟩

protected lemma IsFaceOf.iInter {ι : Sort*} [Nonempty ι] {F : ι → Set X}
    (hF : ∀ i, IsFaceOf R (F i) s) : IsFaceOf R (⋂ i, F i) s :=
  ⟨.iInter fun i ↦ (hF i).toIsExtremeIn, .iInter fun i ↦ (hF i).isConvexSet⟩

protected lemma IsFaceOf.sInter {F : Set (Set X)} (hF : F.Nonempty)
    (hFs : ∀ t ∈ F, IsFaceOf R t s) : IsFaceOf R (⋂₀ F) s :=
  ⟨.sInter hF fun t ht ↦ (hFs t ht).toIsExtremeIn,
    .sInter fun t ht ↦ (hFs t ht).isConvexSet⟩

/-- The preimage of a face under an affine map is a face of the preimage. -/
protected lemma IsFaceOf.preimage {f : X → Y} {s t : Set Y} (hf : IsAffineMap R f)
    (hts : IsFaceOf R t s) : IsFaceOf R (f ⁻¹' t) (f ⁻¹' s) :=
  ⟨hts.toIsExtremeIn.preimage hf, hts.isConvexSet.preimage hf⟩

/-- `x` is an extreme point of `s` iff `{x}` is a face of `s`. -/
@[simp] lemma isFaceOf_singleton : IsFaceOf R {x} s ↔ x ∈ extremePoints R s := by
  simp [isFaceOf_iff]

/-! ### Extreme points -/

/-- If an extreme point `x` of `s` is a convex combination of an indexed family of points of `s`,
then all the points with nonzero weight are equal to `x`. -/
lemma eq_of_mem_extremePoints_of_iConvexComb_eq (hx : x ∈ extremePoints R s) {w : StdSimplex R ι}
    {f : ι → X} (hf : ∀ i, w.weights i ≠ 0 → f i ∈ s) (hw : w.iConvexComb f = x) {i : ι}
    (hi : w.weights i ≠ 0) : f i = x :=
  (isExtremeIn_singleton.2 hx).mem_of_iConvexComb_mem hf hw hi

lemma mem_extremePoints_iff_support_subset : x ∈ extremePoints R s ↔ x ∈ s ∧
    ∀ w : StdSimplex R X, ↑w.weights.support ⊆ s → w.sConvexComb = x →
      ↑w.weights.support ⊆ ({x} : Set X) := by
  simp only [support_weights_subset_singleton]; rfl

lemma extremePoints_subset_self : extremePoints R s ⊆ s := fun _ hx ↦ hx.1

variable (R) in
@[simp] lemma extremePoints_empty : extremePoints R (∅ : Set X) = ∅ :=
  subset_empty_iff.1 extremePoints_subset_self

variable (R x) in
@[simp] lemma extremePoints_singleton : extremePoints R ({x} : Set X) = {x} :=
  extremePoints_subset_self.antisymm <| singleton_subset_iff.2 <| isExtremeIn_singleton.1 .rfl

lemma inter_extremePoints_subset_extremePoints_of_subset (hts : t ⊆ s) :
    t ∩ extremePoints R s ⊆ extremePoints R t :=
  fun _ ⟨hxt, hxs⟩ ↦ ⟨hxt, fun _ hw ↦ hxs.2 (hw.trans hts)⟩

lemma IsExtremeIn.extremePoints_subset_extremePoints (hts : IsExtremeIn R t s) :
    extremePoints R t ⊆ extremePoints R s :=
  fun _ ↦ by simpa only [← isExtremeIn_singleton] using fun hx ↦ hx.trans hts

lemma IsExtremeIn.extremePoints_eq_inter (hts : IsExtremeIn R t s) :
    extremePoints R t = t ∩ extremePoints R s :=
  subset_antisymm (fun _ hx ↦ ⟨hx.1, hts.extremePoints_subset_extremePoints hx⟩)
    (inter_extremePoints_subset_extremePoints_of_subset hts.subset)

@[nontriviality]
lemma extremePoints_eq_self_of_subsingleton [Subsingleton X] (s : Set X) : extremePoints R s = s :=
  extremePoints_subset_self.antisymm fun _ h ↦ ⟨h, fun _ _ _ ↦ Subsingleton.elim ..⟩

lemma extremePoints_convexHull_subset : extremePoints R (convexHull R s) ⊆ s := by
  rintro x hx
  by_contra h
  exact (convexHull_min (subset_sdiff.2 ⟨subset_convexHull_self, disjoint_singleton_right.2 h⟩)
    ((isExtremeIn_singleton.2 hx).isConvexSet_sdiff .convexHull) hx.1).2 rfl

/-- A set and its convex hull have the same extreme points. -/
@[simp] lemma extremePoints_convexHull (s : Set X) :
    extremePoints R (convexHull R s) = extremePoints R s := by
  refine subset_antisymm (fun x hx ↦ inter_extremePoints_subset_extremePoints_of_subset
    subset_convexHull_self ⟨extremePoints_convexHull_subset hx, hx⟩) fun x hx ↦ ?_
  refine mem_extremePoints_iff_support_subset.2
    ⟨subset_convexHull_self hx.1, fun w hw hwx y hy ↦ ?_⟩
  -- Write each point of `w` as a convex combination of points of `s`, and flatten.
  have : Nonempty X := ⟨x⟩
  choose! u hus hu using fun y (hy : w.weights y ≠ 0) ↦
    mem_convexHull_iff_exists_sConvexComb.1 (hw (by simpa using hy))
  have huw : (w.iConvexComb u).sConvexComb = x := by
    rw [← hwx]
    simp_rw [← iConvexComb_id, ← iConvexComb_assoc]
    exact iConvexComb_congr rfl fun y hy ↦ by simp [hu y hy]
  have key := support_weights_subset_singleton.2 <|
    hx.2 (StdSimplex.support_weights_iConvexComb_subset.2 hus) huw
  rw [SetLike.mem_coe, mem_support_iff] at hy
  have huy := support_weights_subset_singleton.1 <|
    StdSimplex.support_weights_iConvexComb_subset.1 key y hy
  simpa [huy, eq_comm] using hu y hy

@[simp]
lemma extremePoints_prod (s : Set X) (t : Set Y) :
    extremePoints R (s ×ˢ t) = extremePoints R s ×ˢ extremePoints R t := by
  ext ⟨x, y⟩
  constructor
  · refine fun h ↦ ⟨mem_extremePoints_iff_support_subset.2 ⟨h.1.1, fun w hw hwx x' hx' ↦ ?_⟩,
      mem_extremePoints_iff_support_subset.2 ⟨h.1.2, fun w hw hwy y' hy' ↦ ?_⟩⟩
    · exact congrArg Prod.fst <| eq_of_mem_extremePoints_of_iConvexComb_eq h (f := (·, y))
        (fun i hi ↦ ⟨hw (by simpa using hi), h.1.2⟩) (by ext <;> simp [hwx]) (by simpa using hx')
    · exact congrArg Prod.snd <| eq_of_mem_extremePoints_of_iConvexComb_eq h (f := (x, ·))
        (fun i hi ↦ ⟨h.1.1, hw (by simpa using hi)⟩) (by ext <;> simp [hwy]) (by simpa using hy')
  · rintro ⟨hx, hy⟩
    refine mem_extremePoints_iff_support_subset.2 ⟨⟨hx.1, hy.1⟩, fun w hw hwxy z hz ↦ ?_⟩
    rw [SetLike.mem_coe, mem_support_iff] at hz
    exact Prod.ext
      (eq_of_mem_extremePoints_of_iConvexComb_eq hx (fun i hi ↦ (hw (by simpa using hi)).1)
        (congrArg Prod.fst hwxy) hz)
      (eq_of_mem_extremePoints_of_iConvexComb_eq hy (fun i hi ↦ (hw (by simpa using hi)).2)
        (congrArg Prod.snd hwxy) hz)

@[simp]
lemma extremePoints_pi {X : ι → Type*} [∀ i, ConvexSpace R (X i)] (s : ∀ i, Set (X i)) :
    extremePoints R (univ.pi s) = univ.pi fun i ↦ extremePoints R (s i) := by
  classical
  ext x
  constructor
  · refine fun h i _ ↦ mem_extremePoints_iff_support_subset.2
      ⟨h.1 i trivial, fun w hw hwx y hy ↦ ?_⟩
    rw [mem_singleton_iff, ← update_self i y x]
    refine congrFun (eq_of_mem_extremePoints_of_iConvexComb_eq h (w := w) (f := update x i)
      (fun z hz ↦ ?_) ?_ (by simpa using hy)) i
    · exact update_mem_pi_iff.2 ⟨fun j _ ↦ h.1 j trivial, fun _ ↦ hw (by simpa using hz)⟩
    · ext j
      obtain rfl | hji := eq_or_ne j i <;> simp [*]
  · refine fun h ↦ mem_extremePoints_iff_support_subset.2
      ⟨fun i hi ↦ (h i hi).1, fun w hw hwx y hy ↦ funext fun i ↦ ?_⟩
    exact eq_of_mem_extremePoints_of_iConvexComb_eq (h i trivial)
      (fun z hz ↦ hw (by simpa using hz) i trivial) (congrFun hwx i) (by simpa using hy)

/-- The image of the extreme points of `s` under an injective affine map `f` is the set of extreme
points of the image of `s`. -/
lemma image_extremePoints {f : X → Y} (hf : IsAffineMap R f) (hfi : Injective f) (s : Set X) :
    f '' extremePoints R s = extremePoints R (f '' s) := by
  refine subset_antisymm ?_ ?_
  · rintro _ ⟨x, hx, rfl⟩
    refine ⟨mem_image_of_mem _ hx.1, fun w hw hwx ↦ ?_⟩
    obtain ⟨w, rfl⟩ : w ∈ range (StdSimplex.map f) := by
      refine (StdSimplex.mem_range_map_iff ..).2 fun y hy ↦ ?_
      contrapose! hy
      exact image_subset_range _ _ (hw (by simpa using hy))
    rw [← hf.map_sConvexComb] at hwx
    rw [hx.2 (fun y hy ↦ ?_) (hfi hwx), StdSimplex.map_single]
    classical
    rw [← hfi.mem_set_image]
    refine hw ?_
    simpa using mem_image_of_mem f hy
  · rintro _ ⟨⟨x, hx, rfl⟩, hfx⟩
    have hfx := (isExtremeIn_singleton.2 ⟨mem_image_of_mem f hx, hfx⟩).preimage hf
    rw [hfi.preimage_image, ← image_singleton, hfi.preimage_image, isExtremeIn_singleton] at hfx
    exact mem_image_of_mem _ hfx

end Semiring

section DivisionSemiring
variable [DivisionSemiring K] [LinearOrder K] [IsStrictOrderedRing K] [ConvexSpace K X]
  {s t : Set X} {x : X}

/-- Isolate a point from a nontrivial convex combination. -/
private lemma exists_sConvexComb_eq_convexCombPair {w : StdSimplex K X} (hx : w.weights x ≠ 0)
    (hw : w ≠ .single x) :
    ∃ (a b : K) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1) (w' : StdSimplex K X),
      (w'.weights.support : Set X) = ↑w.weights.support \ {x} ∧
        w.sConvexComb = convexCombPair a b ha.le hb.le hab x w'.sConvexComb := by
  classical
  have hw' : ∃ y ∈ ({x} : Set X)ᶜ, w.weights y ≠ 0 := by
    contrapose! hw
    refine support_weights_subset_singleton.1 fun y hy ↦ ?_
    by_contra hyx
    exact mem_support_iff.1 hy (hw y hyx)
  have hpos (p : X → Prop) [DecidablePred p] (hp : ∃ y, p y ∧ w.weights y ≠ 0) :
      0 < (w.weights.filter p).sum fun _ k ↦ k := by
    obtain ⟨y, hpy, hy⟩ := hp
    exact Finset.sum_pos' (by simp [filter_apply, apply_ite])
      ⟨y, by simp [hpy, hy], by simpa [hpy] using (w.weights_nonneg y).lt_of_ne' hy⟩
  refine ⟨_, _, hpos (· ∈ ({x} : Set X)) ⟨x, rfl, hx⟩, hpos (· ∉ ({x} : Set X)) hw', by simp,
    w.restrict {x}ᶜ hw', by ext; simp, ?_⟩
  conv_lhs => rw [← w.convexCombPair_restrict_restrict_compl {x} ⟨x, rfl, hx⟩ hw']
  rw [sConvexComb_convexCombPair, StdSimplex.restrict_singleton, sConvexComb_single]

/-- Extremeness in a convex set can be checked via binary combinations if the scalars form a
division semiring.

The condition is stated for the first point only, but by symmetry it holds for the second one too.
See `Convexity.IsExtremeIn.right_mem_of_convexCombPair_mem`. -/
lemma isExtremeIn_iff_convexCombPair (hs : IsConvexSet K s) :
    IsExtremeIn K t s ↔ t ⊆ s ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ (a b : K) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1),
        convexCombPair a b ha.le hb.le hab x y ∈ t → x ∈ t where
  mp h := ⟨h.subset, fun _ hx _ hy _ _ ha hb hab ↦
    h.left_mem_of_convexCombPair_mem hx hy ha hb.le hab⟩
  mpr h := by
    refine ⟨h.1, fun w hws hwt x hx ↦ ?_⟩
    obtain rfl | hw := eq_or_ne w (.single x)
    · simpa using hwt
    obtain ⟨a, b, ha, hb, hab, w', hw', hww'⟩ :=
      exists_sConvexComb_eq_convexCombPair (by simpa using hx) hw
    exact h.2 x (hws hx) _ (hs.sConvexComb_mem <| hw' ▸ sdiff_subset.trans hws) a b ha hb hab
      (hww' ▸ hwt)

/-- Being a face of a convex set can be checked via binary combinations if the scalars form a
division semiring. -/
lemma isFaceOf_iff_convexCombPair (hs : IsConvexSet K s) :
    IsFaceOf K t s ↔ IsConvexSet K t ∧ t ⊆ s ∧
      ∀ x ∈ s, ∀ y ∈ s, ∀ (a b : K) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1),
        convexCombPair a b ha.le hb.le hab x y ∈ t → x ∈ t := by
  rw [isFaceOf_iff, isExtremeIn_iff_convexCombPair hs, and_comm]

/-- Being an extreme point of a convex set can be checked via binary combinations if the scalars
form a division semiring. -/
lemma mem_extremePoints_iff_convexCombPair (hs : IsConvexSet K s) :
    x ∈ extremePoints K s ↔ x ∈ s ∧
      ∀ y ∈ s, ∀ z ∈ s, ∀ (a b : K) (ha : 0 < a) (hb : 0 < b) (hab : a + b = 1),
        convexCombPair a b ha.le hb.le hab y z = x → y = x := by
  simp [← isExtremeIn_singleton, isExtremeIn_iff_convexCombPair hs]

variable [IsCancelConvexSpace K X]

/-- A useful restatement allowing the weights to merely be nonnegative: `x` is an extreme point of
a convex set `s` iff the only ways to write `x` as a binary convex combination of points of `s` are
the ones having `x` as one of the two points. -/
lemma mem_extremePoints_iff_forall_nonneg (hs : IsConvexSet K s) :
    x ∈ extremePoints K s ↔ x ∈ s ∧
      ∀ y ∈ s, ∀ z ∈ s, ∀ (a b : K) (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1),
        convexCombPair a b ha hb hab y z = x → y = x ∨ z = x := by
  rw [mem_extremePoints_iff_convexCombPair hs]
  refine and_congr_right fun hxs ↦ ⟨fun h y hy z hz a b ha hb hab hmem ↦ ?_,
    fun h y hy z hz a b ha hb hab hmem ↦ ?_⟩
  · obtain rfl | ha' := ha.eq_or_lt
    · obtain rfl : b = 1 := by simpa using hab
      exact .inr (by simpa using hmem)
    obtain rfl | hb' := hb.eq_or_lt
    · obtain rfl : a = 1 := by simpa using hab
      exact .inl (by simpa using hmem)
    exact .inl (h y hy z hz a b ha' hb' hab hmem)
  · obtain hy' | rfl := h y hy z hz a b ha.le hb.le hab hmem
    · exact hy'
    simpa [ha.ne'] using hmem

/-- A point of `s` is extreme iff it is not a convex combination of the other points of `s`. -/
lemma mem_extremePoints_iff_mem_sdiff_convexHull_sdiff :
    x ∈ extremePoints K s ↔ x ∈ s \ convexHull K (s \ {x}) := by
  refine and_congr_right fun hxs ↦ ⟨fun h hx ↦ ?_, fun h w hws hwx ↦ ?_⟩
  · obtain ⟨w, hws, hwx⟩ := mem_convexHull_iff_exists_sConvexComb.1 hx
    obtain rfl := h (hws.trans sdiff_subset) hwx
    simp at hws
  by_contra hw
  by_cases hx : w.weights x = 0
  · exact h <| mem_convexHull_iff_exists_sConvexComb.2
      ⟨w, subset_sdiff_singleton hws (by simpa using hx), hwx⟩
  obtain ⟨a, b, ha, hb, hab, w', hw', hww'⟩ := exists_sConvexComb_eq_convexCombPair hx hw
  rw [hwx, eq_comm, convexCombPair_eq_left, or_iff_left hb.ne'] at hww'
  exact h <| mem_convexHull_iff_exists_sConvexComb.2 ⟨w', hw' ▸ sdiff_subset_sdiff_left hws, hww'⟩

lemma mem_extremePoints_iff_isConvexSet_sdiff (hs : IsConvexSet K s) :
    x ∈ extremePoints K s ↔ x ∈ s ∧ IsConvexSet K (s \ {x}) := by
  rw [mem_extremePoints_iff_mem_sdiff_convexHull_sdiff, hs.sdiff_singleton_iff_notMem_convexHull,
    mem_sdiff]

end DivisionSemiring
end Convexity
