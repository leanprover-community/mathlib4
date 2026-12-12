/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Geometry.Manifold.IsManifold.InteriorBoundary
public import Mathlib.Geometry.Manifold.Orientation

import Mathlib.Analysis.Calculus.ContDiff.WithLp

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Constructing examples of manifolds over ℝ

We introduce the necessary bits to be able to define manifolds modelled over `ℝ^n`, boundaryless
or with boundary or with corners. As a concrete example, we construct explicitly the manifold with
boundary structure on the real interval `[x, y]`, and prove that its boundary is indeed `{x, y}`
whenever `x < y`. As a corollary, a product `M × [x, y]` with a manifold `M` without boundary
has boundary `M × {x, y}`.

More specifically, we introduce

* `modelWithCornersEuclideanHalfSpace n :
  ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n)` for the model space
  used to define `n`-dimensional real manifolds with boundary
* `modelWithCornersEuclideanQuadrant n :
  ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanQuadrant n)` for the model space used
  to define `n`-dimensional real manifolds with corners

## Notation

In the scope `Manifold`, we introduce the notations

* `𝓡 n` for the identity model with corners on `EuclideanSpace ℝ (Fin n)`
* `𝓡∂ n` for `modelWithCornersEuclideanHalfSpace n`.

For instance, if a manifold `M` is boundaryless, smooth and modelled on `EuclideanSpace ℝ (Fin m)`,
and `N` is smooth with boundary modelled on `EuclideanHalfSpace n`, and `f : M → N` is a smooth
map, then the derivative of `f` can be written simply as `mfderiv (𝓡 m) (𝓡∂ n) f` (as to why the
model with corners cannot be implicit, see the discussion in
`Geometry.Manifold.IsManifold`).

## Implementation notes

The manifold structure on the interval `[x, y] = Icc x y` requires the assumption `x < y` as a
typeclass. We provide it as `[Fact (x < y)]`.
-/

@[expose] public section

noncomputable section

open Set Function WithLp

open scoped Manifold ContDiff ENNReal

/-- The half-space in `ℝ^n`, used to model manifolds with boundary. We only define it when
`1 ≤ n`, as the definition only makes sense in this case.
-/
@[implicit_reducible, wikidata Q644719]
def EuclideanHalfSpace (n : ℕ) [NeZero n] : Type :=
  { x : EuclideanSpace ℝ (Fin n) // 0 ≤ x 0 }
deriving TopologicalSpace

/--
The quadrant in `ℝ^n`, used to model manifolds with corners, made of all vectors with nonnegative
coordinates.
-/
@[implicit_reducible]
def EuclideanQuadrant (n : ℕ) : Type :=
  { x : EuclideanSpace ℝ (Fin n) // ∀ i : Fin n, 0 ≤ x i }
deriving TopologicalSpace

section

/- Register class instances for Euclidean half-space and quadrant, that cannot be noticed
without the following reducibility attribute (which is only set in this section). -/

variable {n : ℕ}

instance {n : ℕ} [NeZero n] : Zero (EuclideanHalfSpace n) := ⟨⟨0, by simp⟩⟩

instance {n : ℕ} : Zero (EuclideanQuadrant n) := ⟨⟨0, by simp⟩⟩

instance [NeZero n] : Inhabited (EuclideanHalfSpace n) :=
  ⟨0⟩

instance : Inhabited (EuclideanQuadrant n) :=
  ⟨0⟩

@[ext]
theorem EuclideanQuadrant.ext (x y : EuclideanQuadrant n) (h : x.val = y.val) : x = y :=
  Subtype.ext h

@[ext]
theorem EuclideanHalfSpace.ext [NeZero n] (x y : EuclideanHalfSpace n)
    (h : x.val = y.val) : x = y :=
  Subtype.ext h

theorem EuclideanHalfSpace.convex [NeZero n] :
    Convex ℝ { x : EuclideanSpace ℝ (Fin n) | 0 ≤ x 0 } :=
  fun _ hx _ hy _ _ _ _ _ ↦ by dsimp at hx hy ⊢; positivity

theorem EuclideanQuadrant.convex :
    Convex ℝ { x : EuclideanSpace ℝ (Fin n) | ∀ i, 0 ≤ x i } :=
  fun _ hx _ hy _ _ _ _ _ i ↦ by dsimp at hx hy ⊢; specialize hx i; specialize hy i; positivity

instance EuclideanHalfSpace.pathConnectedSpace [NeZero n] :
    PathConnectedSpace (EuclideanHalfSpace n) :=
  isPathConnected_iff_pathConnectedSpace.mp <| convex.isPathConnected ⟨0, by simp⟩

instance EuclideanQuadrant.pathConnectedSpace : PathConnectedSpace (EuclideanQuadrant n) :=
  isPathConnected_iff_pathConnectedSpace.mp <| convex.isPathConnected ⟨0, by simp⟩

instance [NeZero n] : LocallyPathConnectedSpace (EuclideanHalfSpace n) :=
  EuclideanHalfSpace.convex.locallyPathConnectedSpace

instance : LocallyPathConnectedSpace (EuclideanQuadrant n) :=
  EuclideanQuadrant.convex.locallyPathConnectedSpace

theorem range_euclideanHalfSpace (n : ℕ) [NeZero n] :
    range (Subtype.val : EuclideanHalfSpace n → _) = { y | 0 ≤ y 0 } :=
  Subtype.range_coe_subtype

@[simp]
theorem interior_halfSpace {n : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n) :
    interior { y : PiLp p (fun _ : Fin n ↦ ℝ) | a ≤ y i } = { y | a < y i } := by
  let f : PiLp p (fun _ : Fin n ↦ ℝ) → ℝ := fun x ↦ x i
  change interior (f ⁻¹' Ici a) = f ⁻¹' Ioi a
  rw [← (PiLp.isOpenMap_apply p _ i).preimage_interior_eq_interior_preimage, interior_Ici]
  fun_prop

@[simp]
theorem closure_halfSpace {n : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n) :
    closure { y : PiLp p (fun _ : Fin n ↦ ℝ) | a ≤ y i } = { y | a ≤ y i } := by
  let f : PiLp p (fun _ : Fin n ↦ ℝ) → ℝ := fun x ↦ x i
  change closure (f ⁻¹' Ici a) = f ⁻¹' Ici a
  rw [← (PiLp.isOpenMap_apply p _ i).preimage_closure_eq_closure_preimage, closure_Ici]
  fun_prop

@[simp]
theorem closure_open_halfSpace {n : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n) :
    closure { y : PiLp p (fun _ : Fin n ↦ ℝ) | a < y i } = { y | a ≤ y i } := by
  let f : PiLp p (fun _ : Fin n ↦ ℝ) → ℝ := fun x ↦ x i
  change closure (f ⁻¹' Ioi a) = f ⁻¹' Ici a
  rw [← (PiLp.isOpenMap_apply p _ i).preimage_closure_eq_closure_preimage, closure_Ioi]
  fun_prop

@[simp]
theorem frontier_halfSpace {n : ℕ} (p : ℝ≥0∞) (a : ℝ) (i : Fin n) :
    frontier { y : PiLp p (fun _ : Fin n ↦ ℝ) | a ≤ y i } = { y | a = y i } := by
  rw [frontier, closure_halfSpace, interior_halfSpace]
  ext y
  simpa only [mem_sdiff, mem_ofPred_eq, not_lt] using antisymm_iff

theorem range_euclideanQuadrant (n : ℕ) :
    range (Subtype.val : EuclideanQuadrant n → _) = { y | ∀ i : Fin n, 0 ≤ y i } :=
  Subtype.range_coe_subtype

@[simp]
theorem interior_quadrant {n : ℕ} (p : ℝ≥0∞) (a : ℝ) :
    interior { y : PiLp p (fun _ : Fin n ↦ ℝ) | ∀ i : Fin n, a ≤ y i } =
      { y | ∀ i : Fin n, a < y i } := by
  let f i : PiLp p (fun _ : Fin n ↦ ℝ) → ℝ := fun x ↦ x i
  have h : { y : PiLp p (fun _ : Fin n ↦ ℝ) | ∀ i : Fin n, a ≤ y i } = ⋂ i, (f i) ⁻¹' Ici a := by
    ext; simp; rfl
  have h' : { y : PiLp p (fun _ : Fin n ↦ ℝ) | ∀ i : Fin n, a < y i } = ⋂ i, (f i) ⁻¹' Ioi a := by
    ext; simp; rfl
  rw [h, h', interior_iInter_of_finite]
  apply iInter_congr fun i ↦ ?_
  rw [← (PiLp.isOpenMap_apply p _ i).preimage_interior_eq_interior_preimage, interior_Ici]
  fun_prop

@[deprecated (since := "2026-09-30")] alias interior_euclideanQuadrant := interior_quadrant

@[simp]
theorem closure_quadrant {n : ℕ} (p : ℝ≥0∞) (a : ℝ) :
    closure { y : PiLp p (fun _ : Fin n ↦ ℝ) | ∀ i : Fin n, a ≤ y i } =
      { y | ∀ i : Fin n, a ≤ y i } := by
  rw [closure_eq_iff_isClosed]
  have h : ∀ t ∈ {{y : PiLp p (fun _ : Fin n ↦ ℝ) | a ≤ y i } | i : Fin n}, IsClosed t := by
    rintro - ⟨i, rfl⟩
    rw [← closure_eq_iff_isClosed]
    exact closure_halfSpace p a i
  convert isClosed_sInter h
  simp

@[simp]
theorem frontier_quadrant {n : ℕ} (p : ℝ≥0∞) (a : ℝ) :
    frontier { y : PiLp p (fun _ : Fin n ↦ ℝ) | ∀ i : Fin n, a ≤ y i } =
      { y | (∀ i : Fin n, a ≤ y i) ∧ ∃ i : Fin n, a = y i } := by
  rw [frontier, closure_quadrant, interior_quadrant]
  ext; grind

end

/--
Definition of the model with corners `(EuclideanSpace ℝ (Fin n), EuclideanHalfSpace n)`, used as
a model for manifolds with boundary. In the scope `Manifold`, use the shortcut `𝓡∂ n`.
-/
def modelWithCornersEuclideanHalfSpace (n : ℕ) [NeZero n] :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n) where
  toFun := Subtype.val
  invFun x := ⟨toLp 2 (update x 0 (max (x 0) 0)), by simp⟩
  source := univ
  target := { x | 0 ≤ x 0 }
  map_source' x _ := x.property
  map_target' _ _ := mem_univ _
  left_inv' := fun ⟨xval, xprop⟩ _ => by
    rw [Subtype.mk_eq_mk, ← WithLp.equiv_symm_apply, Equiv.symm_apply_eq, update_eq_iff]
    exact ⟨max_eq_left xprop, fun i _ => rfl⟩
  right_inv' _ hx := by
    rw [Subtype.coe_mk, ← WithLp.equiv_symm_apply, Equiv.symm_apply_eq, update_eq_iff]
    exact ⟨max_eq_left hx, fun _ _ => rfl⟩
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [range_euclideanHalfSpace n]
    exact EuclideanHalfSpace.convex (n := n)
  nonempty_interior' := by
    rw [range_euclideanHalfSpace, interior_halfSpace]
    exact ⟨toLp 2 fun i ↦ 1, by simp⟩
  continuous_toFun := continuous_subtypeVal
  continuous_invFun :=
    ((PiLp.continuous_toLp 2 _).comp <| (PiLp.continuous_ofLp 2 _).update 0 <|
      (PiLp.continuous_apply 2 _ 0).max continuous_const).subtype_mk _

/--
Definition of the model with corners `(EuclideanSpace ℝ (Fin n), EuclideanQuadrant n)`, used as a
model for manifolds with corners -/
def modelWithCornersEuclideanQuadrant (n : ℕ) :
    ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanQuadrant n) where
  toFun := Subtype.val
  invFun x := ⟨toLp 2 fun i ↦ max (x i) 0,
    fun i ↦ by simp only [le_sup_right]⟩
  source := univ
  target := { x | ∀ i, 0 ≤ x i }
  map_source' x _ := x.property
  map_target' _ _ := mem_univ _
  left_inv' x _ := by ext i; simp only [x.property i, sup_of_le_left]
  right_inv' x hx := by ext1 i; simp only [hx i, sup_of_le_left]
  source_eq := rfl
  convex_range' := by
    simp only [instIsRCLikeNormedField, ↓reduceDIte]
    apply Convex.convex_isRCLikeNormedField
    rw [range_euclideanQuadrant]
    exact EuclideanQuadrant.convex
  nonempty_interior' := by
    rw [range_euclideanQuadrant, interior_quadrant]
    exact ⟨toLp 2 fun i ↦ 1, by simp⟩
  continuous_toFun := continuous_subtypeVal
  continuous_invFun := Continuous.subtype_mk ((PiLp.continuous_toLp 2 _).comp
    (continuous_pi fun i ↦ ((PiLp.continuous_apply 2 _ i).max continuous_const))) _

/-- The model space used to define `n`-dimensional real manifolds without boundary. -/
scoped[Manifold]
  notation3 "𝓡 " n =>
    (modelWithCornersSelf ℝ (EuclideanSpace ℝ (Fin n)) :
      ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanSpace ℝ (Fin n)))

/-- The model space used to define `n`-dimensional real manifolds with boundary. -/
scoped[Manifold]
  notation3 "𝓡∂ " n =>
    (modelWithCornersEuclideanHalfSpace n :
      ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanHalfSpace n))

/-- The model space used to define `n`-dimensional real manifolds with corners. -/
scoped[Manifold]
  notation3 "𝓡c " n =>
    (modelWithCornersEuclideanQuadrant n :
      ModelWithCorners ℝ (EuclideanSpace ℝ (Fin n)) (EuclideanQuadrant n))

lemma modelWithCornersEuclideanHalfSpace_toFun (n : ℕ) [NeZero n] :
    (𝓡∂ n : _ → _) = Subtype.val := rfl

@[simp]
lemma modelWithCornersEuclideanHalfSpace_apply (n : ℕ) [NeZero n] {p : EuclideanHalfSpace n} :
    (𝓡∂ n) p = p.val := rfl

lemma modelWithCornersEuclideanHalfSpace_symm_apply {n : ℕ} [NeZero n]
    (x : EuclideanSpace ℝ (Fin n)) :
    (𝓡∂ n).symm x = ⟨toLp 2 (update x 0 (max (x 0) 0)), by simp⟩ := rfl

lemma modelWithCornersEuclideanHalfSpace_symm_apply_of_le {n : ℕ} [NeZero n]
    {x : EuclideanSpace ℝ (Fin n)} (hx : 0 ≤ x 0) :
    (𝓡∂ n).symm x = ⟨x, hx⟩ := by
  simp [modelWithCornersEuclideanHalfSpace_symm_apply, hx]

lemma modelWithCornersEuclideanHalfSpace_zero {n : ℕ} [NeZero n] : (𝓡∂ n) 0 = 0 := rfl

lemma range_modelWithCornersEuclideanHalfSpace (n : ℕ) [NeZero n] :
    range (𝓡∂ n) = { y | 0 ≤ y 0 } := range_euclideanHalfSpace n

lemma interior_range_modelWithCornersEuclideanHalfSpace (n : ℕ) [NeZero n] :
    interior (range (𝓡∂ n)) = { y | 0 < y 0 } := by
  calc interior (range (𝓡∂ n))
    _ = interior ({ y | 0 ≤ y 0}) := by
      congr 1
      exact range_euclideanHalfSpace n
    _ = { y | 0 < y 0 } := interior_halfSpace _ _ _

lemma frontier_range_modelWithCornersEuclideanHalfSpace (n : ℕ) [NeZero n] :
    frontier (range (𝓡∂ n)) = { y | 0 = y 0 } := by
  calc frontier (range (𝓡∂ n))
    _ = frontier ({ y | 0 ≤ y 0 }) := by
      congr 1
      exact range_euclideanHalfSpace n
    _ = { y | 0 = y 0 } := frontier_halfSpace 2 _ _

@[simp]
lemma modelWithCornersEuclideanQuadrant_apply (n : ℕ) {p : EuclideanQuadrant n} :
    (𝓡c n) p = p.val := rfl

lemma modelWithCornersEuclideanQuadrant_symm_apply {n : ℕ} (x : EuclideanSpace ℝ (Fin n)) :
    (𝓡c n).symm x = ⟨toLp 2 fun i ↦ max (x i) 0,
    fun i ↦ by simp only [le_sup_right]⟩ := rfl

lemma modelWithCornersEuclideanQuadrant_symm_apply_of_le {n : ℕ}
    {x : EuclideanSpace ℝ (Fin n)} (hx : ∀ i, 0 ≤ x i) :
    (𝓡c n).symm x = ⟨x, hx⟩ := by
  simp [modelWithCornersEuclideanQuadrant_symm_apply, hx]

lemma modelWithCornersEuclideanQuadrant_zero {n : ℕ} : (𝓡c n) 0 = 0 := rfl

lemma range_modelWithCornersEuclideanQuadrant (n : ℕ) :
    range (𝓡c n) = { y | ∀ i, 0 ≤ y i } := range_euclideanQuadrant n

lemma interior_range_modelWithCornersEuclideanQuadrant (n : ℕ) :
    interior (range (𝓡c n)) = { y | ∀ i, 0 < y i } := by
  calc interior (range (𝓡c n))
    _ = interior ({ y | ∀ i, 0 ≤ y i}) := by
      congr 1
      apply range_euclideanQuadrant n
    _ = { y | ∀ i, 0 < y i } := interior_quadrant _ _

lemma frontier_range_modelWithCornersEuclideanQuadrant (n : ℕ) :
    frontier (range (𝓡c n)) = { y | (∀ i : Fin n, 0 ≤ y i) ∧ ∃ i : Fin n, 0 = y i } := by
  calc frontier (range (𝓡c n))
    _ = frontier ({ y | ∀ i, 0 ≤ y i }) := by
      congr
      apply range_euclideanQuadrant
    _ = { y | (∀ i : Fin n, 0 ≤ y i) ∧ ∃ i : Fin n, 0 = y i } := frontier_quadrant 2 _

/-- The left chart for the topological space `[x, y]`, defined on `[x,y)` and sending `x` to `0` in
`EuclideanHalfSpace 1`.
-/
def IccLeftChart (x y : ℝ) [h : Fact (x < y)] :
    OpenPartialHomeomorph (Icc x y) (EuclideanHalfSpace 1) where
  source := { z : Icc x y | z.val < y }
  target := { z : EuclideanHalfSpace 1 | z.val 0 < y - x }
  toFun := fun z : Icc x y => ⟨toLp 2 fun _ ↦ z.val - x, sub_nonneg.mpr z.property.1⟩
  invFun z := ⟨min (z.val 0 + x) y, by simp [z.prop, h.out.le]⟩
  map_source' := by simp
  map_target' := by
    simp only [min_lt_iff, mem_ofPred_eq]; intro z hz; left
    linarith
  left_inv' := by
    rintro ⟨z, hz⟩ h'z
    simp only [mem_ofPred_eq, mem_Icc] at hz h'z
    simp only [Fin.isValue, sub_add_cancel, hz, inf_of_le_left]
  right_inv' := by
    rintro ⟨z, hz⟩ h'z
    rw [Subtype.mk_eq_mk]
    ext i
    dsimp at hz h'z
    have A : x + z 0 ≤ y := by linarith
    rw [Subsingleton.elim i 0]
    simp only [Fin.isValue, add_comm, A, inf_of_le_left, add_sub_cancel_left]
  open_source :=
    haveI : IsOpen { z : ℝ | z < y } := isOpen_Iio
    this.preimage continuous_subtypeVal
  open_target := by
    have : IsOpen { z : ℝ | z < y - x } := isOpen_Iio
    have : IsOpen { z : EuclideanSpace ℝ (Fin 1) | z 0 < y - x } :=
      this.preimage (@PiLp.continuous_apply 2 (Fin 1) (fun _ => ℝ) _ 0)
    exact this.preimage continuous_subtypeVal
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

variable {x y : ℝ} [hxy : Fact (x < y)]

lemma IccLeftChart_apply (z : Icc x y) :
    IccLeftChart x y z = ⟨toLp 2 fun _ ↦ z.val - x, by aesop⟩ :=
  rfl

lemma IccLeftChart_symm_apply (x y : ℝ) [h : Fact (x < y)] (z : EuclideanHalfSpace 1) :
    (IccLeftChart x y).symm z = ⟨min (z.val 0 + x) y, by simp [z.prop, h.out.le]⟩ :=
  rfl

lemma IccLeftChart_symm_apply_of_le {z : EuclideanHalfSpace 1} (hz : z.val 0 ≤ y - x) :
    (IccLeftChart x y).symm z =
      ⟨z.val 0 + x, by simpa [z.prop, hxy.out.le, ← le_add_neg_iff_add_le]⟩ := by
  ext
  simp only [IccLeftChart_symm_apply, inf_eq_left]
  linarith

namespace Fact.Manifold

scoped instance : Fact (x ≤ y) := Fact.mk hxy.out.le

end Fact.Manifold

open Fact.Manifold

lemma IccLeftChart_extend_bot : (IccLeftChart x y).extend (𝓡∂ 1) ⊥ = 0 := by
  norm_num [IccLeftChart, modelWithCornersEuclideanHalfSpace_zero]
  congr

lemma iccLeftChart_extend_zero {p : Set.Icc x y} :
    (IccLeftChart x y).extend (𝓡∂ 1) p 0 = p.val - x := rfl

lemma IccLeftChart_extend_interior_pos {p : Set.Icc x y} (hp : x < p.val ∧ p.val < y) :
    0 < (IccLeftChart x y).extend (𝓡∂ 1) p 0 := by
  simp_rw [iccLeftChart_extend_zero]
  simp [hp.1]

lemma IccLeftChart_extend_bot_mem_frontier :
    (IccLeftChart x y).extend (𝓡∂ 1) ⊥ ∈ frontier (range (𝓡∂ 1)) := by
  rw [IccLeftChart_extend_bot, frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_ofPred, PiLp.zero_apply]

/-- The right chart for the topological space `[x, y]`, defined on `(x,y]` and sending `y` to `0` in
`EuclideanHalfSpace 1`.
-/
def IccRightChart (x y : ℝ) [h : Fact (x < y)] :
    OpenPartialHomeomorph (Icc x y) (EuclideanHalfSpace 1) where
  source := { z : Icc x y | x < z.val }
  target := { z : EuclideanHalfSpace 1 | z.val 0 < y - x }
  toFun z := ⟨toLp 2 fun _ ↦ y - z.val, sub_nonneg.mpr z.property.2⟩
  invFun z :=
    ⟨max (y - z.val 0) x, by simp [z.prop, h.out.le, sub_eq_add_neg]⟩
  map_source' := by simp
  map_target' := by
    simp only [lt_max_iff, mem_ofPred_eq]; intro z hz; left
    linarith
  left_inv' := by
    rintro ⟨z, hz⟩ h'z
    simp only [mem_ofPred_eq, mem_Icc] at hz h'z
    simp only [Fin.isValue, sub_eq_add_neg, neg_add_rev, neg_neg,
      add_neg_cancel_comm_assoc, hz, sup_of_le_left]
  right_inv' := by
    rintro ⟨z, hz⟩ h'z
    rw [Subtype.mk_eq_mk]
    ext i
    dsimp at hz h'z
    have A : x ≤ y - z 0 := by linarith
    rw [Subsingleton.elim i 0]
    simp only [Fin.isValue, A, sup_of_le_left, sub_sub_cancel]
  open_source :=
    haveI : IsOpen { z : ℝ | x < z } := isOpen_Ioi
    this.preimage continuous_subtypeVal
  open_target := by
    have : IsOpen { z : ℝ | z < y - x } := isOpen_Iio
    have : IsOpen { z : EuclideanSpace ℝ (Fin 1) | z 0 < y - x } :=
      this.preimage (@PiLp.continuous_apply 2 (Fin 1) (fun _ ↦ ℝ) _ 0)
    exact this.preimage continuous_subtypeVal
  continuousOn_toFun := by fun_prop
  continuousOn_invFun := by fun_prop

lemma IccRightChart_apply (z : Icc x y) :
    IccRightChart x y z = ⟨toLp 2 fun _ ↦ y - z.val, by aesop⟩ :=
  rfl

lemma IccRightChart_symm_apply (x y : ℝ) [h : Fact (x < y)] (z : EuclideanHalfSpace 1) :
    (IccRightChart x y).symm z =
      ⟨max (y - z.val 0) x, by simp [z.prop, h.out.le, sub_eq_add_neg]⟩ :=
  rfl

lemma IccRightChart_symm_apply_of_le {z : EuclideanHalfSpace 1} (hz : z.val 0 ≤ y - x) :
    (IccRightChart x y).symm z =
      ⟨y - z.val 0, by simp [z.prop, sub_eq_add_neg, add_le_of_le_sub_left hz]⟩ := by
  ext
  simp only [IccRightChart_symm_apply, sup_eq_left]
  linarith

lemma IccRightChart_extend_top :
    (IccRightChart x y).extend (𝓡∂ 1) ⊤ = 0 := by
  norm_num [IccRightChart, modelWithCornersEuclideanHalfSpace_zero]
  congr

lemma IccRightChart_extend_top_mem_frontier :
    (IccRightChart x y).extend (𝓡∂ 1) ⊤ ∈ frontier (range (𝓡∂ 1)) := by
  rw [IccRightChart_extend_top, frontier_range_modelWithCornersEuclideanHalfSpace,
    mem_ofPred, PiLp.zero_apply]

/-- Charted space structure on `[x, y]`, using only two charts taking values in
`EuclideanHalfSpace 1`.
-/
instance instIccChartedSpace (x y : ℝ) [h : Fact (x < y)] :
    ChartedSpace (EuclideanHalfSpace 1) (Icc x y) where
  atlas := {IccLeftChart x y, IccRightChart x y}
  chartAt z := if z.val < y then IccLeftChart x y else IccRightChart x y
  mem_chart_source z := by
    by_cases h' : z.val < y
    · simp only [h', ite_true]
      exact h'
    · simp only [h', ite_false]
      apply lt_of_lt_of_le h.out
      simpa only [not_lt] using h'
  chart_mem_atlas z := by by_cases h' : (z : ℝ) < y <;> simp [h']

@[simp]
lemma Icc_chartedSpaceChartAt {z : Set.Icc x y} :
    chartAt _ z = if z.val < y then IccLeftChart x y else IccRightChart x y := rfl

lemma Icc_chartedSpaceChartAt_of_le_top {z : Set.Icc x y} (h : z.val < y) :
    chartAt _ z = IccLeftChart x y := by
  simp [Icc_chartedSpaceChartAt, h]

lemma Icc_chartedSpaceChartAt_of_top_le {z : Set.Icc x y} (h : y ≤ z.val) :
    chartAt _ z = IccRightChart x y := by
  simp [Icc_chartedSpaceChartAt, reduceIte, not_lt.mpr h]

lemma Icc_isBoundaryPoint_bot : (𝓡∂ 1).IsBoundaryPoint (⊥ : Set.Icc x y) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt,
    Icc_chartedSpaceChartAt_of_le_top (by simp [hxy.out])]
  exact IccLeftChart_extend_bot_mem_frontier

lemma Icc_isBoundaryPoint_top : (𝓡∂ 1).IsBoundaryPoint (⊤ : Set.Icc x y) := by
  rw [ModelWithCorners.isBoundaryPoint_iff, extChartAt,
    Icc_chartedSpaceChartAt_of_top_le (by simp)]
  exact IccRightChart_extend_top_mem_frontier

lemma Icc_isInteriorPoint_interior {p : Set.Icc x y} (hp : x < p.val ∧ p.val < y) :
    (𝓡∂ 1).IsInteriorPoint p := by
  rw [ModelWithCorners.IsInteriorPoint, extChartAt, Icc_chartedSpaceChartAt_of_le_top hp.2,
    interior_range_modelWithCornersEuclideanHalfSpace]
  exact IccLeftChart_extend_interior_pos hp

lemma boundary_Icc : (𝓡∂ 1).boundary (Icc x y) = {⊥, ⊤} := by
  ext p
  rcases Set.eq_endpoints_or_mem_Ioo_of_mem_Icc p.property with (hp | hp | hp)
  · have : p = ⊥ := SetCoe.ext hp
    rw [this]
    apply iff_of_true Icc_isBoundaryPoint_bot (mem_insert ⊥ {⊤})
  · have : p = ⊤ := SetCoe.ext hp
    rw [this]
    apply iff_of_true Icc_isBoundaryPoint_top (mem_insert_of_mem ⊥ rfl)
  · apply iff_of_false
    · simpa [← mem_compl_iff, ModelWithCorners.compl_boundary] using!
        Icc_isInteriorPoint_interior hp
    · rintro (rfl | rfl) <;> simp at hp

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  {H : Type*} [TopologicalSpace H] (I : ModelWithCorners ℝ E H)
  {M : Type*} [TopologicalSpace M] [ChartedSpace H M]

/-- A product `M × [x,y]` for `M` boundaryless has boundary `M × {x, y}`. -/
lemma boundary_product [I.Boundaryless] :
    (I.prod (𝓡∂ 1)).boundary (M × Icc x y) = Set.prod univ {⊥, ⊤} := by
  rw [I.boundary_of_boundaryless_left, boundary_Icc]

/-- The manifold structure on `[x, y]` is smooth. -/
instance instIsManifoldIcc (x y : ℝ) [Fact (x < y)] {n : ℕ∞ω} :
    IsManifold (𝓡∂ 1) n (Icc x y) := by
  have M : ContDiff ℝ n (show EuclideanSpace ℝ (Fin 1) → EuclideanSpace ℝ (Fin 1)
      from fun z ↦ toLp 2 fun i ↦ -z i + (y - x)) :=
    PiLp.contDiff_toLp.comp <| PiLp.contDiff_ofLp.neg.add contDiff_const
  apply isManifold_of_contDiffOn
  intro e e' he he'
  simp only [atlas] at he he'
  /- We need to check that any composition of two charts gives a `C^∞` function. Each chart can be
  either the left chart or the right chart, leaving 4 possibilities that we handle successively. -/
  rcases he with (rfl | rfl) <;> rcases he' with (rfl | rfl)
  · -- `e = left chart`, `e' = left chart`
    exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1
  · -- `e = left chart`, `e' = right chart`
    apply M.contDiffOn.congr
    rintro _ ⟨⟨hz₁, hz₂⟩, ⟨⟨z, hz₀⟩, rfl⟩⟩
    simp only [modelWithCornersEuclideanHalfSpace, IccLeftChart, IccRightChart, update_self,
      max_eq_left, hz₀, lt_sub_iff_add_lt, mfld_simps] at hz₁ hz₂
    rw [min_eq_left hz₁.le, lt_add_iff_pos_left] at hz₂
    ext i
    rw [Subsingleton.elim i 0]
    simp only [modelWithCornersEuclideanHalfSpace, IccLeftChart, IccRightChart, *,
      max_eq_left, min_eq_left hz₁.le, update_self, mfld_simps]
    abel
  · -- `e = right chart`, `e' = left chart`
    apply M.contDiffOn.congr
    rintro _ ⟨⟨hz₁, hz₂⟩, ⟨z, hz₀⟩, rfl⟩
    simp only [modelWithCornersEuclideanHalfSpace, IccLeftChart, IccRightChart, max_lt_iff,
      update_self, max_eq_left hz₀, mfld_simps] at hz₁ hz₂
    rw [lt_sub_comm] at hz₁
    ext i
    rw [Subsingleton.elim i 0]
    simp only [modelWithCornersEuclideanHalfSpace, IccLeftChart, IccRightChart,
      update_self, max_eq_left, hz₀, hz₁.le, mfld_simps]
    abel
  · -- `e = right chart`, `e' = right chart`
    exact (mem_groupoid_of_pregroupoid.mpr (symm_trans_mem_contDiffGroupoid _)).1

set_option backward.isDefEq.respectTransparency false in
/-- In the cross-chart case on `[x,y]`, the tangent coordinate change is `-id` (i.e. `v ↦ -v`). -/
private theorem Icc_tangentCoordChange_neg (p q r : Set.Icc x y)
    (hr : r ∈ (chartAt (EuclideanHalfSpace 1) p).source ∩
      (chartAt (EuclideanHalfSpace 1) q).source)
    (hpq : ¬((p : ℝ) < y ↔ (q : ℝ) < y)) :
    (tangentCoordChange (𝓡∂ 1) p q r).toLinearMap = (-1 : ℝ) • LinearMap.id := by
  ext v : 1
  rw [ContinuousLinearMap.coe_coe, LinearMap.smul_apply, LinearMap.id_apply, neg_one_smul,
    tangentCoordChange_def]
  -- Decompose the cross-chart assumption into the two cases
  obtain ⟨hp', hq'⟩ | ⟨hp', hq'⟩ :
      ((p : ℝ) < y ∧ ¬(q : ℝ) < y) ∨ (¬(p : ℝ) < y ∧ (q : ℝ) < y) := by
    tauto
  -- Both cases: the IccLeftChart ↔ IccRightChart transition is z ↦ (y-x) - z on range I
  all_goals
    -- The chart transition agrees with `z ↦ c - z` near the point (within `range I`), so its
    -- derivative there is `-id`, which sends `v` to `-v`.
    have hw_mem : extChartAt (𝓡∂ 1) p r ∈ (extChartAt (𝓡∂ 1) p).target :=
      (extChartAt (𝓡∂ 1) p).map_source (by rw [extChartAt_source]; exact hr.1)
    have hEqOn : Set.EqOn ((extChartAt (𝓡∂ 1) q) ∘ (extChartAt (𝓡∂ 1) p).symm)
        (fun z ↦ toLp 2 (fun _ ↦ y - x) - z)
        (extChartAt (𝓡∂ 1) p).target := by
      rw [extChartAt_target]
      intro z hz
      obtain ⟨h_target, h, rfl⟩ := hz
      have hlt : h.1 0 < y - x :=
        (show h.1 0 < y - x ∧ x < y by
          simpa [Icc_chartedSpaceChartAt, hp', IccLeftChart, IccRightChart,
            modelWithCornersEuclideanHalfSpace] using h_target).1
      ext i
      rw [Subsingleton.elim i 0]
      simp [Function.comp_apply, extChartAt, Icc_chartedSpaceChartAt, hp', hq',
        modelWithCornersEuclideanHalfSpace, IccLeftChart, IccRightChart, mfld_simps,
        max_eq_left h.2, min_eq_left (by linarith : h.1 0 + x ≤ y),
        max_eq_left (show x ≤ y - h.1 0 by linarith)]
      ring
    -- Reduce to the derivative of `z ↦ c - z`, which is `-id`, and evaluate it at `v`.
    rw [(hEqOn.eventuallyEq_of_mem
      (extChartAt_target_mem_nhdsWithin_of_mem hw_mem)).fderivWithin_eq (hEqOn hw_mem)]
    set c : EuclideanSpace ℝ (Fin 1) := toLp 2 (fun _ ↦ y - x)
    have hderiv : fderivWithin ℝ (fun z : EuclideanSpace ℝ (Fin 1) ↦ c - z) (Set.range (𝓡∂ 1))
        (extChartAt (𝓡∂ 1) p r) =
          -(1 : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1)) :=
      (((hasFDerivAt_const c (extChartAt (𝓡∂ 1) p r)).sub
        (hasFDerivAt_id (𝕜 := ℝ) (extChartAt (𝓡∂ 1) p r))).hasFDerivWithinAt.fderivWithin
          ((extChartAt_target_subset_range (I := 𝓡∂ 1) (x := p) hw_mem).elim
            fun h hx ↦ hx ▸ (𝓡∂ 1).uniqueDiffWithinAt_image)).trans (zero_sub _)
    simpa [neg_apply] using
      congrArg (fun L : EuclideanSpace ℝ (Fin 1) →L[ℝ] EuclideanSpace ℝ (Fin 1) ↦ L v) hderiv

/-- The interval tangent coordinate change from the chart at `p` to the chart at `q`, evaluated at
`r`, has positive Jacobian determinant exactly when `p` and `q` use the same chart (both `< y` or
both `≥ y`). -/
private theorem Icc_zero_lt_det_tangentCoordChange_iff (p q r : Set.Icc x y)
    (hr : r ∈ (chartAt (EuclideanHalfSpace 1) p).source ∩
      (chartAt (EuclideanHalfSpace 1) q).source) :
    0 < LinearMap.det (tangentCoordChange (𝓡∂ 1) p q r).toLinearMap ↔
      ((p : ℝ) < y ↔ (q : ℝ) < y) := by
  by_cases hpq : ((p : ℝ) < y ↔ (q : ℝ) < y)
  · -- Charts agree: the coordinate change is the identity, with determinant `1 > 0`.
    refine iff_of_true ?_ hpq
    have hach : achart (EuclideanHalfSpace 1) p = achart (EuclideanHalfSpace 1) q := by
      apply Subtype.ext
      rw [coe_achart, coe_achart]
      by_cases hp : (p : ℝ) < y
      · rw [Icc_chartedSpaceChartAt, Icc_chartedSpaceChartAt, if_pos hp, if_pos (hpq.mp hp)]
      · rw [Icc_chartedSpaceChartAt, Icc_chartedSpaceChartAt, if_neg hp,
          if_neg (fun h => hp (hpq.mpr h))]
    have hself : (tangentCoordChange (𝓡∂ 1) p q r).toLinearMap = LinearMap.id := by
      ext v : 1
      simp only [tangentCoordChange, hach, ContinuousLinearMap.coe_coe, LinearMap.id_coe, id_eq]
      exact (tangentBundleCore (𝓡∂ 1) (Set.Icc x y)).coordChange_self
        (achart (EuclideanHalfSpace 1) q) r hr.2 v
    rw [hself, LinearMap.det_id]
    exact one_pos
  · -- Charts differ: the coordinate change is `-id`, with determinant `-1 < 0`.
    refine iff_of_false (not_lt.mpr (le_of_lt ?_)) hpq
    rw [Icc_tangentCoordChange_neg p q r hr hpq, LinearMap.det_smul, LinearMap.det_id,
      finrank_euclideanSpace, Fintype.card_fin]
    norm_num

public instance instIccOrientationIndexCard :
    Fact (Fintype.card (Fin 1) =
      Module.finrank ℝ (EuclideanSpace ℝ (Fin 1))) :=
  ⟨by simp only [finrank_euclideanSpace]⟩

/-- The standard orientation of the model space for the interval. -/
def iccModelOrientation :
    _root_.Orientation ℝ (EuclideanSpace ℝ (Fin 1)) (Fin 1) :=
  (EuclideanSpace.basisFun (Fin 1) ℝ).toBasis.orientation

instance instOrientedManifoldIcc :
    Manifold.OrientedManifold (𝓡∂ 1) (Set.Icc x y) (Fin 1) where
  manifoldOrientation := Manifold.Orientation.mk
    { modelOrientation := iccModelOrientation
      chartSign p z := open scoped Classical in
        if z ∈ (chartAt (EuclideanHalfSpace 1) p).source then (if (p : ℝ) < y then 1 else -1) else 1
      continuousOn_chartSign p :=
        ContinuousOn.congr (continuousOn_const (c := if (p : ℝ) < y then (1 : ℤˣ) else -1))
          (fun z hz ↦ by simp only [if_pos hz])
      chartSign_eq_one_of_notMem p z hz := if_neg hz
      compatible p q z hzp hzq := by
        simp only [if_pos hzp, if_pos hzq]
        apply Manifold.OrientationLift.compatible_of_det
        rw [tangentCoordChangeEquiv_toLinearMap hzp hzq,
          Icc_zero_lt_det_tangentCoordChange_iff p q z ⟨hzp, hzq⟩]
        by_cases hp : (p : ℝ) < y <;> by_cases hq : (q : ℝ) < y <;> simp [hp, hq] }

/-! Register the manifold structure on `Icc 0 1`. These are merely special cases of
`instIccChartedSpace` and `instIsManifoldIcc`. -/

section

instance : ChartedSpace (EuclideanHalfSpace 1) (Icc (0 : ℝ) 1) := by infer_instance

instance {n : ℕ∞ω} : IsManifold (𝓡∂ 1) n (Icc (0 : ℝ) 1) := by infer_instance

end
