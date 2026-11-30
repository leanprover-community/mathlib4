/-
Copyright (c) 2026 Yaël Dillies. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yaël Dillies
-/
module

public import Mathlib.Algebra.Module.BigOperators
public import Mathlib.Geometry.Convex.ConvexSpace.AffineSpace
public import Mathlib.Geometry.Convex.ConvexSpace.EnvelopingModule
public import Mathlib.LinearAlgebra.AffineSpace.AffineSubspace.Basic
public import Mathlib.LinearAlgebra.Finsupp.LinearCombination

/-!
# The enveloping affine space of a convex space

The enveloping module `Convexity.EnvelopingModule K X` of a convex space `X` is one dimension too
big: the canonical map `Convexity.EnvelopingModule.of` lands in the affine hyperplane of elements
of weight `1`, which does not contain `0`. This file defines that hyperplane, the
*enveloping affine space* `Convexity.EnvelopingAffineSpace K X`, and shows that the enveloping
module is its homogenisation: linear maps out of `EnvelopingModule K X` are the same as affine maps
out of `EnvelopingAffineSpace K X`.

## Main declarations

* `Convexity.EnvelopingModule.lift`: The universal property of the enveloping module: an affine map
  from `X` to a module extends to a linear map from `EnvelopingModule K X`.
* `Convexity.EnvelopingModule.weight`: The total weight of an element of the enveloping module.
* `Convexity.ConvexSpace.Direction K X`: The direction of `X`, namely the elements of the enveloping
  module of weight `0`.
* `Convexity.ConvexSpace.vsub`: The difference of two points of `X`, as an element of its direction.
  It has the notation `x -ᵥ[K] y`.
* `Convexity.envelopingAffineSubspace K X`: The affine subspace of `EnvelopingModule K X` of
  elements of weight `1`.
* `Convexity.EnvelopingAffineSpace K X`: The enveloping affine space of `X`, as a type.
* `Convexity.EnvelopingAffineSpace.instAddTorsor`: The enveloping affine space is an affine space
  over the direction.
* `Convexity.EnvelopingAffineSpace.instHVAdd`: A vector in the direction of `X` can be added to a
  point of `X`, resulting in a point of the enveloping affine space.
* `Convexity.EnvelopingAffineSpace.instConvexSpace`: The enveloping affine space is a convex space,
  as a convex subset of the enveloping module. This agrees with its convex space structure as an
  affine space, see `Convexity.EnvelopingAffineSpace.instIsAffineConvexSpace`.
* `Convexity.EnvelopingAffineSpace.isAffineMap_of`: The canonical map from `X` to its enveloping
  affine space is affine.
* `Convexity.affineSpan_range_of`: The enveloping affine space is the affine span of `X`.
* `Convexity.direction_envelopingAffineSubspace`: The direction of the enveloping affine space is
  the kernel of the weight.
* `Convexity.EnvelopingAffineSpace.linearMapEquiv`: The enveloping module is the homogenisation of
  the enveloping affine space.
-/

open Finsupp Function

@[expose] public noncomputable section

namespace Convexity
variable {K X M : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K] [ConvexSpace K X]

namespace EnvelopingModule

lemma mkQ_surjective : Surjective (mkQ K X) := Quotient.mk_surjective

/-- Two linear maps out of the enveloping module are equal if they agree on the image of `of`. -/
@[ext]
lemma linearMap_ext [AddCommMonoid M] [Module K M] {L L' : EnvelopingModule K X →ₗ[K] M}
    (h : ∀ x, L (of K x) = L' (of K x)) : L = L' := by
  have : L ∘ₗ mkQ K X = L' ∘ₗ mkQ K X := Finsupp.lhom_ext' fun x ↦ LinearMap.ext_ring <| h x
  ext v
  obtain ⟨f, rfl⟩ := mkQ_surjective v
  exact congr($this f)

section lift
variable [AddCommGroup M] [Module K M] [ConvexSpace K M] [IsModuleConvexSpace K M] {f : X → M}

private lemma linearCombination_weights (hf : IsAffineMap K f) (w : StdSimplex K X) :
    linearCombination K f w.weights = f w.sConvexComb := by
  rw [linearCombination_apply, hf.map_sConvexComb, sConvexComb_map, iConvexComb_eq_sum]

lemma linearCombination_eq_of_envelopingRel (hf : IsAffineMap K f) {g h : X →₀ K}
    (hgh : EnvelopingRel K g h) : linearCombination K f g = linearCombination K f h := by
  obtain rfl | ⟨c, w₁, w₂, -, hw, hgh⟩ := hgh
  · rfl
  simpa [linearCombination_weights hf, hw] using congr(linearCombination K f $hgh)

/-- The universal property of the enveloping module: an affine map from a convex space `X` to a
module extends uniquely to a linear map from `EnvelopingModule K X`. -/
def lift (f : X → M) (hf : IsAffineMap K f) : EnvelopingModule K X →ₗ[K] M where
  toFun := Quotient.lift (linearCombination K f) fun _ _ hgh ↦
    linearCombination_eq_of_envelopingRel hf <| mkQ_eq_mkQ.1 <| Quotient.sound hgh
  map_add' v w := by
    obtain ⟨g, rfl⟩ := mkQ_surjective v
    obtain ⟨h, rfl⟩ := mkQ_surjective w
    exact map_add (linearCombination K f) g h
  map_smul' c v := by
    obtain ⟨g, rfl⟩ := mkQ_surjective v
    exact map_smul (linearCombination K f) c g

@[simp] lemma lift_mkQ (hf : IsAffineMap K f) (g : X →₀ K) :
    lift f hf (mkQ K X g) = linearCombination K f g := rfl

@[simp] lemma lift_of (hf : IsAffineMap K f) (x : X) : lift f hf (of K x) = f x := by
  simp [of_apply]

end lift

variable (K X) in
/-- The total weight of an element of the enveloping module. -/
def weight : EnvelopingModule K X →ₗ[K] K := lift (fun _ ↦ 1) (.const _)

@[simp] lemma weight_of (x : X) : weight K X (of K x) = 1 := lift_of ..

lemma weight_mkQ (f : X →₀ K) : weight K X (mkQ K X f) = f.sum fun _ r ↦ r := by
  simp [weight, linearCombination_apply]

end EnvelopingModule

open EnvelopingModule

namespace ConvexSpace

variable (K X) in
/-- The direction of a convex space `X`: the submodule of its enveloping module consisting of
elements of weight `0`. Differences of points of `X` live there, see `Convexity.ConvexSpace.vsub`.

It is the underlying module of the enveloping affine space of `X`. -/
abbrev Direction : Type _ := LinearMap.ker (weight K X)

variable (K) in
/-- The difference of two points of a convex space, as an element of its direction.

This is not an instance of `VSub (Direction K X) X`, since `K` cannot be inferred from `X`.
Instead, it has the notation `x -ᵥ[K] y`. -/
def vsub (x y : X) : Direction K X :=
  ⟨of K x - of K y, by rw [LinearMap.mem_ker, map_sub, weight_of, weight_of, sub_self]⟩

@[inherit_doc] notation:65 x:65 " -ᵥ[" K "] " y:66 => vsub K x y

@[simp] lemma coe_vsub (x y : X) : (x -ᵥ[K] y : EnvelopingModule K X) = of K x - of K y := rfl

end ConvexSpace

open ConvexSpace (Direction)

variable (K X) in
/-- The affine subspace of the enveloping module of a convex space `X` consisting of elements of
weight `1`. It is the affine span of `X`, see `Convexity.affineSpan_range_of`. -/
def envelopingAffineSubspace : AffineSubspace K (EnvelopingModule K X) :=
  .comap (weight K X).toAffineMap {1}

variable (K X) in
/-- The enveloping affine space of a convex space `X`: the elements of the enveloping module of
weight `1`. It is an affine space over `Convexity.ConvexSpace.Direction K X`.

Its homogenisation is `Convexity.EnvelopingModule K X`, see
`Convexity.EnvelopingAffineSpace.linearMapEquiv`.

This is not defined as the coercion of `Convexity.envelopingAffineSubspace K X` to a type, since
that would come with an affine space structure over `(envelopingAffineSubspace K X).direction`,
which is only propositionally equal to `Direction K X`. -/
abbrev EnvelopingAffineSpace : Type _ := {v : EnvelopingModule K X // weight K X v = 1}

@[simp] lemma mem_envelopingAffineSubspace {v : EnvelopingModule K X} :
    v ∈ envelopingAffineSubspace K X ↔ weight K X v = 1 := .rfl

lemma of_mem_envelopingAffineSubspace (x : X) : of K x ∈ envelopingAffineSubspace K X := weight_of x

/-- The enveloping affine space is the affine span of the image of `X`. -/
lemma affineSpan_range_of :
    affineSpan K (Set.range (of K : X → EnvelopingModule K X)) = envelopingAffineSubspace K X := by
  refine le_antisymm (affineSpan_le.2 <| Set.range_subset_iff.2 of_mem_envelopingAffineSubspace)
    fun v hv ↦ ?_
  obtain ⟨f, rfl⟩ := mkQ_surjective v
  rw [mem_envelopingAffineSubspace, weight_mkQ] at hv
  obtain _ | ⟨⟨x₀⟩⟩ := isEmpty_or_nonempty X
  · simp [Subsingleton.elim f 0] at hv
  have : mkQ K X f = (f.sum fun x r ↦ r • (of K x -ᵥ of K x₀)) +ᵥ of K x₀ := by
    have h₁ : (f.sum fun _ r ↦ r • of K x₀) = of K x₀ := by
      rw [Finsupp.sum, ← Finset.sum_smul (R := K) (M := EnvelopingModule K X)]
      simp_all [Finsupp.sum]
    simp only [vsub_eq_sub, vadd_eq_add, smul_sub, Finsupp.sum_sub, h₁, sub_add_cancel, mkQ_eq_sum]
  rw [this]
  refine AffineSubspace.vadd_mem_of_mem_direction ?_ (mem_affineSpan K <| Set.mem_range_self x₀)
  rw [direction_affineSpan]
  exact Submodule.finsuppSum_mem K _ _ _ fun x _ ↦ Submodule.smul_mem _ _ <|
    vsub_mem_vectorSpan K (Set.mem_range_self x) (Set.mem_range_self x₀)

/-- The direction of the enveloping affine space is the kernel of the weight. -/
lemma direction_envelopingAffineSubspace [Nonempty X] :
    (envelopingAffineSubspace K X).direction = LinearMap.ker (weight K X) := by
  rw [envelopingAffineSubspace, AffineSubspace.direction_comap, AffineSubspace.direction_singleton]
  · rfl
  · exact (AffineSubspace.nonempty_iff_ne_bot _).1
      ⟨_, of_mem_envelopingAffineSubspace (K := K) (Classical.arbitrary X)⟩

/-- The enveloping affine space is a convex subset of the enveloping module. -/
lemma isConvexSet_envelopingAffineSubspace :
    IsConvexSet K (envelopingAffineSubspace K X : Set (EnvelopingModule K X)) := by
  refine .of_sConvexComb_mem fun w hw ↦ ?_
  have (v) (hv : v ∈ w.weights.support) : weight K X v = 1 := hw hv
  simp only [SetLike.mem_coe, mem_envelopingAffineSubspace, sConvexComb_eq_sum, map_finsuppSum,
    map_smul, smul_eq_mul]
  exact (Finsupp.sum_congr (g2 := fun _ r ↦ r) fun v hv ↦ by rw [this v hv, mul_one]).trans w.total

namespace EnvelopingAffineSpace

/-- The enveloping affine space is a convex space as a convex subset of the enveloping module.

When `X` is nonempty, this agrees with the convex space structure coming from the affine space
structure, see `Convexity.EnvelopingAffineSpace.instIsAffineConvexSpace`. -/
instance instConvexSpace : ConvexSpace K (EnvelopingAffineSpace K X) :=
  .subtype (envelopingAffineSubspace K X : Set (EnvelopingModule K X))
    isConvexSet_envelopingAffineSubspace

@[simp] lemma coe_sConvexComb (w : StdSimplex K (EnvelopingAffineSpace K X)) :
    (w.sConvexComb : EnvelopingModule K X) = w.iConvexComb (↑) := rfl

@[fun_prop]
lemma isAffineMap_subtypeVal :
    IsAffineMap K ((↑) : EnvelopingAffineSpace K X → EnvelopingModule K X) := ⟨fun _ ↦ rfl⟩

instance : IsCancelConvexSpace K (EnvelopingAffineSpace K X) :=
  .of_injective isAffineMap_subtypeVal Subtype.val_injective

instance [Nonempty X] : Nonempty (EnvelopingAffineSpace K X) :=
  ⟨⟨of K (Classical.arbitrary X), weight_of _⟩⟩

variable (K) in
/-- The canonical map from a convex space to its enveloping affine space. -/
def of (x : X) : EnvelopingAffineSpace K X := ⟨EnvelopingModule.of K x, weight_of x⟩

@[simp] lemma coe_of (x : X) : (of K x : EnvelopingModule K X) = EnvelopingModule.of K x := rfl

@[fun_prop]
lemma isAffineMap_of : IsAffineMap K (of K : X → EnvelopingAffineSpace K X) where
  map_sConvexComb w := Subtype.ext <| by
    rw [coe_of, EnvelopingModule.isAffineMap_of.map_sConvexComb, coe_sConvexComb, iConvexComb_map]
    rfl

/-- The canonical map from a cancellative convex space to its enveloping affine space is
injective. -/
lemma of_injective [IsCancelConvexSpace K X] : Injective (of K : X → EnvelopingAffineSpace K X) :=
  fun _ _ h ↦ EnvelopingModule.of_injective congr(Subtype.val $h)

/-! ### The enveloping affine space as an affine space -/

instance : VAdd (Direction K X) (EnvelopingAffineSpace K X) where
  vadd v a := ⟨v + a, by rw [map_add, LinearMap.mem_ker.1 v.property, a.property, zero_add]⟩

instance : VSub (Direction K X) (EnvelopingAffineSpace K X) where
  vsub a b := ⟨a - b, by rw [LinearMap.mem_ker, map_sub, a.property, b.property, sub_self]⟩

@[simp] lemma coe_vadd (v : Direction K X) (a : EnvelopingAffineSpace K X) :
    ((v +ᵥ a : EnvelopingAffineSpace K X) : EnvelopingModule K X) = v + a := rfl

@[simp] lemma coe_vsub (a b : EnvelopingAffineSpace K X) :
    ((a -ᵥ b : Direction K X) : EnvelopingModule K X) = a - b := rfl

/-- The enveloping affine space of a nonempty convex space `X` is an affine space over the
direction of `X`. -/
instance instAddTorsor [Nonempty X] : AddTorsor (Direction K X) (EnvelopingAffineSpace K X) where
  zero_vadd _ := Subtype.ext <| zero_add _
  add_vadd _ _ _ := Subtype.ext <| add_assoc _ _ _
  vsub_vadd' _ _ := Subtype.ext <| sub_add_cancel _ _
  vadd_vsub' _ _ := Subtype.ext <| add_sub_cancel_right _ _

@[simp] lemma of_vsub_of (x y : X) : (of K x -ᵥ of K y : Direction K X) = x -ᵥ[K] y := rfl

/-- A vector in the direction of a convex space `X` can be added to a point of `X`, resulting in a
point of the enveloping affine space. -/
instance instHVAdd : HVAdd (Direction K X) X (EnvelopingAffineSpace K X) where
  hVAdd v x := v +ᵥ of K x

@[simp] lemma vadd_of (v : Direction K X) (x : X) : v +ᵥ of K x = v +ᵥ x := rfl

@[simp] lemma _root_.Convexity.ConvexSpace.coe_vadd (v : Direction K X) (x : X) :
    ((v +ᵥ x : EnvelopingAffineSpace K X) : EnvelopingModule K X) = v + EnvelopingModule.of K x :=
  rfl

variable [Nonempty X] [AddCommGroup M] [Module K M]

variable (K X) in
/-- The inclusion of the enveloping affine space into the enveloping module, as an affine map. -/
def subtype : EnvelopingAffineSpace K X →ᵃ[K] EnvelopingModule K X where
  toFun := Subtype.val
  linear := (LinearMap.ker (weight K X)).subtype
  map_vadd' _ _ := rfl

@[simp] lemma coe_subtype : ⇑(subtype K X) = Subtype.val := rfl

@[simp] lemma subtype_linear : (subtype K X).linear = (LinearMap.ker (weight K X)).subtype := rfl

/-- Projection of the enveloping module onto the direction, using an arbitrary basepoint. -/
def directionProj : EnvelopingModule K X →ₗ[K] Direction K X :=
  .codRestrict _
    (.id - (weight K X).smulRight (EnvelopingModule.of K (Classical.arbitrary X))) fun v ↦ by simp

/-- The linear extension of an affine map out of the enveloping affine space to the enveloping
module. -/
def linearExtend (φ : EnvelopingAffineSpace K X →ᵃ[K] M) :
    EnvelopingModule K X →ₗ[K] M :=
  φ.linear ∘ₗ directionProj + (weight K X).smulRight (φ (of K (Classical.arbitrary X)))

lemma linearExtend_coe (φ : EnvelopingAffineSpace K X →ᵃ[K] M)
    (a : EnvelopingAffineSpace K X) : linearExtend φ a = φ a := by
  have ha : weight K X a = 1 := a.property
  have : directionProj (a : EnvelopingModule K X) = a -ᵥ of K (Classical.arbitrary X) := by
    ext; simp [directionProj, ha]
  simp [linearExtend, this, ha]

variable (K X M) in
/-- **The enveloping module is the homogenisation of the enveloping affine space**: linear maps
out of `EnvelopingModule K X` are in bijection with affine maps out of
`EnvelopingAffineSpace K X`, by restriction. -/
def linearMapEquiv :
    (EnvelopingModule K X →ₗ[K] M) ≃ₗ[K] (EnvelopingAffineSpace K X →ᵃ[K] M) where
  toFun L := L.toAffineMap.comp (subtype K X)
  invFun := linearExtend
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  left_inv L := by ext x; exact linearExtend_coe _ (of K x)
  right_inv φ := by ext a; exact linearExtend_coe φ a

@[simp] lemma linearMapEquiv_apply (L : EnvelopingModule K X →ₗ[K] M)
    (a : EnvelopingAffineSpace K X) : linearMapEquiv K X M L a = L a := rfl

@[simp] lemma linearMapEquiv_symm_apply_coe (φ : EnvelopingAffineSpace K X →ᵃ[K] M)
    (a : EnvelopingAffineSpace K X) : (linearMapEquiv K X M).symm φ a = φ a :=
  linearExtend_coe φ a

/-- The convex space structure on the enveloping affine space coming from the enveloping module
agrees with the one coming from its affine space structure. -/
instance instIsAffineConvexSpace :
    IsAffineConvexSpace K (Direction K X) (EnvelopingAffineSpace K X) where
  sConvexComb_eq_convexComb w := Subtype.ext <| by
    have := Finset.map_affineCombination w.weights.support id w.weights w.total (subtype K X)
    rw [coe_subtype] at this
    rw [AddTorsor.convexCombination, this,
      Finset.affineCombination_eq_linear_combination _ _ _ w.total, coe_sConvexComb,
      iConvexComb_eq_sum]
    rfl

end EnvelopingAffineSpace
end Convexity
