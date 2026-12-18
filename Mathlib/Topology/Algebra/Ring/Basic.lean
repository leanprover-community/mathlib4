/-
Copyright (c) 2018 Patrick Massot. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Patrick Massot, Johannes Hölzl
-/
module

public import Mathlib.Algebra.Order.AbsoluteValue.Basic
public import Mathlib.Algebra.Ring.Subring.Basic
public import Mathlib.Algebra.Ring.Subsemiring.Basic
public import Mathlib.RingTheory.NonUnitalSubring.Basic
public import Mathlib.Topology.Algebra.ContinuousMonoidHom
public import Mathlib.Topology.Algebra.Group.GroupTopology
public import Mathlib.Topology.Algebra.Group.Subgroup

import Mathlib.Topology.Algebra.Group.Neighborhood

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Topological (semi)rings

A topological (semi)ring is a (semi)ring equipped with a topology such that all operations are
continuous. Besides this definition, this file proves that the topological closure of a subring
(resp. an ideal) is a subring (resp. an ideal) and defines products and quotients
of topological (semi)rings.

## Main Results

* `Subring.topologicalClosure`/`Subsemiring.topologicalClosure`: the topological closure of a
  `Subring`/`Subsemiring` is itself a `Sub(semi)ring`.
* The product of two topological (semi)rings is a topological (semi)ring.
* The indexed product of topological (semi)rings is a topological (semi)ring.
-/

@[expose] public section

assert_not_exists Cardinal

open Set Filter TopologicalSpace Function Topology Filter

section IsTopologicalSemiring

variable (R : Type*)

/-- A topological semiring is a semiring `R` where addition and multiplication are continuous.
We allow for non-unital and non-associative semirings as well.

The `IsTopologicalSemiring` class should _only_ be instantiated in the presence of a
`NonUnitalNonAssocSemiring` instance; if there is an instance of `NonUnitalNonAssocRing`,
then `IsTopologicalRing` should be used. Note: in the presence of `NonAssocRing`, these classes are
mathematically equivalent (see `IsTopologicalSemiring.continuousNeg_of_mul` or
`IsTopologicalSemiring.toIsTopologicalRing`). -/
class IsTopologicalSemiring [TopologicalSpace R] [NonUnitalNonAssocSemiring R] : Prop
    extends ContinuousAdd R, ContinuousMul R

/-- A topological ring is a ring `R` where addition, multiplication and negation are continuous.

If `R` is a (unital) ring, then continuity of negation can be derived from continuity of
multiplication as it is multiplication with `-1`. (See `IsTopologicalSemiring.continuousNeg_of_mul`
and `IsTopologicalSemiring.toIsTopologicalRing`) -/
class IsTopologicalRing [TopologicalSpace R] [NonUnitalNonAssocRing R] : Prop
    extends IsTopologicalSemiring R, ContinuousNeg R

/-- A semitopological semiring is a semiring `R` where addition is jointly continuous and
multiplication is continuous in each variable separately.
We allow for non-unital and non-associative semirings as well.

The `IsSemitopologicalSemiring` class should _only_ be instantiated in the presence of a
`NonUnitalNonAssocSemiring` instance; if there is an instance of `NonUnitalNonAssocRing`,
then `IsSemitopologicalRing` should be used. Note: in the presence of `NonAssocRing`, these classes
are mathematically equivalent (see `IsTopologicalSemiring.continuousNeg_of_mul` or
`IsSemitopologicalSemiring.toIsTopologicalRing`). -/
class IsSemitopologicalSemiring (R : Type*) [TopologicalSpace R] [NonUnitalNonAssocSemiring R]
  extends ContinuousAdd R, SeparatelyContinuousMul R

/-- A semitopological ring is a ring `R` where addition is jointly continuous and
multiplication is continuous in each variable separately, and negation is continuous as well.
We allow for non-unital and non-associative rings as well.

If `R` is a (unital) ring, then continuity of negation can be derived from continuity of
multiplication as it is multiplication with `-1`. (See `IsTopologicalSemiring.continuousNeg_of_mul`
and `IsSemitopologicalSemiring.toIsSemitopologicalRing`) -/
class IsSemitopologicalRing (R : Type*) [TopologicalSpace R] [NonUnitalNonAssocRing R]
  extends IsSemitopologicalSemiring R, ContinuousNeg R

variable {R}

/-- If `R` is a ring with a separately continuous multiplication, then negation is continuous as
well since it is just multiplication with `-1`. -/
theorem IsSemitopologicalSemiring.continuousNeg_of_mul [TopologicalSpace R] [NonAssocRing R]
    [SeparatelyContinuousMul R] : ContinuousNeg R where
  continuous_neg := by simpa using continuous_id.const_mul (-1 : R)

/-- If `R` is a ring which is a semitopological semiring, then it is automatically a
semitopological ring. This exists so that one can place a topological ring structure on `R` without
explicitly proving `continuous_neg`. -/
theorem IsSemitopologicalSemiring.toIsSemitopologicalRing [TopologicalSpace R] [NonAssocRing R]
    (_ : IsSemitopologicalSemiring R) : IsSemitopologicalRing R where
  toContinuousNeg := IsSemitopologicalSemiring.continuousNeg_of_mul

/-- If `R` is a ring which is a topological semiring, then it is automatically a topological
ring. This exists so that one can place a topological ring structure on `R` without explicitly
proving `continuous_neg`. -/
theorem IsTopologicalSemiring.toIsTopologicalRing [TopologicalSpace R] [NonAssocRing R]
    (_ : IsTopologicalSemiring R) : IsTopologicalRing R where
  toContinuousNeg := IsSemitopologicalSemiring.continuousNeg_of_mul

instance (priority := 100) IsTopologicalRing.toIsSemitopologicalRing (R : Type*)
    [TopologicalSpace R] [NonUnitalNonAssocRing R] [IsTopologicalRing R] :
    IsSemitopologicalRing R where

instance (priority := 100) IsTopologicalSemiring.toIsSemitopologicalSemiring (R : Type*)
    [TopologicalSpace R] [NonUnitalNonAssocSemiring R] [IsTopologicalSemiring R] :
    IsSemitopologicalSemiring R where

-- See note [lower instance priority]
instance (priority := 100) IsSemitopologicalRing.toIsTopologicalAddGroup [NonUnitalNonAssocRing R]
    [TopologicalSpace R] [IsSemitopologicalRing R] : IsTopologicalAddGroup R := ⟨⟩

-- kept just to avoid breaking manual usage of the previous instance
theorem IsTopologicalRing.isTopologicalAddGroup [NonUnitalNonAssocRing R]
    [TopologicalSpace R] [IsTopologicalRing R] : IsTopologicalAddGroup R := ⟨⟩

@[deprecated (since := "2026-08-21")]
alias IsTopologicalRing.to_topologicalAddGroup := IsTopologicalRing.isTopologicalAddGroup

instance (priority := 50) DiscreteTopology.topologicalSemiring [TopologicalSpace R]
    [NonUnitalNonAssocSemiring R] [DiscreteTopology R] : IsTopologicalSemiring R := ⟨⟩

instance (priority := 50) DiscreteTopology.topologicalRing [TopologicalSpace R]
    [NonUnitalNonAssocRing R] [DiscreteTopology R] : IsTopologicalRing R := ⟨⟩

section

namespace NonUnitalSubsemiring

variable [TopologicalSpace R] [NonUnitalSemiring R]

instance instIsSemitopologicalSemiring [IsSemitopologicalSemiring R] (S : NonUnitalSubsemiring R) :
    IsSemitopologicalSemiring S :=
  { S.toSubsemigroup.separatelyContinuousMul, S.toAddSubmonoid.continuousAdd with }

instance instIsTopologicalSemiring [IsTopologicalSemiring R] (S : NonUnitalSubsemiring R) :
    IsTopologicalSemiring S :=
  { S.toSubsemigroup.continuousMul, S.toAddSubmonoid.continuousAdd with }

variable [IsSemitopologicalSemiring R]

/-- The (topological) closure of a non-unital subsemiring of a non-unital topological semiring is
itself a non-unital subsemiring. -/
def topologicalClosure (s : NonUnitalSubsemiring R) : NonUnitalSubsemiring R :=
  { s.toSubsemigroup.topologicalClosure, s.toAddSubmonoid.topologicalClosure with
    carrier := _root_.closure (s : Set R) }

@[simp]
theorem topologicalClosure_coe (s : NonUnitalSubsemiring R) :
    (s.topologicalClosure : Set R) = _root_.closure (s : Set R) :=
  rfl

/-- A non-unital subsemiring of a non-unital topological semiring is dense if and only if its
topological closure is the entire semiring. -/
theorem dense_iff_topologicalClosure_eq_top {s : NonUnitalSubsemiring R} :
    Dense (s : Set R) ↔ s.topologicalClosure = ⊤ := by
  rw [← SetLike.coe_set_eq, dense_iff_closure_eq]
  simp

theorem le_topologicalClosure (s : NonUnitalSubsemiring R) : s ≤ s.topologicalClosure :=
  _root_.subset_closure

theorem isClosed_topologicalClosure (s : NonUnitalSubsemiring R) :
    IsClosed (s.topologicalClosure : Set R) := isClosed_closure

theorem topologicalClosure_minimal (s : NonUnitalSubsemiring R) {t : NonUnitalSubsemiring R}
    (h : s ≤ t) (ht : IsClosed (t : Set R)) : s.topologicalClosure ≤ t :=
  closure_minimal h ht

@[gcongr]
theorem topologicalClosure_mono {s t : NonUnitalSubsemiring R} (h : s ≤ t) :
    s.topologicalClosure ≤ t.topologicalClosure :=
  _root_.closure_mono h

/-- If a non-unital subsemiring of a non-unital topological semiring is commutative, then so is its
topological closure. -/
instance isMulCommutative_topologicalClosure [T2Space R] (s : NonUnitalSubsemiring R)
    [IsMulCommutative s] : IsMulCommutative s.topologicalClosure :=
  s.toSubsemigroup.isMulCommutative_topologicalClosure

open scoped IsMulCommutative in
/-- If a non-unital subsemiring of a non-unital topological semiring is commutative, then so is its
topological closure.

See {library_note}`reducible non-instances` -/
@[deprecated isMulCommutative_topologicalClosure +typeChanged (since := "2026-07-29")]
abbrev nonUnitalCommSemiringTopologicalClosure [T2Space R] (s : NonUnitalSubsemiring R)
    (hs : ∀ x y : s, x * y = y * x) : NonUnitalCommSemiring s.topologicalClosure :=
  haveI : IsMulCommutative s := ⟨⟨hs⟩⟩
  inferInstance

end NonUnitalSubsemiring

variable [TopologicalSpace R] [Semiring R]

instance [IsTopologicalSemiring R] : IsTopologicalSemiring (ULift R) where

namespace Subsemiring

instance semitopologicalSemiring [IsSemitopologicalSemiring R] (S : Subsemiring R) :
    IsSemitopologicalSemiring S :=
  { S.toSubmonoid.separatelyContinuousMul, S.toAddSubmonoid.continuousAdd with }

instance topologicalSemiring [IsTopologicalSemiring R] (S : Subsemiring R) :
    IsTopologicalSemiring S :=
  { S.toSubmonoid.continuousMul, S.toAddSubmonoid.continuousAdd with }

instance continuousSMul (s : Subsemiring R) (X) [TopologicalSpace X] [MulAction R X]
    [ContinuousSMul R X] : ContinuousSMul s X :=
  Submonoid.continuousSMul

end Subsemiring

variable [IsSemitopologicalSemiring R]

/-- The (topological-space) closure of a subsemiring of a topological semiring is
itself a subsemiring. -/
def Subsemiring.topologicalClosure (s : Subsemiring R) : Subsemiring R :=
  { s.toSubmonoid.topologicalClosure, s.toAddSubmonoid.topologicalClosure with
    carrier := _root_.closure (s : Set R) }

@[simp]
theorem Subsemiring.topologicalClosure_coe (s : Subsemiring R) :
    (s.topologicalClosure : Set R) = _root_.closure (s : Set R) :=
  rfl

/-- A subsemiring of a topological semiring is dense if and only if its topological closure is the
entire semiring. -/
theorem Subsemiring.dense_iff_topologicalClosure_eq_top {s : Subsemiring R} :
    Dense (s : Set R) ↔ s.topologicalClosure = ⊤ := by
  rw [← SetLike.coe_set_eq, dense_iff_closure_eq]
  simp

theorem Subsemiring.le_topologicalClosure (s : Subsemiring R) : s ≤ s.topologicalClosure :=
  _root_.subset_closure

theorem Subsemiring.isClosed_topologicalClosure (s : Subsemiring R) :
    IsClosed (s.topologicalClosure : Set R) := isClosed_closure

theorem Subsemiring.topologicalClosure_minimal (s : Subsemiring R) {t : Subsemiring R} (h : s ≤ t)
    (ht : IsClosed (t : Set R)) : s.topologicalClosure ≤ t :=
  closure_minimal h ht

@[gcongr]
theorem Subsemiring.topologicalClosure_mono {s t : Subsemiring R} (h : s ≤ t) :
    s.topologicalClosure ≤ t.topologicalClosure :=
  _root_.closure_mono h

/-- If a subsemiring of a topological semiring is commutative, then so is its
topological closure. -/
instance Subsemiring.isMulCommutative_topologicalClosure [T2Space R] (s : Subsemiring R)
    [IsMulCommutative s] : IsMulCommutative s.topologicalClosure :=
  s.toSubmonoid.isMulCommutative_topologicalClosure

open scoped IsMulCommutative in
/-- If a subsemiring of a topological semiring is commutative, then so is its
topological closure.

See {library_note}`reducible non-instances`. -/
@[deprecated isMulCommutative_topologicalClosure +typeChanged (since := "2026-07-29")]
abbrev Subsemiring.commSemiringTopologicalClosure [T2Space R] (s : Subsemiring R)
    (hs : ∀ x y : s, x * y = y * x) : CommSemiring s.topologicalClosure :=
  haveI : IsMulCommutative s := ⟨⟨hs⟩⟩
  inferInstance

end

section

variable {S : Type*} [TopologicalSpace R] [TopologicalSpace S]

/-- The product topology on the Cartesian product of two topological semirings
  makes the product into a topological semiring. -/
instance [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] [IsTopologicalSemiring R]
    [IsTopologicalSemiring S] : IsTopologicalSemiring (R × S) where

/-- The product topology on the Cartesian product of two topological rings
  makes the product into a topological ring. -/
instance [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing S] [IsTopologicalRing R]
    [IsTopologicalRing S] : IsTopologicalRing (R × S) where

/-- The product topology on the Cartesian product of two semitopological semirings
  makes the product into a semitopological semiring. -/
instance [NonUnitalNonAssocSemiring R] [NonUnitalNonAssocSemiring S] [IsSemitopologicalSemiring R]
    [IsSemitopologicalSemiring S] : IsSemitopologicalSemiring (R × S) where

/-- The product topology on the Cartesian product of two semitopological rings
  makes the product into a semitopological ring. -/
instance [NonUnitalNonAssocRing R] [NonUnitalNonAssocRing S] [IsSemitopologicalRing R]
    [IsSemitopologicalRing S] : IsSemitopologicalRing (R × S) where

end

instance Pi.instIsTopologicalSemiring {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)]
    [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, IsTopologicalSemiring (R i)] :
    IsTopologicalSemiring (∀ i, R i) where

instance Pi.instIsTopologicalRing {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)]
    [∀ i, NonUnitalNonAssocRing (R i)] [∀ i, IsTopologicalRing (R i)] :
    IsTopologicalRing (∀ i, R i) := ⟨⟩

instance Pi.instIsSemitopologicalSemiring {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)]
    [∀ i, NonUnitalNonAssocSemiring (R i)] [∀ i, IsSemitopologicalSemiring (R i)] :
    IsSemitopologicalSemiring (∀ i, R i) where

instance Pi.instIsSemitopologicalRing {ι : Type*} {R : ι → Type*} [∀ i, TopologicalSpace (R i)]
    [∀ i, NonUnitalNonAssocRing (R i)] [∀ i, IsSemitopologicalRing (R i)] :
    IsSemitopologicalRing (∀ i, R i) := ⟨⟩

section MulOpposite

open MulOpposite

instance [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [ContinuousAdd R] :
    ContinuousAdd Rᵐᵒᵖ :=
  continuousAdd_induced opAddEquiv.symm

instance [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [IsSemitopologicalSemiring R] :
    IsSemitopologicalSemiring Rᵐᵒᵖ := ⟨⟩

instance [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring Rᵐᵒᵖ := ⟨⟩

instance [NonUnitalNonAssocRing R] [TopologicalSpace R] [ContinuousNeg R] : ContinuousNeg Rᵐᵒᵖ :=
  opHomeomorph.symm.isInducing.continuousNeg fun _ => rfl

instance [NonUnitalNonAssocRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing Rᵐᵒᵖ := ⟨⟩

instance [NonUnitalNonAssocRing R] [TopologicalSpace R] [IsSemitopologicalRing R] :
    IsSemitopologicalRing Rᵐᵒᵖ := ⟨⟩

end MulOpposite

section AddOpposite

open AddOpposite

instance [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [SeparatelyContinuousMul R] :
    SeparatelyContinuousMul Rᵃᵒᵖ :=
  separatelyContinuousMul_induced opMulEquiv.symm

instance [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [IsSemitopologicalSemiring R] :
    IsSemitopologicalSemiring Rᵃᵒᵖ := ⟨⟩

instance [NonUnitalNonAssocRing R] [TopologicalSpace R] [IsSemitopologicalRing R] :
    IsSemitopologicalRing Rᵃᵒᵖ := ⟨⟩

instance [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [ContinuousMul R] :
    ContinuousMul Rᵃᵒᵖ :=
  continuousMul_induced opMulEquiv.symm

instance [NonUnitalNonAssocSemiring R] [TopologicalSpace R] [IsTopologicalSemiring R] :
    IsTopologicalSemiring Rᵃᵒᵖ := ⟨⟩

instance [NonUnitalNonAssocRing R] [TopologicalSpace R] [IsTopologicalRing R] :
    IsTopologicalRing Rᵃᵒᵖ := ⟨⟩

end AddOpposite

section

variable {R : Type*} [NonUnitalNonAssocRing R] [TopologicalSpace R]

theorem IsTopologicalRing.of_addGroup_of_nhds_zero [IsTopologicalAddGroup R]
    (hmul : Tendsto (uncurry ((· * ·) : R → R → R)) (𝓝 0 ×ˢ 𝓝 0) <| 𝓝 0)
    (hmul_left : ∀ x₀ : R, Tendsto (fun x : R => x₀ * x) (𝓝 0) <| 𝓝 0)
    (hmul_right : ∀ x₀ : R, Tendsto (fun x : R => x * x₀) (𝓝 0) <| 𝓝 0) : IsTopologicalRing R where
  continuous_mul := by
    refine continuous_of_continuousAt_zero₂ (AddMonoidHom.mul (R := R)) ?_ ?_ ?_ <;>
      simpa only [ContinuousAt, mul_zero, zero_mul, nhds_prod_eq, AddMonoidHom.mul_apply]

theorem IsTopologicalRing.of_nhds_zero
    (hadd : Tendsto (uncurry ((· + ·) : R → R → R)) (𝓝 0 ×ˢ 𝓝 0) <| 𝓝 0)
    (hneg : Tendsto (fun x => -x : R → R) (𝓝 0) (𝓝 0))
    (hmul : Tendsto (uncurry ((· * ·) : R → R → R)) (𝓝 0 ×ˢ 𝓝 0) <| 𝓝 0)
    (hmul_left : ∀ x₀ : R, Tendsto (fun x : R => x₀ * x) (𝓝 0) <| 𝓝 0)
    (hmul_right : ∀ x₀ : R, Tendsto (fun x : R => x * x₀) (𝓝 0) <| 𝓝 0)
    (hleft : ∀ x₀ : R, 𝓝 x₀ = map (fun x => x₀ + x) (𝓝 0)) : IsTopologicalRing R :=
  have := IsTopologicalAddGroup.of_comm_of_nhds_zero hadd hneg hleft
  IsTopologicalRing.of_addGroup_of_nhds_zero hmul hmul_left hmul_right

end

variable [TopologicalSpace R]

section

variable [NonUnitalNonAssocRing R]

instance [IsTopologicalRing R] : IsTopologicalRing (ULift R) where

variable [IsSemitopologicalRing R]

/-- In a topological semiring, the left-multiplication `AddMonoidHom` is continuous. -/
theorem mulLeft_continuous (x : R) : Continuous (AddMonoidHom.mulLeft x) :=
  continuous_id.const_mul _

/-- In a topological semiring, the right-multiplication `AddMonoidHom` is continuous. -/
theorem mulRight_continuous (x : R) : Continuous (AddMonoidHom.mulRight x) :=
  continuous_id.mul_const _

end

namespace ContinuousAddEquiv

variable [Semiring R] [IsTopologicalSemiring R]

/-- The additive homeomorphism from a topological ring to itself,
induced by left multiplication by a unit. -/
@[simps! apply]
def mulLeft (r : Rˣ) : R ≃ₜ+ R where
  __ := r.mulLeft
  map_add' x₁ x₂ := left_distrib ↑r x₁ x₂
  continuous_toFun := continuous_const_mul _
  continuous_invFun := continuous_const_mul _

/-- The additive homeomorphism from a topological ring to itself,
induced by right multiplication by a unit. -/
@[simps! apply]
def mulRight (r : Rˣ) : R ≃ₜ+ R where
  __ := r.mulRight
  map_add' x₁ x₂ := right_distrib x₁ x₂ r
  continuous_toFun := continuous_mul_const _
  continuous_invFun := continuous_mul_const _

end ContinuousAddEquiv

namespace NonUnitalSubring

variable [NonUnitalRing R]

instance instIsTopologicalRing [IsTopologicalRing R] (S : NonUnitalSubring R) :
    IsTopologicalRing S :=
  { S.toSubsemigroup.continuousMul, (inferInstance : IsTopologicalAddGroup S.toAddSubgroup) with }

instance instIsSemitopologicalRing [IsSemitopologicalRing R] (S : NonUnitalSubring R) :
    IsSemitopologicalRing S :=
  { S.toSubsemigroup.separatelyContinuousMul,
    (inferInstance : IsTopologicalAddGroup S.toAddSubgroup) with }

variable [IsSemitopologicalRing R]

/-- The (topological) closure of a non-unital subring of a non-unital topological ring is
itself a non-unital subring. -/
def topologicalClosure (S : NonUnitalSubring R) : NonUnitalSubring R :=
  { S.toSubsemigroup.topologicalClosure, S.toAddSubgroup.topologicalClosure with
    carrier := _root_.closure (S : Set R) }

@[simp]
theorem coe_topologicalClosure (s : NonUnitalSubring R) :
    (s.topologicalClosure : Set R) = _root_.closure (s : Set R) :=
  rfl

/-- A non-unital subring of a non-unital topological ring is dense if and only if its topological
closure is the entire ring. -/
theorem dense_iff_topologicalClosure_eq_top {s : NonUnitalSubring R} :
    Dense (s : Set R) ↔ s.topologicalClosure = ⊤ := by
  rw [← SetLike.coe_set_eq, dense_iff_closure_eq]
  simp

theorem le_topologicalClosure (s : NonUnitalSubring R) : s ≤ s.topologicalClosure :=
  _root_.subset_closure

theorem isClosed_topologicalClosure (s : NonUnitalSubring R) :
    IsClosed (s.topologicalClosure : Set R) := isClosed_closure

theorem topologicalClosure_minimal (s : NonUnitalSubring R) {t : NonUnitalSubring R} (h : s ≤ t)
    (ht : IsClosed (t : Set R)) : s.topologicalClosure ≤ t :=
  closure_minimal h ht

@[gcongr]
theorem topologicalClosure_mono {s t : NonUnitalSubring R} (h : s ≤ t) :
    s.topologicalClosure ≤ t.topologicalClosure :=
  _root_.closure_mono h

/-- If a non-unital subring of a non-unital topological ring is commutative, then so is its
topological closure. -/
instance isMulCommutative_topologicalClosure [T2Space R] (s : NonUnitalSubring R)
    [IsMulCommutative s] : IsMulCommutative s.topologicalClosure :=
  s.toSubsemigroup.isMulCommutative_topologicalClosure

open scoped IsMulCommutative in
/-- If a non-unital subring of a non-unital topological ring is commutative, then so is its
topological closure.

See {library_note}`reducible non-instances` -/
@[deprecated isMulCommutative_topologicalClosure +typeChanged (since := "2026-07-29")]
abbrev nonUnitalCommRingTopologicalClosure [T2Space R] (s : NonUnitalSubring R)
    (hs : ∀ x y : s, x * y = y * x) : NonUnitalCommRing s.topologicalClosure :=
  haveI : IsMulCommutative s := ⟨⟨hs⟩⟩
  inferInstance

end NonUnitalSubring

variable [Ring R]

instance Subring.instIsTopologicalRing [IsTopologicalRing R] (S : Subring R) :
    IsTopologicalRing S :=
  { S.toSubmonoid.continuousMul, (inferInstance : IsTopologicalAddGroup S.toAddSubgroup) with }

instance Subring.instIsSemitopologicalRing [IsSemitopologicalRing R] (S : Subring R) :
    IsSemitopologicalRing S :=
  { S.toSubmonoid.separatelyContinuousMul,
    (inferInstance : IsTopologicalAddGroup S.toAddSubgroup) with }

variable [IsSemitopologicalRing R]

instance Subring.continuousSMul (s : Subring R) (X) [TopologicalSpace X] [MulAction R X]
    [ContinuousSMul R X] : ContinuousSMul s X :=
  Subsemiring.continuousSMul s.toSubsemiring X

/-- The (topological-space) closure of a subring of a topological ring is
itself a subring. -/
def Subring.topologicalClosure (S : Subring R) : Subring R :=
  { S.toSubmonoid.topologicalClosure, S.toAddSubgroup.topologicalClosure with
    carrier := _root_.closure (S : Set R) }

@[simp]
theorem Subring.coe_topologicalClosure (s : Subring R) :
    (s.topologicalClosure : Set R) = _root_.closure (s : Set R) :=
  rfl

/-- A subring of a topological ring is dense if and only if its topological closure is the entire
ring. -/
theorem Subring.dense_iff_topologicalClosure_eq_top {s : Subring R} :
    Dense (s : Set R) ↔ s.topologicalClosure = ⊤ := by
  rw [← SetLike.coe_set_eq, dense_iff_closure_eq]
  simp

theorem Subring.le_topologicalClosure (s : Subring R) : s ≤ s.topologicalClosure :=
  _root_.subset_closure

theorem Subring.isClosed_topologicalClosure (s : Subring R) :
    IsClosed (s.topologicalClosure : Set R) := isClosed_closure

theorem Subring.topologicalClosure_minimal (s : Subring R) {t : Subring R} (h : s ≤ t)
    (ht : IsClosed (t : Set R)) : s.topologicalClosure ≤ t :=
  closure_minimal h ht

@[gcongr]
theorem Subring.topologicalClosure_mono {s t : Subring R} (h : s ≤ t) :
    s.topologicalClosure ≤ t.topologicalClosure :=
  _root_.closure_mono h

/-- If a subring of a topological ring is commutative, then so is its topological closure. -/
instance Subring.isMulCommutative_topologicalClosure [T2Space R] (s : Subring R)
    [IsMulCommutative s] : IsMulCommutative s.topologicalClosure :=
  s.toSubsemigroup.isMulCommutative_topologicalClosure

open scoped IsMulCommutative in
/-- If a subring of a topological ring is commutative, then so is its topological closure.

See {library_note}`reducible non-instances`. -/
@[deprecated isMulCommutative_topologicalClosure +typeChanged (since := "2026-07-29")]
abbrev Subring.commRingTopologicalClosure [T2Space R] (s : Subring R)
    (hs : ∀ x y : s, x * y = y * x) : CommRing s.topologicalClosure :=
  haveI : IsMulCommutative s := ⟨⟨hs⟩⟩
  inferInstance

end IsTopologicalSemiring

/-!
### Lattice of ring topologies
We define a type class `RingTopology R` which endows a ring `R` with a topology such that all ring
operations are continuous.

Ring topologies on a fixed ring `R` are ordered, by reverse inclusion. They form a complete lattice,
with `⊥` the discrete topology and `⊤` the indiscrete topology.

Any function `f : R → S` induces `coinduced f : TopologicalSpace R → RingTopology S`. -/

universe u v

/-- A ring topology on a ring `R` is a topology for which addition, negation and multiplication
are continuous. -/
structure RingTopology (R : Type u) [Ring R] : Type u
  extends TopologicalSpace R, IsTopologicalRing R

namespace RingTopology

variable {R : Type*} [Ring R]

instance inhabited {R : Type u} [Ring R] : Inhabited (RingTopology R) :=
  ⟨let _ : TopologicalSpace R := ⊤;
    { continuous_add := continuous_top
      continuous_mul := continuous_top
      continuous_neg := continuous_top }⟩

theorem toTopologicalSpace_injective :
    Injective (toTopologicalSpace : RingTopology R → TopologicalSpace R) := by
  intro f g _; cases f; cases g; congr

@[ext]
theorem ext {f g : RingTopology R} (h : f.IsOpen = g.IsOpen) : f = g :=
  toTopologicalSpace_injective <| TopologicalSpace.ext h

/-- The ordering on ring topologies on the ring `R`.
  `t ≤ s` if every set open in `s` is also open in `t` (`t` is finer than `s`). -/
instance : PartialOrder (RingTopology R) :=
  PartialOrder.lift RingTopology.toTopologicalSpace toTopologicalSpace_injective

set_option backward.privateInPublic true in
private def def_sInf (S : Set (RingTopology R)) : RingTopology R :=
  let _ := sInf (toTopologicalSpace '' S)
  { toContinuousAdd := continuousAdd_sInf <| forall_mem_image.2 fun t _ =>
      let _ := t.toTopologicalSpace; t.toContinuousAdd
    toContinuousMul := continuousMul_sInf <| forall_mem_image.2 fun t _ =>
      let _ := t.toTopologicalSpace; t.toContinuousMul
    toContinuousNeg := continuousNeg_sInf <| forall_mem_image.2 fun t _ =>
      let _ := t.toTopologicalSpace; t.toContinuousNeg }

set_option backward.privateInPublic true in
set_option backward.privateInPublic.warn false in
/--
Ring topologies on `R` form a complete lattice, with `⊥` the discrete topology and `⊤` the
indiscrete topology.

The infimum of a collection of ring topologies is the topology generated by all their open sets
(which is a ring topology).

The supremum of two ring topologies `s` and `t` is the infimum of the family of all ring topologies
contained in the intersection of `s` and `t`.
-/
instance : CompleteSemilatticeInf (RingTopology R) where
  sInf := def_sInf
  isGLB_sInf _ := .of_image (f := toTopologicalSpace) .rfl (isGLB_sInf _)

instance : CompleteLattice (RingTopology R) :=
  completeLatticeOfCompleteSemilatticeInf _

/-- Given `f : R → S` and a topology on `R`, the coinduced ring topology on `S` is the finest
topology such that `f` is continuous and `S` is a topological ring. -/
def coinduced {R S : Type*} [t : TopologicalSpace R] [Ring S] (f : R → S) : RingTopology S :=
  sInf { b : RingTopology S | t.coinduced f ≤ b.toTopologicalSpace }

theorem coinduced_continuous {R S : Type*} [t : TopologicalSpace R] [Ring S] (f : R → S) :
    Continuous[t, (coinduced f).toTopologicalSpace] f :=
  continuous_sInf_rng.2 <| forall_mem_image.2 fun _ => continuous_iff_coinduced_le.2

/-- The forgetful functor from ring topologies on `a` to additive group topologies on `a`. -/
def toAddGroupTopology (t : RingTopology R) : AddGroupTopology R where
  toTopologicalSpace := t.toTopologicalSpace
  toIsTopologicalAddGroup :=
    @IsTopologicalRing.isTopologicalAddGroup _ _ t.toTopologicalSpace t.toIsTopologicalRing

/-- The order embedding from ring topologies on `a` to additive group topologies on `a`. -/
def toAddGroupTopology.orderEmbedding : OrderEmbedding (RingTopology R) (AddGroupTopology R) :=
  OrderEmbedding.ofMapLEIff toAddGroupTopology fun _ _ => Iff.rfl

end RingTopology

section AbsoluteValue

/-- Construct an absolute value on a semiring `T` from an absolute value on a semiring `R`
and an injective ring homomorphism `f : T →+* R` -/
@[simps!]
def AbsoluteValue.comp {R S T : Type*} [Semiring T] [Semiring R] [Semiring S] [PartialOrder S]
    (v : AbsoluteValue R S) {f : T →+* R} (hf : Function.Injective f) : AbsoluteValue T S where
  toMulHom := v.toMulHom.comp f
  nonneg' _ := v.nonneg _
  eq_zero' _ := v.eq_zero.trans (map_eq_zero_iff f hf)
  add_le' _ _ := congr(v $(map_add f ..)).trans_le (v.add_le _ _)

end AbsoluteValue
