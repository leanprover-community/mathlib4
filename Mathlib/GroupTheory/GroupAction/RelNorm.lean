/-
Copyright (c) 2026 Nicola Falciola. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicola Falciola
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.GroupTheory.GroupAction.FixingSubgroup
public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
Let `G` act on `X` and let `H ≤ G` be a subgroup. If `x : X` is fixed by `H`,
then `g ↦ g • x` descends to a `G`-equivariant map `G ⧸ H → X`.

## Main definitions

* `MulAction.fixedPointsSubgroupEquiv H : fixedPoints H X ≃ (G ⧸ H →[G] X)`: an `H`-fixed point `x`
  gives the `G`-equivariant map `⟦g⟧ ↦ g • x`, and every `G`-equivariant map out of `G ⧸ H` arises
  this way.
* `FixedPoints.relTrace H : FixedPoints.addSubmonoid H M →+ FixedPoints.addSubmonoid G M` and
  `FixedPoints.relNorm H : FixedPoints.submonoid H M →* FixedPoints.submonoid G M`: for `G ⧸ H`
  finite, the relative trace `x ↦ ∑_{gH ∈ G ⧸ H} g • x` and relative norm
  `x ↦ ∏_{gH ∈ G ⧸ H} g • x`.
* `FixedPoints.relTraceAddSubgroup H`, `FixedPoints.relNormSubgroup H`: the same maps between the
  (additive) subgroups of fixed points, when `M` is a group.

## Main statements

* `MulAction.map_fixedPointsSubgroupEquiv_apply`: `fixedPointsSubgroupEquiv` is natural with
  respect to `G`-equivariant maps.
* `MulAction.fixedPointsSubgroupEquiv_apply_eq_coe_smul`: for `H` normal,
  `fixedPointsSubgroupEquiv H x q` is `q • x` for the action of `G ⧸ H` on `fixedPoints H X`.
-/

@[expose] public section

open QuotientGroup

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)

/-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g • x`, and a map `f` gives `f ⟦1⟧`. -/
@[to_additive /-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g +ᵥ x`, and a map `f` gives `f ⟦0⟧`. -/]
def fixedPointsSubgroupEquiv : fixedPoints H X ≃ (G ⧸ H →[G] X) where
  toFun x :=
    { toFun q := q.liftOn' (· • (x : X)) fun a b h ↦ by
        simpa [mul_smul, eq_inv_smul_iff] using
          (mem_fixedPoints.mp x.property ⟨a⁻¹ * b, leftRel_apply.mp h⟩).symm
      map_smul' g q := Quotient.inductionOn q fun _ ↦ mul_smul .. }
  invFun f := ⟨f (1 : G), fun h ↦ by
    simpa [Subgroup.smul_def, ← map_smul] using congrArg f (QuotientGroup.eq.mpr (by simp))⟩
  left_inv x := Subtype.ext (one_smul G x.val)
  right_inv f := by
    ext q
    induction q using QuotientGroup.induction_on with | H g => ?_
    exact (map_smul f g ((1 : G) : G ⧸ H)).symm.trans (congrArg f (by simp))

variable (x : fixedPoints H X)

@[to_additive (attr := simp)]
theorem fixedPointsSubgroupEquiv_apply_mk (g : G) : fixedPointsSubgroupEquiv H x g = g • (x : X) :=
  rfl

@[to_additive (attr := simp)]
theorem coe_fixedPointsSubgroupEquiv_symm_apply (f : G ⧸ H →[G] X) :
    ((fixedPointsSubgroupEquiv H).symm f : X) = f (1 : G) :=
  rfl

@[to_additive]
theorem fixedPointsSubgroupEquiv_apply_mem_orbit (q : G ⧸ H) :
    fixedPointsSubgroupEquiv H x q ∈ orbit G (x : X) :=
  Quotient.inductionOn q fun _ ↦ ⟨_, rfl⟩

@[to_additive (attr := simp)]
theorem range_fixedPointsSubgroupEquiv :
    Set.range (fixedPointsSubgroupEquiv H x) = orbit G (x : X) := by
  simp [← QuotientGroup.mk_surjective.range_comp, Function.comp_def, orbit]

/-- `fixedPointsSubgroupEquiv` commutes with `G`-equivariant maps. -/
@[to_additive /-- `fixedPointsSubgroupEquiv` commutes with `G`-equivariant maps. -/]
theorem map_fixedPointsSubgroupEquiv_apply {Y : Type*} [MulAction G Y] (f : X →[G] Y) (q : G ⧸ H) :
    f (fixedPointsSubgroupEquiv H x q) =
      fixedPointsSubgroupEquiv H ⟨f x, f.map_mem_fixedPoints x.property⟩ q := by
  induction q using QuotientGroup.induction_on
  simp

@[to_additive]
theorem comp_fixedPointsSubgroupEquiv {Y : Type*} [MulAction G Y] (f : X →[G] Y) :
    f.comp (fixedPointsSubgroupEquiv H x) =
      fixedPointsSubgroupEquiv H ⟨f x, f.map_mem_fixedPoints x.property⟩ :=
  MulActionHom.ext (map_fixedPointsSubgroupEquiv_apply H x f)

@[to_additive]
theorem fixedPointsSubgroupEquiv_apply_of_mem_fixedPoints (hx : (x : X) ∈ fixedPoints G X)
    (q : G ⧸ H) : fixedPointsSubgroupEquiv H x q = x := by
  induction q using QuotientGroup.induction_on
  exact hx _

/-- For `H` normal, `fixedPointsSubgroupEquiv H x q` is `q • x` for the action of `G ⧸ H` on the
`H`-fixed points. -/
theorem fixedPointsSubgroupEquiv_apply_eq_coe_smul [H.Normal] (q : G ⧸ H) :
    fixedPointsSubgroupEquiv H x q = ((q • x : fixedPoints H X) : X) := by
  induction q using QuotientGroup.induction_on
  rfl

end MulAction

namespace FixedPoints

open MulAction

variable {G : Type*} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)]

section CommMonoid

variable {M : Type*} [CommMonoid M] [MulDistribMulAction G M]

/-- The relative norm `x ↦ ∏_{gH ∈ G ⧸ H} g • x` from `H`-fixed points to `G`-fixed points. -/
def relNorm : submonoid H M →* submonoid G M where
  toFun x := ⟨∏ q : G ⧸ H, fixedPointsSubgroupEquiv H
      ⟨(x : M), mem_fixedPoints_of_mem_submonoid x.property⟩ q,
    (mem_submonoid G M _).mpr fun g ↦ by
      rw [Finset.smul_prod']
      exact Fintype.prod_equiv (toPerm g) _ _ fun q ↦
        (map_smul (fixedPointsSubgroupEquiv H _) g q).symm⟩
  map_one' := by
    ext
    simp only [Submonoid.coe_one]
    refine Finset.prod_eq_one fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp
  map_mul' x y := by
    ext
    simp only [Submonoid.coe_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp [smul_mul']

theorem coe_relNorm_apply (x : submonoid H M) :
    (relNorm H x : M) =
      ∏ q : G ⧸ H, fixedPointsSubgroupEquiv H
        ⟨(x : M), mem_fixedPoints_of_mem_submonoid x.property⟩ q :=
  rfl

theorem coe_relNorm_eq_pow_of_mem_fixedPoints (x : submonoid H M)
    (hx : (x : M) ∈ fixedPoints G M) : (relNorm H x : M) = (x : M) ^ Fintype.card (G ⧸ H) := by
  simp [coe_relNorm_apply, fixedPointsSubgroupEquiv_apply_of_mem_fixedPoints H
    ⟨(x : M), mem_fixedPoints_of_mem_submonoid x.property⟩ hx]

end CommMonoid

section CommGroup

variable {M : Type*} [CommGroup M] [MulDistribMulAction G M]

/-- `relNorm` as a homomorphism between the subgroups of `H`-fixed and `G`-fixed points. -/
def relNormSubgroup : subgroup H M →* subgroup G M where
  toFun x := ⟨relNorm H ⟨(x : M), (mem_submonoid H M x).mpr ((mem_subgroup H M x).mp x.property)⟩,
    (mem_subgroup G M _).mpr ((mem_submonoid G M _).mp (relNorm H _).property)⟩
  map_one' := by ext; exact congrArg Subtype.val (map_one (relNorm (M := M) H))
  map_mul' x y := by
    ext; exact congrArg Subtype.val (map_mul (relNorm (M := M) H) ⟨(x : M), _⟩ ⟨(y : M), _⟩)

theorem coe_relNormSubgroup_apply (x : subgroup H M) :
    (relNormSubgroup H x : M) =
      relNorm H ⟨(x : M), (mem_submonoid H M x).mpr ((mem_subgroup H M x).mp x.property)⟩ :=
  rfl

end CommGroup

section AddCommMonoid

variable {M : Type*} [AddCommMonoid M] [DistribMulAction G M]

/-- The relative trace `x ↦ ∑_{gH ∈ G ⧸ H} g • x` from `H`-fixed points to `G`-fixed points. -/
def relTrace : addSubmonoid H M →+ addSubmonoid G M where
  toFun x := ⟨∑ q : G ⧸ H, fixedPointsSubgroupEquiv H
      ⟨(x : M), mem_fixedPoints_of_mem_addSubmonoid x.property⟩ q,
    (mem_addSubmonoid G M _).mpr fun g ↦ by
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (toPerm g) _ _ fun q ↦
        (map_smul (fixedPointsSubgroupEquiv H _) g q).symm⟩
  map_zero' := by
    ext
    simp only [AddSubmonoid.coe_zero]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp
  map_add' x y := by
    ext
    simp only [AddSubmonoid.coe_add, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp

theorem coe_relTrace_apply (x : addSubmonoid H M) :
    (relTrace H x : M) =
      ∑ q : G ⧸ H, fixedPointsSubgroupEquiv H
        ⟨(x : M), mem_fixedPoints_of_mem_addSubmonoid x.property⟩ q :=
  rfl

theorem coe_relTrace_eq_nsmul_of_mem_fixedPoints (x : addSubmonoid H M)
    (hx : (x : M) ∈ fixedPoints G M) : (relTrace H x : M) = Fintype.card (G ⧸ H) • (x : M) := by
  simp [coe_relTrace_apply, fixedPointsSubgroupEquiv_apply_of_mem_fixedPoints H
    ⟨(x : M), mem_fixedPoints_of_mem_addSubmonoid x.property⟩ hx]

end AddCommMonoid

section AddCommGroup

variable {M : Type*} [AddCommGroup M] [DistribMulAction G M]

/-- `relTrace` as a homomorphism between the additive subgroups of `H`-fixed and `G`-fixed
points. -/
def relTraceAddSubgroup : addSubgroup H M →+ addSubgroup G M where
  toFun x := ⟨relTrace H
      ⟨(x : M), (mem_addSubmonoid H M x).mpr ((mem_addSubgroup H M x).mp x.property)⟩,
    (mem_addSubgroup G M _).mpr ((mem_addSubmonoid G M _).mp (relTrace H _).property)⟩
  map_zero' := by ext; exact congrArg Subtype.val (map_zero (relTrace (M := M) H))
  map_add' x y := by
    ext; exact congrArg Subtype.val (map_add (relTrace (M := M) H) ⟨(x : M), _⟩ ⟨(y : M), _⟩)

theorem coe_relTraceAddSubgroup_apply (x : addSubgroup H M) :
    (relTraceAddSubgroup H x : M) =
      relTrace H ⟨(x : M), (mem_addSubmonoid H M x).mpr ((mem_addSubgroup H M x).mp x.property)⟩ :=
  rfl

end AddCommGroup

end FixedPoints
