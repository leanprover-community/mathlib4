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

* `MulAction.fixedPointsEquivQuotientMulActionHom H : fixedPoints H X ≃ (G ⧸ H →[G] X)`: an
  `H`-fixed point `x` gives the `G`-equivariant map `⟦g⟧ ↦ g • x`, and every `G`-equivariant map
  out of `G ⧸ H` arises this way.
* `MulAction.fixedPointsMulEquivQuotientMulActionHom H M` and
  `MulAction.fixedPointsAddEquivQuotientMulActionHom H M`: the same equivalence as a multiplicative
  (resp. additive) equivalence when `M` is a monoid (resp. additive monoid) and `G` acts
  compatibly.
* `FixedPoints.relTrace H M : fixedPoints H M →+ fixedPoints G M` and
  `FixedPoints.relNorm H M : fixedPoints H M →* fixedPoints G M`: for `G ⧸ H` finite, the relative
  trace `x ↦ ∑_{gH ∈ G ⧸ H} g • x` and relative norm `x ↦ ∏_{gH ∈ G ⧸ H} g • x`.

## Main statements

* `MulAction.map_fixedPointsEquivQuotientMulActionHom_apply`:
  `fixedPointsEquivQuotientMulActionHom` is natural with respect to `G`-equivariant maps.
* `MulAction.fixedPointsEquivQuotientMulActionHom_apply_eq_coe_smul`: for `H` normal,
  `fixedPointsEquivQuotientMulActionHom H x q` is `q • x` for the action of `G ⧸ H` on
  `fixedPoints H X`.
-/

@[expose] public section

open QuotientGroup

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)

/-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g • x`, and a map `f` gives `f ⟦1⟧`. -/
@[to_additive /-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g +ᵥ x`, and a map `f` gives `f ⟦0⟧`. -/]
def fixedPointsEquivQuotientMulActionHom : fixedPoints H X ≃ (G ⧸ H →[G] X) where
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
theorem fixedPointsEquivQuotientMulActionHom_apply_mk (g : G) :
    fixedPointsEquivQuotientMulActionHom H x g = g • (x : X) :=
  rfl

@[to_additive (attr := simp)]
theorem coe_fixedPointsEquivQuotientMulActionHom_symm_apply (f : G ⧸ H →[G] X) :
    ((fixedPointsEquivQuotientMulActionHom H).symm f : X) = f (1 : G) :=
  rfl

@[to_additive]
theorem fixedPointsEquivQuotientMulActionHom_apply_mem_orbit (q : G ⧸ H) :
    fixedPointsEquivQuotientMulActionHom H x q ∈ orbit G (x : X) :=
  Quotient.inductionOn q fun _ ↦ ⟨_, rfl⟩

@[to_additive (attr := simp)]
theorem range_fixedPointsEquivQuotientMulActionHom :
    Set.range (fixedPointsEquivQuotientMulActionHom H x) = orbit G (x : X) := by
  simp [← QuotientGroup.mk_surjective.range_comp, Function.comp_def, orbit]

/-- `fixedPointsEquivQuotientMulActionHom` commutes with `G`-equivariant maps. -/
@[to_additive /-- `fixedPointsEquivQuotientMulActionHom` commutes with `G`-equivariant maps. -/]
theorem map_fixedPointsEquivQuotientMulActionHom_apply {Y : Type*} [MulAction G Y] (f : X →[G] Y)
    (q : G ⧸ H) :
    f (fixedPointsEquivQuotientMulActionHom H x q) =
      fixedPointsEquivQuotientMulActionHom H ⟨f x, f.map_mem_fixedPoints x.property⟩ q := by
  induction q using QuotientGroup.induction_on
  simp

@[to_additive]
theorem comp_fixedPointsEquivQuotientMulActionHom {Y : Type*} [MulAction G Y] (f : X →[G] Y) :
    f.comp (fixedPointsEquivQuotientMulActionHom H x) =
      fixedPointsEquivQuotientMulActionHom H ⟨f x, f.map_mem_fixedPoints x.property⟩ :=
  MulActionHom.ext (map_fixedPointsEquivQuotientMulActionHom_apply H x f)

@[to_additive]
theorem fixedPointsEquivQuotientMulActionHom_apply_of_mem_fixedPoints
    (hx : (x : X) ∈ fixedPoints G X) (q : G ⧸ H) :
    fixedPointsEquivQuotientMulActionHom H x q = x := by
  induction q using QuotientGroup.induction_on
  exact hx _

/-- For `H` normal, `fixedPointsEquivQuotientMulActionHom H x q` is `q • x` for the action of
`G ⧸ H` on the `H`-fixed points. -/
theorem fixedPointsEquivQuotientMulActionHom_apply_eq_coe_smul [H.Normal] (q : G ⧸ H) :
    fixedPointsEquivQuotientMulActionHom H x q = (q • x :) := by
  induction q using QuotientGroup.induction_on
  rfl

/-- `fixedPointsEquivQuotientMulActionHom` as a multiplicative equivalence. -/
def fixedPointsMulEquivQuotientMulActionHom (M : Type*) [Monoid M] [MulDistribMulAction G M] :
    fixedPoints H M ≃* (G ⧸ H →[G] M) where
  __ := fixedPointsEquivQuotientMulActionHom H
  map_mul' x y := by
    ext q
    induction q using QuotientGroup.induction_on
    simp

@[simp]
theorem coe_fixedPointsMulEquivQuotientMulActionHom (M : Type*) [Monoid M]
    [MulDistribMulAction G M] :
    ⇑(fixedPointsMulEquivQuotientMulActionHom H M) = fixedPointsEquivQuotientMulActionHom H :=
  rfl

/-- `fixedPointsEquivQuotientMulActionHom` as an additive equivalence. -/
def fixedPointsAddEquivQuotientMulActionHom (M : Type*) [AddMonoid M] [DistribMulAction G M] :
    fixedPoints H M ≃+ (G ⧸ H →[G] M) where
  __ := fixedPointsEquivQuotientMulActionHom H
  map_add' x y := by
    ext q
    induction q using QuotientGroup.induction_on
    simp

@[simp]
theorem coe_fixedPointsAddEquivQuotientMulActionHom (M : Type*) [AddMonoid M]
    [DistribMulAction G M] :
    ⇑(fixedPointsAddEquivQuotientMulActionHom H M) = fixedPointsEquivQuotientMulActionHom H :=
  rfl

end MulAction

namespace FixedPoints

open MulAction

variable {G : Type*} [Group G] (H : Subgroup G) [Fintype (G ⧸ H)]

section CommMonoid

variable (M : Type*) [CommMonoid M] [MulDistribMulAction G M]

/-- The relative norm `x ↦ ∏_{gH ∈ G ⧸ H} g • x` from `H`-fixed points to `G`-fixed points. -/
def relNorm : fixedPoints H M →* fixedPoints G M where
  toFun x := ⟨∏ q : G ⧸ H, fixedPointsEquivQuotientMulActionHom H x q,
    mem_fixedPoints.mpr fun g ↦ by
      rw [Finset.smul_prod']
      exact Fintype.prod_equiv (toPerm g) _ _ fun q ↦
        (map_smul (fixedPointsEquivQuotientMulActionHom H x) g q).symm⟩
  map_one' := by
    ext
    simpa using congr(∏ q, $(map_one (fixedPointsMulEquivQuotientMulActionHom H M)) q)
  map_mul' x y := by
    ext
    simpa [Finset.prod_mul_distrib] using
      congr(∏ q, $(map_mul (fixedPointsMulEquivQuotientMulActionHom H M) x y) q)

theorem coe_relNorm_apply (x : fixedPoints H M) :
    relNorm H M x = ∏ q : G ⧸ H, fixedPointsEquivQuotientMulActionHom H x q :=
  rfl

theorem coe_relNorm_eq_pow_of_mem_fixedPoints (x : fixedPoints H M)
    (hx : (x : M) ∈ fixedPoints G M) : relNorm H M x = (x : M) ^ Fintype.card (G ⧸ H) := by
  simp [coe_relNorm_apply, fixedPointsEquivQuotientMulActionHom_apply_of_mem_fixedPoints H x hx]

end CommMonoid

section AddCommMonoid

variable (M : Type*) [AddCommMonoid M] [DistribMulAction G M]

/-- The relative trace `x ↦ ∑_{gH ∈ G ⧸ H} g • x` from `H`-fixed points to `G`-fixed points. -/
def relTrace : fixedPoints H M →+ fixedPoints G M where
  toFun x := ⟨∑ q : G ⧸ H, fixedPointsEquivQuotientMulActionHom H x q,
    mem_fixedPoints.mpr fun g ↦ by
      rw [Finset.smul_sum]
      exact Fintype.sum_equiv (toPerm g) _ _ fun q ↦
        (map_smul (fixedPointsEquivQuotientMulActionHom H x) g q).symm⟩
  map_zero' := by
    ext
    simpa using congr(∑ q, $(map_zero (fixedPointsAddEquivQuotientMulActionHom H M)) q)
  map_add' x y := by
    ext
    simpa [Finset.sum_add_distrib] using
      congr(∑ q, $(map_add (fixedPointsAddEquivQuotientMulActionHom H M) x y) q)

theorem coe_relTrace_apply (x : fixedPoints H M) :
    relTrace H M x = ∑ q : G ⧸ H, fixedPointsEquivQuotientMulActionHom H x q :=
  rfl

theorem coe_relTrace_eq_nsmul_of_mem_fixedPoints (x : fixedPoints H M)
    (hx : (x : M) ∈ fixedPoints G M) : relTrace H M x = Fintype.card (G ⧸ H) • (x : M) := by
  simp [coe_relTrace_apply, fixedPointsEquivQuotientMulActionHom_apply_of_mem_fixedPoints H x hx]

end AddCommMonoid

end FixedPoints
