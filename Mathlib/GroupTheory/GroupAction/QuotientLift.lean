/-
Copyright (c) 2026 Nicola Falciola. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicola Falciola
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Group.Action.TransferInstance
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.OfQuotient
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
Let `G` act on `X` and let `H ≤ G` be a subgroup. If `x : X` is fixed by `H`,
then `g ↦ g • x` descends to a `G`-equivariant map `G ⧸ H → X`.

## Main definitions

* `MulAction.ofQuotientEquiv H : fixedPoints H X ≃ (G ⧸ H →[G] X)`: an `H`-fixed point `x` gives
  the `G`-equivariant map `⟦g⟧ ↦ g • x`, and every `G`-equivariant map out of `G ⧸ H` arises
  this way.
* `MulAction.relTrace H x`, `MulAction.relNorm H x`: for `G ⧸ H` finite, the relative
  trace `∑_{gH ∈ G ⧸ H} g • x` and relative norm `∏_{gH ∈ G ⧸ H} g • x` of an `H`-fixed `x`.
* `FixedPoints.relTraceHom H : FixedPoints.addSubmonoid H M →+ FixedPoints.addSubmonoid G M` and
  `FixedPoints.relNormHom H : FixedPoints.submonoid H M →* FixedPoints.submonoid G M`:
  the same, bundled as maps from `H`-fixed points to `G`-fixed points.

## Main statements

* `MulAction.smul_relTrace`, `MulAction.smul_relNorm`: the relative trace and norm are
  `G`-invariant.
* `MulAction.map_ofQuotientEquiv_apply`: `ofQuotientEquiv` is natural with respect to
  `G`-equivariant maps.
* `MulAction.ofQuotientEquiv_apply_eq_coe_smul`: for `H` normal, `ofQuotientEquiv H x q` is `q • x`
  for the action of `G ⧸ H` on `fixedPoints H X`.
-/

@[expose] public section

open Function QuotientGroup

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)

/-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g • x`, and a map `f` gives `f ⟦1⟧`. -/
@[to_additive /-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g +ᵥ x`, and a map `f` gives `f ⟦0⟧`. -/]
def ofQuotientEquiv : fixedPoints H X ≃ (G ⧸ H →[G] X) where
  toFun x :=
    { toFun q := q.liftOn' (· • (x : X)) fun a b h ↦ by
        simpa [smul_smul] using
          congr(a • $(mem_fixedPoints.mp x.property ⟨a⁻¹ * b, leftRel_apply.mp h⟩)).symm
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
theorem ofQuotientEquiv_apply_mk (g : G) : ofQuotientEquiv H x g = g • (x : X) :=
  rfl

@[to_additive (attr := simp)]
theorem coe_ofQuotientEquiv_symm_apply (f : G ⧸ H →[G] X) :
    ((ofQuotientEquiv H).symm f : X) = f (1 : G) :=
  rfl

@[to_additive]
theorem ofQuotientEquiv_apply_mem_orbit (q : G ⧸ H) : ofQuotientEquiv H x q ∈ orbit G (x : X) :=
  Quotient.inductionOn q fun _ ↦ ⟨_, rfl⟩

@[to_additive (attr := simp)]
theorem range_ofQuotientEquiv : Set.range (ofQuotientEquiv H x) = orbit G (x : X) :=
  Set.ext fun _ ↦ ⟨by rintro ⟨_, rfl⟩; exact ofQuotientEquiv_apply_mem_orbit ..,
    by rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩⟩

@[to_additive]
theorem coe_ofQuotientEquiv_stabilizer (a : X) :
    ⇑(ofQuotientEquiv (stabilizer G a) ⟨a, mem_fixedPoints_stabilizer a⟩) =
      ofQuotientStabilizer G a :=
  rfl

/-- `ofQuotientEquiv` factors through `ofQuotientStabilizer`. -/
@[to_additive /-- `ofQuotientEquiv` factors through `ofQuotientStabilizer`. -/]
theorem coe_ofQuotientEquiv_eq_comp :
    ⇑(ofQuotientEquiv H x) = ofQuotientStabilizer G (x : X) ∘
      Subgroup.quotientMapOfLE (le_stabilizer_of_mem_fixedPoints H x.property) := by
  ext q
  induction q using QuotientGroup.induction_on
  rfl

/-- `ofQuotientEquiv` is natural with respect to `G`-equivariant maps. -/
@[to_additive /-- `ofQuotientEquiv` is natural with respect to `G`-equivariant maps. -/]
theorem map_ofQuotientEquiv_apply {Y : Type*} [MulAction G Y] (f : X →[G] Y) (q : G ⧸ H) :
    f (ofQuotientEquiv H x q) =
      ofQuotientEquiv H ⟨f x, mem_fixedPoints.mpr fun h ↦ by
        simpa [Subgroup.smul_def] using congrArg f (mem_fixedPoints.mp x.property h)⟩ q := by
  induction q using QuotientGroup.induction_on
  simp

/-- If `x` is fixed by all of `G`, then `ofQuotientEquiv H x` is constant. -/
@[to_additive /-- If `x` is fixed by all of `G`, then `ofQuotientEquiv H x` is constant. -/]
theorem ofQuotientEquiv_apply_of_forall_smul_eq (hG : ∀ g : G, g • (x : X) = x) (q : G ⧸ H) :
    ofQuotientEquiv H x q = x := by
  induction q using QuotientGroup.induction_on
  exact hG _

/-- For `H` normal, `ofQuotientEquiv H x q` is `q • x` for the action of `G ⧸ H` on the
`H`-fixed points. -/
theorem ofQuotientEquiv_apply_eq_coe_smul [H.Normal] (q : G ⧸ H) :
    ofQuotientEquiv H x q = ((q • x : fixedPoints H X) : X) := by
  induction q using QuotientGroup.induction_on
  rfl

section RelNorm

variable [Fintype (G ⧸ H)]

/-- The relative norm `∏_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element `x`. -/
@[to_additive (dont_translate := G) _root_.MulAction.relTrace
/-- The relative trace `∑_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element `x`. -/]
def relNorm {M : Type*} [CommMonoid M] [MulAction G M] (x : fixedPoints H M) : M :=
  ∏ q : G ⧸ H, ofQuotientEquiv H x q

@[to_additive (dont_translate := G) _root_.MulAction.relTrace_eq_sum]
theorem relNorm_eq_prod {M : Type*} [CommMonoid M] [MulAction G M] (x : fixedPoints H M) :
    relNorm H x = ∏ q : G ⧸ H, ofQuotientEquiv H x q :=
  rfl

@[to_additive (dont_translate := G) _root_.MulAction.relTrace_of_forall_smul_eq]
theorem relNorm_of_forall_smul_eq {M : Type*} [CommMonoid M] [MulAction G M]
    (x : fixedPoints H M) (hG : ∀ g : G, g • (x : M) = x) :
    relNorm H x = x ^ Fintype.card (G ⧸ H) := by
  simp [relNorm_eq_prod, ofQuotientEquiv_apply_of_forall_smul_eq, hG]

/- `to_additive` would translate `MulDistribMulAction` to `AddDistribAddAction` rather than
`DistribMulAction`, so the invariance lemmas are stated separately. -/

theorem smul_relNorm {M : Type*} [CommMonoid M] [MulDistribMulAction G M] (x : fixedPoints H M)
    (g : G) : g • relNorm H x = relNorm H x := by
  rw [relNorm_eq_prod, Finset.smul_prod']
  exact Fintype.prod_equiv (toPerm g) _ _ fun q ↦ (map_smul (ofQuotientEquiv H x) g q).symm

theorem smul_relTrace {M : Type*} [AddCommMonoid M] [DistribMulAction G M] (x : fixedPoints H M)
    (g : G) : g • relTrace H x = relTrace H x := by
  rw [relTrace_eq_sum, Finset.smul_sum]
  exact Fintype.sum_equiv (toPerm g) _ _ fun q ↦ (map_smul (ofQuotientEquiv H x) g q).symm

end RelNorm

end MulAction

namespace FixedPoints

open MulAction

variable {G M : Type*} [Group G] [AddCommMonoid M] [DistribMulAction G M]
  (H : Subgroup G)

variable [Fintype (G ⧸ H)]

/-- The relative trace from `H`-fixed points to `G`-fixed points,
`x ↦ ∑_{gH ∈ G ⧸ H} g • x`. -/
def relTraceHom : addSubmonoid H M →+ addSubmonoid G M where
  toFun x := ⟨MulAction.relTrace H ⟨x.val, mem_fixedPoints_of_mem_addSubmonoid x.property⟩,
    smul_relTrace H _⟩
  map_zero' := by
    ext
    simp only [AddSubmonoid.coe_zero, MulAction.relTrace_eq_sum]
    refine Finset.sum_eq_zero fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp
  map_add' x y := by
    ext
    simp only [AddSubmonoid.coe_add, MulAction.relTrace_eq_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp

theorem coe_relTraceHom_apply (x : addSubmonoid H M) :
    (relTraceHom H x : M) =
      MulAction.relTrace H ⟨x.val, mem_fixedPoints_of_mem_addSubmonoid x.property⟩ :=
  rfl

theorem relTraceHom_of_forall_smul_eq (x : addSubmonoid H M) (hG : ∀ g : G, g • (x : M) = x) :
    (relTraceHom H x : M) = Fintype.card (G ⧸ H) • (x : M) :=
  MulAction.relTrace_of_forall_smul_eq H ⟨x.val, _⟩ hG

end FixedPoints

namespace FixedPoints

open MulAction

variable {G M : Type*} [Group G] [CommMonoid M] [MulDistribMulAction G M]
  (H : Subgroup G)

variable [Fintype (G ⧸ H)]

/-- The relative norm from `H`-fixed points to `G`-fixed points,
`x ↦ ∏_{gH ∈ G ⧸ H} g • x`. -/
def relNormHom : submonoid H M →* submonoid G M where
  toFun x := ⟨MulAction.relNorm H ⟨x.val, mem_fixedPoints_of_mem_submonoid x.property⟩,
    smul_relNorm H _⟩
  map_one' := by
    ext
    simp only [Submonoid.coe_one, MulAction.relNorm_eq_prod]
    refine Finset.prod_eq_one fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp
  map_mul' x y := by
    ext
    simp only [Submonoid.coe_mul, MulAction.relNorm_eq_prod, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp

theorem coe_relNormHom_apply (x : submonoid H M) :
    (relNormHom H x : M) =
      MulAction.relNorm H ⟨x.val, mem_fixedPoints_of_mem_submonoid x.property⟩ :=
  rfl

theorem relNormHom_of_forall_smul_eq (x : submonoid H M) (hG : ∀ g : G, g • (x : M) = x) :
    (relNormHom H x : M) = (x : M) ^ Fintype.card (G ⧸ H) :=
  MulAction.relNorm_of_forall_smul_eq H ⟨x.val, _⟩ hG

end FixedPoints
