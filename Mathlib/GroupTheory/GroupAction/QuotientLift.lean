/-
Copyright (c) 2026 Thomas Browning. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Thomas Browning, Nicola Falciola
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
# Maps out of `G ⧸ H` given by an `H`-fixed point

Let `G` act on `X` and let `H ≤ G` be a subgroup. If `x : X` is fixed by `H`
(i.e. `H ≤ stabilizer G x`), then `g ↦ g • x` descends to a `G`-equivariant map `G ⧸ H → X`.

## Main definitions

* `MulAction.ofQuotient H x hx : G ⧸ H → X`: the map `⟦g⟧ ↦ g • x`.
  This generalizes `MulAction.ofQuotientStabilizer`, which is the case `H = stabilizer G x`.
* `MulAction.ofQuotientHom H x hx : G ⧸ H →[G] X`: the same map, bundled as a `G`-equivariant map.
* `FixedPoints.relTrace H : FixedPoints.addSubmonoid H M →+ FixedPoints.addSubmonoid G M`:
  for `G ⧸ H` finite, the relative trace `x ↦ ∑_{gH ∈ G ⧸ H} g • x`.
* `FixedPoints.relNorm H : FixedPoints.submonoid H M →* FixedPoints.submonoid G M`:
  for `G ⧸ H` finite, the relative norm `x ↦ ∏_{gH ∈ G ⧸ H} g • x`.
* `MulAction.liftQuotient`: if `H` is normal and acts trivially on `X`, then `G ⧸ H` acts on `X`.
  Variants `DistribMulAction.liftQuotient`, `MulDistribMulAction.liftQuotient` and
  `MulSemiringAction.liftQuotient` are also provided.

## Main statements

* `MulAction.smul_sum_ofQuotient`: the relative trace `∑_{gH ∈ G ⧸ H} g • x` is `G`-invariant.
* `MulAction.smul_prod_ofQuotient`: the relative norm `∏_{gH ∈ G ⧸ H} g • x` is `G`-invariant.
* `MulAction.smul_finsum_ofQuotient`, `MulAction.smul_finprod_ofQuotient`: the same, only
  assuming `Finite (G ⧸ H)`.
* `MulAction.map_ofQuotient`: `ofQuotient` is natural with respect to `G`-equivariant maps.
-/

@[expose] public section

open Function QuotientGroup

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)

section ofQuotient

variable (x : X) (hx : H ≤ stabilizer G x)

/-- If `x` is fixed by `H`, this is the map `G ⧸ H → X` sending `⟦g⟧` to `g • x`. -/
@[to_additive /-- If `x` is fixed by `H`, this is the map `G ⧸ H → X` sending `⟦g⟧` to
`g +ᵥ x`. -/]
def ofQuotient (q : G ⧸ H) : X :=
  q.liftOn' (· • x) fun a b h ↦ by
    simpa [smul_smul] using congr(a • $(hx (leftRel_apply.mp h))).symm

@[to_additive (attr := simp)]
theorem ofQuotient_mk (g : G) : ofQuotient H x hx g = g • x :=
  rfl

@[to_additive]
theorem ofQuotient_smul (g : G) (q : G ⧸ H) :
    ofQuotient H x hx (g • q) = g • ofQuotient H x hx q :=
  Quotient.inductionOn q fun _ ↦ mul_smul _ _ _

@[to_additive]
theorem ofQuotient_mem_orbit (q : G ⧸ H) : ofQuotient H x hx q ∈ orbit G x :=
  Quotient.inductionOn q fun g ↦ ⟨g, rfl⟩

@[to_additive (attr := simp)]
theorem range_ofQuotient : Set.range (ofQuotient H x hx) = orbit G x :=
  Set.ext fun _ ↦ ⟨by rintro ⟨q, rfl⟩; exact ofQuotient_mem_orbit H x hx q,
    by rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩⟩

@[to_additive]
theorem ofQuotient_stabilizer :
    ofQuotient (stabilizer G x) x le_rfl = ofQuotientStabilizer G x :=
  rfl

/-- `ofQuotient` factors through `ofQuotientStabilizer`. -/
@[to_additive /-- `ofQuotient` factors through `ofQuotientStabilizer`. -/]
theorem ofQuotient_eq_comp :
    ofQuotient H x hx = ofQuotientStabilizer G x ∘ Subgroup.quotientMapOfLE hx := by
  ext q
  induction q using QuotientGroup.induction_on
  rfl

/-- `ofQuotient` as a `G`-equivariant map. -/
@[to_additive (attr := simps) /-- `ofQuotient` as a `G`-equivariant map. -/]
def ofQuotientHom : G ⧸ H →[G] X where
  toFun := ofQuotient H x hx
  map_smul' := ofQuotient_smul H x hx

/-- `ofQuotient` is natural with respect to `G`-equivariant maps. -/
@[to_additive /-- `ofQuotient` is natural with respect to `G`-equivariant maps. -/]
theorem map_ofQuotient {Y : Type*} [MulAction G Y] (f : X →[G] Y) (q : G ⧸ H) :
    f (ofQuotient H x hx q) =
      ofQuotient H (f x) (fun h hh ↦ by simpa using congr(f $(hx hh))) q := by
  induction q using QuotientGroup.induction_on
  simp

/-- If `x` is fixed by all of `G`, then `ofQuotient` is constant. -/
@[to_additive /-- If `x` is fixed by all of `G`, then `ofQuotient` is constant. -/]
theorem ofQuotient_of_forall_smul_eq (hG : ∀ g : G, g • x = x) (q : G ⧸ H) :
    ofQuotient H x hx q = x := by
  induction q using QuotientGroup.induction_on
  exact hG _

end ofQuotient

section Trace

variable [Fintype (G ⧸ H)]

/-- The relative trace `∑_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element is `G`-fixed. -/
theorem smul_sum_ofQuotient {M : Type*} [AddCommMonoid M] [DistribMulAction G M]
    (x : M) (hx : H ≤ stabilizer G x) (g : G) :
    g • ∑ q : G ⧸ H, ofQuotient H x hx q = ∑ q : G ⧸ H, ofQuotient H x hx q := by
  rw [Finset.smul_sum]
  exact Fintype.sum_equiv (toPerm g) _ _ fun q ↦ (ofQuotient_smul H x hx g q).symm

/-- The relative norm `∏_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element is `G`-fixed. -/
theorem smul_prod_ofQuotient {M : Type*} [CommMonoid M] [MulDistribMulAction G M]
    (x : M) (hx : H ≤ stabilizer G x) (g : G) :
    g • ∏ q : G ⧸ H, ofQuotient H x hx q = ∏ q : G ⧸ H, ofQuotient H x hx q := by
  rw [Finset.smul_prod']
  exact Fintype.prod_equiv (toPerm g) _ _ fun q ↦ (ofQuotient_smul H x hx g q).symm

/-- On a `G`-fixed element, the relative trace is multiplication by the index. -/
theorem sum_ofQuotient_of_forall_smul_eq {M : Type*} [AddCommMonoid M] [DistribMulAction G M]
    (x : M) (hx : H ≤ stabilizer G x) (hG : ∀ g : G, g • x = x) :
    ∑ q : G ⧸ H, ofQuotient H x hx q = Fintype.card (G ⧸ H) • x := by
  simp [ofQuotient_of_forall_smul_eq H x hx hG]

/-- On a `G`-fixed element, the relative norm is the power by the index. -/
theorem prod_ofQuotient_of_forall_smul_eq {M : Type*} [CommMonoid M] [MulDistribMulAction G M]
    (x : M) (hx : H ≤ stabilizer G x) (hG : ∀ g : G, g • x = x) :
    ∏ q : G ⧸ H, ofQuotient H x hx q = x ^ Fintype.card (G ⧸ H) := by
  simp [ofQuotient_of_forall_smul_eq H x hx hG]

end Trace

/-- Version of `smul_sum_ofQuotient` with `finsum`, only assuming `G ⧸ H` finite. -/
theorem smul_finsum_ofQuotient [Finite (G ⧸ H)] {M : Type*} [AddCommMonoid M]
    [DistribMulAction G M] (x : M) (hx : H ≤ stabilizer G x) (g : G) :
    g • ∑ᶠ q : G ⧸ H, ofQuotient H x hx q = ∑ᶠ q : G ⧸ H, ofQuotient H x hx q := by
  have := Fintype.ofFinite (G ⧸ H)
  simpa only [finsum_eq_sum_of_fintype] using smul_sum_ofQuotient H x hx g

/-- Version of `smul_prod_ofQuotient` with `finprod`, only assuming `G ⧸ H` finite. -/
theorem smul_finprod_ofQuotient [Finite (G ⧸ H)] {M : Type*} [CommMonoid M]
    [MulDistribMulAction G M] (x : M) (hx : H ≤ stabilizer G x) (g : G) :
    g • ∏ᶠ q : G ⧸ H, ofQuotient H x hx q = ∏ᶠ q : G ⧸ H, ofQuotient H x hx q := by
  have := Fintype.ofFinite (G ⧸ H)
  simpa only [finprod_eq_prod_of_fintype] using smul_prod_ofQuotient H x hx g

end MulAction

namespace FixedPoints

open MulAction

variable {G M : Type*} [Group G] [AddCommMonoid M] [DistribMulAction G M]
  (H : Subgroup G)

theorem le_stabilizer_of_mem_addSubmonoid {x : M} (hx : x ∈ addSubmonoid H M) :
    H ≤ stabilizer G x :=
  fun h hh ↦ hx ⟨h, hh⟩

variable [Fintype (G ⧸ H)]

/-- The relative trace from `H`-fixed points to `G`-fixed points,
`x ↦ ∑_{gH ∈ G ⧸ H} g • x`. -/
def relTrace : addSubmonoid H M →+ addSubmonoid G M where
  toFun x := ⟨∑ q : G ⧸ H, ofQuotient H x.val (le_stabilizer_of_mem_addSubmonoid H x.property) q,
    smul_sum_ofQuotient H _ _⟩
  map_zero' := by
    ext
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
      ∑ q : G ⧸ H, ofQuotient H x.val (le_stabilizer_of_mem_addSubmonoid H x.property) q :=
  rfl

theorem relTrace_of_forall_smul_eq (x : addSubmonoid H M) (hG : ∀ g : G, g • (x : M) = x) :
    (relTrace H x : M) = Fintype.card (G ⧸ H) • (x : M) :=
  sum_ofQuotient_of_forall_smul_eq H _ _ hG

end FixedPoints

namespace FixedPoints

open MulAction

variable {G M : Type*} [Group G] [CommMonoid M] [MulDistribMulAction G M]
  (H : Subgroup G)

theorem le_stabilizer_of_mem_submonoid {x : M} (hx : x ∈ submonoid H M) :
    H ≤ stabilizer G x :=
  fun h hh ↦ hx ⟨h, hh⟩

variable [Fintype (G ⧸ H)]

/-- The relative norm from `H`-fixed points to `G`-fixed points,
`x ↦ ∏_{gH ∈ G ⧸ H} g • x`. -/
def relNorm : submonoid H M →* submonoid G M where
  toFun x := ⟨∏ q : G ⧸ H, ofQuotient H x.val (le_stabilizer_of_mem_submonoid H x.property) q,
    smul_prod_ofQuotient H _ _⟩
  map_one' := by
    ext
    refine Finset.prod_eq_one fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp
  map_mul' x y := by
    ext
    simp only [Submonoid.coe_mul, ← Finset.prod_mul_distrib]
    refine Finset.prod_congr rfl fun q _ ↦ ?_
    induction q using QuotientGroup.induction_on
    simp

theorem coe_relNorm_apply (x : submonoid H M) :
    (relNorm H x : M) =
      ∏ q : G ⧸ H, ofQuotient H x.val (le_stabilizer_of_mem_submonoid H x.property) q :=
  rfl

theorem relNorm_of_forall_smul_eq (x : submonoid H M) (hG : ∀ g : G, g • (x : M) = x) :
    (relNorm H x : M) = (x : M) ^ Fintype.card (G ⧸ H) :=
  prod_ofQuotient_of_forall_smul_eq H _ _ hG

end FixedPoints

/-! ### Actions of `G ⧸ H` when `H` acts trivially -/

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : X, H ≤ stabilizer G x)

/-- If the normal subgroup `H` acts trivially on `X`, then `G ⧸ H` acts on `X` via
`⟦g⟧ • x = g • x`. -/
@[to_additive (attr := implicit_reducible) /-- If the normal subgroup `H` acts trivially on `X`,
then `G ⧸ H` acts on `X` via `⟦g⟧ +ᵥ x = g +ᵥ x`. -/]
def liftQuotient : MulAction (G ⧸ H) X where
  smul q x := ofQuotient H x (hH x) q
  one_smul := one_smul G
  mul_smul q₁ q₂ x := Quotient.inductionOn₂ q₁ q₂ fun g₁ g₂ ↦ mul_smul g₁ g₂ x

@[to_additive]
theorem liftQuotient_smul_def (q : G ⧸ H) (x : X) :
    letI := liftQuotient H hH
    q • x = ofQuotient H x (hH x) q :=
  rfl

@[to_additive]
theorem liftQuotient_mk_smul (g : G) (x : X) :
    letI := liftQuotient H hH
    (g : G ⧸ H) • x = g • x :=
  rfl

@[to_additive]
theorem isScalarTower_liftQuotient :
    letI := liftQuotient H hH
    IsScalarTower G (G ⧸ H) X :=
  letI := liftQuotient H hH
  ⟨fun g q x ↦ Quotient.inductionOn q fun g' ↦ mul_smul g g' x⟩

@[to_additive]
theorem smulCommClass_liftQuotient {R : Type*} [SMul R X] [SMulCommClass G R X] :
    letI := liftQuotient H hH
    SMulCommClass (G ⧸ H) R X :=
  letI := liftQuotient H hH
  ⟨fun q r x ↦ Quotient.inductionOn q fun g ↦ smul_comm g r x⟩

@[to_additive]
theorem mem_fixedPoints_liftQuotient_iff (x : X) :
    letI := liftQuotient H hH
    x ∈ fixedPoints (G ⧸ H) X ↔ x ∈ fixedPoints G X :=
  letI := liftQuotient H hH
  ⟨fun h g ↦ h g, fun h q ↦ Quotient.inductionOn q fun g ↦ h g⟩

end MulAction

namespace DistribMulAction

variable {G M : Type*} [Group G] [AddMonoid M] [DistribMulAction G M] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : M, H ≤ MulAction.stabilizer G x)

/-- If the normal subgroup `H` acts trivially on `M`, then `G ⧸ H` acts on `M`. -/
@[implicit_reducible]
def liftQuotient : DistribMulAction (G ⧸ H) M where
  __ := MulAction.liftQuotient H hH
  smul_zero q := Quotient.inductionOn q fun g ↦ smul_zero g
  smul_add q x y := Quotient.inductionOn q fun g ↦ smul_add g x y

end DistribMulAction

namespace MulDistribMulAction

variable {G M : Type*} [Group G] [Monoid M] [MulDistribMulAction G M] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : M, H ≤ MulAction.stabilizer G x)

/-- If the normal subgroup `H` acts trivially on `M`, then `G ⧸ H` acts on `M`. -/
@[implicit_reducible]
def liftQuotient : MulDistribMulAction (G ⧸ H) M where
  __ := MulAction.liftQuotient H hH
  smul_one q := Quotient.inductionOn q fun g ↦ smul_one g
  smul_mul q x y := Quotient.inductionOn q fun g ↦ smul_mul' g x y
end MulDistribMulAction

namespace MulSemiringAction

variable {G R : Type*} [Group G] [Semiring R] [MulSemiringAction G R] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : R, H ≤ MulAction.stabilizer G x)

/-- If the normal subgroup `H` acts trivially on `R`, then `G ⧸ H` acts on `R`. -/
@[implicit_reducible]
def liftQuotient : MulSemiringAction (G ⧸ H) R where
  __ := DistribMulAction.liftQuotient H hH
  __ := MulDistribMulAction.liftQuotient H hH

end MulSemiringAction
