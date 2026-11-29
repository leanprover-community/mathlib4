/-
Copyright (c) 2026 Nicola Falciola. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nicola Falciola
-/
module

public import Mathlib.Algebra.BigOperators.GroupWithZero.Action
public import Mathlib.Algebra.Ring.Action.Basic
public import Mathlib.Algebra.Ring.Action.Submonoid
public import Mathlib.GroupTheory.GroupAction.FixedPoints
public import Mathlib.GroupTheory.GroupAction.Quotient

/-!
Let `G` act on `X` and let `H ≤ G` be a subgroup. If `x : X` is fixed by `H`
(i.e. `x ∈ fixedPoints H X`), then `g ↦ g • x` descends to a `G`-equivariant map `G ⧸ H → X`.

## Main definitions

* `MulAction.ofQuotient H x hx : G ⧸ H → X`: the map `⟦g⟧ ↦ g • x`.
  This generalizes `MulAction.ofQuotientStabilizer`, which is the case `H = stabilizer G x`.
* `MulAction.ofQuotientHom H x hx : G ⧸ H →[G] X`: the same map, bundled as a `G`-equivariant map.
* `MulAction.ofQuotientEquiv H : fixedPoints H X ≃ (G ⧸ H →[G] X)`: `G`-equivariant maps out of
  `G ⧸ H` are the same as `H`-fixed points.
* `MulAction.relTrace H x hx`, `MulAction.relNorm H x hx`: for `G ⧸ H` finite, the relative
  trace `∑_{gH ∈ G ⧸ H} g • x` and relative norm `∏_{gH ∈ G ⧸ H} g • x` of an `H`-fixed `x`.
* `FixedPoints.relTraceHom H : FixedPoints.addSubmonoid H M →+ FixedPoints.addSubmonoid G M` and
  `FixedPoints.relNormHom H : FixedPoints.submonoid H M →* FixedPoints.submonoid G M`:
  the same, bundled as maps from `H`-fixed points to `G`-fixed points.
* `MulAction.liftQuotient`: if `H` is normal and acts trivially on `X`, then `G ⧸ H` acts on `X`.
  Variants `DistribMulAction.liftQuotient`, `MulDistribMulAction.liftQuotient` and
  `MulSemiringAction.liftQuotient` are also provided.

## Main statements

* `MulAction.smul_relTrace`, `MulAction.smul_relNorm`: the relative trace and norm are
  `G`-invariant.
* `MulAction.relTrace_of_forall_smul_eq`, `MulAction.relNorm_of_forall_smul_eq`: on a `G`-fixed
  element they are multiplication by, resp. the power by, the index `[G : H]`.
* `MulAction.smul_finsum_ofQuotient`, `MulAction.smul_finprod_ofQuotient`: the same, only
  assuming `Finite (G ⧸ H)`.
* `MulAction.map_ofQuotient`: `ofQuotient` is natural with respect to `G`-equivariant maps.
* For an action of `G ⧸ H` compatible with the action of `G` (i.e. `IsScalarTower G (G ⧸ H) X`):
  `MulAction.mem_fixedPoints_of_isScalarTower` (`H` acts trivially),
  `MulAction.fixedPoints_quotient`, `MulAction.orbit_quotient`,
  `MulAction.isPretransitive_quotient_iff`, `MulAction.stabilizer_quotient_eq_map` and
  `MulAction.faithfulSMul_quotient_iff`.
* `MulAction.eq_liftQuotient`: `liftQuotient` is the unique such action.
-/

@[expose] public section

open Function QuotientGroup

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G)

section ofQuotient

variable (x : X) (hx : x ∈ fixedPoints H X)

/-- If `x` is fixed by `H`, this is the map `G ⧸ H → X` sending `⟦g⟧` to `g • x`. -/
@[to_additive /-- If `x` is fixed by `H`, this is the map `G ⧸ H → X` sending `⟦g⟧` to
`g +ᵥ x`. -/]
def ofQuotient (q : G ⧸ H) : X :=
  q.liftOn' (· • x) fun a b h ↦ by
    simpa [smul_smul] using congr(a • $(mem_fixedPoints.mp hx ⟨a⁻¹ * b, leftRel_apply.mp h⟩)).symm

@[to_additive (attr := simp)]
theorem ofQuotient_mk (g : G) : ofQuotient H x hx g = g • x :=
  rfl

@[to_additive]
theorem ofQuotient_smul (g : G) (q : G ⧸ H) :
    ofQuotient H x hx (g • q) = g • ofQuotient H x hx q :=
  Quotient.inductionOn q fun _ ↦ mul_smul ..

@[to_additive]
theorem ofQuotient_mem_orbit (q : G ⧸ H) : ofQuotient H x hx q ∈ orbit G x :=
  Quotient.inductionOn q fun _ ↦ ⟨_, rfl⟩

@[to_additive (attr := simp)]
theorem range_ofQuotient : Set.range (ofQuotient H x hx) = orbit G x :=
  Set.ext fun _ ↦ ⟨by rintro ⟨_, rfl⟩; exact ofQuotient_mem_orbit ..,
    by rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩⟩

@[to_additive]
theorem ofQuotient_stabilizer :
    ofQuotient (stabilizer G x) x (mem_fixedPoints_stabilizer x) = ofQuotientStabilizer G x :=
  rfl

/-- `ofQuotient` factors through `ofQuotientStabilizer`. -/
@[to_additive /-- `ofQuotient` factors through `ofQuotientStabilizer`. -/]
theorem ofQuotient_eq_comp :
    ofQuotient H x hx = ofQuotientStabilizer G x ∘
      Subgroup.quotientMapOfLE (le_stabilizer_of_mem_fixedPoints H hx) := by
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
      ofQuotient H (f x) (mem_fixedPoints.mpr fun h ↦ by
        simpa [Subgroup.smul_def] using congrArg f (mem_fixedPoints.mp hx h)) q := by
  induction q using QuotientGroup.induction_on
  simp

/-- If `x` is fixed by all of `G`, then `ofQuotient` is constant. -/
@[to_additive /-- If `x` is fixed by all of `G`, then `ofQuotient` is constant. -/]
theorem ofQuotient_of_forall_smul_eq (hG : ∀ g : G, g • x = x) (q : G ⧸ H) :
    ofQuotient H x (mem_fixedPoints.mpr fun _ ↦ hG _) q = x := by
  induction q using QuotientGroup.induction_on
  exact hG _

end ofQuotient

/-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g • x`, and a map `f` gives `f ⟦1⟧`. -/
@[to_additive /-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g +ᵥ x`, and a map `f` gives `f ⟦0⟧`. -/]
def ofQuotientEquiv : fixedPoints H X ≃ (G ⧸ H →[G] X) where
  toFun x := ofQuotientHom H x.val x.property
  invFun f := ⟨f (1 : G), fun h ↦ by
    simpa [Subgroup.smul_def, ← map_smul] using congrArg f (QuotientGroup.eq.mpr (by simp))⟩
  left_inv x := Subtype.ext (one_smul G x.val)
  right_inv f := by
    ext q
    induction q using QuotientGroup.induction_on with | H g => ?_
    simp [ofQuotientHom_apply, ofQuotient_mk, ← map_smul]

@[to_additive (attr := simp)]
theorem ofQuotientEquiv_apply (x : fixedPoints H X) (q : G ⧸ H) :
    ofQuotientEquiv H x q = ofQuotient H x.val x.property q :=
  rfl

@[to_additive (attr := simp)]
theorem coe_ofQuotientEquiv_symm_apply (f : G ⧸ H →[G] X) :
    ((ofQuotientEquiv H).symm f : X) = f (1 : G) :=
  rfl

section Trace

variable [Fintype (G ⧸ H)]

/-- The relative trace `∑_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element `x`. -/
def relTrace {M : Type*} [AddCommMonoid M] [DistribMulAction G M]
    (x : M) (hx : x ∈ fixedPoints H M) : M :=
  ∑ q : G ⧸ H, ofQuotient H x hx q

theorem relTrace_eq_sum {M : Type*} [AddCommMonoid M] [DistribMulAction G M]
    (x : M) (hx : x ∈ fixedPoints H M) : relTrace H x hx = ∑ q : G ⧸ H, ofQuotient H x hx q :=
  rfl

/-- The relative trace of an `H`-fixed element is `G`-fixed. -/
theorem smul_relTrace {M : Type*} [AddCommMonoid M] [DistribMulAction G M]
    (x : M) (hx : x ∈ fixedPoints H M) (g : G) :
    g • relTrace H x hx = relTrace H x hx := by
  rw [relTrace_eq_sum, Finset.smul_sum]
  exact Fintype.sum_equiv (toPerm g) _ _ fun _ ↦ (ofQuotient_smul ..).symm

/-- On a `G`-fixed element, the relative trace is multiplication by the index. -/
theorem relTrace_of_forall_smul_eq {M : Type*} [AddCommMonoid M] [DistribMulAction G M]
    (x : M) (hG : ∀ g : G, g • x = x) :
    relTrace H x (mem_fixedPoints.mpr fun h ↦ hG h) = Fintype.card (G ⧸ H) • x := by
  simp [relTrace_eq_sum, ofQuotient_of_forall_smul_eq, hG]

end Trace

section Norm

variable [Fintype (G ⧸ H)]

/-- The relative norm `∏_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element `x`. -/
def relNorm {M : Type*} [CommMonoid M] [MulDistribMulAction G M]
    (x : M) (hx : x ∈ fixedPoints H M) : M :=
  ∏ q : G ⧸ H, ofQuotient H x hx q

theorem relNorm_eq_prod {M : Type*} [CommMonoid M] [MulDistribMulAction G M]
    (x : M) (hx : x ∈ fixedPoints H M) : relNorm H x hx = ∏ q : G ⧸ H, ofQuotient H x hx q :=
  rfl

/-- The relative norm of an `H`-fixed element is `G`-fixed. -/
theorem smul_relNorm {M : Type*} [CommMonoid M] [MulDistribMulAction G M]
    (x : M) (hx : x ∈ fixedPoints H M) (g : G) :
    g • relNorm H x hx = relNorm H x hx := by
  rw [relNorm_eq_prod, Finset.smul_prod']
  exact Fintype.prod_equiv (toPerm g) _ _ fun q ↦ (ofQuotient_smul H x hx g q).symm

/-- On a `G`-fixed element, the relative norm is the power by the index. -/
theorem relNorm_of_forall_smul_eq {M : Type*} [CommMonoid M] [MulDistribMulAction G M]
    (x : M) (hG : ∀ g : G, g • x = x) :
    relNorm H x (mem_fixedPoints.mpr fun h ↦ hG h) = x ^ Fintype.card (G ⧸ H) := by
  simp [relNorm_eq_prod, ofQuotient_of_forall_smul_eq, hG]

end Norm

/-- Version of `smul_relTrace` with `finsum`, only assuming `G ⧸ H` finite. -/
theorem smul_finsum_ofQuotient [Finite (G ⧸ H)] {M : Type*} [AddCommMonoid M]
    [DistribMulAction G M] (x : M) (hx : x ∈ fixedPoints H M) (g : G) :
    g • ∑ᶠ q : G ⧸ H, ofQuotient H x hx q = ∑ᶠ q : G ⧸ H, ofQuotient H x hx q := by
  have := Fintype.ofFinite (G ⧸ H)
  simpa only [relTrace_eq_sum, finsum_eq_sum_of_fintype] using smul_relTrace H x hx g

/-- Version of `smul_relNorm` with `finprod`, only assuming `G ⧸ H` finite. -/
theorem smul_finprod_ofQuotient [Finite (G ⧸ H)] {M : Type*} [CommMonoid M]
    [MulDistribMulAction G M] (x : M) (hx : x ∈ fixedPoints H M) (g : G) :
    g • ∏ᶠ q : G ⧸ H, ofQuotient H x hx q = ∏ᶠ q : G ⧸ H, ofQuotient H x hx q := by
  have := Fintype.ofFinite (G ⧸ H)
  simpa only [relNorm_eq_prod, finprod_eq_prod_of_fintype] using smul_relNorm H x hx g

end MulAction

namespace FixedPoints

open MulAction

variable {G M : Type*} [Group G] [AddCommMonoid M] [DistribMulAction G M]
  (H : Subgroup G)

variable [Fintype (G ⧸ H)]

/-- The relative trace from `H`-fixed points to `G`-fixed points,
`x ↦ ∑_{gH ∈ G ⧸ H} g • x`. -/
def relTraceHom : addSubmonoid H M →+ addSubmonoid G M where
  toFun x := ⟨MulAction.relTrace H x.val (mem_fixedPoints_of_mem_addSubmonoid x.property),
    smul_relTrace H _ _⟩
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
      MulAction.relTrace H x.val (mem_fixedPoints_of_mem_addSubmonoid x.property) :=
  rfl

theorem relTraceHom_of_forall_smul_eq (x : addSubmonoid H M) (hG : ∀ g : G, g • (x : M) = x) :
    (relTraceHom H x : M) = Fintype.card (G ⧸ H) • (x : M) :=
  MulAction.relTrace_of_forall_smul_eq H _ hG

end FixedPoints

namespace FixedPoints

open MulAction

variable {G M : Type*} [Group G] [CommMonoid M] [MulDistribMulAction G M]
  (H : Subgroup G)

variable [Fintype (G ⧸ H)]

/-- The relative norm from `H`-fixed points to `G`-fixed points,
`x ↦ ∏_{gH ∈ G ⧸ H} g • x`. -/
def relNormHom : submonoid H M →* submonoid G M where
  toFun x := ⟨MulAction.relNorm H x.val (mem_fixedPoints_of_mem_submonoid x.property),
    smul_relNorm H _ _⟩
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
      MulAction.relNorm H x.val (mem_fixedPoints_of_mem_submonoid x.property) :=
  rfl

theorem relNormHom_of_forall_smul_eq (x : submonoid H M) (hG : ∀ g : G, g • (x : M) = x) :
    (relNormHom H x : M) = (x : M) ^ Fintype.card (G ⧸ H) :=
  MulAction.relNorm_of_forall_smul_eq H _ hG

end FixedPoints

/-! ### Actions of `G ⧸ H` compatible with the action of `G` -/

namespace MulAction

section IsScalarTower

variable {G X : Type*} [Group G] [MulAction G X] {H : Subgroup G} [H.Normal]
  [MulAction (G ⧸ H) X] [IsScalarTower G (G ⧸ H) X]

/-- If the action of `G` factors through `G ⧸ H`, then `H` acts trivially. -/
@[to_additive /-- If the action of `G` factors through `G ⧸ H`, then `H` acts trivially. -/]
theorem mem_fixedPoints_of_isScalarTower (x : X) : x ∈ fixedPoints H X :=
  mem_fixedPoints.mpr fun h ↦ by
    rw [Subgroup.smul_def, ← coe_quotient_smul (H := H),
      (QuotientGroup.eq_one_iff _).mpr h.property, one_smul]

@[to_additive]
theorem fixedPoints_quotient : fixedPoints (G ⧸ H) X = fixedPoints G X := by
  ext
  simp only [mem_fixedPoints]
  refine ⟨fun h g ↦ by simpa using h g, fun h q ↦ ?_⟩
  induction q using QuotientGroup.induction_on
  simpa using h _

@[to_additive]
theorem orbit_quotient (x : X) : orbit (G ⧸ H) x = orbit G x := by
  ext
  simp only [mem_orbit_iff]
  refine ⟨fun ⟨q, hq⟩ ↦ ?_, fun ⟨g, hg⟩ ↦ ⟨g, by simpa using hg⟩⟩
  obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
  exact ⟨g, by simpa using hq⟩

@[to_additive]
theorem isPretransitive_quotient_iff : IsPretransitive (G ⧸ H) X ↔ IsPretransitive G X := by
  refine ⟨fun _ ↦ ⟨fun x y ↦ ?_⟩, fun _ ↦ ⟨fun x y ↦ ?_⟩⟩
  · obtain ⟨q, hq⟩ := exists_smul_eq (G ⧸ H) x y
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact ⟨g, by simpa using hq⟩
  · obtain ⟨g, hg⟩ := exists_smul_eq G x y
    exact ⟨g, by simpa using hg⟩

@[to_additive]
theorem comap_stabilizer_quotient (x : X) :
    (stabilizer (G ⧸ H) x).comap (QuotientGroup.mk' H) = stabilizer G x := by
  ext
  simp

@[to_additive]
theorem stabilizer_quotient_eq_map (x : X) :
    stabilizer (G ⧸ H) x = (stabilizer G x).map (QuotientGroup.mk' H) := by
  rw [← comap_stabilizer_quotient (H := H) x,
    Subgroup.map_comap_eq_self_of_surjective (QuotientGroup.mk'_surjective H)]

/-- `G ⧸ H` acts faithfully iff every element of `G` acting trivially lies in `H`. -/
@[to_additive /-- `G ⧸ H` acts faithfully iff every element of `G` acting trivially lies in
`H`. -/]
theorem faithfulSMul_quotient_iff :
    FaithfulSMul (G ⧸ H) X ↔ ∀ g : G, (∀ x : X, g • x = x) → g ∈ H := by
  refine ⟨fun _ g hg ↦ ?_, fun h ↦ ⟨fun {q₁ q₂} hq ↦ ?_⟩⟩
  · rw [← QuotientGroup.eq_one_iff]
    exact eq_of_smul_eq_smul (α := X) fun x ↦ by rw [one_smul, coe_quotient_smul]; exact hg x
  · obtain ⟨g₁, rfl⟩ := QuotientGroup.mk_surjective q₁
    obtain ⟨g₂, rfl⟩ := QuotientGroup.mk_surjective q₂
    refine QuotientGroup.eq.mpr (h _ fun x ↦ ?_)
    rw [mul_smul, ← coe_quotient_smul (H := H) g₂, ← hq, coe_quotient_smul, inv_smul_smul]

end IsScalarTower

end MulAction

/-! ### Actions of `G ⧸ H` when `H` acts trivially -/

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : X, x ∈ fixedPoints H X)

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

/-- `liftQuotient` is the only action of `G ⧸ H` compatible with the action of `G`. -/
@[to_additive /-- `liftQuotient` is the only action of `G ⧸ H` compatible with the action of
`G`. -/]
theorem eq_liftQuotient [inst : MulAction (G ⧸ H) X] [IsScalarTower G (G ⧸ H) X] :
    inst = liftQuotient H hH :=
  MulAction.ext <| funext₂ fun q x ↦ by
    obtain ⟨g, rfl⟩ := QuotientGroup.mk_surjective q
    exact coe_quotient_smul g x

end MulAction

namespace DistribMulAction

variable {G M : Type*} [Group G] [AddMonoid M] [DistribMulAction G M] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : M, x ∈ MulAction.fixedPoints H M)

/-- If the normal subgroup `H` acts trivially on `M`, then `G ⧸ H` acts on `M`. -/
@[implicit_reducible]
def liftQuotient : DistribMulAction (G ⧸ H) M where
  __ := MulAction.liftQuotient H hH
  smul_zero q := Quotient.inductionOn q fun g ↦ smul_zero g
  smul_add q x y := Quotient.inductionOn q fun g ↦ smul_add g x y

end DistribMulAction

namespace MulDistribMulAction

variable {G M : Type*} [Group G] [Monoid M] [MulDistribMulAction G M] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : M, x ∈ MulAction.fixedPoints H M)

/-- If the normal subgroup `H` acts trivially on `M`, then `G ⧸ H` acts on `M`. -/
@[implicit_reducible]
def liftQuotient : MulDistribMulAction (G ⧸ H) M where
  __ := MulAction.liftQuotient H hH
  smul_one q := Quotient.inductionOn q fun g ↦ smul_one g
  smul_mul q x y := Quotient.inductionOn q fun g ↦ smul_mul' g x y
end MulDistribMulAction

namespace MulSemiringAction

variable {G R : Type*} [Group G] [Semiring R] [MulSemiringAction G R] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : R, x ∈ MulAction.fixedPoints H R)

/-- If the normal subgroup `H` acts trivially on `R`, then `G ⧸ H` acts on `R`. -/
@[implicit_reducible]
def liftQuotient : MulSemiringAction (G ⧸ H) R where
  __ := DistribMulAction.liftQuotient H hH
  __ := MulDistribMulAction.liftQuotient H hH

end MulSemiringAction
