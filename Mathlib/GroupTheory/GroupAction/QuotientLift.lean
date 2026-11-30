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

* `MulAction.ofQuotient H x : G ⧸ H → X`: for `x : fixedPoints H X`, the map `⟦g⟧ ↦ g • x`.
* `MulAction.ofQuotientHom H x : G ⧸ H →[G] X`: the same map, bundled as a `G`-equivariant map.
* `MulAction.ofQuotientEquiv H : fixedPoints H X ≃ (G ⧸ H →[G] X)`: `G`-equivariant maps out of
  `G ⧸ H` are the same as `H`-fixed points.
* `MulAction.relTrace H x`, `MulAction.relNorm H x`: for `G ⧸ H` finite, the relative
  trace `∑_{gH ∈ G ⧸ H} g • x` and relative norm `∏_{gH ∈ G ⧸ H} g • x` of an `H`-fixed `x`.
* `FixedPoints.relTraceHom H : FixedPoints.addSubmonoid H M →+ FixedPoints.addSubmonoid G M` and
  `FixedPoints.relNormHom H : FixedPoints.submonoid H M →* FixedPoints.submonoid G M`:
  the same, bundled as maps from `H`-fixed points to `G`-fixed points.
* `MulAction.liftQuotient`: if `H` is normal and acts trivially on `X`, then `G ⧸ H` acts on `X`.
  This is the action of `G ⧸ H` on `fixedPoints H X`, transported along `fixedPoints H X ≃ X`.

## Main statements

* `MulAction.smul_relTrace`, `MulAction.smul_relNorm`: the relative trace and norm are
  `G`-invariant.
* `MulAction.map_ofQuotient`: `ofQuotient` is natural with respect to `G`-equivariant maps.
* `MulAction.ofQuotient_eq_coe_smul`: for `H` normal, `ofQuotient H x q` is `q • x` for the action
  of `G ⧸ H` on `fixedPoints H X`.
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

variable (x : fixedPoints H X)

/-- If `x` is fixed by `H`, this is the map `G ⧸ H → X` sending `⟦g⟧` to `g • x`. -/
@[to_additive /-- If `x` is fixed by `H`, this is the map `G ⧸ H → X` sending `⟦g⟧` to
`g +ᵥ x`. -/]
def ofQuotient (q : G ⧸ H) : X :=
  q.liftOn' (· • (x : X)) fun a b h ↦ by
    simpa [smul_smul] using
      congr(a • $(mem_fixedPoints.mp x.property ⟨a⁻¹ * b, leftRel_apply.mp h⟩)).symm

@[to_additive (attr := simp)]
theorem ofQuotient_mk (g : G) : ofQuotient H x g = g • (x : X) :=
  rfl

@[to_additive]
theorem ofQuotient_smul (g : G) (q : G ⧸ H) :
    ofQuotient H x (g • q) = g • ofQuotient H x q :=
  Quotient.inductionOn q fun _ ↦ mul_smul ..

@[to_additive]
theorem ofQuotient_mem_orbit (q : G ⧸ H) : ofQuotient H x q ∈ orbit G (x : X) :=
  Quotient.inductionOn q fun _ ↦ ⟨_, rfl⟩

@[to_additive (attr := simp)]
theorem range_ofQuotient : Set.range (ofQuotient H x) = orbit G (x : X) :=
  Set.ext fun _ ↦ ⟨by rintro ⟨_, rfl⟩; exact ofQuotient_mem_orbit ..,
    by rintro ⟨g, rfl⟩; exact ⟨g, rfl⟩⟩

@[to_additive]
theorem ofQuotient_stabilizer (a : X) :
    ofQuotient (stabilizer G a) ⟨a, mem_fixedPoints_stabilizer a⟩ = ofQuotientStabilizer G a :=
  rfl

/-- `ofQuotient` factors through `ofQuotientStabilizer`. -/
@[to_additive /-- `ofQuotient` factors through `ofQuotientStabilizer`. -/]
theorem ofQuotient_eq_comp :
    ofQuotient H x = ofQuotientStabilizer G (x : X) ∘
      Subgroup.quotientMapOfLE (le_stabilizer_of_mem_fixedPoints H x.property) := by
  ext q
  induction q using QuotientGroup.induction_on
  rfl

/-- `ofQuotient` as a `G`-equivariant map. -/
@[to_additive (attr := simps) /-- `ofQuotient` as a `G`-equivariant map. -/]
def ofQuotientHom : G ⧸ H →[G] X where
  toFun := ofQuotient H x
  map_smul' := ofQuotient_smul H x

/-- `ofQuotient` is natural with respect to `G`-equivariant maps. -/
@[to_additive /-- `ofQuotient` is natural with respect to `G`-equivariant maps. -/]
theorem map_ofQuotient {Y : Type*} [MulAction G Y] (f : X →[G] Y) (q : G ⧸ H) :
    f (ofQuotient H x q) =
      ofQuotient H ⟨f x, mem_fixedPoints.mpr fun h ↦ by
        simpa [Subgroup.smul_def] using congrArg f (mem_fixedPoints.mp x.property h)⟩ q := by
  induction q using QuotientGroup.induction_on
  simp

/-- If `x` is fixed by all of `G`, then `ofQuotient` is constant. -/
@[to_additive /-- If `x` is fixed by all of `G`, then `ofQuotient` is constant. -/]
theorem ofQuotient_of_forall_smul_eq (hG : ∀ g : G, g • (x : X) = x) (q : G ⧸ H) :
    ofQuotient H x q = x := by
  induction q using QuotientGroup.induction_on
  exact hG _

/-- For `H` normal, `ofQuotient H x q` is `q • x` for the action of `G ⧸ H` on the
`H`-fixed points. -/
theorem ofQuotient_eq_coe_smul [H.Normal] (q : G ⧸ H) :
    ofQuotient H x q = ((q • x : fixedPoints H X) : X) := by
  induction q using QuotientGroup.induction_on
  rfl

end ofQuotient

/-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g • x`, and a map `f` gives `f ⟦1⟧`. -/
@[to_additive /-- `G`-equivariant maps out of `G ⧸ H` correspond to `H`-fixed points of `X`:
a fixed point `x` gives `⟦g⟧ ↦ g +ᵥ x`, and a map `f` gives `f ⟦0⟧`. -/]
def ofQuotientEquiv : fixedPoints H X ≃ (G ⧸ H →[G] X) where
  toFun x := ofQuotientHom H x
  invFun f := ⟨f (1 : G), fun h ↦ by
    simpa [Subgroup.smul_def, ← map_smul] using congrArg f (QuotientGroup.eq.mpr (by simp))⟩
  left_inv x := Subtype.ext (one_smul G x.val)
  right_inv f := by
    ext q
    induction q using QuotientGroup.induction_on with | H g => ?_
    simp [ofQuotientHom_apply, ofQuotient_mk, ← map_smul]

@[to_additive (attr := simp)]
theorem ofQuotientEquiv_apply (x : fixedPoints H X) (q : G ⧸ H) :
    ofQuotientEquiv H x q = ofQuotient H x q :=
  rfl

@[to_additive (attr := simp)]
theorem coe_ofQuotientEquiv_symm_apply (f : G ⧸ H →[G] X) :
    ((ofQuotientEquiv H).symm f : X) = f (1 : G) :=
  rfl

section Trace

variable [Fintype (G ⧸ H)]

/-- The relative trace `∑_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element `x`. -/
def relTrace {M : Type*} [AddCommMonoid M] [DistribMulAction G M] (x : fixedPoints H M) : M :=
  ∑ q : G ⧸ H, ofQuotient H x q

theorem relTrace_eq_sum {M : Type*} [AddCommMonoid M] [DistribMulAction G M] (x : fixedPoints H M) :
    relTrace H x = ∑ q : G ⧸ H, ofQuotient H x q :=
  rfl

theorem smul_relTrace {M : Type*} [AddCommMonoid M] [DistribMulAction G M] (x : fixedPoints H M)
    (g : G) : g • relTrace H x = relTrace H x := by
  rw [relTrace_eq_sum, Finset.smul_sum]
  exact Fintype.sum_equiv (toPerm g) _ _ fun _ ↦ (ofQuotient_smul ..).symm

theorem relTrace_of_forall_smul_eq {M : Type*} [AddCommMonoid M] [DistribMulAction G M]
    (x : fixedPoints H M) (hG : ∀ g : G, g • (x : M) = x) :
    relTrace H x = Fintype.card (G ⧸ H) • x := by
  simp [relTrace_eq_sum, ofQuotient_of_forall_smul_eq, hG]

end Trace

section Norm

variable [Fintype (G ⧸ H)]

/-- The relative norm `∏_{gH ∈ G ⧸ H} g • x` of an `H`-fixed element `x`. -/
def relNorm {M : Type*} [CommMonoid M] [MulDistribMulAction G M] (x : fixedPoints H M) : M :=
  ∏ q : G ⧸ H, ofQuotient H x q

theorem relNorm_eq_prod {M : Type*} [CommMonoid M] [MulDistribMulAction G M] (x : fixedPoints H M) :
    relNorm H x = ∏ q : G ⧸ H, ofQuotient H x q :=
  rfl

theorem smul_relNorm {M : Type*} [CommMonoid M] [MulDistribMulAction G M] (x : fixedPoints H M)
    (g : G) : g • relNorm H x = relNorm H x := by
  rw [relNorm_eq_prod, Finset.smul_prod']
  exact Fintype.prod_equiv (toPerm g) _ _ fun q ↦ (ofQuotient_smul H x g q).symm

theorem relNorm_of_forall_smul_eq {M : Type*} [CommMonoid M] [MulDistribMulAction G M]
    (x : fixedPoints H M) (hG : ∀ g : G, g • (x : M) = x) :
    relNorm H x = x ^ Fintype.card (G ⧸ H) := by
  simp [relNorm_eq_prod, ofQuotient_of_forall_smul_eq, hG]

end Norm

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
    simp [mul_smul, ← coe_quotient_smul (H := H) g₂, ← hq]

end IsScalarTower

end MulAction

/-! ### Actions of `G ⧸ H` when `H` acts trivially -/

namespace MulAction

variable {G X : Type*} [Group G] [MulAction G X] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : X, x ∈ fixedPoints H X)

/-- If the normal subgroup `H` acts trivially on `X`, then `G ⧸ H` acts on `X` via
`⟦g⟧ • x = g • x`. This is the action of `G ⧸ H` on `fixedPoints H X`, transported along
`fixedPoints H X ≃ X`. -/
@[implicit_reducible]
def liftQuotient : MulAction (G ⧸ H) X :=
  (Equiv.subtypeUnivEquiv hH).symm.mulAction (G ⧸ H)

theorem liftQuotient_mk_smul (g : G) (x : X) :
    letI := liftQuotient H hH
    (g : G ⧸ H) • x = g • x :=
  rfl

theorem liftQuotient_smul_def (q : G ⧸ H) (x : X) :
    letI := liftQuotient H hH
    q • x = ofQuotient H ⟨x, hH x⟩ q := by
  induction q using QuotientGroup.induction_on
  rfl

theorem isScalarTower_liftQuotient :
    letI := liftQuotient H hH
    IsScalarTower G (G ⧸ H) X :=
  letI := liftQuotient H hH
  ⟨fun g q x ↦ Quotient.inductionOn q fun g' ↦ mul_smul g g' x⟩

theorem smulCommClass_liftQuotient {R : Type*} [SMul R X] [SMulCommClass G R X] :
    letI := liftQuotient H hH
    SMulCommClass (G ⧸ H) R X :=
  letI := liftQuotient H hH
  ⟨fun q r x ↦ Quotient.inductionOn q fun g ↦ smul_comm g r x⟩

/-- `liftQuotient` is the only action of `G ⧸ H` compatible with the action of `G`. -/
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
  smul_zero q := Quotient.inductionOn q fun _ ↦ smul_zero _
  smul_add q _ _ := Quotient.inductionOn q fun _ ↦ smul_add ..

end DistribMulAction

namespace MulDistribMulAction

variable {G M : Type*} [Group G] [Monoid M] [MulDistribMulAction G M] (H : Subgroup G) [H.Normal]
  (hH : ∀ x : M, x ∈ MulAction.fixedPoints H M)

/-- If the normal subgroup `H` acts trivially on `M`, then `G ⧸ H` acts on `M`. -/
@[implicit_reducible]
def liftQuotient : MulDistribMulAction (G ⧸ H) M where
  __ := MulAction.liftQuotient H hH
  smul_one q := Quotient.inductionOn q fun _ ↦ smul_one _
  smul_mul q _ _ := Quotient.inductionOn q fun _ ↦ smul_mul' ..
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
