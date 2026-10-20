/-
Copyright (c) 2024 Nailin Guan. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nailin Guan, Youle Fang, Jujian Zhang, Yuyang Zhao
-/
module

public import Mathlib.Topology.Algebra.Category.ProfiniteGrp.Basic
public import Mathlib.Topology.Algebra.ClopenNhdofOne

import Mathlib.CategoryTheory.ConcreteCategory.EpiMono

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# A profinite group is the projective limit of finite groups

We define the topological group isomorphism between a profinite group and the projective limit of
its quotients by open normal subgroups.

## Main definitions

* `toFiniteQuotientFunctor` : The functor from `OpenNormalSubgroup P` to `FiniteGrp`
  sending an open normal subgroup `U` to `P ⧸ U`, where `P : ProfiniteGrp`.
* `toLimit` : The continuous homomorphism from a profinite group `P` to
  the projective limit of its quotients by open normal subgroups ordered by inclusion.
* `ContinuousMulEquivLimittoFiniteQuotientFunctor` : The `toLimit` is a
  `ContinuousMulEquiv`

## Main Statements

* `OpenNormalSubgroupSubClopenNhdsOfOne` : For any open neighborhood of `1` there is an
  open normal subgroup contained in it.
-/

@[expose] public section

universe u

open CategoryTheory IsTopologicalGroup

namespace ProfiniteGrp

/-- The functor from `OpenNormalSubgroup P` to `FiniteGrp` sending `U` to `P ⧸ U`,
where `P : ProfiniteGrp`. -/
@[to_additive /-- The functor from `OpenNormalAddSubgroup P` to `FiniteAddGrp` sending `U` to
`P ⧸ U`, where `P : ProfiniteAddGrp`. -/]
def toFiniteQuotientFunctor (P : ProfiniteGrp) : OpenNormalSubgroup P ⥤ FiniteGrp where
  obj := fun H => ↧(P ⧸ H.toSubgroup)
  map := fun fHK => FiniteGrp.ofHom (QuotientGroup.map _ _ (.id _) (leOfHom fHK))
  map_id _ := ConcreteCategory.ext <| QuotientGroup.map_id _
  map_comp f g := ConcreteCategory.ext (QuotientGroup.map_comp_map
    _ _ _ (.id _) (.id _) (leOfHom f) (leOfHom g)).symm

/-- The diagram of finite quotients of `P` viewed in `ProfiniteGrp`. -/
@[to_additive (attr := simps! obj map)
/-- The diagram of finite quotients of `P` viewed in `ProfiniteAddGrp`. -/]
def diagram (P : ProfiniteGrp.{u}) : OpenNormalSubgroup P ⥤ ProfiniteGrp.{u} :=
  toFiniteQuotientFunctor P ⋙ forget₂ FiniteGrp ProfiniteGrp

/-- The `MonoidHom` from a profinite group `P` to the projective limit of its quotients by
open normal subgroups ordered by inclusion -/
@[to_additive /-- The `AddMonoidHom` from a profinite additive group `P` to the projective limit of
its quotients by open normal subgroups ordered by inclusion -/]
def toLimitFun (P : ProfiniteGrp.{u}) : P →* limit (diagram P) where
  toFun p := ⟨fun _ => QuotientGroup.mk p, fun _ ↦ fun _ _ ↦ rfl⟩
  map_one' := Subtype.val_inj.mp rfl
  map_mul' _ _ := Subtype.val_inj.mp rfl

set_option backward.isDefEq.respectTransparency false in
@[to_additive]
lemma toLimitFun_continuous (P : ProfiniteGrp.{u}) : Continuous (toLimitFun P) := by
  apply continuous_induced_rng.mpr (continuous_pi _)
  intro H
  dsimp only [Functor.comp_obj, CompHausLike.coe_of, Functor.comp_map,
    CompHausLike.toCompHausLike_map, CompHausLike.compHausLikeToTop_map, Set.mem_ofPred_eq,
    toLimitFun, MonoidHom.coe_mk, OneHom.coe_mk, Function.comp_apply]
  apply Continuous.mk
  intro s _
  rw [← (Set.biUnion_preimage_singleton QuotientGroup.mk s)]
  refine isOpen_iUnion (fun i ↦ isOpen_iUnion (fun _ ↦ ?_))
  convert IsOpen.leftCoset H.toOpenSubgroup.isOpen' (Quotient.out i)
  ext x
  simp only [Set.mem_preimage, Set.mem_singleton_iff]
  nth_rw 1 [← QuotientGroup.out_eq' i, eq_comm, QuotientGroup.eq]
  exact Iff.symm (Set.mem_smul_set_iff_inv_smul_mem)

/-- The morphism in the category of `ProfiniteGrp` from a profinite group `P` to
the projective limit of its quotients by open normal subgroups ordered by inclusion -/
@[to_additive /-- The morphism in the category of `ProfiniteAddGrp` from a profinite additive group
`P` to the projective limit of its quotients by open normal subgroups ordered by inclusion -/]
def toLimit (P : ProfiniteGrp.{u}) : P ⟶ limit (diagram P) :=
  ofHom { toLimitFun P with
  continuous_toFun := toLimitFun_continuous P }

-- An auxiliary result, superseded by `toLimit_surjective`
@[to_additive]
private theorem denseRange_toLimit (P : ProfiniteGrp.{u}) : DenseRange (toLimit P) := by
  apply dense_iff_inter_open.mpr
  rintro U ⟨s, hsO, hsv⟩ ⟨⟨spc, hspc⟩, uDefaultSpec⟩
  simp_rw [← hsv, Set.mem_preimage] at uDefaultSpec
  rcases (isOpen_pi_iff.mp hsO) _ uDefaultSpec with ⟨J, fJ, hJ1, hJ2⟩
  let M := iInf (fun (j : J) => j.val.toOpenSubgroup.toSubgroup)
  have hM : M.Normal := Subgroup.normal_iInf_normal fun j => j.val.isNormal'
  have hMOpen : IsOpen (M : Set P) := by
    rw [Subgroup.coe_iInf]
    exact isOpen_iInter_of_finite fun i => i.val.toOpenSubgroup.isOpen'
  let m : OpenNormalSubgroup P := { M with isOpen' := hMOpen }
  rcases QuotientGroup.mk'_surjective M (spc m) with ⟨origin, horigin⟩
  use (toLimit P) origin
  refine ⟨?_, origin, rfl⟩
  rw [← hsv]
  apply hJ2
  intro a a_in_J
  let M_to_Na : m ⟶ a := (iInf_le (fun (j : J) => j.val.toOpenSubgroup.toSubgroup) ⟨a, a_in_J⟩).hom
  rw [← (P.toLimit origin).property M_to_Na]
  change (P.toFiniteQuotientFunctor.map M_to_Na) (QuotientGroup.mk' M origin) ∈ _
  rw [horigin]
  exact Set.mem_of_eq_of_mem (hspc M_to_Na) (hJ1 a a_in_J).2

@[to_additive]
theorem toLimit_surjective (P : ProfiniteGrp.{u}) : Function.Surjective (toLimit P) := by
  have : IsClosed (Set.range P.toLimit) :=
    P.toLimit.hom.continuous_toFun.isClosedMap.isClosed_range
  rw [← Set.range_eq_univ, ← closure_eq_iff_isClosed.mpr this,
    Dense.closure_eq (denseRange_toLimit P)]

@[to_additive]
theorem toLimit_injective (P : ProfiniteGrp.{u}) : Function.Injective (toLimit P) := by
  change Function.Injective (toLimit P).hom.toMonoidHom
  rw [← MonoidHom.ker_eq_bot_iff, Subgroup.eq_bot_iff_forall]
  intro x h
  by_contra xne1
  rcases exist_openNormalSubgroup_sub_open_nhds_of_one (isOpen_compl_singleton)
    (Set.mem_compl_singleton_iff.mpr fun a => xne1 a.symm) with ⟨H, hH⟩
  exact hH ((QuotientGroup.eq_one_iff x).mp congr($(Subtype.val_inj.mpr h) H)) rfl

/-- The topological group isomorphism between a profinite group and the projective limit of
its quotients by open normal subgroups. -/
@[to_additive
/-- The topological group isomorphism between an additive profinite group and the projective limit
of its quotients by open normal subgroups. -/]
noncomputable def continuousMulEquivLimittoFiniteQuotientFunctor (P : ProfiniteGrp.{u}) :
    P ≃ₜ* (limit <| diagram P) := {
  (Continuous.homeoOfEquivCompactToT2
    (f := Equiv.ofBijective _ ⟨toLimit_injective P, toLimit_surjective P⟩)
    P.toLimit.hom.continuous_toFun) with
  map_mul' := (toLimit P).hom.map_mul' }

@[to_additive]
instance isIso_toLimit (P : ProfiniteGrp.{u}) : IsIso (toLimit P) := by
  rw [CategoryTheory.ConcreteCategory.isIso_iff_bijective]
  exact ⟨toLimit_injective P, toLimit_surjective P⟩

/-- The isomorphism in the category of profinite groups between a profinite group and
the projective limit of its quotients by open normal subgroups. -/
@[to_additive
/-- The isomorphism in the category of additive profinite groups between an additive profinite group
and the projective limit of its quotients by open normal subgroups. -/]
noncomputable def isoLimittoFiniteQuotientFunctor (P : ProfiniteGrp.{u}) :
    P ≅ (limit <| diagram P) :=
  ContinuousMulEquiv.toProfiniteGrpIso (continuousMulEquivLimittoFiniteQuotientFunctor P)

set_option backward.isDefEq.respectTransparency.types false in
set_option fun_prop.reducibleApply false in
/-- The projection from `P` to the quotient by an open normal subgroup. -/
@[to_additive /-- The projection from `P` to the quotient by an open normal subgroup. -/]
def proj {P : ProfiniteGrp.{u}} (U : OpenNormalSubgroup P) : P ⟶ (diagram P).obj U :=
  ProfiniteGrp.ofHom (Y := (diagram P).obj U) {
    toFun := QuotientGroup.mk
    map_one' := rfl
    map_mul' _ _ := rfl
    continuous_toFun := show Continuous ((limitCone <| diagram P).π.app U ∘ toLimit P) by
      fun_prop
  }

/-- The canonical cone over `diagram P` with point `P`. -/
@[to_additive (attr := simps) /-- The canonical cone over `diagram P` with point `P`. -/]
def cone (P : ProfiniteGrp.{u}) : Limits.Cone (diagram P) where
  pt := P
  π := { app := proj }

/-- The canonical cone over `diagram P` is a limit cone. -/
@[to_additive /-- The canonical cone over `diagram P` is a limit cone. -/]
noncomputable def isLimitCone (P : ProfiniteGrp.{u}) : Limits.IsLimit P.cone :=
  Limits.IsLimit.ofIsoLimit (limitConeIsLimit _) <| .symm <|
    Limits.Cone.ext (isoLimittoFiniteQuotientFunctor _) fun _ => rfl

end ProfiniteGrp
