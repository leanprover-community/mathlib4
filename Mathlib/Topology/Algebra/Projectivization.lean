/-
Copyright (c) 2026 Zayn Blore. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Zayn Blore
-/
module

public import Mathlib.LinearAlgebra.Projectivization.Basic
public import Mathlib.Topology.Algebra.GroupWithZero
public import Mathlib.Topology.Algebra.MulAction
public import Mathlib.Topology.Separation.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The quotient topology on projective space

`ℙ K V` is the quotient of the nonzero vectors `{v : V // v ≠ 0}` by the action of `Kˣ`.
When `V` carries a topology we give `ℙ K V` the quotient topology, and we show that the
quotient map `Projectivization.mk'` is an open quotient map as soon as scalar multiplication
by units of `K` is continuous on `V`.

## Main results

* `Projectivization.instTopologicalSpace`: the quotient topology on `ℙ K V`.
* `Projectivization.isQuotientMap_mk'`, `Projectivization.continuous_mk'`:
  `mk' K : {v : V // v ≠ 0} → ℙ K V` is a quotient map, in particular continuous.
* `Projectivization.isOpenQuotientMap_mk'`: `mk' K` is an open quotient map when `Kˣ` acts
  continuously on `V`.
* `Projectivization.continuous_iff`: a map out of `ℙ K V` is continuous iff its composite with
  `mk' K` is.
* `Projectivization.continuous_mk`, `Projectivization.continuous_map`: `Projectivization.mk`
  and `Projectivization.map` are continuous.
* `Projectivization.affineChart`, `Projectivization.isOpenEmbedding_affineChart`,
  `Projectivization.affineChartHomeomorph`: the standard affine chart `v ↦ [v : 1]` into
  `ℙ K (V × K)` is an open embedding onto `{x | x.rep.2 ≠ 0}` and induces a homeomorphism from
  `V` onto its range.
-/

@[expose] public section

open Set Topology
open scoped LinearAlgebra.Projectivization

namespace Projectivization

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

variable [TopologicalSpace V]

/-- The quotient topology on `ℙ K V`, coinduced by `Projectivization.mk'`. -/
instance instTopologicalSpace : TopologicalSpace (ℙ K V) :=
  inferInstanceAs (TopologicalSpace (Quotient (projectivizationSetoid K V)))

theorem isQuotientMap_mk' : IsQuotientMap (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  isQuotientMap_quotient_mk'

@[fun_prop]
theorem continuous_mk' : Continuous (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  continuous_quotient_mk'

variable {α : Type*} [TopologicalSpace α]

theorem continuous_iff {f : ℙ K V → α} : Continuous f ↔ Continuous (f ∘ mk' K) :=
  isQuotientMap_mk'.continuous_iff

/-- `Projectivization.mk` is continuous in the vector, as long as the vector stays nonzero. -/
@[fun_prop]
theorem continuous_mk {f : α → V} (hf : Continuous f) (hf₀ : ∀ x, f x ≠ 0) :
    Continuous fun x ↦ mk K (f x) (hf₀ x) :=
  continuous_mk'.comp (hf.subtype_mk hf₀)

section Map

variable {L W : Type*} [DivisionRing L] [AddCommGroup W] [Module L W] [TopologicalSpace W]

/-- An injective continuous semilinear map induces a continuous map on projective spaces. -/
@[fun_prop]
theorem continuous_map {σ : K →+* L} {f : V →ₛₗ[σ] W} (hf : Function.Injective f)
    (hfc : Continuous f) : Continuous (map f hf) :=
  continuous_iff.2 <| continuous_mk (hfc.comp continuous_subtypeVal) _

end Map

variable [ContinuousConstSMul Kˣ V]

theorem isOpenMap_mk' : IsOpenMap (mk' K : {v : V // v ≠ 0} → ℙ K V) := fun U hU ↦ by
  rw [← isQuotientMap_mk'.isOpen_preimage, preimage_image_mk']
  exact isOpen_iUnion fun a ↦ isOpenMap_smul a U hU

theorem isOpenQuotientMap_mk' : IsOpenQuotientMap (mk' K : {v : V // v ≠ 0} → ℙ K V) :=
  ⟨Quotient.mk''_surjective, continuous_mk', isOpenMap_mk'⟩

end Projectivization

namespace Projectivization

section AffineChart

variable {K V : Type*} [DivisionRing K] [AddCommGroup V] [Module K V]

/-- The affine chart sending `v : V` to `[v : 1]` in `ℙ K (V × K)`. -/
def affineChart (v : V) : ℙ K (V × K) :=
  mk K (v, 1) (fun h ↦ one_ne_zero (congrArg Prod.snd h))

private lemma affineChart_eq_mk_iff (v : V) (p : V × K) (hp : p ≠ 0) :
    affineChart v = mk K p hp ↔ p.snd ≠ 0 ∧ p.snd⁻¹ • p.fst = v := by
  rw [affineChart, mk_eq_mk_iff']
  constructor
  · rintro ⟨a, ha⟩
    have h₁ : a • p.fst = v := congrArg Prod.fst ha
    have h₂ : a * p.snd = 1 := congrArg Prod.snd ha
    have hp₂ : p.snd ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at h₂
      exact zero_ne_one h₂
    refine ⟨hp₂, ?_⟩
    rw [← eq_inv_of_mul_eq_one_left h₂]
    exact h₁
  · rintro ⟨hp₂, hv⟩
    refine ⟨p.snd⁻¹, Prod.ext hv ?_⟩
    exact inv_mul_cancel₀ hp₂

/-- The affine chart `v ↦ [v : 1]` is injective. -/
theorem affineChart_injective : Function.Injective (affineChart (K := K) (V := V)) := by
  intro v w hvw
  have h := (affineChart_eq_mk_iff v (w, 1) _).mp hvw
  simpa using h.2.symm

/-- The image of `affineChart` consists precisely of lines whose second coordinate is nonzero. -/
theorem range_affineChart :
    Set.range (affineChart (K := K) (V := V)) = {x | x.rep.snd ≠ 0} := by
  ext x
  rw [← mk_rep x]
  change (∃ v, affineChart v = mk K x.rep x.rep_ne_zero) ↔
    (mk K x.rep x.rep_ne_zero).rep.snd ≠ 0
  have hrep : (mk K x.rep x.rep_ne_zero).rep.snd ≠ 0 ↔ x.rep.snd ≠ 0 := by
    rw [mk_rep]
  rw [hrep]
  simp only [affineChart_eq_mk_iff]
  exact ⟨fun ⟨_, hp₂, _⟩ ↦ hp₂, fun hp₂ ↦ ⟨_, hp₂, rfl⟩⟩

section Topology

variable [TopologicalSpace K] [TopologicalSpace V]

/-- The affine chart `v ↦ [v : 1]` is continuous. -/
@[fun_prop]
theorem continuous_affineChart : Continuous (affineChart (K := K) (V := V)) :=
  continuous_mk (continuous_id.prodMk continuous_const) _

variable [T1Space K] [ContinuousInv₀ K] [ContinuousSMul K V]

/-- The affine chart `v ↦ [v : 1]` is an open embedding into `ℙ K (V × K)`. -/
theorem isOpenEmbedding_affineChart :
    IsOpenEmbedding (affineChart (K := K) (V := V)) := by
  refine IsOpenEmbedding.of_continuous_injective_isOpenMap
    continuous_affineChart affineChart_injective fun U hU ↦ ?_
  let q : {p : V × K // p ≠ 0} → ℙ K (V × K) := mk' K
  rw [← isQuotientMap_mk'.isOpen_preimage]
  let D : Set (V × K) := {p | p.snd ≠ 0}
  let ratio : V × K → V := fun p ↦ p.snd⁻¹ • p.fst
  have hD : IsOpen D := isOpen_ne.preimage continuous_snd
  have hratio : ContinuousOn ratio D :=
    (continuousOn_inv₀.comp continuous_snd.continuousOn fun _ hp ↦ hp).smul
      continuous_fst.continuousOn
  have hopen : IsOpen (D ∩ ratio ⁻¹' U) := hratio.isOpen_inter_preimage hD hU
  have hpre : q ⁻¹' (affineChart '' U) = Subtype.val ⁻¹' (D ∩ ratio ⁻¹' U) := by
    ext p
    change (∃ v ∈ U, affineChart v = mk K p.val p.property) ↔
      p.val.snd ≠ 0 ∧ p.val.snd⁻¹ • p.val.fst ∈ U
    simp only [affineChart_eq_mk_iff]
    exact ⟨fun ⟨v, hv, hp₂, h⟩ ↦ ⟨hp₂, h.symm ▸ hv⟩,
      fun ⟨hp₂, hpU⟩ ↦ ⟨_, hpU, hp₂, rfl⟩⟩
  rw [hpre]
  exact hopen.preimage continuous_subtypeVal

/-- The affine chart gives a homeomorphism from `V` onto its range in `ℙ K (V × K)`. -/
noncomputable def affineChartHomeomorph :
    V ≃ₜ Set.range (affineChart (K := K) (V := V)) :=
  isOpenEmbedding_affineChart.isEmbedding.toHomeomorph

end Topology

end AffineChart

end Projectivization
