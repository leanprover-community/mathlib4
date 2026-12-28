/-
Copyright (c) 2020 Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Floris van Doorn, Yury Kudryashov
-/
module

public import Mathlib.MeasureTheory.Group.Arithmetic

/-!
# Definitions about invariant measures

In this file we define typeclasses for measures invariant under (scalar) multiplication.

* `MeasureTheory.SMulInvariantMeasure M α μ`
  says that the measure `μ` is invariant under scalar multiplication by `c : M`;
* `MeasureTheory.VAddInvariantMeasure M α μ` is the additive version of this typeclass;
* `MeasureTheory.Measure.IsMulLeftInvariant μ`, `MeasureTheory.Measure.IsMulRightInvariant μ`
  say that the measure `μ` is invariant under multiplication on the left and on the right,
  respectively.
* `MeasureTheory.Measure.IsAddLeftInvariant μ`, `MeasureTheory.Measure.IsAddRightInvariant μ`
  are the additive versions of these typeclasses.

For basic facts about the first two typeclasses, see `Mathlib/MeasureTheory/Group/Action`.
For facts about left/right-invariant measures, see `Mathlib/MeasureTheory/Group/Measure`.

## Implementation notes

All these typeclasses are defined in terms of `MeasureTheory.Measure.map`.
In particular, `IsMulLeftInvariant μ` is equivalent to `SMulInvariantMeasure G G μ`
and `IsMulRightInvariant μ` is equivalent to `SMulInvariantMeasure Gᵐᵒᵖ G μ`
without any measurability assumptions, and we provide instances in both directions.

If the action is measurable (which is the case in most if not all interesting examples),
then these definitions are equivalent to the equality `μ ((c • ·) ⁻¹' s) = μ s`
for all `c` and all measurable sets `s`, see `forall_measure_preimage_smul_iff`.
Without measurability, `MeasureTheory.Measure.map` takes a junk value,
so lemmas about measures of preimages assume `MeasurableConstSMul M α`.
-/

public section

assert_not_exists Module.Basis

namespace MeasureTheory

/-- A measure `μ : Measure α` is invariant under an additive action of `M` on `α`
if for any `c : M`, the pushforward of `μ` under `fun x => c +ᵥ x` is equal to `μ`. -/
class VAddInvariantMeasure (M α : Type*) [VAdd M α] {_ : MeasurableSpace α} (μ : Measure α) :
    Prop where
  map_vadd_eq_self : ∀ c : M, μ.map (c +ᵥ ·) = μ

/-- A measure `μ : Measure α` is invariant under a multiplicative action of `M` on `α`
if for any `c : M`, the pushforward of `μ` under `fun x => c • x` is equal to `μ`. -/
@[to_additive, mk_iff smulInvariantMeasure_iff]
class SMulInvariantMeasure (M α : Type*) [SMul M α] {_ : MeasurableSpace α} (μ : Measure α) :
    Prop where
  map_smul_eq_self : ∀ c : M, μ.map (c • ·) = μ

attribute [to_additive] smulInvariantMeasure_iff

section SMul

variable {M α : Type*} [SMul M α] {_ : MeasurableSpace α} [MeasurableConstSMul M α]
  {μ : Measure α}

@[to_additive]
theorem SMulInvariantMeasure.measure_preimage_smul [SMulInvariantMeasure M α μ] (c : M)
    ⦃s : Set α⦄ (hs : MeasurableSet s) : μ ((c • ·) ⁻¹' s) = μ s :=
  Measure.measure_preimage_of_map_eq_self (map_smul_eq_self c)
    (measurable_const_smul c).aemeasurable hs.nullMeasurableSet

/-- An alternative way to prove that `μ` is invariant under a multiplicative action. -/
@[to_additive /-- An alternative way to prove that `μ` is invariant under an additive action. -/]
theorem forall_measure_preimage_smul_iff :
    (∀ (c : M) (s : Set α), MeasurableSet s → μ ((c • ·) ⁻¹' s) = μ s) ↔
      SMulInvariantMeasure M α μ := by
  refine ⟨fun h ↦ ⟨fun c ↦ ?_⟩, fun h ↦ h.measure_preimage_smul⟩
  ext s hs
  rw [Measure.map_apply (measurable_const_smul c) hs, h c s hs]

end SMul

namespace Measure

variable {G : Type*} [MeasurableSpace G]

/-- A measure `μ` on a measurable additive group is left invariant
  if the measure of left translations of a set are equal to the measure of the set itself. -/
class IsAddLeftInvariant [Add G] (μ : Measure G) : Prop where
  map_add_left_eq_self : ∀ g : G, map (g + ·) μ = μ

/-- A measure `μ` on a measurable group is left invariant
  if the measure of left translations of a set are equal to the measure of the set itself. -/
@[to_additive existing]
class IsMulLeftInvariant [Mul G] (μ : Measure G) : Prop where
  map_mul_left_eq_self : ∀ g : G, map (g * ·) μ = μ

/-- A measure `μ` on a measurable additive group is right invariant
  if the measure of right translations of a set are equal to the measure of the set itself. -/
class IsAddRightInvariant [Add G] (μ : Measure G) : Prop where
  map_add_right_eq_self : ∀ g : G, map (· + g) μ = μ

/-- A measure `μ` on a measurable group is right invariant
  if the measure of right translations of a set are equal to the measure of the set itself. -/
@[to_additive existing]
class IsMulRightInvariant [Mul G] (μ : Measure G) : Prop where
  map_mul_right_eq_self : ∀ g : G, map (· * g) μ = μ

variable {μ : Measure G}

@[to_additive]
instance IsMulLeftInvariant.smulInvariantMeasure [Mul G] [IsMulLeftInvariant μ] :
    SMulInvariantMeasure G G μ :=
  ⟨IsMulLeftInvariant.map_mul_left_eq_self⟩

@[to_additive]
instance _root_.MeasureTheory.SMulInvariantMeasure.isMulLeftInvariant [Mul G]
    [SMulInvariantMeasure G G μ] : IsMulLeftInvariant μ :=
  ⟨SMulInvariantMeasure.map_smul_eq_self⟩

@[to_additive]
instance [Monoid G] (s : Submonoid G) [IsMulLeftInvariant μ] :
    SMulInvariantMeasure {x // x ∈ s} G μ :=
  ⟨fun x ↦ IsMulLeftInvariant.map_mul_left_eq_self (x : G)⟩

@[to_additive]
instance IsMulRightInvariant.toSMulInvariantMeasure_op [Mul G] [μ.IsMulRightInvariant] :
    SMulInvariantMeasure Gᵐᵒᵖ G μ :=
  ⟨fun x ↦ map_mul_right_eq_self x.unop⟩

@[to_additive]
instance _root_.MeasureTheory.SMulInvariantMeasure.isMulRightInvariant [Mul G]
    [SMulInvariantMeasure Gᵐᵒᵖ G μ] : IsMulRightInvariant μ :=
  ⟨fun x ↦ SMulInvariantMeasure.map_smul_eq_self (MulOpposite.op x)⟩

end Measure

end MeasureTheory
