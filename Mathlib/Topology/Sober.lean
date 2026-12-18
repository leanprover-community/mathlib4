/-
Copyright (c) 2021 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.Topology.Sets.Closeds
public import Mathlib.Topology.Sets.OpenCover

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Sober spaces

A quasi-sober space is a topological space where every irreducible closed subset has a generic
point.
A sober space is a quasi-sober space where every irreducible closed subset
has a _unique_ generic point. This is if and only if the space is T0, and thus sober spaces can be
stated via `[QuasiSober X] [T0Space X]`.

## Main definition

* `IsGenericPoint` : `x` is the generic point of `S` if `S` is the closure of `x`.
* `QuasiSober` : A space is quasi-sober if every irreducible closed subset has a generic point.
* `genericPoints` : The set of generic points of irreducible components.
-/

@[expose] public section

open Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

section genericPoint

/-- `x` is a generic point of `S` if `S` is the closure of `x`. -/
@[stacks 004X "(1)"]
def IsGenericPoint (x : X) (S : Set X) : Prop :=
  closure ({x} : Set X) = S

theorem isGenericPoint_def {x : X} {S : Set X} : IsGenericPoint x S ↔ closure ({x} : Set X) = S :=
  Iff.rfl

theorem IsGenericPoint.def {x : X} {S : Set X} (h : IsGenericPoint x S) :
    closure ({x} : Set X) = S :=
  h

theorem isGenericPoint_closure {x : X} : IsGenericPoint x (closure ({x} : Set X)) :=
  refl _

variable {x y : X} {S U Z : Set X}

theorem isGenericPoint_iff_specializes : IsGenericPoint x S ↔ ∀ y, x ⤳ y ↔ y ∈ S := by
  simp only [specializes_iff_mem_closure, IsGenericPoint, Set.ext_iff]

namespace IsGenericPoint

theorem specializes_iff_mem (h : IsGenericPoint x S) : x ⤳ y ↔ y ∈ S :=
  isGenericPoint_iff_specializes.1 h y

protected theorem specializes (h : IsGenericPoint x S) (h' : y ∈ S) : x ⤳ y :=
  h.specializes_iff_mem.2 h'

protected theorem mem (h : IsGenericPoint x S) : x ∈ S :=
  h.specializes_iff_mem.1 specializes_rfl

protected theorem isClosed (h : IsGenericPoint x S) : IsClosed S :=
  h.def ▸ isClosed_closure

protected theorem isIrreducible (h : IsGenericPoint x S) : IsIrreducible S :=
  h.def ▸ isIrreducible_singleton.closure

protected theorem inseparable (h : IsGenericPoint x S) (h' : IsGenericPoint y S) :
    Inseparable x y :=
  (h.specializes h'.mem).antisymm (h'.specializes h.mem)

/-- In a T₀ space, each set has at most one generic point. -/
protected theorem eq [T0Space X] (h : IsGenericPoint x S) (h' : IsGenericPoint y S) : x = y :=
  (h.inseparable h').eq

theorem mem_open_set_iff (h : IsGenericPoint x S) (hU : IsOpen U) : x ∈ U ↔ (S ∩ U).Nonempty :=
  ⟨fun h' => ⟨x, h.mem, h'⟩, fun ⟨_y, hyS, hyU⟩ => (h.specializes hyS).mem_open hU hyU⟩

theorem disjoint_iff (h : IsGenericPoint x S) (hU : IsOpen U) : Disjoint S U ↔ x ∉ U := by
  rw [h.mem_open_set_iff hU, ← not_disjoint_iff_nonempty_inter, Classical.not_not]

theorem mem_closed_set_iff (h : IsGenericPoint x S) (hZ : IsClosed Z) : x ∈ Z ↔ S ⊆ Z := by
  rw [← h.def, hZ.closure_subset_iff, singleton_subset_iff]

protected theorem image (h : IsGenericPoint x S) {f : X → Y} (hf : Continuous f) :
    IsGenericPoint (f x) (closure (f '' S)) := by
  rw [isGenericPoint_def, ← h.def, ← image_singleton, closure_image_closure hf]

end IsGenericPoint

theorem isGenericPoint_iff_forall_closed (hS : IsClosed S) (hxS : x ∈ S) :
    IsGenericPoint x S ↔ ∀ Z : Set X, IsClosed Z → x ∈ Z → S ⊆ Z := by
  have : closure {x} ⊆ S := closure_minimal (singleton_subset_iff.2 hxS) hS
  simp_rw [IsGenericPoint, subset_antisymm_iff, this, true_and, closure, subset_sInter_iff,
    mem_ofPred_eq, and_imp, singleton_subset_iff]

end genericPoint

section Sober

/-- A space is quasi-sober if every irreducible closed subset has a generic point. -/
@[mk_iff, stacks 004X "(3)", pibase topology P000192]
class QuasiSober (X : Type*) [TopologicalSpace X] : Prop where
  sober : ∀ {S : Set X}, IsIrreducible S → IsClosed S → ∃ x, IsGenericPoint x S

/-- A generic point of the closure of an irreducible space. -/
noncomputable def IsIrreducible.genericPoint [QuasiSober X] {S : Set X} (hS : IsIrreducible S) :
    X :=
  (QuasiSober.sober hS.closure isClosed_closure).choose

theorem IsIrreducible.isGenericPoint_genericPoint_closure
    [QuasiSober X] {S : Set X} (hS : IsIrreducible S) :
    IsGenericPoint hS.genericPoint (closure S) :=
  (QuasiSober.sober hS.closure isClosed_closure).choose_spec

theorem IsIrreducible.isGenericPoint_genericPoint [QuasiSober X] {S : Set X}
    (hS : IsIrreducible S) (hS' : IsClosed S) :
    IsGenericPoint hS.genericPoint S := by
  convert hS.isGenericPoint_genericPoint_closure; exact hS'.closure_eq.symm

@[simp]
theorem IsIrreducible.genericPoint_closure_eq [QuasiSober X] {S : Set X} (hS : IsIrreducible S) :
    closure ({hS.genericPoint} : Set X) = closure S :=
  hS.isGenericPoint_genericPoint_closure

theorem IsIrreducible.closure_genericPoint [QuasiSober X] {S : Set X}
    (hS : IsIrreducible S) (hS' : IsClosed S) :
    closure ({hS.genericPoint} : Set X) = S :=
  hS.isGenericPoint_genericPoint_closure.trans hS'.closure_eq

variable (X)

/-- A generic point of a sober irreducible space. -/
noncomputable def genericPoint [QuasiSober X] [IrreducibleSpace X] : X :=
  (IrreducibleSpace.isIrreducible_univ X).genericPoint

theorem genericPoint_spec [QuasiSober X] [IrreducibleSpace X] :
    IsGenericPoint (genericPoint X) univ := by
  simpa using! (IrreducibleSpace.isIrreducible_univ X).isGenericPoint_genericPoint_closure

@[simp]
theorem genericPoint_closure [QuasiSober X] [IrreducibleSpace X] :
    closure ({genericPoint X} : Set X) = univ :=
  genericPoint_spec X

variable {X}

theorem genericPoint_specializes [QuasiSober X] [IrreducibleSpace X] (x : X) : genericPoint X ⤳ x :=
  (IsIrreducible.isGenericPoint_genericPoint_closure _).specializes (by simp)

attribute [local instance] specializationOrder

/-- The closed irreducible subsets of a sober space bijects with the points of the space. -/
noncomputable def irreducibleSetEquivPoints [QuasiSober X] [T0Space X] :
    TopologicalSpace.IrreducibleCloseds X ≃o X where
  toFun s := s.isIrreducible'.genericPoint
  invFun x := ⟨closure ({x} : Set X), isIrreducible_singleton.closure, isClosed_closure⟩
  left_inv s := by
    refine TopologicalSpace.IrreducibleCloseds.ext ?_
    simp only [IsIrreducible.genericPoint_closure_eq, TopologicalSpace.IrreducibleCloseds.coe_mk,
      closure_eq_iff_isClosed.mpr s.isClosed']
    rfl
  right_inv x := isIrreducible_singleton.closure.isGenericPoint_genericPoint_closure.eq
      (by rw [closure_closure]; exact isGenericPoint_closure)
  map_rel_iff' := by
    rintro ⟨s, hs, hs'⟩ ⟨t, ht, ht'⟩
    refine specializes_iff_closure_subset.trans ?_
    simp
    rfl

@[simp]
lemma coe_irreducibleEquivPoints_symm_apply [QuasiSober X] [T0Space X] (x : X) :
    (irreducibleSetEquivPoints.symm x : Set X) = closure {x} := rfl

lemma Topology.IsClosedEmbedding.quasiSober {f : X → Y} (hf : IsClosedEmbedding f) [QuasiSober Y] :
    QuasiSober X where
  sober hS hS' := by
    have hS'' := hS.image f hf.continuous.continuousOn
    obtain ⟨x, hx⟩ := QuasiSober.sober hS'' (hf.isClosedMap _ hS')
    obtain ⟨y, -, rfl⟩ := hx.mem
    use y
    apply image_injective.mpr hf.injective
    rw [← hx.def, ← hf.closure_image_eq, image_singleton]

theorem Topology.IsOpenEmbedding.quasiSober {f : X → Y} (hf : IsOpenEmbedding f) [QuasiSober Y] :
    QuasiSober X where
  sober hS hS' := by
    have hS'' := hS.image f hf.continuous.continuousOn
    obtain ⟨x, hx⟩ := QuasiSober.sober hS''.closure isClosed_closure
    obtain ⟨T, hT, rfl⟩ := hf.isInducing.isClosed_iff.mp hS'
    rw [image_preimage_eq_inter_range] at hx hS''
    have hxT : x ∈ T := by
      rw [← hT.closure_eq]
      exact closure_mono inter_subset_left hx.mem
    obtain ⟨y, rfl⟩ : x ∈ range f := by
      rw [hx.mem_open_set_iff hf.isOpen_range]
      refine Nonempty.mono ?_ hS''.1
      simpa using subset_closure
    use y
    change _ = _
    rw [hf.isEmbedding.closure_eq_preimage_closure_image, image_singleton, show _ = _ from hx]
    apply image_injective.mpr hf.injective
    ext z
    simp only [image_preimage_eq_inter_range, mem_inter_iff, and_congr_left_iff]
    exact fun hy => ⟨fun h => hT.closure_eq ▸ closure_mono inter_subset_left h,
      fun h => subset_closure ⟨h, hy⟩⟩

lemma TopologicalSpace.IsOpenCover.quasiSober_iff_forall {ι : Type*} {U : ι → Opens X}
    (hU : TopologicalSpace.IsOpenCover U) : QuasiSober X ↔ ∀ i, QuasiSober (U i) := by
  refine ⟨fun h i ↦ (U i).isOpenEmbedding'.quasiSober, fun hU' ↦ (quasiSober_iff _).mpr ?_⟩
  rintro t ⟨⟨x, hx⟩, h⟩ h'
  obtain ⟨i, hi⟩ := hU.exists_mem x
  have H : IsIrreducible ((↑) ⁻¹' t : Set (U i)) :=
    ⟨⟨⟨x, hi⟩, hx⟩, h.preimage (U i).isOpenEmbedding'⟩
  use H.genericPoint
  apply le_antisymm
  · simpa [h'.closure_subset_iff, h'.closure_eq] using!
      continuous_subtypeVal.closure_preimage_subset _ H.isGenericPoint_genericPoint_closure.mem
  rw [← image_singleton, ← closure_image_closure continuous_subtypeVal,
    H.isGenericPoint_genericPoint_closure.def]
  refine (subset_closure_inter_of_isPreirreducible_of_isOpen h (U i).isOpen ⟨x, ⟨hx, hi⟩⟩).trans
    (closure_mono ?_)
  simpa only [inter_comm t, ← Subtype.image_preimage_coe] using! Set.image_mono subset_closure

lemma TopologicalSpace.IsOpenCover.quasiSober {ι : Type*} {U : ι → Opens X}
    (hU : TopologicalSpace.IsOpenCover U) [∀ i, QuasiSober (U i)] : QuasiSober X :=
  hU.quasiSober_iff_forall.mpr ‹_›

/-- A space is quasi-sober if it can be covered by open quasi-sober subsets. -/
theorem quasiSober_of_open_cover (S : Set (Set X)) (hS : ∀ s : S, IsOpen (s : Set X))
    [∀ s : S, QuasiSober s] (hS' : ⋃₀ S = ⊤) : QuasiSober X :=
  TopologicalSpace.IsOpenCover.quasiSober (U := fun s : S ↦ ⟨s, hS s⟩) <| by
    simpa [TopologicalSpace.IsOpenCover, ← SetLike.coe_set_eq, sUnion_eq_iUnion] using hS'

/--
Any R1 space is a quasi-sober space because any irreducible set is
contained in the closure of a singleton.
-/
-- see note [lower instance priority]
instance (priority := 100) R1Space.quasiSober [R1Space X] : QuasiSober X where
  sober h hs := by
    obtain ⟨x, hx⟩ := h.nonempty
    use x
    apply subset_antisymm
    · rw [← hs.closure_eq]
      exact closure_mono (singleton_subset_iff.mpr hx)
    · exact isPreirreducible_iff_forall_mem_subset_closure_singleton.mp h.isPreirreducible x hx

attribute [local instance] specializationPreorder in
/--
In a quasi-sober irreducible space, every point of a non-dense subset is a strict
specialization of the generic point of the whole space.
-/
lemma QuasiSober.val_lt_genericPoint_of_closure_ne_univ [QuasiSober X] [IrreducibleSpace X]
    {p : Set X} (hp : closure p ≠ univ) : ∀ x : p, (Subtype.val x) < genericPoint X := by
  simp_all only [ne_eq, Subtype.forall]
  refine fun x hx ↦ ⟨genericPoint_specializes x, fun h ↦ ?_⟩
  have : closure {Subtype.val ⟨x, hx⟩} ⊆ closure p := closure_mono (by simp [hx])
  simp_all [specializes_iff_closure_subset]

open scoped Set.Notation in
lemma QuasiSober.of_subset {V W : Set X} [QuasiSober W] (hV : IsClosed (W ↓∩ V)) (h : V ⊆ W) :
    QuasiSober V := Topology.IsClosedEmbedding.quasiSober <| .inclusion h hV

lemma QuasiSober.inter_of_isClosed_of_quasiSober_left {V : Set X} (W : Set X) [QuasiSober W]
    (hV : IsClosed V) : QuasiSober (W ∩ V : Set X) := by
  refine QuasiSober.of_subset ?_ (Set.inter_subset_left : W ∩ V ⊆ W)
  rw [Subtype.preimage_coe_self_inter W V]
  exact IsClosed.preimage_val hV

lemma QuasiSober.inter_of_isClosed_of_quasiSober_right {V : Set X} (W : Set X) [QuasiSober V]
    (hW : IsClosed W) : QuasiSober (W ∩ V : Set X) := by
  rw [inter_comm]
  exact .inter_of_isClosed_of_quasiSober_left V hW

end Sober

section genericPoints

variable (X) in
/-- The set of generic points of irreducible components. -/
def genericPoints : Set X := { x | closure {x} ∈ irreducibleComponents X }

namespace genericPoints

/-- The irreducible component of a generic point -/
def component (x : genericPoints X) : irreducibleComponents X :=
  ⟨closure {x.val}, x.property⟩

lemma isGenericPoint (x : genericPoints X) : IsGenericPoint x.val (component x).val := rfl

lemma component_injective [T0Space X] : Function.Injective (component (X := X)) :=
  fun x y e ↦ Subtype.ext ((isGenericPoint x).eq (e ▸ isGenericPoint y))

/-- The generic point of an irreducible component. -/
noncomputable
def ofComponent [QuasiSober X] (x : irreducibleComponents X) : genericPoints X :=
  ⟨x.property.1.genericPoint, show _ ∈ irreducibleComponents X from
    (x.property.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents x.val x.property)).symm ▸ x.property⟩

lemma isGenericPoint_ofComponent [QuasiSober X] (x : irreducibleComponents X) :
    IsGenericPoint (ofComponent x).val x :=
    x.property.1.isGenericPoint_genericPoint
      (isClosed_of_mem_irreducibleComponents x.val x.property)

@[simp]
lemma component_ofComponent [QuasiSober X] (x : irreducibleComponents X) :
    component (ofComponent x) = x :=
  Subtype.ext (isGenericPoint_ofComponent x)

@[simp]
lemma ofComponent_component [T0Space X] [QuasiSober X] (x : genericPoints X) :
    ofComponent (component x) = x :=
  component_injective (component_ofComponent _)

lemma component_surjective [QuasiSober X] : Function.Surjective (component (X := X)) :=
  Function.HasRightInverse.surjective ⟨ofComponent, component_ofComponent⟩

lemma finite [T0Space X] (h : (irreducibleComponents X).Finite) : (genericPoints X).Finite :=
  @Finite.of_injective _ _ h _ component_injective

/-- In a sober space, the generic points corresponds bijectively to irreducible components -/
@[simps]
noncomputable
def equiv [T0Space X] [QuasiSober X] : genericPoints X ≃ irreducibleComponents X :=
  ⟨component, ofComponent, ofComponent_component, component_ofComponent⟩

lemma closure [QuasiSober X] : closure (genericPoints X) = Set.univ := by
  refine Set.eq_univ_iff_forall.mpr fun x ↦ Set.subset_def.mp ?_ x mem_irreducibleComponent
  refine (isGenericPoint_ofComponent
    ⟨_, irreducibleComponent_mem_irreducibleComponents x⟩).symm.trans_subset (closure_mono ?_)
  exact Set.singleton_subset_iff.mpr (ofComponent _).property

end genericPoints

lemma genericPoints_eq_singleton [QuasiSober X] [IrreducibleSpace X] [T0Space X] :
    genericPoints X = {genericPoint X} := by
  ext x
  rw [genericPoints, irreducibleComponents_eq_singleton]
  exact ⟨((genericPoint_spec X).eq · |>.symm), (· ▸ genericPoint_spec X)⟩

end genericPoints
