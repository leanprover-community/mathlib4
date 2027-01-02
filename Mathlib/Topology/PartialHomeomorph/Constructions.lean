/-
Copyright (c) 2026 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov
-/
module

public import Mathlib.Topology.PartialHomeomorph.Composition

/-!
# Constructions of new partial homeomorphisms from old

## Main definitions

* `PartialHomeomorph.prod`: the product of two partial homeomorphisms,
  as a partial homeomorphism on the product space;
* `PartialHomeomorph.pi`: the product of a family of partial homeomorphisms;
* `PartialHomeomorph.subtypeRestr`: restriction to a subtype.

## Implementation notes

The data fields of `PartialHomeomorph.prod` and `PartialHomeomorph.pi` are written explicitly
instead of using `PartialEquiv.prod` and `PartialEquiv.pi`, and these definitions are
`@[instance_reducible]`. This way, their sources, targets, and maps unfold at instance transparency.
-/

@[expose] public section

open Function Set Topology

variable {X X' Y Y' Z Z' : Type*}
  [TopologicalSpace X] [TopologicalSpace X'] [TopologicalSpace Y] [TopologicalSpace Y']
  [TopologicalSpace Z] [TopologicalSpace Z']

namespace PartialHomeomorph

/-! ### Products of two partial homeomorphisms -/

section Prod

/-- The product of two partial homeomorphisms, as a partial homeomorphism on the product space. -/
@[instance_reducible]
def prod (e : PartialHomeomorph X X') (e' : PartialHomeomorph Y Y') :
    PartialHomeomorph (X × Y) (X' × Y') where
  toFun p := (e.toFun p.1, e'.toFun p.2)
  invFun p := (e.invFun p.1, e'.invFun p.2)
  source := e.source ×ˢ e'.source
  target := e.target ×ˢ e'.target
  map_source' := (e.toPartialEquiv.prod e'.toPartialEquiv).map_source'
  map_target' := (e.toPartialEquiv.prod e'.toPartialEquiv).map_target'
  left_inv' := (e.toPartialEquiv.prod e'.toPartialEquiv).left_inv'
  right_inv' := (e.toPartialEquiv.prod e'.toPartialEquiv).right_inv'
  continuousOn_toFun := e.continuousOn.prodMap e'.continuousOn
  continuousOn_invFun := e.continuousOn_symm.prodMap e'.continuousOn_symm

variable (e : PartialHomeomorph X X') (e' : PartialHomeomorph Y Y')

@[simp]
theorem prod_toPartialEquiv :
    (e.prod e').toPartialEquiv = e.toPartialEquiv.prod e'.toPartialEquiv :=
  rfl

@[simp]
theorem coe_prod : ⇑(e.prod e') = Prod.map e e' :=
  rfl

theorem prod_apply (p : X × Y) : e.prod e' p = (e p.1, e' p.2) :=
  rfl

theorem prod_source : (e.prod e').source = e.source ×ˢ e'.source :=
  rfl

theorem prod_target : (e.prod e').target = e.target ×ˢ e'.target :=
  rfl

@[simp]
theorem prod_symm : (e.prod e').symm = e.symm.prod e'.symm :=
  rfl

@[simp]
theorem refl_prod_refl :
    (PartialHomeomorph.refl X).prod (PartialHomeomorph.refl Y) = PartialHomeomorph.refl (X × Y) :=
  PartialHomeomorph.ext _ _ (fun _ ↦ rfl) (fun _ ↦ rfl) univ_prod_univ

@[simp]
theorem prod_trans (e : PartialHomeomorph X Y) (f : PartialHomeomorph Y Z)
    (e' : PartialHomeomorph X' Y') (f' : PartialHomeomorph Y' Z') :
    (e.prod e').trans (f.prod f') = (e.trans f).prod (e'.trans f') :=
  toPartialEquiv_injective <| PartialEquiv.prod_trans ..

end Prod

/-! ### Products of families of partial homeomorphisms -/

section Pi

variable {ι : Type*} {X Y Z : ι → Type*} [∀ i, TopologicalSpace (X i)]
  [∀ i, TopologicalSpace (Y i)] [∀ i, TopologicalSpace (Z i)]

/-- The product of a family of partial homeomorphisms.
Unlike `OpenPartialHomeomorph.pi`, this definition doesn't need the family to be finite. -/
@[instance_reducible]
protected def pi (e : ∀ i, PartialHomeomorph (X i) (Y i)) :
    PartialHomeomorph (∀ i, X i) (∀ i, Y i) where
  toFun f i := (e i).toFun (f i)
  invFun f i := (e i).invFun (f i)
  source := univ.pi fun i ↦ (e i).source
  target := univ.pi fun i ↦ (e i).target
  map_source' := (PartialEquiv.pi fun i ↦ (e i).toPartialEquiv).map_source'
  map_target' := (PartialEquiv.pi fun i ↦ (e i).toPartialEquiv).map_target'
  left_inv' := (PartialEquiv.pi fun i ↦ (e i).toPartialEquiv).left_inv'
  right_inv' := (PartialEquiv.pi fun i ↦ (e i).toPartialEquiv).right_inv'
  continuousOn_toFun := continuousOn_pi.2 fun i ↦
    (e i).continuousOn.comp (continuous_apply i).continuousOn fun _ hf ↦ hf i trivial
  continuousOn_invFun := continuousOn_pi.2 fun i ↦
    (e i).continuousOn_symm.comp (continuous_apply i).continuousOn fun _ hf ↦ hf i trivial

variable (e : ∀ i, PartialHomeomorph (X i) (Y i))

@[simp]
theorem pi_toPartialEquiv :
    (PartialHomeomorph.pi e).toPartialEquiv = .pi fun i ↦ (e i).toPartialEquiv :=
  rfl

@[simp]
theorem coe_pi : ⇑(PartialHomeomorph.pi e) = Pi.map fun i ↦ e i :=
  rfl

theorem pi_apply (f : ∀ i, X i) (i : ι) : PartialHomeomorph.pi e f i = e i (f i) :=
  rfl

theorem pi_source : (PartialHomeomorph.pi e).source = univ.pi fun i ↦ (e i).source :=
  rfl

theorem pi_target : (PartialHomeomorph.pi e).target = univ.pi fun i ↦ (e i).target :=
  rfl

@[simp]
theorem pi_symm : (PartialHomeomorph.pi e).symm = .pi fun i ↦ (e i).symm :=
  rfl

@[simp]
theorem pi_refl :
    (PartialHomeomorph.pi fun i ↦ PartialHomeomorph.refl (X i)) = .refl (∀ i, X i) :=
  toPartialEquiv_injective PartialEquiv.pi_refl

@[simp]
theorem pi_trans (e' : ∀ i, PartialHomeomorph (Y i) (Z i)) :
    (PartialHomeomorph.pi e).trans (.pi e') = .pi fun i ↦ (e i).trans (e' i) :=
  toPartialEquiv_injective <| PartialEquiv.pi_trans ..

end Pi

/-! ### Restriction to a subtype -/

section SubtypeRestr

variable (e : PartialHomeomorph X Y) {s : Set X} (hs : Nonempty s)

/-- The restriction of a partial homeomorphism `e` to a subset `s` of the domain, as a partial
homeomorphism from the subtype `s`. If `e` has an open source, then so does the restriction.
For open targets, see `PartialHomeomorph.isOpen_subtypeRestr_target`. -/
noncomputable def subtypeRestr : PartialHomeomorph s Y :=
  (s.partialHomeomorphSubtypeCoe hs).trans e

theorem subtypeRestr_def : e.subtypeRestr hs = (s.partialHomeomorphSubtypeCoe hs).trans e :=
  rfl

@[simp]
theorem coe_subtypeRestr : ⇑(e.subtypeRestr hs) = s.domRestrict e :=
  rfl

@[simp]
theorem subtypeRestr_source : (e.subtypeRestr hs).source = (↑) ⁻¹' e.source := by
  simp [subtypeRestr_def]

@[simp]
theorem subtypeRestr_target : (e.subtypeRestr hs).target = e.target ∩ e.symm ⁻¹' s := by
  rw [subtypeRestr_def, trans_target, partialHomeomorphSubtypeCoe_target]

theorem isOpen_subtypeRestr_target (hso : IsOpen s) (he : IsOpen e.target) :
    IsOpen (e.subtypeRestr hs).target := by
  rw [subtypeRestr_target]
  exact e.continuousOn_symm.isOpen_inter_preimage he hso

theorem coe_subtypeRestr_symm_apply {y : Y} (hy : y ∈ (e.subtypeRestr hs).target) :
    ((e.subtypeRestr hs).symm y : X) = e.symm y := by
  rw [subtypeRestr_target] at hy
  exact IsEmbedding.subtypeVal.toPartialHomeomorph_right_inv _ (by simpa using hy.2)

end SubtypeRestr

end PartialHomeomorph
