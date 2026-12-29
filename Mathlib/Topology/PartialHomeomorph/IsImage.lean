/-
Copyright (c) 2019 Sébastien Gouëzel. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Sébastien Gouëzel
-/
module

public import Mathlib.Topology.PartialHomeomorph.Basic

/-!
# Partial homeomorphisms: restriction to a set and equality on the source

## Main definitions

* `PartialHomeomorph.restr`: restriction of a partial homeomorphism to any set;
* `PartialHomeomorph.ofSet`: the identity on a set `s`;
* `PartialHomeomorph.eqOnSourceSetoid`: two partial homeomorphisms are equivalent
  if they have the same source and are equal on it.

See `Mathlib/Topology/OpenPartialHomeomorph/IsImage.lean` for a version of this file for
partial homeomorphisms with open source and target.
-/

@[expose] public section

open Function Set

variable {X Y : Type*} [TopologicalSpace X] [TopologicalSpace Y]

namespace PartialHomeomorph

variable (e : PartialHomeomorph X Y)

/-- Restrict a partial homeomorphism `e` to `e.source ∩ s`. Unlike `OpenPartialHomeomorph.restr`,
this definition doesn't replace `s` with its interior. -/
@[simps! -fullyApplied apply symm_apply, simps! -isSimp source target]
protected def restr (s : Set X) : PartialHomeomorph X Y where
  toPartialEquiv := e.toPartialEquiv.restr s
  continuousOn_toFun := e.continuousOn.mono inter_subset_left
  continuousOn_invFun := e.continuousOn_symm.mono inter_subset_left

@[simp]
theorem restr_toPartialEquiv (s : Set X) :
    (e.restr s).toPartialEquiv = e.toPartialEquiv.restr s :=
  rfl

theorem restr_eq_of_source_subset {e : PartialHomeomorph X Y} {s : Set X} (h : e.source ⊆ s) :
    e.restr s = e :=
  toPartialEquiv_injective <| PartialEquiv.restr_eq_of_source_subset h

@[simp]
theorem restr_univ {e : PartialHomeomorph X Y} : e.restr univ = e :=
  restr_eq_of_source_subset (subset_univ _)

/-- The identity partial homeomorphism on a set `s` -/
@[simps! -fullyApplied apply, simps! -isSimp source target]
def ofSet (s : Set X) : PartialHomeomorph X X where
  toPartialEquiv := PartialEquiv.ofSet s
  continuousOn_toFun := continuousOn_id
  continuousOn_invFun := continuousOn_id

@[simp]
theorem ofSet_toPartialEquiv (s : Set X) : (ofSet s).toPartialEquiv = PartialEquiv.ofSet s :=
  rfl

@[simp]
theorem ofSet_symm (s : Set X) : (ofSet s).symm = ofSet s :=
  rfl

/-- Two partial homeomorphisms are equivalent, if they have the same source and are equal on it. -/
instance eqOnSourceSetoid : Setoid (PartialHomeomorph X Y) :=
  { PartialEquiv.eqOnSourceSetoid.comap toPartialEquiv with
    r := fun e e' ↦ e.EqOnSource e'.toPartialEquiv }

theorem eqOnSource_refl : e ≈ e := Setoid.refl _

/-- If two partial homeomorphisms are equivalent, so are their inverses. -/
theorem EqOnSource.symm' {e e' : PartialHomeomorph X Y} (h : e ≈ e') : e.symm ≈ e'.symm :=
  PartialEquiv.EqOnSource.symm' h

/-- Two equivalent partial homeomorphisms have the same source. -/
theorem EqOnSource.source_eq {e e' : PartialHomeomorph X Y} (h : e ≈ e') :
    e.source = e'.source :=
  h.1

/-- Two equivalent partial homeomorphisms have the same target. -/
theorem EqOnSource.target_eq {e e' : PartialHomeomorph X Y} (h : e ≈ e') :
    e.target = e'.target :=
  h.symm'.1

/-- Two equivalent partial homeomorphisms have coinciding `toFun` on the source -/
theorem EqOnSource.eqOn {e e' : PartialHomeomorph X Y} (h : e ≈ e') : EqOn e e' e.source :=
  h.2

/-- Restriction of partial homeomorphisms respects equivalence -/
theorem EqOnSource.restr {e e' : PartialHomeomorph X Y} (he : e ≈ e') (s : Set X) :
    e.restr s ≈ e'.restr s :=
  PartialEquiv.EqOnSource.restr he _

/-- Two equivalent partial homeomorphisms are equal when the source and target are `univ`. -/
theorem eq_of_eqOnSource_univ {e e' : PartialHomeomorph X Y} (h : e ≈ e') (s : e.source = univ)
    (t : e.target = univ) : e = e' :=
  toPartialEquiv_injective <| PartialEquiv.eq_of_eqOnSource_univ _ _ h s t

end PartialHomeomorph
