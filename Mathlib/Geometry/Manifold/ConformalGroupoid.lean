/-
Copyright (c) 2021 Yourong Zang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yourong Zang
-/
module

public import Mathlib.Analysis.Calculus.Conformal.NormedSpace
public import Mathlib.Geometry.Manifold.StructureGroupoid

/-!
# Conformal Groupoid

In this file we define the groupoid of conformal maps on normed spaces.

## Main definitions

* `conformalGroupoid`: the groupoid of conformal open partial homeomorphisms.

## Tags

conformal, groupoid
-/

@[expose] public section

variable {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]

/-- The pregroupoid of conformal maps on open sets. The set has to be open, because
`ConformalAt f x` depends on the values of `f` in a neighborhood of `x`. -/
def conformalPregroupoid : Pregroupoid X where
  property f u := IsOpen u ∧ ∀ x ∈ u, ConformalAt f x
  comp {f _ _ _} hf hg :=
    ⟨ContinuousOn.isOpen_inter_preimage
      (fun x hx ↦ (hf.2 x hx).differentiableAt.continuousAt.continuousWithinAt) hf.1 hg.1,
      fun x hx ↦ (hg.2 (f x) hx.2).comp x (hf.2 x hx.1)⟩
  id_mem := ⟨isOpen_univ, fun x _ ↦ conformalAt_id x⟩
  locality {_ u} h := by
    refine ⟨isOpen_iff_mem_nhds.2 fun x hx ↦ ?_, fun x hx ↦ ?_⟩ <;>
      obtain ⟨v, _, hxv, huv, hf⟩ := h x hx
    · exact Filter.mem_of_superset (huv.mem_nhds ⟨hx, hxv⟩) Set.inter_subset_left
    · exact hf x ⟨hx, hxv⟩
  congr h hf := ⟨hf.1, fun x hx ↦ (hf.2 x hx).congr hx hf.1 h⟩

/-- The groupoid of conformal maps. -/
def conformalGroupoid : StructureGroupoid X :=
  conformalPregroupoid.groupoid

theorem mem_conformalGroupoid_iff {e : OpenPartialHomeomorph X X} :
    e.toPartialHomeomorph ∈ conformalGroupoid ↔
      (∀ x ∈ e.source, ConformalAt e x) ∧ ∀ x ∈ e.target, ConformalAt e.symm x :=
  and_congr (and_iff_right e.open_source) (and_iff_right e.open_target)
