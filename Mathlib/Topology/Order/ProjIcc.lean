/-
Copyright (c) 2020 Yury Kudryashov. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Yury Kudryashov, Patrick Massot
-/
module

public import Mathlib.Order.Interval.Set.ProjIcc
public import Mathlib.Topology.Order.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Projection onto a closed interval

In this file we prove that the projection `Set.projIcc f a b h` is a quotient map, and use it
to show that `Set.IccExtend h f` is continuous if and only if `f` is continuous.
-/

public section

open Set Filter Topology

variable {X Y Z : Type*} [LinearOrder X] {a b : X} {h : a ≤ b}

protected theorem Filter.Tendsto.IccExtend (f : Z → Icc a b → Y) {la : Filter X} {lb : Filter Y}
    {lc : Filter Z} (hf : Tendsto ↿f (lc ×ˢ la.map (projIcc a b h)) lb) :
    Tendsto (↿(IccExtend h ∘ f)) (lc ×ˢ la) lb :=
  hf.comp <| tendsto_id.prodMap tendsto_map

variable [TopologicalSpace X] [OrderTopology X] [TopologicalSpace Y] [TopologicalSpace Z]

@[continuity, fun_prop]
theorem continuous_projIcc : Continuous (projIcc a b h) := Continuous.subtype_mk (by fun_prop) _

theorem isQuotientMap_projIcc : IsQuotientMap (projIcc a b h) where
  surjective := projIcc_surjective h
  isCoinducing := .of_isOpen_preimage_iff_isOpen fun s ↦
    ⟨fun hs => ⟨_, hs, by ext; simp⟩, fun hs => hs.preimage continuous_projIcc⟩

@[simp]
theorem continuous_IccExtend_iff {f : Icc a b → Y} : Continuous (IccExtend h f) ↔ Continuous f :=
  isQuotientMap_projIcc.continuous_iff.symm

/-- See {library_note}`continuity lemma statement`. -/
@[fun_prop]
protected theorem Continuous.IccExtend {f : Z → Icc a b → Y} {g : Z → X} (hf : Continuous ↿f)
    (hg : Continuous g) : Continuous fun a => IccExtend h (f a) (g a) :=
  show Continuous (↿f ∘ fun x => (x, projIcc a b h (g x)))
  from hf.comp <| continuous_id.prodMk <| continuous_projIcc.comp hg

/-- A useful special case of `Continuous.IccExtend`. -/
@[continuity, fun_prop]
protected theorem Continuous.Icc_extend' {f : Icc a b → Y} (hf : Continuous f) :
    Continuous (IccExtend h f) :=
  hf.comp continuous_projIcc

@[fun_prop]
theorem ContinuousAt.IccExtend {z : Z} (f : Z → Icc a b → Y) {g : Z → X}
    (hf : ContinuousAt ↿f (z, projIcc a b h (g z))) (hg : ContinuousAt g z) :
    ContinuousAt (fun a => IccExtend h (f a) (g a)) z :=
  show ContinuousAt (↿f ∘ fun z => (z, projIcc a b h (g z))) z from
    ContinuousAt.comp hf <| continuousAt_id.prodMk <| continuous_projIcc.continuousAt.comp hg
