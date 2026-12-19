/-
Copyright (c) 2026 Mohamed Rayan Bouchaibi. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Mohamed Rayan Bouchaibi
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact

/-!
# Semisimple abelian categories

An abelian category is semisimple if every short exact sequence splits. This is equivalent
to every object being injective and to every object being projective.
-/

@[expose] public section

namespace CategoryTheory.Abelian

universe v u

variable {C : Type u} [Category.{v, u} C] [Abelian C]

/-- An abelian category is semisimple if every short exact sequence admits a splitting. -/
def IsSemisimple (C : Type u) [Category.{v, u} C] [Abelian C] : Prop :=
  ∀ (S : ShortComplex C), S.ShortExact → Nonempty S.Splitting

/-- Every object of a semisimple abelian category is injective. -/
lemma IsSemisimple.injective (hC : IsSemisimple C) (J : C) : Injective J where
  factors g f hf := by
    obtain ⟨σ⟩ := hC _ { exact := ShortComplex.cokernelSequence_exact f, mono_f := hf }
    exact ⟨σ.r ≫ g, σ.f_r_assoc g⟩

/-- The opposite of a semisimple abelian category is semisimple. -/
lemma IsSemisimple.op (hC : IsSemisimple C) : IsSemisimple Cᵒᵖ :=
  fun S hS ↦ ⟨(hC _ hS.unop).some.op.ofIso S.unopOp⟩

/-- Every object of a semisimple abelian category is projective. -/
lemma IsSemisimple.projective (hC : IsSemisimple C) (P : C) : Projective P :=
  Injective.projective_iff_injective_op.2 (hC.op.injective _)

/-- An abelian category in which every object is injective is semisimple. -/
lemma isSemisimple_of_injective (h : ∀ X : C, Injective X) : IsSemisimple C :=
  fun S hS ↦ have := h S.X₁; ⟨hS.splittingOfInjective⟩

/-- An abelian category in which every object is projective is semisimple. -/
lemma isSemisimple_of_projective (h : ∀ X : C, Projective X) : IsSemisimple C :=
  fun S hS ↦ have := h S.X₃; ⟨hS.splittingOfProjective⟩

/-- An abelian category is semisimple if and only if every object is injective. -/
lemma isSemisimple_iff_injective : IsSemisimple C ↔ ∀ X : C, Injective X :=
  ⟨fun h ↦ h.injective, isSemisimple_of_injective⟩

/-- An abelian category is semisimple if and only if every object is projective. -/
lemma isSemisimple_iff_projective : IsSemisimple C ↔ ∀ X : C, Projective X :=
  ⟨fun h ↦ h.projective, isSemisimple_of_projective⟩

end CategoryTheory.Abelian
