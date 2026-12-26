/-
Copyright (c) 2025 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.FieldTheory.TranscendentalSeparable
public import Mathlib.RingTheory.Etale.Field

/-!
# Smooth algebras over fields

We show that separably generated extensions of fields are smooth.
In particular finitely generated field extensions over perfect fields are smooth.
-/

public section

variable {K L ι : Type*} [Field L] [Field K] [Algebra K L]

open scoped IntermediateField.algebraAdjoinAdjoin in
lemma Algebra.FormallySmooth.adjoin_of_algebraicIndependent {v : ι → L}
    (hb : AlgebraicIndependent K v) :
    Algebra.FormallySmooth K (IntermediateField.adjoin K (Set.range v)) := by
  have : Algebra.FormallySmooth K (adjoin K (Set.range v)) :=
    .of_equiv hb.aevalEquiv
  have : Algebra.FormallySmooth (adjoin K (Set.range v))
      (IntermediateField.adjoin K (Set.range v)) :=
    .of_isLocalization (nonZeroDivisors _)
  exact .comp _ (adjoin K (Set.range v)) _

/-- Purely transcendental extensions are formally smooth. -/
lemma Algebra.FormallySmooth.of_algebraicIndependent {v : ι → L}
    (hb : AlgebraicIndependent K v) (hb' : IntermediateField.adjoin K (Set.range v) = ⊤) :
    Algebra.FormallySmooth K L := by
  have := Algebra.FormallySmooth.adjoin_of_algebraicIndependent hb
  rw [hb'] at this
  exact .of_equiv IntermediateField.topEquiv

/-- Separably generated extensions are formally smooth. -/
lemma Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable
    {v : ι → L} (hb : AlgebraicIndependent K v)
    [Algebra.IsSeparable (IntermediateField.adjoin K (Set.range v)) L] :
    Algebra.FormallySmooth K L := by
  have := FormallySmooth.adjoin_of_algebraicIndependent hb
  have : FormallyEtale (IntermediateField.adjoin K (Set.range v)) L :=
    Algebra.FormallyEtale.of_isSeparable _ L
  exact .comp _ (IntermediateField.adjoin K (Set.range v)) _

variable (K L) in
lemma Algebra.FormallySmooth.of_isSeparablyGenerated [Algebra.IsSeparablyGenerated K L] :
    Algebra.FormallySmooth K L := by
  rcases ‹Algebra.IsSeparablyGenerated K L› with ⟨s, isT, sep⟩
  have : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L := by
    convert sep <;> simp
  exact Algebra.FormallySmooth.of_algebraicIndependent_of_isSeparable isT.1

instance (priority := low) Algebra.FormallySmooth.of_perfectField
    [PerfectField K] [Algebra.EssFiniteType K L] : Algebra.FormallySmooth K L := by
  obtain ⟨s, hs, H⟩ := exists_isTranscendenceBasis_and_isSeparable_of_perfectField K L
  have : Algebra.IsSeparable (IntermediateField.adjoin K (Set.range ((↑) : s → L))) L := by
    convert H <;> simp
  exact .of_algebraicIndependent_of_isSeparable hs.1

/-- Transcendental separable field extensions are formally smooth. -/
instance (priority := low) Algebra.FormallySmooth.of_isTranscendentalSeparable
    [Algebra.IsTranscendentalSeparable K L] : Algebra.FormallySmooth K L := by
  refine (Algebra.formallySmooth_iff _ _).mpr ⟨inferInstance, ?_⟩
  refine Algebra.subsingleton_h1Cotangent_of_forall_finset (fun s ↦ ?_)
  use (IntermediateField.adjoin K (s : Set L)).toSubalgebra
  refine ⟨IntermediateField.subset_adjoin _ _, ?_⟩
  have fg : EssFiniteType K (IntermediateField.adjoin K (s : Set L)) :=
    IntermediateField.essFiniteType_iff.mpr ⟨s, rfl⟩
  have sep := Algebra.IsTranscendentalSeparable.forall_isSeparablyGenerated
    (IntermediateField.adjoin K (s : Set L)) fg
  exact (Algebra.FormallySmooth.of_isSeparablyGenerated K
    (IntermediateField.adjoin K (s : Set L))).subsingleton_h1Cotangent
