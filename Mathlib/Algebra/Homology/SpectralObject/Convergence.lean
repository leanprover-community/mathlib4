/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.StationaryAt
public import Mathlib.Algebra.Homology.SpectralSequence.ConvergenceStripes

/-!
# Convergence

-/

@[expose] public section

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C]

open Limits

variable {κ ι : Type*} [Preorder ι] {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (X : SpectralObject C ι) [OrderBot ι] [OrderTop ι]

abbrev abutment (n : ℤ) := (X.H n).obj (.mk₁ (homOfLE bot_le : ⊥ ⟶ ⊤))

@[no_expose, local implicit_reducible]
noncomputable def abutmentFiltrationObj (n : ℤ) (i : ι) : C :=
  X.opcycles (homOfLE bot_le : ⊥ ⟶ i) (homOfLE le_top : i ⟶ ⊤) n

@[no_expose]
noncomputable def abutmentFiltrationι (n : ℤ) (i : ι) :
    X.abutmentFiltrationObj n i ⟶ X.abutment n :=
  X.fromOpcycles _ _ _ (by simp) n

@[no_expose]
noncomputable def abutmentFiltrationMap (n : ℤ) (j₁ j₂ : ι) (h : j₁ ≤ j₂ := by lia) :
    X.abutmentFiltrationObj n j₁ ⟶ X.abutmentFiltrationObj n j₂ :=
  X.opcyclesMap _ _ _ _ (by exact ComposableArrows.homMk₂ (𝟙 _) (homOfLE h) (𝟙 _)) _

@[reassoc (attr := simp)]
lemma abutmentFiltrationMap_ι (n : ℤ) (j₁ j₂ : ι) (h : j₁ ≤ j₂ := by lia) :
    X.abutmentFiltrationMap n j₁ j₂ h ≫ X.abutmentFiltrationι n j₂ =
    X.abutmentFiltrationι n j₁ := by
  dsimp [abutmentFiltrationMap, abutmentFiltrationι]
  rw [← cancel_epi (X.pOpcycles ..), p_fromOpcycles,
    p_opcyclesMap_assoc .., p_fromOpcycles, ← Functor.map_comp]
  rfl

instance (n : ℤ) (i : ι) : Mono (X.abutmentFiltrationι n i) := by
  dsimp [abutmentFiltrationι]
  infer_instance

instance (n : ℤ) (j₁ j₂ : ι) (h : j₁ ≤ j₂) :
    Mono (X.abutmentFiltrationMap n j₁ j₂ h) :=
  mono_of_mono_fac (X.abutmentFiltrationMap_ι n j₁ j₂)

@[simps!, implicit_reducible]
noncomputable def abutmentFiltration (n : ℤ) :
    Filtration (X.abutment n) ι where
  toMonoOver.obj i := MonoOver.mk (X.abutmentFiltrationι n i)
  toMonoOver.map f := MonoOver.homMk (X.abutmentFiltrationMap n _ _ (leOfHom f))

@[simps, implicit_reducible]
noncomputable def filteredObject (n : ℤ) : FilteredObject C ι where
  X := (X.H n).obj (.mk₁ (homOfLE bot_le : ⊥ ⟶ ⊤))
  filtration := X.abutmentFiltration n

section
variable (n₀ n₁ n₂ : ℤ) (i j : ι)

@[no_expose]
noncomputable def toPageInfinity (hij : i ≤ j := by lia)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.abutmentFiltration n₁).obj j ⟶ X.pageInfinity n₀ n₁ n₂ i j hij hn₁ hn₂ :=
  X.opcyclesToE _ _ _ _ (by simp) ..

instance (hij : i ≤ j) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    dsimp% Epi (X.toPageInfinity n₀ n₁ n₂ i j hij hn₁ hn₂) := by
  dsimp [toPageInfinity, abutmentFiltration]
  infer_instance

@[reassoc (attr := simp)]
lemma abutmentFiltrationMap_toPageInfinity (hij : i ≤ j := by lia)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.abutmentFiltrationMap n₁ i j hij ≫
      X.toPageInfinity n₀ n₁ n₂ i j hij hn₁ hn₂ = 0 :=
  X.opcyclesMap_threeδ₂Toδ₁_opcyclesToE _ _ _ _ _ _ rfl ..

@[simps!, implicit_reducible]
noncomputable
def abutmentFiltrationShortComplex (hij : i ≤ j := by lia)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    ShortComplex C :=
  ShortComplex.mk _ _ (X.abutmentFiltrationMap_toPageInfinity n₀ n₁ n₂ i j hij hn₁ hn₂)

instance (hij : i ≤ j) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    Mono (X.abutmentFiltrationShortComplex n₀ n₁ n₂ i j hij hn₁ hn₂).f := by
  dsimp
  infer_instance

instance (hij : i ≤ j) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    Epi (X.abutmentFiltrationShortComplex n₀ n₁ n₂ i j hij hn₁ hn₂).g := by
  dsimp [toPageInfinity]
  infer_instance

lemma abutmentFiltrationShortComplex_shortExact (hij : i ≤ j := by lia)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.abutmentFiltrationShortComplex n₀ n₁ n₂ i j hij hn₁ hn₂).ShortExact :=
  X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact _ _ _ _ _ _ rfl ..

end

variable (data : SpectralSequenceDataCore ι c r₀)
  {σ : Type*} {α : σ → Type*} [∀ n, LinearOrder (α n)]
  (s : SpectralSequence.ConvergenceStripes κ α)

namespace SpectralSequenceDataCore

structure CompatibleWithConvergenceStripes where
  deg : σ → ℤ
  deg_stripe (pq : κ) : deg (s.stripe pq) = data.deg pq := by aesop
  i₂ (n : σ) (i : α n) : ι
  monotone_i₂ (n : σ) : Monotone (i₂ n) := by intro _ _ _ _; aesop
  hi₂ (n : σ) (i : α n) (hi : ¬ IsMin i) : i₂ n i = data.i₂ (s.position n i hi) := by aesop

namespace CompatibleWithConvergenceStripes

variable {data s} (hdata : data.CompatibleWithConvergenceStripes s) (n : σ)

abbrev functor : α n ⥤ ι := (hdata.monotone_i₂ n).functor

end CompatibleWithConvergenceStripes

end SpectralSequenceDataCore

@[simps, implicit_reducible]
def coreE₂CohomologicalCompatibility :
    coreE₂Cohomological.CompatibleWithConvergenceStripes
      SpectralSequence.cohomologicalStripes where
  deg n := n
  i₂ n i := i

@[simps, implicit_reducible]
def coreE₂CohomologicalNatCompatibility :
    coreE₂CohomologicalNat.CompatibleWithConvergenceStripes
      SpectralSequence.cohomologicalStripesNat where
  deg n := n
  i₂ n i := i
  hi₂ n i hi := by
    obtain ⟨_ | i, hi⟩ := i
    · grind [isMin_iff_eq_bot]
    · aesop

variable {data s}

class ConvergesInDegree
    (X : SpectralObject C ι) (hdata : data.CompatibleWithConvergenceStripes s) (n : σ) : Prop where
  stationnaryAt (X hdata) (pq : κ) (hpq : s.stripe pq = n) : X.StationaryAt data pq :=
    by infer_instance
  --isZero₁ (X hdata) : ∃ (i : α n), ∀ (j : α n) (hj : ¬ IsMin j), j ≤ i →
  --  IsZero ((X.H (hdata.deg n)).obj (.mk₁ (homOfLE bot_le : ⊥ ⟶ data.i₂ (s.position n j hj))))
  --isZero₂ (X hdata) : ∃ (i : α n) (hi : ¬ IsMin i),
  --  IsZero ((X.H (hdata.deg n)).obj (.mk₁ (homOfLE le_top : data.i₂ (s.position n i hi) ⟶ ⊤)))
  -- more conditions are needed

variable (X : SpectralObject C ι) (hdata : data.CompatibleWithConvergenceStripes s) (n : σ)

omit [OrderTop ι] [OrderBot ι] in
lemma stationaryAt_of_convergesInDegree
    [X.ConvergesInDegree hdata n] (pq : κ) (hpq : s.stripe pq = n) :
    X.StationaryAt data pq :=
  ConvergesInDegree.stationnaryAt X hdata pq hpq

omit [OrderTop ι] [OrderBot ι] in
lemma hasPageInfinityAt_of_convergesInDegree
    [X.HasSpectralSequence data] [X.ConvergesInDegree hdata n] (pq : κ)
    (hpq : s.stripe pq = n) :
    (X.spectralSequence data).HasPageInfinityAt pq := by
  have := X.stationaryAt_of_convergesInDegree hdata n pq hpq
  infer_instance

variable [X.HasSpectralSequence data] [∀ n, PredOrder (α n)]

/-noncomputable def grIso (n : σ) (i : α n) (hi : ¬ IsMin i)
    (i₁ i₂ : ι)
    (hi₁ : hdata.i₂ n (Order.pred i) = i₁)
    (hi₂ : hdata.i₂ n i = i₂)
    (n₀ n₁ n₂ : ℤ)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    ((X.filteredObject (hdata.deg n)).reindex (hdata.functor n)).gr i ≅
      X.pageInfinity n₀ n₁ n₂ i₁ i₂
        (by simpa only [← hi₁, ← hi₂] using hdata.monotone_i₂ n (Order.pred_le i)) hn₁ hn₂ := by
  sorry

variable [X.ConvergesInDegree hdata n]
noncomputable def veryWeaklyConvergesToInDegree :
    (X.spectralSequence data).VeryWeaklyConvergesToInDegree s n
      ((X.filteredObject (hdata.deg n)).reindex (hdata.functor n)) where
  hasPageInfinityAt := X.hasPageInfinityAt_of_convergesInDegree hdata n
  grIso i pq hi hpq :=
    haveI := X.stationaryAt_of_convergesInDegree hdata n pq (by simp [← hpq])
    X.grIso hdata n i hi _ _ rfl rfl (hdata.deg n - 1) (hdata.deg n) _ (by simp) rfl ≪≫
      (X.spectralSequencePageInfinityIso data pq _ _ _
        (by rw [← hdata.deg_stripe pq, ← hpq, s.stripe_position]) _ _ (by
            sorry)
          (by rw [hdata.hi₂ n i hi, hpq]) _ _).symm-/

end CategoryTheory.Abelian.SpectralObject
