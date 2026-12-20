/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.Stationary
public import Mathlib.Algebra.Homology.SpectralSequence.ConvergenceStripes

/-!
# Convergence of spectral sequences attached to spectral objects

-/

@[expose] public section

namespace CategoryTheory.Abelian.SpectralObject

variable {C : Type*} [Category* C] [Abelian C]

open Limits

variable {κ ι : Type*} [LinearOrder ι] [OrderBot ι] [OrderTop ι]
  {c : ℤ → ComplexShape κ} {r₀ : ℤ} (X : SpectralObject C ι)

/-- If `X` is a spectral object indexed with a linear order with `⊥` and `⊤`,
this is `H^n(⊥ ≤ ⊤)`. -/
abbrev abutment (n : ℤ) := (X.H n).obj (.mk₁ (homOfLE bot_le : ⊥ ⟶ ⊤))

/-- Given a spectral object `X`, `n : ℤ` and `i : ι`, this is the cokernel
of `H^{n-1}(i ≤ ⊤) ⟶ H^n(⊥ ≤ i)`.  -/
@[no_expose, local implicit_reducible]
noncomputable def abutmentFiltrationObj (n : ℤ) (i : ι) : C :=
  X.opcycles (homOfLE bot_le : ⊥ ⟶ i) (homOfLE le_top : i ⟶ ⊤) n

/-- Given a spectral object `X`, `n : ℤ` and `i : ι`, this is the monomorphism
`X.abutmentFiltrationObj n i ⟶ X.abutment n`. -/
@[no_expose]
noncomputable abbrev abutmentFiltrationι (n : ℤ) (i : ι) :
    X.abutmentFiltrationObj n i ⟶ X.abutment n :=
  X.fromOpcycles _ _ _ (by simp) n

instance (n : ℤ) (i : ι) : Mono (X.abutmentFiltrationι n i) := by
  dsimp [abutmentFiltrationι]
  infer_instance

lemma isIso_abutmentFiltrationι_of_isZero (n : ℤ) (i : ι)
    (h : IsZero ((X.H n).obj (.mk₁ (homOfLE le_top : i ⟶ ⊤)))) :
    IsIso (X.abutmentFiltrationι n i) :=
  X.isIso_fromOpcycles _ _ _ _ _ h

/-- The monomorphism `X.abutmentFiltrationObj n j₁ ⟶ X.abutmentFiltrationObj n j₂`
when `X` is a spectral object and `j₁ ≤ j₂`. -/
@[no_expose]
noncomputable def abutmentFiltrationMap (n : ℤ) (j₁ j₂ : ι) (h : j₁ ≤ j₂ := by grind) :
    X.abutmentFiltrationObj n j₁ ⟶ X.abutmentFiltrationObj n j₂ :=
  X.opcyclesMap _ _ _ _ (by exact ComposableArrows.homMk₂ (𝟙 _) (homOfLE h) (𝟙 _)) _

@[reassoc (attr := simp)]
lemma abutmentFiltrationMap_ι (n : ℤ) (j₁ j₂ : ι) (h : j₁ ≤ j₂ := by grind) :
    X.abutmentFiltrationMap n j₁ j₂ h ≫ X.abutmentFiltrationι n j₂ =
    X.abutmentFiltrationι n j₁ := by
  dsimp [abutmentFiltrationMap, abutmentFiltrationι]
  rw [← cancel_epi (X.pOpcycles ..), p_fromOpcycles,
    p_opcyclesMap_assoc .., p_fromOpcycles, ← Functor.map_comp]
  rfl

instance (n : ℤ) (j₁ j₂ : ι) (h : j₁ ≤ j₂) :
    Mono (X.abutmentFiltrationMap n j₁ j₂ h) :=
  mono_of_mono_fac (X.abutmentFiltrationMap_ι n j₁ j₂)

/-- If `X` is a spectral object indexed with a linear order with `⊥` and `⊤`,
this is the filtration on `X.abutment n`. -/
@[simps, implicit_reducible]
noncomputable def abutmentFiltration (n : ℤ) :
    Filtration (X.abutment n) ι where
  toMonoOver.obj i := MonoOver.mk (X.abutmentFiltrationι n i)
  toMonoOver.map f := MonoOver.homMk (X.abutmentFiltrationMap n _ _ (leOfHom f))

/-- If `X` is a spectral object indexed with a linear order with `⊥` and `⊤`,
and `n : ℤ`, this is the filtered object corresponding to `X.abutment n` with
the filtration `X.abutmentFiltration n`. -/
@[simps, implicit_reducible]
noncomputable def filteredObject (n : ℤ) : FilteredObject C ι where
  X := X.abutment n
  filtration := X.abutmentFiltration n

section

variable (n₀ n₁ n₂ : ℤ) (i j : ι)

/-- If `X` is a spectral object and `hij : i ≤ j`, this is the epimorphism
`(X.abutmentFiltration n₁).obj j ⟶ X.pageInfinity n₀ n₁ n₂ i j hij` -/
@[no_expose]
noncomputable def toPageInfinity (hij : i ≤ j := by grind)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.abutmentFiltration n₁).obj j ⟶ X.pageInfinity n₀ n₁ n₂ i j hij hn₁ hn₂ :=
  X.opcyclesToE _ _ _ _ (by simp) ..

instance (hij : i ≤ j) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) :
    dsimp% Epi (X.toPageInfinity n₀ n₁ n₂ i j hij hn₁ hn₂) := by
  dsimp [toPageInfinity, abutmentFiltration]
  infer_instance

@[reassoc (attr := simp)]
lemma abutmentFiltrationMap_toPageInfinity (hij : i ≤ j := by grind)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.abutmentFiltrationMap n₁ i j hij ≫
      X.toPageInfinity n₀ n₁ n₂ i j hij hn₁ hn₂ = 0 :=
  X.opcyclesMap_threeδ₂Toδ₁_opcyclesToE _ _ _ _ _ _ rfl ..

/-- If `X` is a spectral object and `hij : i ≤ j`, this is the short exact short complex
expressing `X.pageInfinity n₀ n₁ n₂ i j` as the cokernel of the morphism
`(X.abutmentFiltration n₁).obj i ⟶ (X.abutmentFiltration n₁).obj j`,
see `SpectralObject.abutmentFiltrationShortComplex_shortExact`. -/
@[simps!, implicit_reducible]
noncomputable
def abutmentFiltrationShortComplex (hij : i ≤ j := by grind)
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

lemma abutmentFiltrationShortComplex_shortExact (hij : i ≤ j := by grind)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.abutmentFiltrationShortComplex n₀ n₁ n₂ i j hij hn₁ hn₂).ShortExact :=
  X.shortComplexOpcyclesThreeδ₂Toδ₁_shortExact _ _ _ _ _ _ rfl ..

end

variable (data : SpectralSequenceDataCore ι c r₀)
  {σ : Type*} {α : σ → Type*} [∀ n, LinearOrder (α n)] [∀ n, PredOrder (α n)]
  (s : SpectralSequence.ConvergenceStripes κ α)

namespace SpectralSequenceDataCore

/-- This structure expresses compatibilities between a `SpectralSequenceDataCore`
structure and a `SpectralSequence.ConvergenceStripes` structure. -/
structure CompatibleWithConvergenceStripes where
  /-- The cohomological degree attached to a stripe. -/
  deg : σ → ℤ
  deg_stripe (pq : κ) : deg (s.stripe pq) = data.deg pq := by aesop
  /-- this second index must be compatible with the `i₂` field of
  the given `SpectralSequenceDataCore` structure -/
  i₂ (n : σ) (i : α n) : ι
  monotone_i₂ (n : σ) : Monotone (i₂ n) := by intro _ _ _ _; aesop
  hi₁ (n : σ) (i : α n) (hi : ¬ IsMin i) : i₂ n (Order.pred i) = data.i₁ (s.position n i hi) :=
    by aesop
  hi₂ (n : σ) (i : α n) (hi : ¬ IsMin i) : i₂ n i = data.i₂ (s.position n i hi) :=
    by aesop

namespace CompatibleWithConvergenceStripes

variable {data s} (hdata : data.CompatibleWithConvergenceStripes s) (n : σ)

/-- Given `hdata : data.CompatibleWithConvergenceStripes s` where
`data : SpectralSequenceDataCore ι c r₀` and `s : SpectralSequence.ConvergenceStripes κ α`,
this is the functor `α n ⥤ ι` given by `hdata.i₂ n` for all `n`. -/
abbrev functor : α n ⥤ ι := (hdata.monotone_i₂ n).functor

end CompatibleWithConvergenceStripes

end SpectralSequenceDataCore

/-- The compatibility between `SpectralObject.coreE₂Cohomological` and cohomological stripes. -/
@[simps, implicit_reducible]
def coreE₂CohomologicalCompatibility :
    coreE₂Cohomological.CompatibleWithConvergenceStripes
      SpectralSequence.cohomologicalStripes where
  deg n := n
  i₂ n i := i

lemma coreE₂CohomologicalCompatibility.i₂_pred (n i : ℤ) (pq : ℤ × ℤ)
    (hpq : SpectralSequence.cohomologicalStripes.position n i (by simp) = pq) :
    coreE₂CohomologicalCompatibility.i₂ n (Order.pred i) =
      coreE₂Cohomological.i₁ pq := by
  subst hpq
  simp

/-- The compatibility between `SpectralObject.coreE₂CohomologicalNat` and
cohomological stripes. -/
@[simps, implicit_reducible]
def coreE₂CohomologicalNatCompatibility :
    coreE₂CohomologicalNat.CompatibleWithConvergenceStripes
      SpectralSequence.cohomologicalStripesNat where
  deg n := n
  i₂ n i := i
  hi₁ n i hi := by obtain ⟨_ | i, hi⟩ := i <;> aesop
  hi₂ n i hi := by
    obtain ⟨_ | i, hi⟩ := i
    · grind [isMin_iff_eq_bot]
    · aesop

/-- The compatibility between `SpectralObject.coreE₂CohomologicalFin` and
cohomological stripes. -/
@[simps, implicit_reducible]
def coreE₂CohomologicalFinCompatibility (l : ℕ) :
    (coreE₂CohomologicalFin l).CompatibleWithConvergenceStripes
      (SpectralSequence.cohomologicalStripesFin l) where
  deg n := n
  i₂ n i := i
  hi₁ n i hi := by obtain ⟨_ | i, hi⟩ := i <;> aesop

variable {data s}

variable (X : SpectralObject C ι) (hdata : data.CompatibleWithConvergenceStripes s) (n : σ)

/-- Given a spectral object `X`, a `SpectralSequenceDataCore.CompatibleWithConvergenceStripes`
structure `hdata`, a stripe `n : σ` and `i : α n`, this is the isomorphism between
a graded piece of the reindexation of the filtered object attached to `X` and
an object in the infinity page of the spectral object. -/
@[no_expose]
noncomputable def grIso (n : σ) (i : α n) (i₁ i₂ : ι)
    (hi₁ : hdata.i₂ n (Order.pred i) = i₁)
    (hi₂ : hdata.i₂ n i = i₂)
    (n₀ n₁ n₂ : ℤ)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    ((X.filteredObject n₁).reindex (hdata.functor n)).gr i ≅
      X.pageInfinity n₀ n₁ n₂ i₁ i₂
        (by simpa only [← hi₁, ← hi₂] using hdata.monotone_i₂ n (Order.pred_le i)) hn₁ hn₂ :=
  Filtration.grIsoOfShortExact _ (Order.pred i) i rfl _
    (X.abutmentFiltrationShortComplex_shortExact n₀ n₁ n₂ i₁ i₂
      (by simpa only [← hi₁, ← hi₂] using hdata.monotone_i₂ n (Order.pred_le i)))
        (Arrow.isoMk (eqToIso (by subst hi₁; rfl)) (eqToIso (by subst hi₂; rfl)))

/-- Given a spectral object `X`, a `SpectralSequenceDataCore.CompatibleWithConvergenceStripes`
structure `hdata` and a stripe `n`, this is the reindexation of the filtered object attached
to `X` in degree `hdata.deg n`, as a filtered object indexed by the type `α n` attached
to the `n`th stripe. -/
noncomputable abbrev reindexFilteredObject : FilteredObject C (α n) :=
  (X.filteredObject (hdata.deg n)).reindex (hdata.functor n)

/-- Given a spectral object `X`, a `SpectralSequenceDataCore.CompatibleWithConvergenceStripes`
structure `hdata` and a stripe `n`, this condition allows to show that the spectral sequence
attached to `X` strongly converges on the `n`th stripe to a bounded filtered object.
This condition includes suitable `StationaryAt` assumptions, as well as two additional
conditions. -/
class StationaryOnStripe
    (X : SpectralObject C ι) (hdata : data.CompatibleWithConvergenceStripes s) (n : σ) : Prop where
  stationaryAt (X hdata n) (pq : κ) (hpq : s.stripe pq = n) : X.StationaryAt data pq :=
    by infer_instance
  exists_isZero_obj_bot_le (X hdata n) : ∃ (i : α n) (hi : ¬ IsMin i),
    IsZero ((X.H (hdata.deg n)).obj (.mk₁ (homOfLE bot_le : ⊥ ⟶ data.i₁ (s.position n i hi))))
  exists_isZero_obj_le_top (X hdata n) :
    ∃ (i : α n), IsZero ((X.H (hdata.deg n)).obj (.mk₁ (homOfLE le_top : hdata.i₂ n i ⟶ ⊤)))

alias stationaryAt_of_stationaryOnStripe :=
  StationaryOnStripe.stationaryAt
alias exists_isZero_obj_bot_le_of_stationaryOnStripe :=
  StationaryOnStripe.exists_isZero_obj_bot_le
alias exists_isZero_obj_le_top_of_stationaryOnStripe :=
  StationaryOnStripe.exists_isZero_obj_le_top

lemma hasPageInfinityAt_of_veryWeaklyConvergesOnStripe
    [X.HasSpectralSequence data] [X.StationaryOnStripe hdata n] (pq : κ)
    (hpq : s.stripe pq = n) :
    (X.spectralSequence data).HasPageInfinityAt pq := by
  have := X.stationaryAt_of_stationaryOnStripe hdata n pq hpq
  infer_instance

instance [X.StationaryOnStripe hdata n] : (X.reindexFilteredObject hdata n).IsBounded where
  exists_isZero_obj := by
    obtain ⟨i, hi, h⟩ := X.exists_isZero_obj_bot_le_of_stationaryOnStripe hdata n
    exact ⟨Order.pred i, X.isZero_opcycles _ _ _
      (h.of_iso ((X.H _).mapIso
        (ComposableArrows.isoMk₁ (Iso.refl _) (eqToIso (hdata.hi₁ n i hi)))))⟩
  exists_isIso_ι_app := by
    obtain ⟨i, hi⟩ := X.exists_isZero_obj_le_top_of_stationaryOnStripe hdata n
    exact ⟨i, X.isIso_abutmentFiltrationι_of_isZero _ _ hi⟩

/-- When a spectral object satisfies both `HasSpectralSequence` and `StationaryOnStripe`
assumption, the associated spectral sequence strongly converges on the stripe to a bounded
filtered object. -/
noncomputable def veryWeaklyConvergesToOnStripe
    [X.HasSpectralSequence data] [X.StationaryOnStripe hdata n] :
    (X.spectralSequence data).VeryWeaklyConvergesToOnStripe s n
      (X.reindexFilteredObject hdata n) where
  hasPageInfinityAt := X.hasPageInfinityAt_of_veryWeaklyConvergesOnStripe hdata n
  grIso i pq hi hpq :=
    haveI := X.stationaryAt_of_stationaryOnStripe hdata n pq (by simp [← hpq])
    X.grIso hdata n i (data.i₁ pq) (data.i₂ pq) (by rw [hdata.hi₁ n i hi, hpq])
        (by rw [← hpq, hdata.hi₂]) (hdata.deg n - 1) (hdata.deg n) (hdata.deg n + 1)
        (by simp) (by simp) ≪≫
      (X.spectralSequencePageInfinityIso data pq
        (hdata.deg n - 1) (hdata.deg n) (hdata.deg n + 1)
        (by rw [← hdata.deg_stripe pq, ← hpq, s.stripe_position]) _ _ rfl rfl _ _).symm

example [X.StationaryOnStripe hdata n] [Nonempty (α n)] :
    (X.reindexFilteredObject hdata n).IsStronglyConvergent := by
  infer_instance

instance (X : SpectralObject C EInt) [X.Stationary coreE₂Cohomological] (n : ℤ) :
    X.StationaryOnStripe coreE₂CohomologicalCompatibility n where
  exists_isZero_obj_bot_le :=
    ⟨-X.stationaryPage coreE₂Cohomological ⟨n - 1, 0⟩, by simp,
      X.stationaryPage_isZero₀ coreE₂Cohomological ⟨n - 1, 0⟩ n (by simp) _ _ _ (by simp; grind)⟩
  exists_isZero_obj_le_top :=
    ⟨X.stationaryPage coreE₂Cohomological (n + 1, 0),
      X.stationaryPage_isZero₃ coreE₂Cohomological ⟨n + 1, 0⟩ _ (by simp) _ _ _ (by simp)⟩

example (X : SpectralObject C EInt) [X.IsFirstQuadrant] (n : ℤ) :
    X.StationaryOnStripe coreE₂CohomologicalCompatibility n := inferInstance

noncomputable example (X : SpectralObject C EInt) [X.IsFirstQuadrant] (n : ℤ) :
    (X.spectralSequence coreE₂Cohomological).VeryWeaklyConvergesToOnStripe
      SpectralSequence.cohomologicalStripes n
        (X.reindexFilteredObject coreE₂CohomologicalCompatibility n) :=
  X.veryWeaklyConvergesToOnStripe coreE₂CohomologicalCompatibility n

example (X : SpectralObject C EInt) [X.IsFirstQuadrant] (n : ℤ) :
    (X.reindexFilteredObject coreE₂CohomologicalCompatibility n).IsBounded := by
  infer_instance

instance (X : SpectralObject C EInt) [X.IsFirstQuadrant] (n : ℕ) :
    X.StationaryOnStripe coreE₂CohomologicalNatCompatibility n where
  exists_isZero_obj_bot_le :=
    ⟨1, by simp [bot_eq_zero], isZero₁_of_isFirstQuadrant _ _ _ _ (by simp) _⟩
  exists_isZero_obj_le_top := by
    refine ⟨⊤, isZero₂_of_isFirstQuadrant _ _ _ _ _ ?_⟩
    change WithBotTop.coe (n : ℤ) < WithBotTop.coe (n + 1 : ℤ)
    simp

noncomputable example (X : SpectralObject C EInt) [X.IsFirstQuadrant] (n : ℕ) :
    (X.spectralSequence coreE₂CohomologicalNat).VeryWeaklyConvergesToOnStripe
      SpectralSequence.cohomologicalStripesNat n
        (X.reindexFilteredObject coreE₂CohomologicalNatCompatibility n) :=
  X.veryWeaklyConvergesToOnStripe coreE₂CohomologicalNatCompatibility n

example (X : SpectralObject C EInt) [X.IsFirstQuadrant] (n : ℕ) :
    (X.reindexFilteredObject coreE₂CohomologicalNatCompatibility n).IsBounded := by
  infer_instance

instance {l : ℕ} (X : SpectralObject C (Fin (l + 2))) (n : ℤ) :
    X.StationaryOnStripe (coreE₂CohomologicalFinCompatibility (l + 1)) n where
  exists_isZero_obj_bot_le :=
    ⟨1, by simp [bot_eq_zero], X.isZero_H_obj_of_isIso (𝟙 _) inferInstance _⟩
  exists_isZero_obj_le_top :=
    ⟨Fin.last _, X.isZero_H_obj_of_isIso (𝟙 _) inferInstance _⟩

end CategoryTheory.Abelian.SpectralObject
