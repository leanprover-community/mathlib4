/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.PageInfinity

/-!
# Stationary spectral objects

-/

@[expose] public section

namespace CategoryTheory

open Category ComposableArrows Limits

namespace Abelian

namespace SpectralObject

variable {C ι κ : Type*} [Category C] [Abelian C] [Preorder ι]
  (X : SpectralObject C ι)
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : SpectralSequenceDataCore ι c r₀)

/-- If `X : SpectralObject C ι` is a spectral object and we have
`SpectralSequenceDataCore ι c r₀`, we say that `X` is stationary at `pq : κ`
when certain objects `(X.H _).obj _` vanish. This is used in order
to show that the infinity page of the spectral sequence attached to `X`
exists at `pq` and to "compute" it in terms of the spectral object, see the
isomorphism `SpectralObject.spectralSequencePageInfinityIso`. -/
class StationaryAt (pq : κ) : Prop where
  exists_isZero₀ : ∃ (k : ℕ), ∀ (i j : ι) (hij : i ≤ j) (_ : j ≤ data.i₀ (r₀ + k) pq),
    IsZero ((X.H (data.deg pq + 1)).obj (mk₁ (homOfLE hij)))
  exists_isZero₃ : ∃ (k : ℕ), ∀ (i j : ι) (hij : i ≤ j) (_ : data.i₃ (r₀ + k) pq ≤ i),
    IsZero ((X.H (data.deg pq - 1)).obj (mk₁ (homOfLE hij)))

/-- If `X : SpectralObject C ι` is a spectral object and we have
`SpectralSequenceDataCore ι c r₀`, we say that `X` is stationary if
`X.StationaryAt pq` holds for all `pq`. This is used in order
to show that the infinity page of the spectral sequence attached to `X`
exists and to "compute" it in terms of the spectral object, see the
isomorphism `SpectralObject.spectralSequencePageInfinityIso`. -/
class Stationary where
  stationaryAt (pq : κ) : X.StationaryAt data pq := by infer_instance

attribute [instance] Stationary.stationaryAt

section

variable (pq : κ)

/-- Auxiliary definition for `SpectralObject.stationaryPage`. -/
def stationarySet (pq : κ) : Set ℕ :=
  .ofPred fun k ↦
    (∀ (i j : ι) (hij : i ≤ j) (_ : j ≤ data.i₀ (r₀ + k) pq),
      IsZero ((X.H (data.deg pq + 1)).obj (mk₁ (homOfLE hij)))) ∧
    (∀ (i j : ι) (hij : i ≤ j) (_ : data.i₃ (r₀ + k) pq ≤ i),
      IsZero ((X.H (data.deg pq - 1)).obj (mk₁ (homOfLE hij))))

variable [hpq : X.StationaryAt data pq]

lemma nonempty_stationarySet :
    (X.stationarySet data pq).Nonempty :=
  ⟨max hpq.exists_isZero₀.choose hpq.exists_isZero₃.choose,
    ⟨fun i j hij hj ↦ hpq.exists_isZero₀.choose_spec i j hij
      (hj.trans (data.antitone_i₀ _ _ _ (by lia) (by simp))),
    fun i j hij hi ↦ hpq.exists_isZero₃.choose_spec i j hij
      ((data.monotone_i₃ _ _ _ (by lia) (by simp)).trans hi)⟩⟩

/-- If a spectral object is stationary at `pq`, this is the number of page from which
the differentials to and from the object in position `pq` all vanish. -/
@[no_expose]
noncomputable def stationaryPage : ℤ :=
  r₀ + (Nat.lt_wfRel.wf).min (X.stationarySet data pq) (X.nonempty_stationarySet data pq)

lemma le₀_stationaryPage (pq : κ) [X.StationaryAt data pq] :
    r₀ ≤ X.stationaryPage data pq := by
  dsimp [stationaryPage]
  lia

lemma stationaryPage_isZero₀ (n : ℤ) (hn : n = data.deg pq + 1)
    (i j : ι) (hij : i ≤ j)
    (hj : j ≤ data.i₀ (X.stationaryPage data pq) pq (X.le₀_stationaryPage data pq)) :
    IsZero ((X.H n).obj (mk₁ (homOfLE hij))) := by
  subst hn
  exact ((Nat.lt_wfRel.wf).min_mem (X.stationarySet data pq)
    (X.nonempty_stationarySet data pq)).1 i j hij hj

lemma stationaryPage_isZero₃ (n : ℤ) (hn : n = data.deg pq - 1)
    (i j : ι) (hij : i ≤ j)
    (hi : data.i₃ (X.stationaryPage data pq) pq (X.le₀_stationaryPage data pq) ≤ i) :
    IsZero ((X.H n).obj (mk₁ (homOfLE hij))) := by
  subst hn
  exact ((Nat.lt_wfRel.wf).min_mem (X.stationarySet data pq)
    (X.nonempty_stationarySet data pq)).2 i j hij hi

instance [HasSpectralSequence X data] :
    (spectralSequence X data).HasEdgeEpiAtFrom pq (X.stationaryPage data pq) :=
  X.hasEdgeEpiAtFrom_spectralSequence _ _ (X.le₀_stationaryPage data pq) pq _ rfl
    (stationaryPage_isZero₀ _ _ _ _ rfl)

instance [HasSpectralSequence X data] :
    (spectralSequence X data).HasEdgeMonoAtFrom pq (X.stationaryPage data pq) :=
  X.hasEdgeMonoAtFrom_spectralSequence _ _ (X.le₀_stationaryPage data pq) pq _ rfl
    (stationaryPage_isZero₃ _ _ _ _ rfl)

instance [HasSpectralSequence X data] :
    (spectralSequence X data).HasPageInfinityAt pq :=
  hasPageInfinityAt _ _ (X.stationaryPage data pq)
    (X.le₀_stationaryPage data pq) _ _ _
    (stationaryPage_isZero₀ _ _ _ _ rfl) (stationaryPage_isZero₃ _ _ _ _ rfl)

section

variable [OrderBot ι] [OrderTop ι] [HasSpectralSequence X data]
  (n₀ n₁ n₂ : ℤ) (hn₁' : n₁ = data.deg pq)

/-- When a spectral object is stationary, the infinity page of the associated
spectral sequence can be described directly in terms of the spectral object
(`SpectralObject.pageInfinity`) -/
@[no_expose]
noncomputable def spectralSequencePageInfinityIso
    (i₁ i₂ : ι) (hi₁ : i₁ = data.i₁ pq) (hi₂ : i₂ = data.i₂ pq)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.spectralSequence data).pageInfinity pq ≅ X.pageInfinity n₀ n₁ n₂ i₁ i₂
      (data.le₁₂' pq hi₁ hi₂) hn₁ hn₂ :=
  ((X.spectralSequence data).pageInfinityIso pq (X.stationaryPage data pq)).symm ≪≫
    X.spectralSequencePageXIso _ _ (X.le₀_stationaryPage data pq) pq
      _ i₁ i₂ _ rfl hi₁ hi₂ rfl n₀ n₁ n₂ hn₁' hn₁ hn₂ ≪≫
    (X.pageInfinityIsoE _ _ _ _ _ _ _
      (X.stationaryPage_isZero₀ data pq n₂ (by lia) _ _ _ (by rfl))
      (X.stationaryPage_isZero₃ data pq n₀ (by lia) _ _ _ (by rfl)) _ _ _ _ _).symm

@[reassoc]
lemma spectralSequencePageInfinityIso_hom
    (i₀ i₁ i₂ i₃ : ι) (hi₀ : i₀ = data.i₀ _ pq (X.le₀_stationaryPage data pq))
    (hi₁ : i₁ = data.i₁ pq) (hi₂ : i₂ = data.i₂ pq)
    (hi₃ : i₃ = data.i₃ (X.stationaryPage data pq) pq)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
  (X.spectralSequencePageInfinityIso data pq n₀ n₁ n₂ hn₁' i₁ i₂ hi₁ hi₂ hn₁ hn₂).hom =
  ((X.spectralSequence data).pageInfinityIso pq (X.stationaryPage data pq)).inv ≫
    (X.spectralSequencePageXIso data _ (X.le₀_stationaryPage data pq) pq
      i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁' hn₁ hn₂).hom ≫
    (X.pageInfinityIsoE n₀ n₁ n₂ _ _ _ _
      (X.stationaryPage_isZero₀ data pq n₂ (by lia) _ _ _ (by rw [hi₀]))
      (X.stationaryPage_isZero₃ data pq n₀ (by lia) _ _ _ (by rw [hi₃])) _ _ _ _ _).inv := by
  subst hi₀ hi₃
  rfl

end

end

instance (X : SpectralObject C EInt) [X.IsFirstQuadrant] (pq : ℕ × ℕ) :
    X.StationaryAt coreE₂CohomologicalNat pq where
  exists_isZero₀ :=
    ⟨pq.2 + 2, fun i j hij hj ↦ isZero₁_of_isFirstQuadrant _ _ _ _ (hj.trans (by simp; lia)) _⟩
  exists_isZero₃ :=
    ⟨pq.1 + 1, fun i j hij hi ↦
      isZero₂_of_isFirstQuadrant _ _ _ _ _ (lt_of_lt_of_le (by simp; lia) hi)⟩

instance (X : SpectralObject C EInt) [X.IsFirstQuadrant] :
    X.Stationary coreE₂CohomologicalNat where

instance (X : SpectralObject C EInt) [X.IsFirstQuadrant] (pq : ℤ × ℤ) :
    X.StationaryAt coreE₂Cohomological pq where
  exists_isZero₀ := by
    obtain ⟨k, hk⟩ : ∃ (k : ℕ), pq.2 ≤ k := ⟨_, Int.self_le_toNat pq.2⟩
    exact ⟨k, fun i j hij hj ↦ isZero₁_of_isFirstQuadrant _ _ _ _ (hj.trans (by simp; lia)) _⟩
  exists_isZero₃ := by
    obtain ⟨k, hk⟩ : ∃ (k : ℕ), pq.1 ≤ k := ⟨_, Int.self_le_toNat pq.1⟩
    exact ⟨k, fun i j hij hi ↦
      isZero₂_of_isFirstQuadrant _ _ _ _ _ (lt_of_lt_of_le (by simp; lia) hi)⟩

instance (X : SpectralObject C EInt) [X.IsFirstQuadrant] :
    X.Stationary coreE₂Cohomological where

instance (X : SpectralObject C EInt) [X.IsThirdQuadrant] (pq : ℕ × ℕ) :
    X.StationaryAt coreE₂HomologicalNat pq where
  exists_isZero₀ :=
    ⟨pq.1, fun i j hij hj ↦ isZero₂_of_isThirdQuadrant _ _ _ _ _ (hj.trans (by simp; lia))⟩
  exists_isZero₃ :=
    ⟨pq.2, fun i j hij hi ↦ isZero₁_of_isThirdQuadrant _ _ _ _ (lt_of_lt_of_le (by simp) hi) _⟩

instance (X : SpectralObject C EInt) [X.IsThirdQuadrant] :
    X.Stationary coreE₂HomologicalNat where

instance {l : ℕ} (X : SpectralObject C (Fin (l + 1))) (pq : ℤ × Fin l) :
    X.StationaryAt (coreE₂CohomologicalFin l) pq where
  exists_isZero₀ := by
    refine ⟨l, fun i j hij hj ↦ ?_⟩
    obtain rfl : j = 0 := by simp at hj; grind
    obtain rfl : i = 0 := by grind
    exact X.isZero_H_map_mk₁_of_isIso _ (𝟙 0)
  exists_isZero₃ := by
    refine ⟨l, fun i j hij hi ↦ ?_⟩
    obtain rfl : i = Fin.last _ := by simp at hi; grind
    obtain rfl : j = Fin.last _ := by grind
    exact X.isZero_H_map_mk₁_of_isIso _ (𝟙 _)

instance {l : ℕ} (X : SpectralObject C (Fin (l + 1))) :
    X.Stationary (coreE₂CohomologicalFin l) where

end SpectralObject

end Abelian

end CategoryTheory
