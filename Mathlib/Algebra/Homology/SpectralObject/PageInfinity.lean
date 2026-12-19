/-
Copyright (c) 2024 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.SpectralObject.SpectralSequence
public import Mathlib.Algebra.Homology.SpectralSequence.PageInfinity

import all Mathlib.Algebra.Homology.SpectralObject.SpectralSequence


/-!
# The infinity page of a spectral object

If `X` is a spectral object indexed by a preordered type `ι` with
bot and top elements, the "infinity page" of `X` (`SpectralObject.pageInfinity`)
consists of the objects `E^n(⊥ ≤ i₁ ≤ i₂ ≤ ⊤)` for all indices such and `i₁ ≤ i₂`.

If we have indices `i₀ ≤ i₁ ≤ i₂ ≤ i₃` such that both
`H^{n + 1}(⊥ ⟶ i₀)` and `H^{n - 1}(i₃ ⟶ ⊤)` vanish, we construct an
isomorphism between `E^n(⊥ ≤ i₁ ≤ i₂ ≤ ⊤)` and `E^n(i₀ ≤ i₁ ≤ i₂ ≤ i₃)`.
(see `SpectralObject.pageInfinityIsoE`).

In the file `Mathlib/Algebra/Homology/SpectralObject/StationaryAt.lean`,
we show that if `X` is a stationary spectral object, then the objects on the
infinity page of the spectral sequence attached to `X` identify to
objects in the infinity page of the spectral object defined above.

-/

@[expose] public section

namespace CategoryTheory

open Category ComposableArrows Limits

namespace Abelian

namespace SpectralObject

variable {C ι κ : Type*} [Category C] [Abelian C] [Preorder ι]
  (X : SpectralObject C ι)
  {c : ℤ → ComplexShape κ} {r₀ : ℤ}
  (data : SpectralSequenceDataCore ι c r₀) [HasSpectralSequence X data]

lemma spectralSequence_page_d_eq_zero_iff_isIso₁
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (pq' pq'' : κ) (hpq' : (c r).Rel pq' pq'')
    (i₀' i₀ i₁ i₂ i₃ : ι)
    (hi₀' : i₀' = data.i₀ r' pq')
    (hi₀ : i₀ = data.i₀ r pq')
    (hi₁ : i₁ = data.i₁ pq')
    (hi₂ : i₂ = data.i₂ pq')
    (hi₃ : i₃ = data.i₃ r pq')
    (n₀ n₁ n₂ : ℤ) (hn₁' : n₁ = data.deg pq')
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    ((X.spectralSequence data).page r).d pq' pq'' = 0 ↔
      IsIso (X.map _ _ _ _ _ _ (fourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃ (data.i₀_le' hrr' hr pq' hi₀' hi₀)
          (data.le₀₁' r hr pq' hi₀ hi₁) (data.le₁₂' pq' hi₁ hi₂)
          (data.le₂₃' r hr pq' hi₂ hi₃)) n₀ n₁ n₂) := by
  let S := ((spectralSequence X data).page r).sc' ((c r).prev  pq') pq' pq''
  let H : S.HomologyData :=
    X.spectralSequenceHomologyData data r r' hrr' hr _ pq' pq'' rfl ((c r).next_eq' hpq')
      i₀' i₀ i₁ i₂ i₃ _ hi₀' hi₀ hi₁ hi₂ hi₃ rfl n₀ n₁ n₂ hn₁'
  let e := X.spectralSequencePageXIso data r hr pq'
    i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁'
  let φ := (X.map _ _ _ _ _ _ (fourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃ (data.i₀_le' hrr' hr pq' hi₀' hi₀)
    (data.le₀₁' r hr pq' hi₀ hi₁) (data.le₁₂' pq' hi₁ hi₂)
    (data.le₂₃' r hr pq' hi₂ hi₃)) n₀ n₁ n₂)
  have fac : H.left.i = φ ≫ e.inv := X.spectralSequenceHomologyData_left_i ..
  have eq₁ : IsIso φ ↔ IsIso H.left.i := by
    apply (MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    refine Arrow.isoMk (Iso.refl _) e.symm ?_
    dsimp
    rw [fac]
    apply id_comp
  have eq₂ : IsIso H.left.i ↔ S.g = 0 := by
    constructor
    · intro
      rw [← cancel_epi H.left.i, H.left.wi, comp_zero]
    · exact H.left.isIso_i
  change _ ↔ IsIso φ
  rw [eq₁, eq₂]
  rfl

lemma spectralSequence_page_d_eq_zero_iff_isIso₂
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (pq pq' : κ) (hpq' : (c r).Rel pq pq')
    (i₀ i₁ i₂ i₃ i₃' : ι)
    (hi₀ : i₀ = data.i₀ r pq')
    (hi₁ : i₁ = data.i₁ pq')
    (hi₂ : i₂ = data.i₂ pq')
    (hi₃ : i₃ = data.i₃ r pq')
    (hi₃' : i₃' = data.i₃ r' pq')
    (n₀ n₁ n₂ : ℤ) (hn₁' : n₁ = data.deg pq')
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    ((X.spectralSequence data).page r).d pq pq' = 0 ↔
      IsIso (X.map _ _ _ _ _ _
        (fourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃'
          (data.le₀₁' r hr pq' hi₀ hi₁) (data.le₁₂' pq' hi₁ hi₂)
          (data.le₂₃' r hr pq' hi₂ hi₃) (data.le₃₃' hrr' hr pq' hi₃ hi₃'))
          n₀ n₁ n₂ hn₁ hn₂) := by
  let S := ((spectralSequence X data).page r).sc' pq pq' ((c r).next pq')
  let H : S.HomologyData :=
    X.spectralSequenceHomologyData data r r' hrr' hr pq pq' _ ((c r).prev_eq' hpq') rfl
      _ i₀ i₁ i₂ i₃ i₃' rfl hi₀ hi₁ hi₂ hi₃ hi₃' n₀ n₁ n₂ hn₁'
  let e := X.spectralSequencePageXIso data r hr pq'
    i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁'
  let φ := X.map _ _ _ _ _ _ (fourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃'
    (data.le₀₁' r hr pq' hi₀ hi₁) (data.le₁₂' pq' hi₁ hi₂)
    (data.le₂₃' r hr pq' hi₂ hi₃) (data.le₃₃' hrr' hr pq' hi₃ hi₃')) n₀ n₁ n₂
  have fac : H.right.p = e.hom ≫ φ := X.spectralSequenceHomologyData_right_p ..
  have eq₁ : IsIso H.right.p ↔ IsIso φ := by
    apply (MorphismProperty.isomorphisms C).arrow_mk_iso_iff
    refine Arrow.isoMk e (Iso.refl _) ?_
    dsimp
    rw [fac]
    symm
    apply comp_id
  have eq₂ : IsIso H.right.p ↔ S.f = 0 := by
    constructor
    · intro
      rw [← cancel_mono H.right.p, H.right.wp, zero_comp]
    · exact H.right.isIso_p
  change _ ↔ IsIso φ
  rw [← eq₁, eq₂]
  rfl

lemma spectralSequence_page_d_eq_zero_of_isZero₁
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (pq' pq'' : κ) (n₂ : ℤ)
    (hn₂ : n₂ = data.deg pq' + 1)
    (i₀' i₀ : ι)
    (hi₀' : i₀' = data.i₀ r' pq')
    (hi₀ : i₀ = data.i₀ r pq')
    (h : IsZero ((X.H n₂).obj (mk₁ (homOfLE (data.i₀_le' hrr' hr pq' hi₀' hi₀))))) :
    ((X.spectralSequence data).page r).d pq' pq'' = 0 := by
  by_cases hpq' : (c r).Rel pq' pq''
  · rw [X.spectralSequence_page_d_eq_zero_iff_isIso₁ data r r' hrr' hr pq' pq'' hpq'
      _ _ _ _ _ hi₀' hi₀ rfl rfl rfl (data.deg pq' - 1) (data.deg pq') n₂ rfl]
    exact X.isIso_map_fourδ₁Toδ₀_of_isZero _ _ _ _ _ _ _ _ _ h
  · exact HomologicalComplex.shape _ _ _ hpq'

lemma spectralSequence_page_d_eq_zero_of_isZero₂
    (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (pq pq' : κ) (n₀ : ℤ) (hn₀ : n₀ = data.deg pq' - 1)
    (i₃ i₃' : ι)
    (hi₃ : i₃ = data.i₃ r pq')
    (hi₃' : i₃' = data.i₃ r' pq')
    (h : IsZero ((X.H n₀).obj (mk₁ (homOfLE (data.le₃₃' hrr' hr pq' hi₃ hi₃'))))) :
    ((X.spectralSequence data).page r).d pq pq' = 0 := by
  by_cases hpq : (c r).Rel pq pq'
  · rw [X.spectralSequence_page_d_eq_zero_iff_isIso₂ data r r' hrr' hr pq pq' hpq
      _ _ _ i₃ i₃' rfl rfl rfl hi₃ hi₃' n₀ (data.deg pq') (data.deg pq' + 1) rfl]
    exact X.isIso_map_fourδ₄Toδ₃_of_isZero _ _ _ _ _ _ _ _ _ h
  · exact HomologicalComplex.shape _ _ _ hpq

lemma spectralSequenceHasEdgeEpiAt_iff (pq : κ) (r : ℤ) (hr : r₀ ≤ r := by lia) :
    (X.spectralSequence data).HasEdgeEpiAt pq r ↔
      ∀ (pq' : κ) (_ : (c r).Rel pq pq')
        (i₀' i₀ i₁ i₂ i₃ : ι)
        (hi₀' : i₀' = data.i₀ (r + 1) pq)
        (hi₀ : i₀ = data.i₀ r pq)
        (hi₁ : i₁ = data.i₁ pq)
        (hi₂ : i₂ = data.i₂ pq)
        (hi₃ : i₃ = data.i₃ r pq)
        (n₀ n₁ n₂ : ℤ) (_ : n₁ = data.deg pq) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂),
          IsIso (X.map  _ _ _ _ _ _
          (fourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃ (data.i₀_le' rfl hr pq hi₀' hi₀)
            (data.le₀₁' r hr pq hi₀ hi₁) (data.le₁₂' pq hi₁ hi₂)
            (data.le₂₃' r hr pq hi₂ hi₃)) n₀ n₁ n₂ hn₁ hn₂) := by
  refine ⟨fun h pq' hpq i₀' i₀ i₁ i₂ i₃ hi₀' hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁' hn₁ hn₂ ↦ ?_,
    fun h ↦ ⟨hr, fun pq' ↦ ?_⟩⟩
  · rw [← X.spectralSequence_page_d_eq_zero_iff_isIso₁ data r _ rfl hr pq pq' hpq
      i₀' i₀ i₁ i₂ i₃ hi₀' hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁']
    apply (X.spectralSequence data).d_eq_zero_of_hasEdgeEpiAt
  · by_cases hpq : (c r).Rel pq pq'
    · rw [X.spectralSequence_page_d_eq_zero_iff_isIso₁ data r _ rfl hr pq pq' hpq
        _ _ _ _ _ rfl rfl rfl rfl rfl (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) rfl]
      apply h pq' hpq
      all_goals rfl
    · exact HomologicalComplex.shape _ _ _ hpq

lemma hasEdgeEpiAt_spectralSequence (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (pq : κ) (n₂ : ℤ) (hn₂ : n₂ = data.deg pq + 1) (i₀' i₀ : ι)
    (hi₀' : i₀' = data.i₀ r' pq)
    (hi₀ : i₀ = data.i₀ r pq)
    (h : IsZero ((X.H n₂).obj (mk₁ (homOfLE (data.i₀_le' hrr' hr pq hi₀' hi₀))))) :
    (X.spectralSequence data).HasEdgeEpiAt pq r where
  zero pq' := X.spectralSequence_page_d_eq_zero_of_isZero₁ data r r' hrr' hr pq pq' n₂ hn₂
    i₀' i₀ hi₀' hi₀ h

lemma hasEdgeEpiAtFrom_spectralSequence (r : ℤ) (hr : r₀ ≤ r) (pq : κ)
    (n₂ : ℤ) (hn₂ : n₂ = data.deg pq + 1)
    (isZero : ∀ (i j : ι) (hij : i ≤ j)
      (_ : j ≤ data.i₀ r pq),
      IsZero ((X.H n₂).obj (mk₁ (homOfLE hij)))) :
    (X.spectralSequence data).HasEdgeEpiAtFrom pq r where
  hasEdgeEpiAt r' hr' :=
    X.hasEdgeEpiAt_spectralSequence data r' _ rfl (by lia) pq
      n₂ hn₂ _ _ rfl rfl (isZero _ _ _ (data.antitone_i₀ ..))

lemma spectralSequenceHasEdgeMonoAt_iff (pq : κ) (r : ℤ) (hr : r₀ ≤ r) :
    (X.spectralSequence data).HasEdgeMonoAt pq r ↔
      ∀ (pq' : κ) (_ : (c r).Rel pq' pq)
        (i₀ i₁ i₂ i₃ i₃' : ι)
        (hi₀ : i₀ = data.i₀ r pq)
        (hi₁ : i₁ = data.i₁ pq)
        (hi₂ : i₂ = data.i₂ pq)
        (hi₃ : i₃ = data.i₃ r pq)
        (hi₃' : i₃' = data.i₃ (r + 1) pq)
        (n₀ n₁ n₂ : ℤ) (_ : n₁ = data.deg pq) (hn₁ : n₀ + 1 = n₁) (hn₂ : n₁ + 1 = n₂) ,
          IsIso (X.map _ _ _ _ _ _
          (fourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃'
            (data.le₀₁' r hr pq hi₀ hi₁) (data.le₁₂' pq hi₁ hi₂)
            (data.le₂₃' r hr pq hi₂ hi₃) (data.le₃₃' rfl hr pq hi₃ hi₃')) n₀ n₁ n₂ hn₁ hn₂) := by
  refine ⟨fun h pq' hpq i₀ i₁ i₂ i₃ i₃' hi₀ hi₁ hi₂ hi₃ hi₃' n₀ n₁ n₂ hn₁' hn₁ hn₂ ↦ ?_,
    fun h ↦ ⟨hr, fun pq' ↦ ?_⟩⟩
  · rw [← X.spectralSequence_page_d_eq_zero_iff_isIso₂ data r _ rfl hr pq' pq hpq
      i₀ i₁ i₂ i₃ i₃' hi₀ hi₁ hi₂ hi₃ hi₃' n₀ n₁ n₂ hn₁']
    apply (X.spectralSequence data).d_eq_zero_of_hasEdgeMonoAt
  · by_cases hpq : (c r).Rel pq' pq
    · rw [X.spectralSequence_page_d_eq_zero_iff_isIso₂ data r _ rfl hr pq' pq hpq
        _ _ _ _ _ rfl rfl rfl rfl rfl (data.deg pq - 1) (data.deg pq) (data.deg pq + 1) rfl]
      apply h pq' hpq
      all_goals rfl
    · exact HomologicalComplex.shape _ _ _ hpq

lemma hasEdgeMonoAt_spectralSequence (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    (pq : κ) (n₀ : ℤ) (hn₀ : n₀ = data.deg pq - 1) (i₃ i₃' : ι)
    (hi₃ : i₃ = data.i₃ r pq)
    (hi₃' : i₃' = data.i₃ r' pq)
    (h : IsZero ((X.H n₀).obj (mk₁ (homOfLE (data.le₃₃' hrr' hr pq hi₃ hi₃'))))) :
    (X.spectralSequence data).HasEdgeMonoAt pq r where
  zero pq' := X.spectralSequence_page_d_eq_zero_of_isZero₂ data r r' hrr' hr pq' pq n₀ hn₀
    i₃ i₃' hi₃ hi₃' h

lemma hasEdgeMonoAtFrom_spectralSequence (r : ℤ) (hr : r₀ ≤ r) (pq : κ)
    (n₀ : ℤ) (hn₀ : n₀ = data.deg pq - 1)
    (isZero : ∀ (i j : ι) (hij : i ≤ j) (_ : data.i₃ r pq ≤ i),
      IsZero ((X.H n₀).obj (mk₁ (homOfLE hij)))) :
    (X.spectralSequence data).HasEdgeMonoAtFrom pq r where
  hasEdgeMonoAt r' hr' :=
    X.hasEdgeMonoAt_spectralSequence data r' _ rfl (by lia) pq
      n₀ hn₀ _ _ rfl rfl (isZero _ _ _ (data.monotone_i₃ ..))

@[reassoc]
lemma spectralSequence_edgeMonoStep_compatibility
    (pq : κ) (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    [(X.spectralSequence data).HasEdgeMonoAt pq r]
    (i₀' i₀ i₁ i₂ i₃ i₃' : ι)
    (hi₀' : i₀' = data.i₀ r' pq)
    (hi₀ : i₀ = data.i₀ r pq)
    (hi₁ : i₁ = data.i₁ pq)
    (hi₂ : i₂ = data.i₂ pq)
    (hi₃ : i₃ = data.i₃ r pq)
    (hi₃' : i₃' = data.i₃ r' pq)
    (n₀ n₁ n₂ : ℤ) (hn₁' : n₁ = data.deg pq)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.mapFourδ₄Toδ₃' i₀' i₁ i₂ i₃ i₃' _ _
      (data.le₂₃' r hr pq hi₂ hi₃) (data.le₃₃' hrr' hr pq hi₃ hi₃') n₀ n₁ n₂ hn₁ hn₂  ≫
    (X.spectralSequencePageXIso data r' (by lia) pq
      i₀' i₁ i₂ i₃' hi₀' hi₁ hi₂ hi₃' n₀ n₁ n₂ hn₁' hn₁ hn₂).inv ≫
    (X.spectralSequence data).edgeMonoStep pq r r' hrr' =
      X.mapFourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃ (data.i₀_le' hrr' hr pq hi₀' hi₀) _ _ _ n₀ n₁ n₂ hn₁ hn₂  ≫
    ((X.spectralSequencePageXIso data r hr pq
      i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁' hn₁ hn₂)).inv := by
  rw [← X.spectralSequenceHomologyData_left_i data r r' hrr' hr _ pq _ rfl rfl
    i₀' i₀ i₁ i₂ i₃ i₃' hi₀' hi₀ hi₁ hi₂ hi₃ hi₃'  n₀ n₁ n₂ hn₁' hn₁,
    ← (X.spectralSequence data).π_edgeMonoStep_compatibility r r' _ pq _ rfl rfl,
    reassoc_of% X.spectralSequence_iso_hom data r r' hrr' hr _ pq _ rfl rfl i₀' i₀ i₁ i₂ i₃ i₃'
      hi₀' hi₀ hi₁ hi₂ hi₃ hi₃' n₀ n₁ n₂ hn₁', Iso.inv_hom_id_assoc, Iso.inv_hom_id_assoc]
  dsimp

@[reassoc]
lemma spectralSequence_edgeEpiStep_compatibility
    (pq : κ) (r r' : ℤ) (hrr' : r + 1 = r') (hr : r₀ ≤ r)
    [(X.spectralSequence data).HasEdgeEpiAt pq r]
    (i₀' i₀ i₁ i₂ i₃ i₃' : ι)
    (hi₀' : i₀' = data.i₀ r' pq)
    (hi₀ : i₀ = data.i₀ r pq)
    (hi₁ : i₁ = data.i₁ pq)
    (hi₂ : i₂ = data.i₂ pq)
    (hi₃ : i₃ = data.i₃ r pq)
    (hi₃' : i₃' = data.i₃ r' pq)
    (n₀ n₁ n₂ : ℤ) (hn₁' : n₁ = data.deg pq)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.spectralSequence data).edgeEpiStep pq r r' hrr' ≫
    (X.spectralSequencePageXIso data r' (by lia) pq
      i₀' i₁ i₂ i₃' hi₀' hi₁ hi₂ hi₃' n₀ n₁ n₂ hn₁' hn₁ hn₂).hom ≫
    X.mapFourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃' (data.i₀_le' hrr' hr pq hi₀' hi₀) _ _ _ n₀ n₁ n₂ hn₁ hn₂  =
    (X.spectralSequencePageXIso data r hr pq
      i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃  n₀ n₁ n₂ hn₁' hn₁ hn₂).hom ≫
    X.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃' _ _ _
      (data.le₃₃' hrr' hr pq hi₃ hi₃') n₀ n₁ n₂ hn₁ hn₂ := by
  simp [← X.spectralSequenceHomologyData_right_p data r r' hrr' hr _ pq _ rfl rfl
    i₀' i₀ i₁ i₂ i₃ i₃' hi₀' hi₀ hi₁ hi₂ hi₃ hi₃'  n₀ n₁ n₂ hn₁' hn₁,
    ← ((X.spectralSequence data).edgeEpiStep_ι_compatibility r r' _ pq _ rfl rfl),
    reassoc_of% X.spectralSequence_iso_inv data r r' hrr' hr _ pq _ rfl rfl i₀' i₀ i₁ i₂ i₃ i₃'
    hi₀' hi₀ hi₁ hi₂ hi₃ hi₃' n₀ n₁ n₂ hn₁', Iso.inv_hom_id_assoc,
    X.spectralSequenceHomologyData_right_homologyIso_eq_left_homologyIso data r r' hrr' hr
    _ pq _ rfl rfl i₀' i₀ i₁ i₂ i₃ i₃' hi₀' hi₀ hi₁ hi₂ hi₃ hi₃' n₀ n₁ n₂ hn₁' hn₁ hn₂]

lemma hasPageInfinityAt (r : ℤ) (hr : r₀ ≤ r) (pq : κ)
    (n₀ n₂ : ℤ)
    (isZero₁ : ∀ (i j : ι) (hij : i ≤ j) (_ : j ≤ data.i₀ r pq),
      IsZero ((X.H n₂).obj (mk₁ (homOfLE hij))))
    (isZero₂ : ∀ (i j : ι) (hij : i ≤ j) (_ : data.i₃ r pq ≤ i),
      IsZero ((X.H n₀).obj (mk₁ (homOfLE hij))))
    (hn₀ : n₀ = data.deg pq - 1 := by lia) (hn₂ : n₂ = data.deg pq + 1 := by lia) :
    (X.spectralSequence data).HasPageInfinityAt pq where
  exists_hasEdgeEpiAtFrom :=
    ⟨r, X.hasEdgeEpiAtFrom_spectralSequence data r hr pq n₂ hn₂ isZero₁⟩
  exists_hasEdgeMonoAtFrom :=
    ⟨r, X.hasEdgeMonoAtFrom_spectralSequence data r hr pq n₀ hn₀ isZero₂⟩

@[reassoc]
lemma spectralSequence_edgeMonoSteps_compatibility
    (pq : κ) (r r' : ℤ) (hrr' : r ≤ r') (hr : r₀ ≤ r)
    [(X.spectralSequence data).HasEdgeMonoAtFrom pq r]
    (i₀' i₀ i₁ i₂ i₃ i₃' : ι)
    (hi₀' : i₀' = data.i₀ r' pq)
    (hi₀ : i₀ = data.i₀ r pq)
    (hi₁ : i₁ = data.i₁ pq)
    (hi₂ : i₂ = data.i₂ pq)
    (hi₃ : i₃ = data.i₃ r pq)
    (hi₃' : i₃' = data.i₃ r' pq)
    (n₀ n₁ n₂ : ℤ) (hn₁' : n₁ = data.deg pq)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.mapFourδ₄Toδ₃' i₀' i₁ i₂ i₃ i₃' _ _
      (data.le₂₃' r hr pq hi₂ hi₃)
        (data.monotone_i₃' hrr' hr pq hi₃ hi₃') n₀ n₁ n₂ hn₁ hn₂  ≫
      (X.spectralSequencePageXIso data r' (by lia) pq
        i₀' i₁ i₂ i₃' hi₀' hi₁ hi₂ hi₃' n₀ n₁ n₂ hn₁' hn₁ hn₂).inv ≫
      (X.spectralSequence data).edgeMonoSteps pq r r' hrr' =
        X.mapFourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃
          (data.antitone_i₀' hrr' hr pq hi₀ hi₀') _ _ _ n₀ n₁ n₂ hn₁ hn₂  ≫
        (X.spectralSequencePageXIso data r hr pq
          i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁' hn₁ hn₂).inv := by
  obtain ⟨k, hk⟩ := Int.le.dest hrr'
  revert r r' i₀' i₀ i₁ i₂ i₃ i₃'
  induction k with
  | zero =>
    intro r r' hrr'  _ _ i₀' i₀ i₁ i₂ i₃ i₃' hi₀' hi₀ hi₁ hi₂ hi₃ hi₃' h
    obtain rfl : r' = r := by simpa using h.symm
    obtain rfl : i₀' = i₀ := by rw [hi₀, hi₀']
    obtain rfl : i₃' = i₃ := by rw [hi₃, hi₃']
    simp only [SpectralSequence.edgeMonoSteps_eq_id, comp_id]
    rfl
  | succ k hk =>
    intro r r'' hrr'' _ _ i₀'' i₀ i₁ i₂ i₃ i₃'' hi₀'' hi₀ hi₁ hi₂ hi₃ hi₃'' h
    simp only [Nat.cast_succ] at h
    rw [← (X.spectralSequence data).edgeMonoSteps_comp pq r (r + k) r''
        (by lia) (by lia)]
    have := (data.monotone_i₃' (r' := r + k) (by lia) (by lia) pq hi₃ rfl)
    rw [← X.mapFourδ₄Toδ₃'_comp_assoc i₀'' i₁ i₂ i₃ _ i₃'' _ _ _
      (data.monotone_i₃' (r' := r + k) (by lia) (by lia) pq hi₃ rfl)
      (data.monotone_i₃' (by lia) (by lia) pq rfl hi₃'') ..,
      (X.spectralSequence data).edgeMonoSteps_eq_edgeMonoStep pq (r + k) r'' (by lia),
      X.spectralSequence_edgeMonoStep_compatibility_assoc data pq (r + k) r'' (by lia) (by lia)
        i₀'' _ i₁ i₂ _ i₃'' hi₀'' rfl hi₁ hi₂ rfl hi₃'' n₀ n₁ n₂ hn₁',
      ← mapFourδ₁Toδ₀'_mapFourδ₃Toδ₃'_assoc ..,
      hk r (r + k) _ _ _ i₀ i₁ i₂ i₃ _ rfl hi₀ hi₁ hi₂ hi₃ rfl rfl,
      mapFourδ₁Toδ₀'_comp_assoc ..]

@[reassoc]
lemma spectralSequence_edgeEpiSteps_compatibility
    (pq : κ) (r r' : ℤ) (hrr' : r ≤ r') (hr : r₀ ≤ r)
    [(X.spectralSequence data).HasEdgeEpiAtFrom pq r]
    (i₀' i₀ i₁ i₂ i₃ i₃' : ι)
    (hi₀' : i₀' = data.i₀ r' pq)
    (hi₀ : i₀ = data.i₀ r pq)
    (hi₁ : i₁ = data.i₁ pq)
    (hi₂ : i₂ = data.i₂ pq)
    (hi₃ : i₃ = data.i₃ r pq)
    (hi₃' : i₃' = data.i₃ r' pq)
    (n₀ n₁ n₂ : ℤ) (hn₁' : n₁ = data.deg pq)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    (X.spectralSequence data).edgeEpiSteps pq r r' hrr' ≫
      (X.spectralSequencePageXIso data r' (by lia) pq
        i₀' i₁ i₂ i₃' hi₀' hi₁ hi₂ hi₃' n₀ n₁ n₂ hn₁' hn₁ hn₂).hom ≫
        X.mapFourδ₁Toδ₀' i₀' i₀ i₁ i₂ i₃'
          (data.antitone_i₀' hrr' hr pq hi₀ hi₀') _ _ _ n₀ n₁ n₂ hn₁ hn₂ =
      (X.spectralSequencePageXIso data r hr pq
        i₀ i₁ i₂ i₃ hi₀ hi₁ hi₂ hi₃ n₀ n₁ n₂ hn₁' hn₁ hn₂).hom ≫
        X.mapFourδ₄Toδ₃' i₀ i₁ i₂ i₃ i₃' _ _ _
          (data.monotone_i₃' hrr' hr pq hi₃ hi₃') n₀ n₁ n₂ hn₁ hn₂ := by
  obtain ⟨k, hk⟩ := Int.le.dest hrr'
  revert r r' i₀' i₀ i₁ i₂ i₃ i₃'
  induction k with
  | zero =>
    intro r r' hrr' _ _ i₀' i₀ i₁ i₂ i₃ i₃' hi₀' hi₀ hi₁ hi₂ hi₃ hi₃' h
    obtain rfl : r' = r := by simpa using h.symm
    obtain rfl : i₀' = i₀ := by rw [hi₀, hi₀']
    obtain rfl : i₃' = i₃ := by rw [hi₃, hi₃']
    simp only [SpectralSequence.edgeEpiSteps_eq_id, id_comp]
    rfl
  | succ k hk =>
    intro r r'' hrr'' _ _ i₀'' i₀ i₁ i₂ i₃ i₃'' hi₀'' hi₀ hi₁ hi₂ hi₃ hi₃'' h
    simp only [Nat.cast_succ] at h
    rw [← (X.spectralSequence data).edgeEpiSteps_comp pq r (r + k) r''
      (by lia) (by lia),
      ← X.mapFourδ₁Toδ₀'_comp i₀'' _ i₀ i₁ i₂ i₃''
      (data.antitone_i₀' (r := r + k) (by lia) (by lia) pq rfl hi₀'')
      (data.antitone_i₀' (by lia) (by lia) pq hi₀ rfl) _ _ _ n₀ n₁ n₂ hn₁ hn₂, assoc,
      (X.spectralSequence data).edgeEpiSteps_eq_edgeEpiStep pq (r + k) r'' (by lia),
      X.spectralSequence_edgeEpiStep_compatibility_assoc data pq (r + k) r'' (by lia) (by lia)
        i₀'' _ i₁ i₂ _ i₃'' hi₀'' rfl hi₁ hi₂ rfl hi₃'' n₀ n₁ n₂ hn₁' hn₁ hn₂,
      ← mapFourδ₁Toδ₀'_mapFourδ₃Toδ₃' ..,
      reassoc_of% (hk r (r + k) (by lia) (by lia) _ i₀ i₁ i₂ i₃ _ rfl hi₀ hi₁ hi₂ hi₃ rfl rfl),
      X.mapFourδ₄Toδ₃'_comp ..]

variable [OrderBot ι] [OrderTop ι]

/-- If `X` is a spectral object, that `n₀`, `n₁`, `n₂` are consecutive
integers, and `i ≤ j`, this is the object `E^n₁(⊥ ≤ i ≤ j ≤ ⊤)`. -/
@[implicit_reducible]
noncomputable def pageInfinity (n₀ n₁ n₂ : ℤ)
    (i j : ι) (hij : i ≤ j := by grind)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) : C :=
  X.E (homOfLE bot_le) (homOfLE hij) (homOfLE le_top) n₀ n₁ n₂ hn₁ hn₂

section

variable (n₀ n₁ n₂ : ℤ)
  (i₀ i₁ i₂ i₃ : ι)
  (isZero₀ : IsZero ((X.H n₂).obj (mk₁ (homOfLE bot_le : ⊥ ⟶ i₀))))
  (isZero₃ : IsZero ((X.H n₀).obj (mk₁ (homOfLE le_top : i₃ ⟶ ⊤))))

/-- `X.pageInfinity n₀ n₁ n₂ i₁ i₂` identifies to `E^n₁(i₀ ≤ i₁ ≤ i₂ ≤ i₃`)
when `H^{n₁ + 1}(⊥ ⟶ i₀)` and `H^{n₁ - 1}(i₃ ⟶ ⊤)` vanish. -/
noncomputable def pageInfinityIsoE
    (hi₀₁ : i₀ ≤ i₁ := by lia) (hi₁₂ : i₁ ≤ i₂ := by lia) (hi₂₃ : i₂ ≤ i₃ := by lia)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.pageInfinity n₀ n₁ n₂ i₁ i₂ hi₁₂ hn₁ hn₂ ≅
    X.E (homOfLE hi₀₁) (homOfLE hi₁₂) (homOfLE hi₂₃) n₀ n₁ n₂ hn₁ hn₂ :=
  (X.isoMapFourδ₄Toδ₃' ⊥ i₁ i₂ i₃ ⊤ bot_le hi₁₂ hi₂₃ le_top n₀ n₁ n₂ isZero₃ hn₁ hn₂).symm ≪≫
  X.isoMapFourδ₁Toδ₀' ⊥ i₀ i₁ i₂ i₃ bot_le hi₀₁ hi₁₂ hi₂₃ n₀ n₁ n₂ isZero₀ hn₁ hn₂

@[reassoc (attr := simp)]
lemma mapFourδ₁Toδ₀'_pageInfinityIsoE_inv
    (hi₀₁ : i₀ ≤ i₁ := by lia) (hi₁₂ : i₁ ≤ i₂ := by lia) (hi₂₃ : i₂ ≤ i₃ := by lia)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.mapFourδ₁Toδ₀' ⊥ i₀ i₁ i₂ i₃ bot_le hi₀₁ hi₁₂ hi₂₃ n₀ n₁ n₂ hn₁ hn₂ ≫
      (X.pageInfinityIsoE n₀ n₁ n₂ i₀ i₁ i₂ i₃ isZero₀ isZero₃ hi₀₁ hi₁₂ hi₂₃ hn₁ hn₂ ).inv =
    X.mapFourδ₄Toδ₃' ⊥ i₁ i₂ i₃ ⊤ bot_le hi₁₂ hi₂₃ le_top n₀ n₁ n₂ hn₁ hn₂ := by
  simp [pageInfinityIsoE]

@[reassoc (attr := simp)]
lemma mapFourδ₄Toδ₃'_pageInfinityIsoE_inv
    (hi₀₁ : i₀ ≤ i₁ := by lia) (hi₁₂ : i₁ ≤ i₂ := by lia) (hi₂₃ : i₂ ≤ i₃ := by lia)
    (hn₁ : n₀ + 1 = n₁ := by lia) (hn₂ : n₁ + 1 = n₂ := by lia) :
    X.mapFourδ₄Toδ₃' ⊥ i₁ i₂ i₃ ⊤ bot_le hi₁₂ hi₂₃ le_top n₀ n₁ n₂ hn₁ hn₂ ≫
    (X.pageInfinityIsoE n₀ n₁ n₂ i₀ i₁ i₂ i₃ isZero₀ isZero₃ hi₀₁ hi₁₂ hi₂₃ hn₁ hn₂).hom =
    X.mapFourδ₁Toδ₀' ⊥ i₀ i₁ i₂ i₃ bot_le hi₀₁ hi₁₂ hi₂₃ n₀ n₁ n₂ hn₁ hn₂ := by
  simp [pageInfinityIsoE]

end

end SpectralObject

end Abelian

end CategoryTheory
