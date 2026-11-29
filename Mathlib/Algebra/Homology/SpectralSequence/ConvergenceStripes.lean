/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.Algebra.Homology.ShortComplex.ShortExact
public import Mathlib.Algebra.Homology.SpectralSequence.PageInfinity
public import Mathlib.CategoryTheory.Filtration.Convergence
public import Mathlib.Order.Preorder.Finite
public import Mathlib.Order.SuccPred.Fin
public import Mathlib.Order.SuccPred.Int

/-!
# Convergence of spectral sequences

-/

@[expose] public section

namespace CategoryTheory

open Category Limits Preadditive ZeroObject

variable {C : Type*} [Category* C] [Abelian C]
  {ι : Type*} {c : ℤ → ComplexShape ι} {r₀ : ℤ}

namespace SpectralSequence

variable {σ : Type*} {α : σ → Type*}
  [∀ n, LinearOrder (α n)]

variable (ι α) in
structure ConvergenceStripes where
  stripe : ι → σ
  position (n : σ) (i : α n) (hi : ¬ IsMin i) : ι
  stripe_position (n : σ) (i : α n) (hi : ¬ IsMin i) : stripe (position n i hi) = n := by grind

attribute [simp] ConvergenceStripes.stripe_position

@[simps, implicit_reducible]
def cohomologicalStripes :
    ConvergenceStripes (ℤ × ℤ) (fun (_ : ℤ) ↦ ℤ) where
  stripe pq := pq.1 + pq.2
  position n i _ := ⟨n + 1 - i, i - 1⟩

@[simps, implicit_reducible]
def cohomomologicalStripesFin (l : ℕ) :
    ConvergenceStripes (ℤ × Fin l) (fun (_ : ℤ) ↦ Fin (l + 1)) where
  stripe pq := pq.1 + pq.2.val
  position n i hi := --⟨n - i.val, i⟩
    ⟨n + 1 - i.val, i.pred (by simpa using! hi)⟩

@[simps, implicit_reducible]
def cohomologicalStripesNat :
    ConvergenceStripes (ℕ × ℕ) (fun (n : ℕ) ↦ Fin (n + 2)) where
  stripe pq := pq.1 + pq.2
  position n i hi := ⟨n + 1 - i.val, (i.pred (by simpa using! hi)).val⟩

section

variable (E E' E'' : SpectralSequence C c r₀) (s : ConvergenceStripes ι α)
  [∀ n, PredOrder (α n)]

-- how strongly it converges is a property of the filtered object `F`
structure VeryWeaklyConvergesToInDegree (n : σ) (F : FilteredObject C (α n)) where
  hasPageInfinityAt (pq : ι) (_ : s.stripe pq = n) : E.HasPageInfinityAt pq
  grIso (i : α n) (pq : ι) (hi : ¬ IsMin i) (hpq : s.position n i hi = pq) :
    F.gr i ≅ E.pageInfinity pq

namespace VeryWeaklyConvergesToInDegree

variable {E E' E'' s} {n : σ} {F F' F'' : FilteredObject C (α n)}
    (h : E.VeryWeaklyConvergesToInDegree s n F)
    (h' : E'.VeryWeaklyConvergesToInDegree s n F')
    (h'' : E''.VeryWeaklyConvergesToInDegree s n F'')

noncomputable def π (i : α n) (pq : ι) (hi : ¬ IsMin i) (hpq : s.position n i hi = pq) :
    F.filtration.obj i ⟶ E.pageInfinity pq :=
  F.πGr i ≫ (h.grIso i pq hi hpq).hom

instance (i : α n) (pq : ι) (hi : ¬ IsMin i) (hpq : s.position n i hi = pq) :
    Epi (h.π i pq hi hpq) := by
  dsimp [π]
  infer_instance

@[reassoc]
lemma map_π_eq_zero (i j : α n) (pq : ι) (hij : i < j)
    (hpq : s.position n j (not_isMin_of_lt hij) = pq) :
    F.filtration.diagram.map (homOfLE hij.le) ≫
      h.π j pq (not_isMin_of_lt hij) hpq = 0 := by
  simp [π, dsimp% F.map_πGr_eq_zero_assoc i j (Order.le_pred_of_lt hij)]

@[simps, implicit_reducible]
noncomputable def shortComplex (i j : α n) (pq : ι) (hij : i < j)
    (hpq : s.position n j (not_isMin_of_lt hij) = pq) :
    ShortComplex C :=
  ShortComplex.mk _ _ (h.map_π_eq_zero i j pq hij hpq)

noncomputable def shortComplexIso (i j : α n) (pq : ι) (hij : i < j)
    (hpq : s.position n j (not_isMin_of_lt hij) = pq) :
    h.shortComplex i j pq hij hpq ≅ F.shortComplexGr i j (Order.le_pred_of_lt hij) :=
  ShortComplex.isoMk (Iso.refl _) (Iso.refl _) (h.grIso j pq (not_isMin_of_lt hij) hpq).symm
    (by simp) (by simp [π])

instance (i j : α n) (pq : ι) (hij : i < j)
    (hpq : s.position n j (not_isMin_of_lt hij) = pq) :
    Mono (h.shortComplex i j pq hij hpq).f := by
  dsimp
  infer_instance

instance (i j : α n) (pq : ι) (hij : i < j)
    (hpq : s.position n j (not_isMin_of_lt hij) = pq) :
    Epi (h.shortComplex i j pq hij hpq).g := by
  dsimp
  infer_instance

lemma shortExact_shortComplex (i j : α n) (pq : ι) (hj : ¬ IsMin j) (hij : Order.pred j = i)
    (hpq : s.position n j hj = pq) :
  (h.shortComplex i j pq
    (by simpa only [hij] using Order.pred_lt_iff_not_isMin.mpr hj) hpq).ShortExact := by
  subst hij
  rw [ShortComplex.shortExact_iff_of_iso (h.shortComplexIso (Order.pred j) j pq
    (Order.pred_lt_iff_not_isMin.mpr hj) hpq)]
  exact FilteredObject.shortExact_shortComplexGr F _ j rfl

include h in
lemma isZero_of_isZero_pageInfinity [IsPredArchimedean (α n)] [F.IsStronglyConvergent]
    (hφ : ∀ (pq : ι), s.stripe pq = n → IsZero (E.pageInfinity pq)) :
    IsZero F :=
  F.isZero_of_isZero_gr
    (fun j hj ↦ (hφ _ (by simp)).of_iso (h.grIso j _ hj rfl))

section

structure IsHom (f : E ⟶ E') (g : F ⟶ F') : Prop where
  comm_grIso_hom (i : α n) (pq : ι) (hi : ¬ IsMin i) (hpq : s.position n i hi = pq) :
    g.mapGr i ≫ (h'.grIso i pq hi hpq).hom =
      (h.grIso i pq hi hpq).hom ≫ f.mapPageInfinity pq := by cat_disch

namespace IsHom

attribute [reassoc] comm_grIso_hom

lemma id : IsHom h h (𝟙 _) (𝟙 _) where

lemma comp {f : E ⟶ E'} {g : F ⟶ F'} (φ : IsHom h h' f g)
    {f' : E' ⟶ E''} {g' : F' ⟶ F''} (ψ : IsHom h' h'' f' g') :
    IsHom h h'' (f ≫ f') (g ≫ g') where
  comm_grIso_hom i pq hi hpq := by
    have := h'.hasPageInfinityAt pq (by aesop)
    simp only [Functor.map_comp, Category.assoc,
      ψ.comm_grIso_hom, φ.comm_grIso_hom_assoc,
      Hom.mapPageInfinity_comp]

section

variable {h h'} {f : E ⟶ E'} {g : F ⟶ F'} (φ : IsHom h h' f g)
  [IsPredArchimedean (α n)] [F.IsStronglyConvergent] [F'.IsStronglyConvergent]

@[simps!, implicit_reducible]
noncomputable def mapGrArrowIso
    (i : α n) (pq : ι) (hi : ¬ IsMin i) (hpq : s.position n i hi = pq) :
    Arrow.mk (g.mapGr i) ≅ Arrow.mk (f.mapPageInfinity pq) :=
  Arrow.isoMk (h.grIso i pq hi hpq) (h'.grIso i pq hi hpq)
    (φ.comm_grIso_hom i pq hi hpq).symm

variable (hφ : ∀ (pq : ι), s.stripe pq = n → IsIso (f.mapPageInfinity pq))

include φ hφ in
lemma isIso_mapGr (i : α n) : IsIso (g.mapGr i) := by
  wlog hi : ¬ IsMin i
  · exact g.isIso_mapGr_of_isMin i (by simpa only [not_not] using hi)
  exact ((MorphismProperty.isomorphisms _).arrow_mk_iso_iff
    (φ.mapGrArrowIso i _ hi rfl)).2 (hφ _ (by simp))

include φ hφ in
lemma isIso_of_isIso_mapPageInfinity : IsIso g :=
  g.isIso_of_isIso_mapGr (fun _ _ ↦ φ.isIso_mapGr hφ _)

end

end IsHom

end

end VeryWeaklyConvergesToInDegree

end

#exit

namespace Hom

variable (φ : Hom h h' f)

lemma isIso_hom_hom_of_isIso_natTrans (hφ : IsIso φ.hom.natTrans := by infer_instance) :
    IsIso φ.hom.hom := by
  obtain ⟨j, _⟩ := h.exists_isIso
  obtain ⟨j', _⟩ := h'.exists_isIso
  have : Mono φ.hom.hom := by
    rw [← mono_comp_iff_of_isIso (h.filtration.ι.app j), ← φ.hom.comm j]
    infer_instance
  have := epi_of_epi_fac (φ.hom.comm j').symm
  apply Balanced.isIso_of_mono_of_epi

variable (hφ : ∀ (pq : ι), s.stripe pq = n → IsIso (f.mapPageInfinity pq))

lemma isIso_natTrans_of_isIso_mapPageInfinity :
    IsIso φ.hom := by
  sorry

end

/-structure ConvergenceStripes where
  pred (n : σ) (i : α n) : WithBot (α n)
  pred_lt n (i : α n) : pred n i < WithBot.some i := by aesop
  stripe : ι → σ
  position (n : σ) (i : α n) : ι
  stripe_position (n : σ) (i : α n) : stripe (position n i) = n := by grind
  discrete (n : σ) (i j : α n) (h₁ : pred n i < WithBot.some j) : i ≤ j
  finite_icc' (n : σ) (i j : α n) (hij : i ≤ j) : (Set.Icc i j).Finite

variable {α}

@[simps, implicit_reducible]
def cohomologicalStripes :
    ConvergenceStripes (ℤ × ℤ) (fun (_ : ℤ) ↦ ℤ) where
  stripe pq := pq.1 + pq.2
  position n i := ⟨n + 1 - i, i - 1⟩
  pred n i := WithBot.some (i - 1)
  discrete n (i j : ℤ) h := by simp at h; lia
  finite_icc' _ i j hij := by
    obtain ⟨d, rfl⟩ := Int.le.dest hij
    refine Finite.of_surjective
      (fun (k : Fin (d + 1)) ↦ ⟨i + k, ⟨by lia, by have := k.is_lt; lia⟩⟩)
      (fun ⟨x, h₁, h₂⟩ ↦ ?_)
    obtain ⟨k, rfl⟩ := Int.le.dest h₁
    exact ⟨⟨k, by lia⟩, rfl⟩

@[simps, implicit_reducible]
def cohomomologicalStripesFin (l : ℕ) :
    ConvergenceStripes (ℤ × Fin l) (fun (_ : ℤ) ↦ Fin l) where
  stripe pq := pq.1 + pq.2.val
  pred _ j := match j with
    | ⟨0, _⟩   => ⊥
    | ⟨j + 1, _⟩ => WithBot.some ⟨j, by lia⟩
  pred_lt n := by rintro ⟨_ | _⟩ <;> simp
  position n i := ⟨n - i.val, i⟩
  discrete := by rintro n _ ⟨_, _⟩ _; aesop
  finite_icc' _ _ _ _ := .of_injective Subtype.val (fun _ _ _ ↦ by grind)

@[simps, implicit_reducible]
def cohomologicalStripesNat :
    ConvergenceStripes (ℕ × ℕ) (fun (n : ℕ) ↦ Fin (n + 1)) where
  stripe pq := pq.1 + pq.2
  pred n i := match i with
    | 0 => ⊥
    | ⟨j + 1, _⟩ => WithBot.some ⟨j, by omega⟩
  pred_lt n i := by obtain ⟨_ | _, _⟩ := i <;> aesop
  position n i := ⟨n - i.val, i.val⟩
  discrete := by rintro n ⟨_ | _, _⟩ ⟨_, _⟩ _ <;> aesop
  finite_icc' n i j hij := Set.toFinite _

variable {ι}

namespace ConvergenceStripes

variable (s : ConvergenceStripes ι α)

attribute [simp] stripe_position

lemma stripe_eq (n : σ) (i : α n) (pq : ι) (hpq : s.position n i = pq) :
    s.stripe pq = n := by
  simp [← hpq]

include s in
lemma finite_icc (n : σ) (i j : α n) : (Set.Icc i j).Finite := by
  by_cases hij : i ≤ j
  · exact s.finite_icc' n i j hij
  · simp [Set.Icc_eq_empty hij]

lemma pred_le (n : σ) (i : α n) : s.pred n i ≤ WithBot.some i :=
  (s.pred_lt n i).le

lemma pred_monotone (n : σ) : Monotone (s.pred n) := by
  intro i j hij
  obtain _ | rfl := hij.lt_or_eq
  · by_contra!
    by_cases hi : ∃ (k : α n), k = s.pred n i
    · obtain ⟨k, hk⟩ := hi
      have hj := s.discrete n j k (by grind)
      have hk' := s.pred_lt n i
      rw [← WithBot.coe_le_coe] at hij hj
      grind
    · rw [← WithBot.ne_bot_iff_exists, ne_eq, not_not] at hi
      simp [hi] at this
  · rfl

end ConvergenceStripes

section

variable (E : SpectralSequence C c r₀) (s : ConvergenceStripes ι α)

structure VeryStronglyConvergesToInDegree (n : σ) (X : C) where
  hasPageInfinityAt (pq : ι) (_ : s.stripe pq = n) : E.HasPageInfinityAt pq
  filtration : Filtration X (WithBot (α n))
  exists_isZero : ∃ (j : α n), IsZero (filtration.obj (s.pred n j))
  exists_isIso : ∃ (j : α n), IsIso (filtration.ι.app j)
  π (i : α n) (pq : ι) (hpq : s.position n i = pq) : filtration.obj i ⟶ E.pageInfinity pq
  epi_π (i : α n) (pq : ι) (hpq : s.position n i = pq) : Epi (π i pq hpq)
  comp_π (i : WithBot (α n)) (j : α n) (hij : s.pred n j = i) (pq : ι)
      (hpq : s.position n j = pq) :
    filtration.diagram.map (homOfLE (show i ≤ j by simpa [hij] using s.pred_le n j)) ≫
      (π j pq hpq) = 0
  exact_π (i : WithBot (α n)) (j : α n) (hij : s.pred n j = i) (pq : ι)
      (hpq : s.position n j = pq) :
    (ShortComplex.mk _ _ (comp_π i j hij pq hpq)).Exact

abbrev VeryStronglyConvergesTo (X : σ → C) :=
  ∀ (n : σ), E.VeryStronglyConvergesToInDegree s n (X n)

namespace VeryStronglyConvergesToInDegree

variable {E s} {n : σ} {X : C}
  (h : E.VeryStronglyConvergesToInDegree s n X)

abbrev filteredObject : FilteredObject C (WithBot (α n)) where
  X := X
  filtration := h.filtration

end VeryStronglyConvergesToInDegree

end

namespace VeryStronglyConvergesToInDegree

variable {E E' E'' : SpectralSequence C c r₀} {s : ConvergenceStripes ι α} {n : σ}
  {X X' X'' : C} {h : E.VeryStronglyConvergesToInDegree s n X}
  {h' : E'.VeryStronglyConvergesToInDegree s n X'}
  {h'' : E''.VeryStronglyConvergesToInDegree s n X''}
  {f : E ⟶ E'}

variable (h h' f) in
structure Hom where
  hom : h.filteredObject ⟶ h'.filteredObject
  commπ (i : α n) (pq : ι) (hpq : s.position n i = pq) :
    dsimp% h.π i pq hpq ≫ f.mapPageInfinity pq =
      hom.natTrans.app i ≫ h'.π i pq hpq := by cat_disch

namespace Hom

attribute [reassoc] commπ

@[simps]
def ofEq (φ : Hom h h' f) (g : E ⟶ E') (hg : f = g) : Hom h h' g where
  hom := φ.hom
  commπ i pq hpq := by simp [← hg, φ.commπ]

@[simps]
noncomputable def id : Hom h h (𝟙 E) where
  hom := 𝟙 _

def comp {g : E' ⟶ E''} (φ : Hom h h' f) (ψ : Hom h' h'' g) :
    Hom h h'' (f ≫ g) where
  hom := φ.hom ≫ ψ.hom
  commπ i pq hpq := by
    have := h'.hasPageInfinityAt pq (by simp [← hpq])
    simp [φ.commπ_assoc i, ψ.commπ]

variable (φ : Hom h h' f)

lemma isIso_hom_hom_of_isIso_natTrans (hφ : IsIso φ.hom.natTrans := by infer_instance) :
    IsIso φ.hom.hom := by
  obtain ⟨j, _⟩ := h.exists_isIso
  obtain ⟨j', _⟩ := h'.exists_isIso
  have : Mono φ.hom.hom := by
    rw [← mono_comp_iff_of_isIso (h.filtration.ι.app j), ← φ.hom.comm j]
    infer_instance
  have := epi_of_epi_fac (φ.hom.comm j').symm
  apply Balanced.isIso_of_mono_of_epi

variable (hφ : ∀ (pq : ι), s.stripe pq = n → IsIso (f.mapPageInfinity pq))

lemma isIso_natTrans_of_isIso_mapPageInfinity :
    IsIso φ.hom := by
  sorry

end Hom

end VeryStronglyConvergesToInDegree-/

end SpectralSequence

end CategoryTheory
