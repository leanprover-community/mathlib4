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
/-- In order to formalize the convergence of spectral sequences, we subdivide the
indices `ι` of the objects in pages into "stripes". These stripes are indexed by
a type `σ` (field `stripe : ι → σ`). To each stripe `n : σ` is attached a type `α n`
(which we shall assume is linearly ordered with a predecessor function), and we
assume that for each `n : σ`, we have `position` which maps a non-minimal element
in `α n` to an element in `ι` which belongs to the `n`th stripe.
See `SpectralSequence.cohomologicalStripes` for an example. -/
structure ConvergenceStripes where
  /-- the index of the stripe where objects in a page of a spectral sequence belong -/
  stripe : ι → σ
  /-- the position on the page of the `i`th term on the `n`th stripe, when
  `i` is non-minimal element of `α n` -/
  position (n : σ) (i : α n) (hi : ¬ IsMin i) : ι
  stripe_position (n : σ) (i : α n) (hi : ¬ IsMin i) : stripe (position n i hi) = n := by grind

attribute [simp] ConvergenceStripes.stripe_position

/-- The convergence stripes for cohomogical spectral sequences when the objects of
pages are indexed by `ℤ × ℤ`. -/
@[simps, implicit_reducible]
def cohomologicalStripes :
    ConvergenceStripes (ℤ × ℤ) (fun (_ : ℤ) ↦ ℤ) where
  stripe pq := pq.1 + pq.2
  position n i _ := ⟨n + 1 - i, i - 1⟩

/-- The convergence stripes for cohomogical spectral sequences when the objects of
pages are indexed by `ℤ × Fin l`. -/
@[simps, implicit_reducible]
def cohomomologicalStripesFin (l : ℕ) :
    ConvergenceStripes (ℤ × Fin l) (fun (_ : ℤ) ↦ Fin (l + 1)) where
  stripe pq := pq.1 + pq.2.val
  position n i hi := ⟨n + 1 - i.val, i.pred (by simpa using! hi)⟩

/-- The convergence stripes for cohomogical spectral sequences when the objects of
pages are indexed by `ℕ × ℕ`. -/
@[simps, implicit_reducible]
def cohomologicalStripesNat :
    ConvergenceStripes (ℕ × ℕ) (fun (n : ℕ) ↦ Fin (n + 2)) where
  stripe pq := pq.1 + pq.2
  position n i hi := ⟨n + 1 - i.val, (i.pred (by simpa using! hi)).val⟩

section

variable (E E' E'' : SpectralSequence C c r₀) (s : ConvergenceStripes ι α)
  [∀ n, PredOrder (α n)]

/-- If `E` is a spectral sequence, `n` is a stripe and `F` is a filtered
object indexed by `α n`, this structure contains que assumption that the
infinity page of `E` is defined on the `n`th stripe and that it identifies
to the graded pieces of the filtered object `F`. An additional assumption
must be put on the filtered object `F` in order to express that `E`
converges to `F` on the `n`th stripe, see `Filtration.IsWeaklyConvergent`,
`Filtration.IsConvergent`, `Filtration.IsStronglyConvergent` or
`Filtration.IsBounded`. -/
structure VeryWeaklyConvergesToOnStripe (n : σ) (F : FilteredObject C (α n)) where
  hasPageInfinityAt (pq : ι) (_ : s.stripe pq = n) : E.HasPageInfinityAt pq
  /-- the isomorphism between the graded pieces of the filtered object and
  the infinity page of the spectral sequence -/
  grIso (i : α n) (pq : ι) (hi : ¬ IsMin i) (hpq : s.position n i hi = pq) :
    F.gr i ≅ E.pageInfinity pq

namespace VeryWeaklyConvergesToOnStripe

variable {E E' E'' s} {n : σ} {F F' F'' : FilteredObject C (α n)}
    (h : E.VeryWeaklyConvergesToOnStripe s n F)
    (h' : E'.VeryWeaklyConvergesToOnStripe s n F')
    (h'' : E''.VeryWeaklyConvergesToOnStripe s n F'')

/-- When a spectral sequence converges (very weakly), this is the epimorphism
`F.filtration.obj i ⟶ E.pageInfinity pq` when `i : α n` is not a minimal element
and `pq` is such that `s.position n i _ = pq`. -/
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
  simp [π, F.map_πGr_eq_zero_assoc i j (Order.le_pred_of_lt hij)]

/-- When a spectral sequence `E` very weakly converges to a filtered object `F`,
this short complex `F.filtration.obj i ⟶ F.filtration.obj j ⟶ E.pageInfinity pq`
when `i < j` and `s.position n j _ = pq`. -/
@[simps, implicit_reducible]
noncomputable def shortComplex (i j : α n) (pq : ι) (hij : i < j)
    (hpq : s.position n j (not_isMin_of_lt hij) = pq) :
    ShortComplex C :=
  ShortComplex.mk _ _ (h.map_π_eq_zero i j pq hij hpq)

/-- When a spectral sequence `E` very weakly converges to a filtered object `F`,
`i < j` and `s.position n j _ = pq`. this is the isomorphism between the
short complex `F.filtration.obj i ⟶ F.filtration.obj j ⟶ E.pageInfinity pq`
and `F.filtration.obj i ⟶ F.filtration.obj j ⟶ F.gr j`. -/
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
  F.isZero_of_isZero_gr (fun j hj ↦ (hφ _ (by simp)).of_iso (h.grIso j _ hj rfl))

section

/-- When two spectral sequences `E` and `E'` very weakly converges to filtered
objects `F` and `F'`, this is the property which expresses a compatibility
between a morphism of spectral sequences `E ⟶ E'` and a morphism of
filtered objects `F ⟶ F'`. -/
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
    simp [ψ.comm_grIso_hom, φ.comm_grIso_hom_assoc]

section

variable {h h'} {f : E ⟶ E'} {g : F ⟶ F'} (φ : IsHom h h' f g)
  [IsPredArchimedean (α n)] [F.IsStronglyConvergent] [F'.IsStronglyConvergent]

/-- When a morphism `f` between two very weakly convergent spectral sequences is
compatible with a morphism `g` of filtered objects, this is the induces morphism
of arrows between the morphism induces by `g` on the graded pieces and the morphism
induces by `f` on the infinity page. -/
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

end VeryWeaklyConvergesToOnStripe

end

end SpectralSequence

end CategoryTheory
