/-
Copyright (c) 2022 Andrew Yang. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Andrew Yang
-/
module

public import Mathlib.CategoryTheory.Comma.Arrow
public import Mathlib.Order.CompleteBooleanAlgebra

/-!
# Properties of morphisms

We provide the basic framework for talking about properties of morphisms.
The following meta-property is defined

* `RespectsLeft P Q`: `P` respects the property `Q` on the left if `P f → P (i ≫ f)` where
  `i` satisfies `Q`.
* `RespectsRight P Q`: `P` respects the property `Q` on the right if `P f → P (f ≫ i)` where
  `i` satisfies `Q`.
* `Respects`: `P` respects `Q` if `P` respects `Q` both on the left and on the right.
-/

@[expose] public section

universe w v v' u u'

open CategoryTheory Opposite

noncomputable section

namespace CategoryTheory

/-- A `MorphismProperty C` is a class of morphisms between objects in `C`. -/
def MorphismProperty (C : Type u) [CategoryStruct.{v} C] :=
  ∀ ⦃X Y : C⦄ (_ : X ⟶ Y), Prop

namespace MorphismProperty

section

variable (C : Type u) [CategoryStruct.{v} C]

instance : CompleteBooleanAlgebra (MorphismProperty C) where
  le P₁ P₂ := ∀ ⦃X Y : C⦄ (f : X ⟶ Y), P₁ f → P₂ f
  __ := (inferInstance : CompleteBooleanAlgebra (∀ ⦃X Y : C⦄ (_ : X ⟶ Y), Prop))

lemma le_def {P Q : MorphismProperty C} :
    P ≤ Q ↔ ∀ {X Y : C} (f : X ⟶ Y), P f → Q f := Iff.rfl

instance : Inhabited (MorphismProperty C) :=
  ⟨⊤⟩

lemma top_eq : (⊤ : MorphismProperty C) = fun _ _ _ => True := rfl

variable {C}

@[ext]
lemma ext (W W' : MorphismProperty C) (h : ∀ ⦃X Y : C⦄ (f : X ⟶ Y), W f ↔ W' f) :
    W = W' := by
  funext X Y f
  rw [h]

@[simp]
lemma top_apply {X Y : C} (f : X ⟶ Y) : (⊤ : MorphismProperty C) f := by
  simp [top_eq]

lemma of_eq_top {P : MorphismProperty C} (h : P = ⊤) {X Y : C} (f : X ⟶ Y) : P f := by
  simp [h]

@[simp]
lemma sup_iff (W W' : MorphismProperty C) {X Y : C} (f : X ⟶ Y) : (W ⊔ W') f ↔ W f ∨ W' f :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma sSup_iff (S : Set (MorphismProperty C)) {X Y : C} (f : X ⟶ Y) :
    sSup S f ↔ ∃ W ∈ S, W f := by
  simp +instances [MorphismProperty]

@[simp]
lemma iSup_iff {ι : Sort*} (W : ι → MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    iSup W f ↔ ∃ i, W i f := by
  simp [← sSup_range]

@[simp]
lemma inf_iff (W W' : MorphismProperty C) {X Y : C} (f : X ⟶ Y) : (W ⊓ W') f ↔ W f ∧ W' f :=
  Iff.rfl

set_option backward.isDefEq.respectTransparency.types false in
@[simp]
lemma sInf_iff (S : Set (MorphismProperty C)) {X Y : C} (f : X ⟶ Y) :
    sInf S f ↔ ∀ W ∈ S, W f := by
  simp +instances [MorphismProperty]

@[simp]
lemma iInf_iff {ι : Type*} (W : ι → MorphismProperty C) {X Y : C} (f : X ⟶ Y) :
    iInf W f ↔ ∀ i, W i f := by
  simp [← sInf_range]

/-- The morphism property in `Cᵒᵖ` associated to a morphism property in `C` -/
@[simp, implicit_reducible]
def op (P : MorphismProperty C) : MorphismProperty Cᵒᵖ := fun _ _ f => P f.unop

/-- The morphism property in `C` associated to a morphism property in `Cᵒᵖ` -/
@[simp, implicit_reducible]
def unop (P : MorphismProperty Cᵒᵖ) : MorphismProperty C := fun _ _ f => P f.op

theorem unop_op (P : MorphismProperty C) : P.op.unop = P :=
  rfl

theorem op_unop (P : MorphismProperty Cᵒᵖ) : P.unop.op = P :=
  rfl

end

section

variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D] {E : Type*} [Category* E]

/-- The inverse image of a `MorphismProperty D` by a functor `C ⥤ D` -/
def inverseImage (P : MorphismProperty D) (F : C ⥤ D) : MorphismProperty C := fun _ _ f =>
  P (F.map f)

@[simp]
lemma inverseImage_iff (P : MorphismProperty D) (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) :
    P.inverseImage F f ↔ P (F.map f) := by rfl

@[simp]
lemma op_inverseImage (P : MorphismProperty D) (F : C ⥤ D) :
    (P.inverseImage F).op = P.op.inverseImage F.op := rfl

@[gcongr]
lemma monotone_inverseImage (F : C ⥤ D) :
    Monotone (fun P : MorphismProperty D ↦ P.inverseImage F) :=
  fun _ _ h _ _ _ hf ↦ h _ hf

@[simp]
lemma inverseImage_id (P : MorphismProperty C) : P.inverseImage (𝟭 C) = P :=
  rfl

@[simp]
lemma inverseImage_inverseImage (P : MorphismProperty E) (F : C ⥤ D) (G : D ⥤ E) :
    (P.inverseImage G).inverseImage F = P.inverseImage (F ⋙ G) :=
  rfl

/-- The (strict) image of a `MorphismProperty C` by a functor `C ⥤ D` -/
inductive strictMap (P : MorphismProperty C) (F : C ⥤ D) : MorphismProperty D where
  | map {X Y : C} {f : X ⟶ Y} (hf : P f) : strictMap _ _ (F.map f)

lemma map_mem_strictMap (P : MorphismProperty C) (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) (hf : P f) :
    (P.strictMap F) (F.map f) := ⟨hf⟩

@[gcongr]
lemma monotone_strictMap (F : C ⥤ D) : Monotone (fun P : MorphismProperty C ↦ P.strictMap F) :=
  fun _ _ h _ _ _ ⟨hf⟩ ↦ ⟨h _ hf⟩

@[simp]
lemma strictMap_id (P : MorphismProperty C) :
    P.strictMap (𝟭 C) = P := by
  ext
  exact ⟨fun ⟨h⟩ ↦ h, fun h ↦ ⟨h⟩⟩

@[simp]
lemma strictMap_strictMap (P : MorphismProperty C) (F : C ⥤ D) (G : D ⥤ E) :
    (P.strictMap F).strictMap G = P.strictMap (F ⋙ G) := by
  ext
  exact ⟨fun ⟨⟨h⟩⟩ ↦ ⟨h⟩, fun ⟨h⟩ ↦ ⟨⟨h⟩⟩⟩

@[simp]
lemma strictMap_le_iff_le_inverseImage (F : C ⥤ D) (P : MorphismProperty C)
    (P' : MorphismProperty D) : P.strictMap F ≤ P' ↔ P ≤ P'.inverseImage F :=
  ⟨fun h _ _ _ hf ↦ h _ ⟨hf⟩, fun h _ _ _ ⟨hf⟩ ↦ h _ hf⟩

lemma gc_strictMap (F : C ⥤ D) : GaloisConnection (strictMap · F) (inverseImage · F) :=
  strictMap_le_iff_le_inverseImage F

lemma le_inverseImage_strictMap (P : MorphismProperty C) (F : C ⥤ D) :
    P ≤ (P.strictMap F).inverseImage F :=
  (gc_strictMap F).le_u_l P

lemma strictMap_inverseImage_le (P : MorphismProperty D) (F : C ⥤ D) :
    (P.inverseImage F).strictMap F ≤ P :=
  (gc_strictMap F).l_u_le P

@[simp]
lemma strictMap_inverseImage_strictMap (P : MorphismProperty C) (F : C ⥤ D) :
    ((P.strictMap F).inverseImage F).strictMap F = P.strictMap F :=
  (gc_strictMap F).l_u_l_eq_l P

@[simp]
lemma inverseImage_strictMap_inverseImage (P : MorphismProperty D) (F : C ⥤ D) :
    ((P.inverseImage F).strictMap F).inverseImage F = P.inverseImage F :=
  (gc_strictMap F).u_l_u_eq_u P

@[simp]
lemma strictMap_bot (F : C ⥤ D) :
    strictMap ⊥ F = ⊥ :=
  (gc_strictMap F).l_bot

@[simp]
lemma inverseImage_strictMap_top (F : C ⥤ D) :
    (strictMap ⊤ F).inverseImage F = ⊤ :=
  (gc_strictMap F).u_l_top

@[simp]
lemma inverseImage_bot (F : C ⥤ D) :
    inverseImage ⊥ F = ⊥ :=
  rfl

@[simp]
lemma inverseImage_top (F : C ⥤ D) :
    inverseImage ⊤ F = ⊤ :=
  rfl

@[simp]
lemma strictMap_sup (F : C ⥤ D) (P P' : MorphismProperty C) :
    (P ⊔ P').strictMap F = P.strictMap F ⊔ P'.strictMap F :=
  (gc_strictMap F).l_sup

@[simp]
lemma strictMap_iSup (F : C ⥤ D) {ι : Type*} (P : ι → MorphismProperty C) :
    (⨆ i, P i).strictMap F = ⨆ i, (P i).strictMap F :=
  (gc_strictMap F).l_iSup

@[simp]
lemma strictMap_sSup (F : C ⥤ D) (P : Set (MorphismProperty C)) :
    (sSup P).strictMap F = ⨆ P' ∈ P, P'.strictMap F :=
  (gc_strictMap F).l_sSup

@[simp]
lemma inverseImage_inf (F : C ⥤ D) (P P' : MorphismProperty D) :
    (P ⊓ P').inverseImage F = P.inverseImage F ⊓ P'.inverseImage F :=
  (gc_strictMap F).u_inf

@[simp]
lemma inverseImage_iInf (F : C ⥤ D) {ι : Type*} (P : ι → MorphismProperty D) :
    (⨅ i, P i).inverseImage F = ⨅ i, (P i).inverseImage F :=
  (gc_strictMap F).u_iInf

@[simp]
lemma inverseImage_sInf (F : C ⥤ D) (P : Set (MorphismProperty D)) :
    (sInf P).inverseImage F = ⨅ P' ∈ P, P'.inverseImage F :=
  (gc_strictMap F).u_sInf

@[simp]
lemma inverseImage_sup (F : C ⥤ D) (P P' : MorphismProperty D) :
    (P ⊔ P').inverseImage F = P.inverseImage F ⊔ P'.inverseImage F :=
  rfl

@[simp]
lemma inverseImage_iSup (F : C ⥤ D) {ι : Type*} (P : ι → MorphismProperty D) :
    (⨆ i, P i).inverseImage F = ⨆ i, (P i).inverseImage F := by
  ext; simp

@[simp]
lemma inverseImage_sSup (F : C ⥤ D) (P : Set (MorphismProperty D)) :
    (sSup P).inverseImage F = ⨆ P' ∈ P, P'.inverseImage F := by
  ext; simp

/-- The image (up to isomorphisms) of a `MorphismProperty C` by a functor `C ⥤ D` -/
def map (P : MorphismProperty C) (F : C ⥤ D) : MorphismProperty D := fun _ _ f =>
  ∃ (X' Y' : C) (f' : X' ⟶ Y') (_ : P f'), Nonempty (Arrow.mk (F.map f') ≅ Arrow.mk f)

lemma map_mem_map (P : MorphismProperty C) (F : C ⥤ D) {X Y : C} (f : X ⟶ Y) (hf : P f) :
    (P.map F) (F.map f) := ⟨X, Y, f, hf, ⟨Iso.refl _⟩⟩

@[gcongr]
lemma monotone_map (F : C ⥤ D) :
    Monotone (map · F) := by
  intro P Q h X Y f ⟨X', Y', f', hf', ⟨e⟩⟩
  exact ⟨X', Y', f', h _ hf', ⟨e⟩⟩

@[simp]
lemma map_top_eq_top_of_essSurj_of_full (F : C ⥤ D) [F.EssSurj] [F.Full] :
    (⊤ : MorphismProperty C).map F = ⊤ := by
  rw [eq_top_iff]
  intro X Y f _
  refine ⟨F.objPreimage X, F.objPreimage Y, F.preimage ?_, ⟨⟨⟩, ⟨?_⟩⟩⟩
  · exact (Functor.objObjPreimageIso F X).hom ≫ f ≫ (Functor.objObjPreimageIso F Y).inv
  · exact Arrow.isoMk' _ _ (Functor.objObjPreimageIso F X) (Functor.objObjPreimageIso F Y)
      (by simp)

section

variable (P : MorphismProperty C)

/-- The set in `Set (Arrow C)` which corresponds to `P : MorphismProperty C`. -/
def toSet : Set (Arrow C) := Set.ofPred (fun f ↦ P f.hom)

lemma mem_toSet_iff (f : Arrow C) : f ∈ P.toSet ↔ P f.hom := Iff.rfl

lemma toSet_iSup {ι : Type*} (W : ι → MorphismProperty C) :
    (⨆ i, W i).toSet = ⋃ i, (W i).toSet := by
  ext
  simp [mem_toSet_iff]

lemma toSet_max (W₁ W₂ : MorphismProperty C) :
    (W₁ ⊔ W₂).toSet = W₁.toSet ∪ W₂.toSet := rfl

/-- The family of morphisms indexed by `P.toSet` which corresponds
to `P : MorphismProperty C`, see `MorphismProperty.ofHoms_homFamily`. -/
def homFamily (f : P.toSet) : f.val.left ⟶ f.val.right := f.val.hom

lemma homFamily_apply (f : P.toSet) : P.homFamily f = f.val.hom := rfl

@[simp]
lemma homFamily_arrow_mk {X Y : C} (f : X ⟶ Y) (hf : P f) :
    P.homFamily ⟨Arrow.mk f, hf⟩ = f := rfl

@[simp]
lemma arrow_mk_mem_toSet_iff {X Y : C} (f : X ⟶ Y) : Arrow.mk f ∈ P.toSet ↔ P f := Iff.rfl

lemma of_eq {X Y : C} {f : X ⟶ Y} (hf : P f)
    {X' Y' : C} {f' : X' ⟶ Y'}
    (hX : X = X') (hY : Y = Y') (h : f' = eqToHom hX.symm ≫ f ≫ eqToHom hY) :
    P f' := by
  rw [← P.arrow_mk_mem_toSet_iff] at hf ⊢
  rwa [(Arrow.mk_eq_mk_iff f' f).2 ⟨hX.symm, hY.symm, h⟩]

end

/-- The class of morphisms given by a family of morphisms `f i : X i ⟶ Y i`. -/
inductive ofHoms {ι : Type*} {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) : MorphismProperty C
  | mk (i : ι) : ofHoms f (f i)

lemma ofHoms_iff {ι : Type*} {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) {A B : C} (g : A ⟶ B) :
    ofHoms f g ↔ ∃ i, Arrow.mk g = Arrow.mk (f i) := by
  constructor
  · rintro ⟨i⟩
    exact ⟨i, rfl⟩
  · rintro ⟨i, h⟩
    rw [← (ofHoms f).arrow_mk_mem_toSet_iff, h, arrow_mk_mem_toSet_iff]
    constructor

@[simp]
lemma ofHoms_homFamily (P : MorphismProperty C) : ofHoms P.homFamily = P := by
  ext _ _ f
  constructor
  · intro hf
    rw [ofHoms_iff] at hf
    obtain ⟨⟨f, hf⟩, ⟨-, -⟩⟩ := hf
    exact hf
  · intro hf
    exact ⟨(⟨f, hf⟩ : P.toSet)⟩

lemma iSup_ofHoms {α : Type*} {ι : α → Type*} {A B : ∀ a, ι a → C}
    (f : ∀ a, ∀ i, A a i ⟶ B a i) :
    ⨆ (a : α), ofHoms (f a) = ofHoms (fun (j : Σ (a : α), ι a) ↦ f j.1 j.2) := by
  ext f
  simp [ofHoms_iff]

@[simp]
lemma ofHoms_le_iff {ι : Type*} {X Y : ι → C} (f : ∀ i, X i ⟶ Y i) (P : MorphismProperty C) :
    ofHoms f ≤ P ↔ ∀ i, P (f i) :=
  ⟨fun h i ↦ h _ (ofHoms.mk i), fun h _ _ _⟨i⟩ ↦ h i⟩

/-- The class of morphisms containing a single morphism. -/
abbrev single {X Y : C} (f : X ⟶ Y) : MorphismProperty C := .ofHoms (fun (_ : Unit) ↦ f)

lemma prop_single {X Y : C} (f : X ⟶ Y) : (single f) f := by tauto

@[simp high]
lemma single_le_iff (W : MorphismProperty C) {X Y : C} (f : X ⟶ Y) : single f ≤ W ↔ W f := by
  simp

end

section

variable {C : Type u} [CategoryStruct.{v} C]

/-- A morphism property `P` satisfies `P.RespectsRight Q` if it is stable under post-composition
with morphisms satisfying `Q`, i.e. whenever `P` holds for `f` and `Q` holds for `i` then `P`
holds for `f ≫ i`. -/
class RespectsRight (P Q : MorphismProperty C) : Prop where
  postcomp {X Y Z : C} (i : Y ⟶ Z) (hi : Q i) (f : X ⟶ Y) (hf : P f) : P (f ≫ i)

/-- A morphism property `P` satisfies `P.RespectsLeft Q` if it is stable under
pre-composition with morphisms satisfying `Q`, i.e. whenever `P` holds for `f`
and `Q` holds for `i` then `P` holds for `i ≫ f`. -/
class RespectsLeft (P Q : MorphismProperty C) : Prop where
  precomp {X Y Z : C} (i : X ⟶ Y) (hi : Q i) (f : Y ⟶ Z) (hf : P f) : P (i ≫ f)

/-- A morphism property `P` satisfies `P.Respects Q` if it is stable under composition on the
left and right by morphisms satisfying `Q`. -/
class Respects (P Q : MorphismProperty C) : Prop extends P.RespectsLeft Q, P.RespectsRight Q where

instance (P Q : MorphismProperty C) [P.RespectsLeft Q] [P.RespectsRight Q] : P.Respects Q where

instance (P Q : MorphismProperty C) [P.RespectsLeft Q] : P.op.RespectsRight Q.op where
  postcomp i hi f hf := RespectsLeft.precomp (Q := Q) i.unop hi f.unop hf

instance (P Q : MorphismProperty C) [P.RespectsRight Q] : P.op.RespectsLeft Q.op where
  precomp i hi f hf := RespectsRight.postcomp (Q := Q) i.unop hi f.unop hf

instance RespectsLeft.inf (P₁ P₂ Q : MorphismProperty C) [P₁.RespectsLeft Q]
    [P₂.RespectsLeft Q] : (P₁ ⊓ P₂).RespectsLeft Q where
  precomp i hi f hf := ⟨precomp i hi f hf.left, precomp i hi f hf.right⟩

lemma RespectsLeft.sInf {W : Set (MorphismProperty C)} {Q : MorphismProperty C}
    (h : ∀ W' ∈ W, W'.RespectsLeft Q) : (sInf W).RespectsLeft Q where
  precomp _ hi _ hf := by
    rw [sInf_iff] at hf ⊢
    exact fun _ hW' ↦ (h _ hW').precomp _ hi _ (hf _ hW')

instance RespectsLeft.iInf {ι : Type*} {W : ι → MorphismProperty C} {Q : MorphismProperty C}
    [∀ i, (W i).RespectsLeft Q] : (⨅ i, W i).RespectsLeft Q := by
  rw [← sInf_range]
  exact sInf (by simpa)

instance RespectsRight.inf (P₁ P₂ Q : MorphismProperty C) [P₁.RespectsRight Q]
    [P₂.RespectsRight Q] : (P₁ ⊓ P₂).RespectsRight Q where
  postcomp i hi f hf := ⟨postcomp i hi f hf.left, postcomp i hi f hf.right⟩

lemma RespectsRight.sInf {W : Set (MorphismProperty C)} {Q : MorphismProperty C}
    (h : ∀ W' ∈ W, W'.RespectsRight Q) : (sInf W).RespectsRight Q where
  postcomp _ hi _ hf := by
    rw [sInf_iff] at hf ⊢
    exact fun _ hW' ↦ (h _ hW').postcomp _ hi _ (hf _ hW')

instance RespectsRight.iInf {ι : Type*} {W : ι → MorphismProperty C} {Q : MorphismProperty C}
    [∀ i, (W i).RespectsRight Q] : (⨅ i, W i).RespectsRight Q := by
  rw [← sInf_range]
  exact sInf (by simpa)

end

section

variable (C : Type u) [Category.{v} C]

/-- The `MorphismProperty C` satisfied by isomorphisms in `C`. -/
abbrev isomorphisms : MorphismProperty C := fun _ _ f => IsIso f

/-- The `MorphismProperty C` satisfied by monomorphisms in `C`. -/
abbrev monomorphisms : MorphismProperty C := fun _ _ f => Mono f

/-- The `MorphismProperty C` satisfied by epimorphisms in `C`. -/
abbrev epimorphisms : MorphismProperty C := fun _ _ f => Epi f

@[simp]
lemma op_isomorphisms : (isomorphisms C).op = isomorphisms Cᵒᵖ := by
  ext
  apply isIso_unop_iff

section

variable {C}

/-- `P` respects isomorphisms, if it respects the morphism property `isomorphisms C`, i.e.
it is stable under pre- and postcomposition with isomorphisms. -/
abbrev RespectsIso (P : MorphismProperty C) : Prop := P.Respects (isomorphisms C)

instance RespectsIso.inf (P Q : MorphismProperty C) [P.RespectsIso] [Q.RespectsIso] :
    (P ⊓ Q).RespectsIso where

lemma RespectsIso.sInf {W : Set (MorphismProperty C)} (h : ∀ W' ∈ W, W'.RespectsIso) :
    (sInf W).RespectsIso where
  toRespectsLeft := RespectsLeft.sInf (fun W' hW' ↦ (h W' hW').toRespectsLeft)
  toRespectsRight := RespectsRight.sInf (fun W' hW' ↦ (h W' hW').toRespectsRight)

instance RespectsIso.iInf {ι : Type*} {W : ι → MorphismProperty C} [∀ i, (W i).RespectsIso] :
    (⨅ i, W i).RespectsIso := by
  rw [← sInf_range]
  exact sInf (by simpa)

lemma RespectsIso.mk (P : MorphismProperty C)
    (hprecomp : ∀ {X Y Z : C} (e : X ≅ Y) (f : Y ⟶ Z) (_ : P f), P (e.hom ≫ f))
    (hpostcomp : ∀ {X Y Z : C} (e : Y ≅ Z) (f : X ⟶ Y) (_ : P f), P (f ≫ e.hom)) :
    P.RespectsIso where
  precomp e (_ : IsIso e) f hf := hprecomp (asIso e) f hf
  postcomp e (_ : IsIso e) f hf := hpostcomp (asIso e) f hf

lemma RespectsIso.precomp (P : MorphismProperty C) [P.RespectsIso] {X Y Z : C} (e : X ⟶ Y)
    [IsIso e] (f : Y ⟶ Z) (hf : P f) : P (e ≫ f) :=
  RespectsLeft.precomp (Q := isomorphisms C) e ‹IsIso e› f hf

instance : RespectsIso (⊤ : MorphismProperty C) where
  precomp _ _ _ _ := trivial
  postcomp _ _ _ _ := trivial

lemma RespectsIso.postcomp (P : MorphismProperty C) [P.RespectsIso] {X Y Z : C} (e : Y ⟶ Z)
    [IsIso e] (f : X ⟶ Y) (hf : P f) : P (f ≫ e) :=
  RespectsRight.postcomp (Q := isomorphisms C) e ‹IsIso e› f hf

instance RespectsIso.op (P : MorphismProperty C) [RespectsIso P] : RespectsIso P.op where
  precomp e (_ : IsIso e) f hf := postcomp P e.unop f.unop hf
  postcomp e (_ : IsIso e) f hf := precomp P e.unop f.unop hf

instance RespectsIso.unop (P : MorphismProperty Cᵒᵖ) [RespectsIso P] : RespectsIso P.unop where
  precomp e (_ : IsIso e) f hf := postcomp P e.op f.op hf
  postcomp e (_ : IsIso e) f hf := precomp P e.op f.op hf

/-- The closure by isomorphisms of a `MorphismProperty` -/
def isoClosure (P : MorphismProperty C) : MorphismProperty C :=
  fun _ _ f => ∃ (Y₁ Y₂ : C) (f' : Y₁ ⟶ Y₂) (_ : P f'), Nonempty (Arrow.mk f' ≅ Arrow.mk f)

lemma le_isoClosure (P : MorphismProperty C) : P ≤ P.isoClosure :=
  fun _ _ f hf => ⟨_, _, f, hf, ⟨Iso.refl _⟩⟩

instance isoClosure_respectsIso (P : MorphismProperty C) :
    RespectsIso P.isoClosure where
  precomp := fun e (he : IsIso e) f ⟨_, _, f', hf', ⟨iso⟩⟩ => ⟨_, _, f', hf',
      ⟨Arrow.isoMk (asIso iso.hom.left ≪≫ asIso (inv e)) (asIso iso.hom.right) (by simp)⟩⟩
  postcomp := fun e (he : IsIso e) f ⟨_, _, f', hf', ⟨iso⟩⟩ => ⟨_, _, f', hf',
      ⟨Arrow.isoMk (asIso iso.hom.left) (asIso iso.hom.right ≪≫ asIso e) (by simp)⟩⟩

lemma monotone_isoClosure : Monotone (isoClosure (C := C)) := by
  intro P Q h X Y f ⟨X', Y', f', hf', ⟨e⟩⟩
  exact ⟨X', Y', f', h _ hf', ⟨e⟩⟩

theorem cancel_left_of_respectsIso (P : MorphismProperty C) [hP : RespectsIso P] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso f] : P (f ≫ g) ↔ P g :=
  ⟨fun h => by simpa using RespectsIso.precomp P (inv f) (f ≫ g) h, RespectsIso.precomp P f g⟩

theorem cancel_right_of_respectsIso (P : MorphismProperty C) [hP : RespectsIso P] {X Y Z : C}
    (f : X ⟶ Y) (g : Y ⟶ Z) [IsIso g] : P (f ≫ g) ↔ P f :=
  ⟨fun h => by simpa using RespectsIso.postcomp P (inv g) (f ≫ g) h, RespectsIso.postcomp P g f⟩

lemma comma_iso_iff (P : MorphismProperty C) [P.RespectsIso]
    {A B : Type*} [Category* A] [Category* B]
    {L : A ⥤ C} {R : B ⥤ C} {f g : Comma L R} (e : f ≅ g) :
    P f.hom ↔ P g.hom := by
  simp [← Comma.inv_left_hom_right e.hom, cancel_left_of_respectsIso, cancel_right_of_respectsIso]

theorem arrow_iso_iff (P : MorphismProperty C) [RespectsIso P] {f g : Arrow C}
    (e : f ≅ g) : P f.hom ↔ P g.hom :=
  P.comma_iso_iff e

theorem arrow_mk_iso_iff (P : MorphismProperty C) [RespectsIso P] {W X Y Z : C}
    {f : W ⟶ X} {g : Y ⟶ Z} (e : Arrow.mk f ≅ Arrow.mk g) : P f ↔ P g :=
  P.arrow_iso_iff e

theorem RespectsIso.of_respects_arrow_iso (P : MorphismProperty C)
    (hP : ∀ (f g : Arrow C) (_ : f ≅ g) (_ : P f.hom), P g.hom) : RespectsIso P where
  precomp {X Y Z} e (he : IsIso e) f hf := by
    refine hP (Arrow.mk f) (Arrow.mk (e ≫ f)) (Arrow.isoMk (asIso (inv e)) (Iso.refl _) ?_) hf
    simp
  postcomp {X Y Z} e (he : IsIso e) f hf := by
    refine hP (Arrow.mk f) (Arrow.mk (f ≫ e)) (Arrow.isoMk (Iso.refl _) (asIso e) ?_) hf
    simp

lemma isoClosure_eq_iff (P : MorphismProperty C) :
    P.isoClosure = P ↔ P.RespectsIso := by
  refine ⟨(· ▸ P.isoClosure_respectsIso), fun hP ↦ le_antisymm ?_ (P.le_isoClosure)⟩
  intro X Y f ⟨X', Y', f', hf', ⟨e⟩⟩
  exact (P.arrow_mk_iso_iff e).1 hf'

lemma isoClosure_eq_self (P : MorphismProperty C) [P.RespectsIso] :
    P.isoClosure = P := by rwa [isoClosure_eq_iff]

@[simp]
lemma isoClosure_isoClosure (P : MorphismProperty C) :
    P.isoClosure.isoClosure = P.isoClosure :=
  P.isoClosure.isoClosure_eq_self

lemma isoClosure_le_iff (P Q : MorphismProperty C) [Q.RespectsIso] :
    P.isoClosure ≤ Q ↔ P ≤ Q := by
  constructor
  · exact P.le_isoClosure.trans
  · intro h
    exact (monotone_isoClosure h).trans (by rw [Q.isoClosure_eq_self])

section

variable {D : Type*} [Category* D]

lemma isoClosure_strictMap_le (P : MorphismProperty C) (F : C ⥤ D) :
    P.isoClosure.strictMap F ≤ (P.strictMap F).isoClosure :=
  fun _ _ _ ⟨⟨_, _, _, hf, ⟨i⟩⟩⟩ ↦ ⟨_, _, _, ⟨hf⟩, ⟨F.mapArrow.mapIso i⟩⟩

lemma map_eq_isoClosure (W : MorphismProperty C) (F : C ⥤ D) :
    W.map F = (W.strictMap F).isoClosure := by
  ext
  refine ⟨fun ⟨_, _, f, hf, hf'⟩ ↦ ⟨_, _, _, ⟨hf⟩, hf'⟩, fun ⟨_, _, f, hf, hf'⟩ ↦ ?_⟩
  obtain ⟨hf⟩ := hf
  exact ⟨_, _, _, hf, hf'⟩

instance map_respectsIso (P : MorphismProperty C) (F : C ⥤ D) :
    (P.map F).RespectsIso := by
  rw [map_eq_isoClosure]
  infer_instance

lemma map_le_iff (P : MorphismProperty C) {F : C ⥤ D} (Q : MorphismProperty D) [RespectsIso Q] :
    P.map F ≤ Q ↔ P ≤ Q.inverseImage F := by
  rw [map_eq_isoClosure, isoClosure_le_iff, strictMap_le_iff_le_inverseImage]

@[simp]
lemma map_isoClosure (P : MorphismProperty C) (F : C ⥤ D) :
    P.isoClosure.map F = P.map F := by
  apply le_antisymm
  · rw [map_eq_isoClosure, map_eq_isoClosure, isoClosure_le_iff]
    exact isoClosure_strictMap_le _ _
  · exact monotone_map _ (le_isoClosure P)

lemma map_id_eq_isoClosure (P : MorphismProperty C) :
    P.map (𝟭 _) = P.isoClosure := rfl

lemma map_id (P : MorphismProperty C) [RespectsIso P] :
    P.map (𝟭 _) = P := by
  rw [map_id_eq_isoClosure, P.isoClosure_eq_self]

@[simp]
lemma map_map (P : MorphismProperty C) (F : C ⥤ D) {E : Type*} [Category* E] (G : D ⥤ E) :
    (P.map F).map G = P.map (F ⋙ G) := by
  apply le_antisymm
  · rw [map_le_iff]
    intro X Y f ⟨X', Y', f', hf', ⟨e⟩⟩
    exact ⟨X', Y', f', hf', ⟨G.mapArrow.mapIso e⟩⟩
  · rw [map_le_iff]
    intro X Y f hf
    exact map_mem_map _ _ _ (map_mem_map _ _ _ hf)

instance RespectsIso.inverseImage (P : MorphismProperty D) [RespectsIso P] (F : C ⥤ D) :
    RespectsIso (P.inverseImage F) where
  precomp {X Y Z} e (he : IsIso e) f hf := by
    simpa [MorphismProperty.inverseImage, cancel_left_of_respectsIso] using hf
  postcomp {X Y Z} e (he : IsIso e) f hf := by
    simpa [MorphismProperty.inverseImage, cancel_right_of_respectsIso] using hf

lemma map_eq_of_iso (P : MorphismProperty C) {F G : C ⥤ D} (e : F ≅ G) :
    P.map F = P.map G := by
  revert F G e
  suffices ∀ {F G : C ⥤ D} (_ : F ≅ G), P.map F ≤ P.map G from
    fun F G e => le_antisymm (this e) (this e.symm)
  intro F G e X Y f ⟨X', Y', f', hf', ⟨e'⟩⟩
  exact ⟨X', Y', f', hf', ⟨((Functor.mapArrowFunctor _ _).mapIso e.symm).app (Arrow.mk f') ≪≫ e'⟩⟩

lemma map_inverseImage_le (P : MorphismProperty D) (F : C ⥤ D) :
    (P.inverseImage F).map F ≤ P.isoClosure :=
  fun _ _ _ ⟨_, _, f, hf, ⟨e⟩⟩ => ⟨_, _, F.map f, hf, ⟨e⟩⟩

lemma inverseImage_equivalence_inverse_eq_map_functor
    (P : MorphismProperty D) [RespectsIso P] (E : C ≌ D) :
    P.inverseImage E.functor = P.map E.inverse := by
  apply le_antisymm
  · intro X Y f hf
    refine ⟨_, _, _, hf, ⟨?_⟩⟩
    exact ((Functor.mapArrowFunctor _ _).mapIso E.unitIso.symm).app (Arrow.mk f)
  · rw [map_le_iff]
    intro X Y f hf
    exact (P.arrow_mk_iso_iff
      (((Functor.mapArrowFunctor _ _).mapIso E.counitIso).app (Arrow.mk f))).2 hf

lemma inverseImage_equivalence_functor_eq_map_inverse
    (Q : MorphismProperty C) [RespectsIso Q] (E : C ≌ D) :
    Q.inverseImage E.inverse = Q.map E.functor :=
  inverseImage_equivalence_inverse_eq_map_functor Q E.symm

lemma map_inverseImage_eq_of_isEquivalence
    (P : MorphismProperty D) [P.RespectsIso] (F : C ⥤ D) [F.IsEquivalence] :
    (P.inverseImage F).map F = P := by
  erw [P.inverseImage_equivalence_inverse_eq_map_functor F.asEquivalence, map_map,
    P.map_eq_of_iso F.asEquivalence.counitIso, map_id]

lemma inverseImage_map_eq_of_isEquivalence
    (P : MorphismProperty C) [P.RespectsIso] (F : C ⥤ D) [F.IsEquivalence] :
    (P.map F).inverseImage F = P := by
  erw [((P.map F).inverseImage_equivalence_inverse_eq_map_functor (F.asEquivalence)), map_map,
    P.map_eq_of_iso F.asEquivalence.unitIso.symm, map_id]

end

end

section

variable {C}
variable {X Y : C} (f : X ⟶ Y)

@[simp]
theorem isomorphisms.iff : (isomorphisms C) f ↔ IsIso f := by rfl

@[simp]
theorem monomorphisms.iff : (monomorphisms C) f ↔ Mono f := by rfl

@[simp]
theorem epimorphisms.iff : (epimorphisms C) f ↔ Epi f := by rfl

theorem isomorphisms.infer_property [hf : IsIso f] : (isomorphisms C) f :=
  hf

theorem monomorphisms.infer_property [hf : Mono f] : (monomorphisms C) f :=
  hf

theorem epimorphisms.infer_property [hf : Epi f] : (epimorphisms C) f :=
  hf

end

instance RespectsIso.monomorphisms : RespectsIso (monomorphisms C) := by
  apply RespectsIso.mk
  all_goals
    intro X Y Z e f
    simp only [monomorphisms.iff]
    intro
    apply mono_comp

instance RespectsIso.epimorphisms : RespectsIso (epimorphisms C) := by
  apply RespectsIso.mk
  all_goals
    intro X Y Z e f
    simp only [epimorphisms.iff]
    intro
    apply epi_comp

instance RespectsIso.isomorphisms : RespectsIso (isomorphisms C) := by
  apply RespectsIso.mk
  all_goals
    intro X Y Z e f
    simp only [isomorphisms.iff]
    intro
    exact IsIso.comp_isIso

end

/-- If `W₁` and `W₂` are morphism properties on two categories `C₁` and `C₂`,
this is the induced morphism property on `C₁ × C₂`. -/
def prod {C₁ C₂ : Type*} [CategoryStruct C₁] [CategoryStruct C₂]
    (W₁ : MorphismProperty C₁) (W₂ : MorphismProperty C₂) :
    MorphismProperty (C₁ × C₂) :=
  fun _ _ f => W₁ f.1 ∧ W₂ f.2

/-- If `W j` are morphism properties on categories `C j` for all `j`, this is the
induced morphism property on the category `∀ j, C j`. -/
def pi {J : Type w} {C : J → Type u} [∀ j, Category.{v} (C j)]
    (W : ∀ j, MorphismProperty (C j)) : MorphismProperty (∀ j, C j) :=
  fun _ _ f => ∀ j, (W j) (f j)

variable {C} [Category.{v} C]

/-- The morphism property on `J ⥤ C` which is defined objectwise
from `W : MorphismProperty C`. -/
def functorCategory (W : MorphismProperty C) (J : Type*) [Category* J] :
    MorphismProperty (J ⥤ C) :=
  fun _ _ f => ∀ (j : J), W (f.app j)

@[simp]
lemma functorCategory_iff (W : MorphismProperty C) {J : Type*} [Category* J]
    {F₁ F₂ : J ⥤ C} (f : F₁ ⟶ F₂) :
    W.functorCategory J f ↔ ∀ j, W (f.app j) := Iff.rfl

lemma functorCategory_inf (W₁ W₂ : MorphismProperty C) (J : Type*) [Category* J] :
    (W₁ ⊓ W₂).functorCategory J = W₁.functorCategory J ⊓ W₂.functorCategory J := by
  cat_disch

instance (W : MorphismProperty C) (J : Type*) [Category* J] [W.RespectsIso] :
    (W.functorCategory J).RespectsIso :=
  RespectsIso.of_respects_arrow_iso _
    (fun _ _ e h j ↦ (W.arrow_mk_iso_iff (Arrow.isoMk ((Arrow.leftFunc.mapIso e).app j)
      ((Arrow.rightFunc.mapIso e).app j) congr($(e.hom.w).app j))).1 (h j))

/-- Given `W : MorphismProperty C`, this is the morphism property on `Arrow C` of morphisms
whose left and right parts are in `W`. -/
def arrow (W : MorphismProperty C) :
    MorphismProperty (Arrow C) :=
  fun _ _ f => W f.left ∧ W f.right

@[simp]
lemma arrow_iff (W : MorphismProperty C) {X Y : Arrow C} (f : X ⟶ Y) :
    W.arrow f ↔ W f.left ∧ W f.right := by rfl

lemma arrow_inf (W₁ W₂ : MorphismProperty C) :
    (W₁ ⊓ W₂).arrow = W₁.arrow ⊓ W₂.arrow := by
  cat_disch

instance (W : MorphismProperty C) [W.RespectsIso] : W.arrow.RespectsIso where
  precomp f (_ : IsIso f) _ h :=
    ⟨RespectsIso.precomp _ _ _ h.1, RespectsIso.precomp _ _ _ h.2⟩
  postcomp f (_ : IsIso f) _ h :=
    ⟨RespectsIso.postcomp _ _ _ h.1, RespectsIso.postcomp _ _ _ h.2⟩

end MorphismProperty

namespace NatTrans

variable {C : Type u} [Category.{v} C] {D : Type*} [Category* D]

lemma isIso_app_iff_of_iso {F G : C ⥤ D} (α : F ⟶ G) {X Y : C} (e : X ≅ Y) :
    IsIso (α.app X) ↔ IsIso (α.app Y) :=
  (MorphismProperty.isomorphisms D).arrow_mk_iso_iff
    (Arrow.isoMk (F.mapIso e) (G.mapIso e) (by simp))

end NatTrans

end CategoryTheory
