/-
Copyright (c) 2026 Matteo Cipollina. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Simone M. Chiarello, Matteo Cipollina
-/

module

public import Mathlib.CategoryTheory.MorphismProperty.Composition
public import Mathlib.CategoryTheory.Preadditive.AdditiveFunctor
public import Mathlib.CategoryTheory.Subobject.MonoOver

import Mathlib.CategoryTheory.Limits.Shapes.Pullback.IsPullback.Basic

/-!
# Filtrations

In this file, a filtration on `X` indexed by a category `I` is defined as a functor
`I ⥤ MonoOver X`.

We also define the category of filtered objects and strict morphisms, characterized by
pullback squares at each filtration level.

## Implementation notes

We model a filtration as a functor to `MonoOver X`, so that the filtration steps and their
inclusions into `X` are bundled together and functorial in the index category.

## References

* {cite "deligne_hodge2"}[P. Deligne, _Théorie de Hodge : II_]
-/

@[expose] public section

namespace CategoryTheory

open Limits ZeroObject

universe v u

variable {C : Type u} [Category.{v} C]

/-- A filtration on `X` indexed by `I`, as a functor `I ⥤ MonoOver X`. -/
structure Filtration (X : C) (I : Type*) [Category I] where
  /-- The underlying functor `I ⥤ MonoOver X`. -/
  toMonoOver : I ⥤ MonoOver X

namespace Filtration

variable {X : C} {I : Type*} [Category I]

/-- The underlying diagram in `C` obtained by forgetting `MonoOver`. -/
@[simps! -isSimp]
abbrev diagram (F : Filtration X I) : I ⥤ C :=
  F.toMonoOver ⋙ MonoOver.forget _ ⋙ Over.forget _

instance (F : Filtration X I) {i j : I} (f : i ⟶ j) : Mono (F.diagram.map f) := by
  dsimp
  infer_instance

/-- The object at index `i` (domain of the mono into `X`). -/
abbrev obj (F : Filtration X I) (i : I) : C :=
  F.diagram.obj i

/-- The natural transformation from the filtration diagram to the constant underlying object. -/
@[implicit_reducible, simps -isSimp]
def ι (F : Filtration X I) : F.diagram ⟶ (Functor.const _).obj X where
  app i := (F.toMonoOver.obj i).obj.hom

instance (F : Filtration X I) (i : I) : Mono (F.ι.app i) := by
  simp only [ι_app]
  infer_instance

instance (F : Filtration X I) : Mono F.ι :=
  NatTrans.mono_of_mono_app _

@[reassoc (attr := simp)]
lemma w (F : Filtration X I) {i j : I} (f : i ⟶ j) :
    dsimp% F.diagram.map f ≫ F.ι.app j = F.ι.app i :=
  ((MonoOver.forget _).map (F.toMonoOver.map f)).w

instance (F : Filtration X I) (i : I) : Mono (F.ι.app i) := by
  dsimp [ι_app]
  infer_instance

lemma isZero_obj_of_isZero [HasZeroMorphisms C] (F : Filtration X I) (hX : IsZero X) (i : I) :
    IsZero (F.obj i) := by
  rw [IsZero.iff_id_eq_zero, ← cancel_mono (F.ι.app i)]
  apply hX.eq_of_tgt

/-- Given an object `X` and an index category `I`, this is the "constant"
filtration of `X` which maps any `i : I` to the identity `𝟙 X : X ⟶ X`. -/
@[simps, implicit_reducible]
def const : Filtration X I where
  toMonoOver := (Functor.const _).obj (.mk (𝟙 X))

@[simp]
lemma const_ι_app (i : I) :
    (const (X := X)).ι.app i = 𝟙 X := by rfl

/-- If `F : Filtration X I` and `G : J ⥤ I`, this is the filtration of `X`
indexed by `J` that is obtained by reindexing. -/
@[simps, implicit_reducible]
def reindex (F : Filtration X I) {J : Type*} [Category* J] (G : J ⥤ I) : Filtration X J where
  toMonoOver := G ⋙ F.toMonoOver

end Filtration

/-- A filtered object: an object equipped with a filtration. -/
structure FilteredObject (C : Type u) [Category.{v} C] (I : Type*) [Category I] where
  /-- The underlying object. -/
  X : C
  /-- The filtration on `X`. -/
  filtration : Filtration X I

namespace FilteredObject

variable {I : Type*} [Category I]

/-- The filtration diagram in `C`. -/
abbrev filtrationDiagram (F : FilteredObject C I) : I ⥤ C :=
  F.filtration.diagram

/-- Morphisms of filtered objects: a morphism on objects and a compatible natural transformation
between the filtration diagrams. -/
@[ext]
structure Hom (F G : FilteredObject C I) where
  /-- The underlying morphism on objects. -/
  hom : F.X ⟶ G.X
  /-- The levelwise maps between filtration steps, natural in the index. -/
  natTrans : F.filtration.diagram ⟶ G.filtration.diagram
  /-- Commutativity with the structure maps into the underlying objects. -/
  comm (i : I) : natTrans.app i ≫ G.filtration.ι.app i = F.filtration.ι.app i ≫ hom := by
    cat_disch

attribute [reassoc (attr := simp)] Hom.comm

/-- The category structure on filtered objects. -/
@[simps! id_hom id_natTrans comp_hom comp_natTrans]
instance : Category (FilteredObject C I) where
  Hom := Hom
  id _ := .mk (𝟙 _) (𝟙 _)
  comp f g := .mk (f.hom ≫ g.hom) (f.natTrans ≫ g.natTrans)

@[ext]
lemma hom_ext {F G : FilteredObject C I} {f g : F ⟶ G} (h : f.hom = g.hom) :
    f = g :=
  Hom.ext h (by
    ext i
    simp [← cancel_mono (G.filtration.ι.app i), h])

/-- Constructor for morphisms of filtered objects. -/
@[implicit_reducible, simps]
def homMk {F G : FilteredObject C I}
    (hom : F.X ⟶ G.X)
    (app : ∀ (i : I), F.filtration.obj i ⟶ G.filtration.obj i)
    (comm : ∀ (i : I), app i ≫ G.filtration.ι.app i =
      F.filtration.ι.app i ≫ hom := by cat_disch) :
    F ⟶ G where
  hom := hom
  natTrans.app := app
  natTrans.naturality i j f := by
    rw [← cancel_mono (G.filtration.ι.app j)]
    simp [comm, dsimp% G.filtration.ι.naturality f,
      dsimp% F.filtration.ι.naturality_assoc f]
  comm := comm

/-- Constructor for isomorphisms of filtered objects. -/
@[implicit_reducible, simps]
def isoMk {F G : FilteredObject C I}
    (iso : F.X ≅ G.X)
    (app : ∀ (i : I), F.filtration.obj i ≅ G.filtration.obj i)
    (comm : ∀ (i : I), (app i).hom ≫ G.filtration.ι.app i =
      F.filtration.ι.app i ≫ iso.hom := by cat_disch) :
    F ≅ G where
  hom := homMk iso.hom (fun i ↦ (app i).hom) comm
  inv := homMk iso.inv (fun i ↦ (app i).inv) (fun i ↦ by
    rw [← cancel_mono iso.hom, Category.assoc, ← comm]
    simp)

/-- If `F` is a filtered object indexed by `I` and `G : J ⥤ I`, this is the
filtered object indexed by `J` obtained by reindexing. -/
@[simps, implicit_reducible]
def reindex (F : FilteredObject C I) {J : Type*} [Category* J] (G : J ⥤ I) :
    FilteredObject C J where
  X := F.X
  filtration := F.filtration.reindex G

/-- Strictness of a filtered morphism: each compatibility square is a pullback. -/
class IsStrictHom {F G : FilteredObject C I} (f : F ⟶ G) : Prop where
  /-- The square at each filtration step is a pullback square. -/
  isPullback (f) (i : I) :
    IsPullback (f.natTrans.app i) (F.filtration.ι.app i) (G.filtration.ι.app i) f.hom

instance (F : FilteredObject C I) : IsStrictHom (𝟙 F) where
  isPullback _ := IsPullback.of_id_fst

instance {F G H : FilteredObject C I} (f : F ⟶ G) (g : G ⟶ H)
    [IsStrictHom f] [IsStrictHom g] : IsStrictHom (f ≫ g) where
  isPullback i :=
    (IsStrictHom.isPullback f i).paste_horiz (IsStrictHom.isPullback g i)

variable (C I) in
/-- The morphism property of strict morphisms of filtered objects. -/
abbrev isStrictHom : MorphismProperty (FilteredObject C I) :=
  fun _ _ f ↦ IsStrictHom f

instance : (isStrictHom C I).IsMultiplicative where
  id_mem _ := inferInstance
  comp_mem _ _ _ _ := inferInstance

/-- Given an object `X` and an index category `I`, this is the filtered object
which consists of the object `X` that is equipped with the "constant"
filtration which maps any `i : I` to the identity `𝟙 X : X ⟶ X`. -/
@[simps, implicit_reducible]
def const : C ⥤ FilteredObject C I where
  obj X := { X := X, filtration := .const }
  map f :=
    { hom := f
      natTrans.app _ := f }

/-- The forgetful functor `FilteredObject C I ⥤ C`. -/
@[implicit_reducible, simps]
def forget : FilteredObject C I ⥤ C where
  obj A := A.X
  map f := f.hom

instance {F G : FilteredObject C I} (f : F ⟶ G) [IsIso f] : IsIso f.hom :=
  inferInstanceAs (IsIso (forget.map f))

/-- The functor `FilteredObject C I ⥤ I ⥤ C` which sends a filtered object
to the underlying diagram. -/
@[implicit_reducible, simps]
def diagramFunctor : FilteredObject C I ⥤ I ⥤ C where
  obj F := F.filtration.diagram
  map f := f.natTrans

instance {F G : FilteredObject C I} (f : F ⟶ G) [IsIso f] : IsIso f.natTrans :=
  inferInstanceAs (IsIso (diagramFunctor.map f))

/-- The reindexing functor `FilteredObject C I ⥤ FilteredObject C J` inducing
by `G : J ⥤ I`. -/
@[simps, implicit_reducible]
def reindexFunctor {J : Type*} [Category* J] (G : J ⥤ I) :
    FilteredObject C I ⥤ FilteredObject C J where
  obj F := F.reindex G
  map f :=
    { hom := f.hom
      natTrans.app j := f.natTrans.app _
      natTrans.naturality _ _ g := f.natTrans.naturality (G.map g)
      comm j := f.comm (G.obj j) }

lemma Hom.isIso_iff {F G : FilteredObject C I} (f : F ⟶ G) :
    IsIso f ↔ IsIso f.hom ∧ IsIso f.natTrans :=
  ⟨fun _ ↦ ⟨inferInstance, inferInstance⟩,
    fun ⟨_, _⟩ ↦ (isoMk (asIso f.hom) (asIso f.natTrans).app).isIso_hom⟩

section

variable [HasZeroMorphisms C]

@[simps]
instance {F G : FilteredObject C I} :
    Zero (F ⟶ G) where
  zero := { hom := 0, natTrans := 0 }

instance : HasZeroMorphisms (FilteredObject C I) where

lemma isZero_iff {F : FilteredObject C I} :
    IsZero F ↔ IsZero F.X := by
  simp [IsZero.iff_id_eq_zero, FilteredObject.hom_ext_iff]

lemma isZero {F : FilteredObject C I} (h : IsZero F.X) :
    IsZero F := by
  rwa [isZero_iff]

variable (C I) in
lemma isZero_const_obj_zero [HasZeroObject C] :
    IsZero (const.obj 0 : FilteredObject C I) :=
  isZero (isZero_zero C)

instance [HasZeroObject C] : HasZeroObject (FilteredObject C I) where
  zero := ⟨_, isZero_const_obj_zero C I⟩

end

section

variable [Preadditive C]

@[simps]
instance {F G : FilteredObject C I} : Neg (F ⟶ G) where
  neg f := { hom := -f.hom, natTrans := -f.natTrans }

@[simps]
instance {F G : FilteredObject C I} : Add (F ⟶ G) where
  add f g := { hom := f.hom + g.hom, natTrans := f.natTrans + g.natTrans }

@[simps]
instance {F G : FilteredObject C I} : Sub (F ⟶ G) where
  sub f g := { hom := f.hom - g.hom, natTrans := f.natTrans - g.natTrans }

@[simps]
instance {F G : FilteredObject C I} : NSMul (F ⟶ G) where
  nsmul n f :=
    { hom := n • f.hom
      natTrans := n • f.natTrans
      comm i := by simp [NatTrans.app_nsmul, Preadditive.nsmul_comp, Preadditive.comp_nsmul] }

@[simps]
instance {F G : FilteredObject C I} : ZSMul (F ⟶ G) where
  zsmul n f :=
    { hom := n • f.hom
      natTrans := n • f.natTrans
      comm i := by simp [NatTrans.app_zsmul, Preadditive.zsmul_comp, Preadditive.comp_zsmul] }

attribute [local simp] add_assoc AddMonoid.nsmul_succ in
instance {F G : FilteredObject C I} :
    AddCommGroup (F ⟶ G) where
  add_comm f g := by ext; rw [add_hom, add_hom, add_comm]
  add_assoc := by cat_disch
  zero_add := by cat_disch
  add_zero := by cat_disch
  neg_add_cancel := by cat_disch
  sub_eq_add_neg f g := by ext; rw [sub_hom, add_hom, neg_hom, sub_eq_add_neg]
  nsmul_zero := by cat_disch
  nsmul_succ := by cat_disch
  zsmul_zero' := by cat_disch
  zsmul_succ' _ _ := by ext; apply SubNegMonoid.zsmul_succ'
  zsmul_neg' _ _ := by ext; apply SubNegMonoid.zsmul_neg'

instance : Preadditive (FilteredObject C I) where

instance : (forget (C := C) (I := I)).Additive where

instance : (diagramFunctor (C := C) (I := I)).Additive where

end

end FilteredObject

end CategoryTheory
