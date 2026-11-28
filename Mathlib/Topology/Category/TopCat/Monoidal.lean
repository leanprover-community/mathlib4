/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.ConcreteCategory.Representable
public import Mathlib.CategoryTheory.Monoidal.Cartesian.Basic
public import Mathlib.Topology.Category.TopCat.Limits.Products
public import Mathlib.Topology.UnitInterval

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# The cartesian monoidal structure on `TopCat`

We define the cartesian monoidal category structure on `TopCat`.
We also introduce the unit interval as an object `TopCat.I` of `TopCat`.
-/

@[expose] public section

universe u

open CategoryTheory Limits MonoidalCategory

namespace TopCat

instance : CartesianMonoidalCategory TopCat.{u} :=
  .ofChosenFiniteProducts ⟨_, isTerminalPUnit⟩
    (fun X Y ↦ ⟨prodBinaryFan X Y, X.prodBinaryFanIsLimit Y⟩)

instance : BraidedCategory TopCat.{u} := .ofCartesianMonoidalCategory

@[simp]
theorem tensor_apply {W X Y Z : TopCat.{u}} (f : W ⟶ X) (g : Y ⟶ Z) (p : ↑(W ⊗ Y)) :
    (f ⊗ₘ g).hom p = (f p.1, g p.2) :=
  rfl

@[simp]
theorem whiskerLeft_apply (X : TopCat.{u}) {Y Z : TopCat.{u}} (f : Y ⟶ Z) (p : ↑(X ⊗ Y)) :
    (X ◁ f) p = (p.1, f p.2) :=
  rfl

@[simp]
theorem whiskerRight_apply {Y Z : TopCat.{u}} (f : Y ⟶ Z) (X : TopCat.{u}) (p : ↑(Y ⊗ X)) :
    (f ▷ X) p = (f p.1, p.2) :=
  rfl

@[simp]
theorem leftUnitor_hom_apply {X : TopCat.{u}} {x : X} {p : PUnit.{u + 1}} :
    (λ_ X).hom (p, x) = x :=
  rfl

@[simp]
theorem leftUnitor_inv_apply {X : TopCat.{u}} {x : X} :
    (λ_ X).inv x = (PUnit.unit, x) :=
  rfl

@[simp]
theorem rightUnitor_hom_apply {X : TopCat.{u}} {x : X} {p : PUnit.{u + 1}} :
    (ρ_ X).hom (x, p) = x :=
  rfl

@[simp]
theorem rightUnitor_inv_apply {X : TopCat.{u}} {x : X} :
    (ρ_ X).inv x = (x, .unit) :=
  rfl

@[simp]
theorem associator_hom_apply {X Y Z : TopCat.{u}} {x : X} {y : Y} {z : Z} :
    (α_ X Y Z).hom ((x, y), z) = (x, (y, z)) :=
  rfl

@[simp]
theorem associator_inv_apply {X Y Z : TopCat.{u}} {x : X} {y : Y} {z : Z} :
    (α_ X Y Z).inv (x, (y, z)) = ((x, y), z) :=
  rfl

@[simp] theorem associator_hom_apply_1 {X Y Z : TopCat.{u}} {x} :
    ((α_ X Y Z).hom x).1 = x.1.1 :=
  rfl

@[simp] theorem associator_hom_apply_2_1 {X Y Z : TopCat.{u}} {x} :
    ((α_ X Y Z).hom x).2.1 = x.1.2 :=
  rfl

@[simp] theorem associator_hom_apply_2_2 {X Y Z : TopCat.{u}} {x} :
    ((α_ X Y Z).hom x).2.2 = x.2 :=
  rfl

@[simp] theorem associator_inv_apply_1_1 {X Y Z : TopCat.{u}} {x} :
    ((α_ X Y Z).inv x).1.1 = x.1 :=
  rfl

@[simp] theorem associator_inv_apply_1_2 {X Y Z : TopCat.{u}} {x} :
    ((α_ X Y Z).inv x).1.2 = x.2.1 :=
  rfl

@[simp] theorem associator_inv_apply_2 {X Y Z : TopCat.{u}} {x} :
    ((α_ X Y Z).inv x).2 = x.2.2 :=
  rfl

@[simp]
theorem braiding_hom_apply {X Y : TopCat.{u}} {x : X} {y : Y} :
    (β_ X Y).hom (x, y) = (y, x) :=
  rfl

@[simp]
theorem braiding_inv_apply {X Y : TopCat.{u}} {x : X} {y : Y} :
    (β_ X Y).inv (y, x) = (x, y) :=
  rfl

@[simp]
protected theorem lift_apply {X Y Z : TopCat.{u}} {f : X ⟶ Y} {g : X ⟶ Z} {x : X} :
    CartesianMonoidalCategory.lift f g x = (f x, g x) :=
  rfl

/-- The unit interval, as an object of `TopCat`. -/
@[implicit_reducible]
def I : TopCat.{u} := ↧(ULift unitInterval)

instance : LocallyCompactSpace I :=
  inferInstanceAs (LocallyCompactSpace (ULift unitInterval))

namespace I

/-- The unit interval `TopCat.I` is homeomorphic to `unitInterval`. -/
def homeomorph : I ≃ₜ unitInterval := Homeomorph.ulift

@[ext]
lemma ext {x y : I.{u}} (h : homeomorph x = homeomorph y) : x = y :=
  homeomorph.injective h

/-- The symmetrization map `TopCat.I ⟶ TopCat.I`. -/
def symm : I.{u} ⟶ I :=
  ofHom ⟨homeomorph.symm ∘ unitInterval.symm ∘ homeomorph, by fun_prop⟩

@[simp]
lemma homeomorph_symm (x : I) :
    homeomorph (symm x) = unitInterval.symm (homeomorph x) := rfl

instance : OfNat I.{u} 0 := ⟨homeomorph.symm 0⟩
instance : OfNat I.{u} 1 := ⟨homeomorph.symm 1⟩

@[simp] lemma homeomorph_zero : homeomorph (0 : I.{u}) = 0 := by simp [OfNat.ofNat]
@[simp] lemma homeomorph_one : homeomorph (1 : I.{u}) = 1 := by simp [OfNat.ofNat]
@[simp] lemma symm_one : I.symm 1 = 0 := by aesop
@[simp] lemma symm_zero : I.symm 0 = 1 := by aesop

end I

open CartesianMonoidalCategory

/-- The inclusion `X ⟶ X ⊗ I` given by `0 : I` for `X : TopCat`. -/
noncomputable def ι₀ {X : TopCat.{u}} : X ⟶ X ⊗ I :=
  lift (𝟙 X) (const 0)

@[reassoc (attr := simp)]
lemma ι₀_comp {X Y : TopCat.{u}} (f : X ⟶ Y) : ι₀ ≫ f ▷ _ = f ≫ ι₀ := rfl

@[reassoc (attr := simp)]
lemma ι₀_fst (X : TopCat.{u}) : ι₀ ≫ fst X _ = 𝟙 X := rfl

@[reassoc (attr := simp)]
lemma ι₀_snd (X : TopCat.{u}) : ι₀ ≫ snd X _ = TopCat.const 0 := rfl

@[simp] lemma ι₀_apply {X : TopCat.{u}} (x : X) : ι₀ x = ⟨x, 0⟩ := rfl

/-- The inclusion `X ⟶ X ⊗ I` given by `1 : I` for `X : TopCat`. -/
noncomputable def ι₁ {X : TopCat.{u}} : X ⟶ X ⊗ I :=
  lift (𝟙 X) (const 1)

@[reassoc (attr := simp)]
lemma ι₁_comp {X Y : TopCat.{u}} (f : X ⟶ Y) : ι₁ ≫ f ▷ _ = f ≫ ι₁ := rfl

@[reassoc (attr := simp)]
lemma ι₁_fst (X : TopCat.{u}) : ι₁ ≫ fst X _ = 𝟙 X := rfl

@[reassoc (attr := simp)]
lemma ι₁_snd (X : TopCat.{u}) : ι₁ ≫ snd X _ = const 1 := rfl

@[simp]
lemma ι₁_apply {X : TopCat.{u}} (x : X) : ι₁ x = ⟨x, 1⟩ := rfl

end TopCat

/-!
Unfortunately, `↥(X ⊗ Y)` is not reducibly def-eq to `↥X × ↥Y`. In some cases the unification hint
below helps, but most often we need to duplicate API over from `Prod`.  Similar statements hold
for `𝟙_ TopCat` as well.
-/
namespace TopCat

open CategoryTheory MonoidalCategory SemiCartesianMonoidalCategory Limits Topology

/-- The carrier of `X ⊗ Y` unifies with the product of the carriers. -/
unif_hint tensorObjCarrier (X₁ X₂ Y₁ Y₂ : TopCat.{u}) where
X₁ ≟ X₂
Y₁ ≟ Y₂ ⊢ ↥(X₁ ⊗ Y₁) ≟ (↥X₂ × ↥Y₂)

@[ext]
lemma tensorObj_ext {X Y : TopCat} (x y : ↥(X ⊗ Y)) (h : x.fst = y.fst) (h' : x.snd = y.snd) :
    x = y := by
  fapply Prod.ext
  exacts [h, h']

@[simp]
lemma specializes_tensorObj {X Y : TopCat} (x₁ x₂ : ↥X) (y₁ y₂ : ↥Y) :
    @Specializes ↥(X ⊗ Y) _ (x₁, y₁) (x₂, y₂) ↔ (x₁ ⤳ x₂ ∧ y₁ ⤳ y₂) :=
  specializes_prod

instance {X Y : TopCat} [Finite X] [Finite Y] : Finite ↥(X ⊗ Y) :=
  inferInstanceAs <| Finite (↥X × ↥Y)

/-- We choose `of PUnit` as the canonical corepresenting object of the forgetful functor in
`TopCat`. -/
@[simps -isSimp]
def forgetCorepr : ConcreteCategory.ForgetCorepresentableBy (𝟙_ TopCat.{u}) :=
  { homEquiv := { toFun f := f ⟨⟩, invFun y := TopCat.ofHom <| .const _ y } }

instance : (forget TopCat).IsCorepresentable := forgetCorepr.isCorepresentable

/-- The continuous map `fun ⟨⟩ ↦ x` for some `x : X` in `TopCat`. -/
abbrev homOfElement {X : TopCat.{u}} (x : X) : (𝟙_ TopCat.{u}) ⟶ X := forgetCorepr.homOfElement x

noncomputable instance instUniqueTensorUnit : Unique (𝟙_ TopCat.{u}) :=
  Equiv.unique
    (homeoOfIso (IsTerminal.uniqueUpToIso isTerminalTensorUnit TopCat.isTerminalPUnit)).toEquiv

@[reassoc (attr := simp)]
lemma comp_homOfElement {X Y : TopCat.{u}} (f : X ⟶ 𝟙_ TopCat.{u}) (y : Y) :
    f ≫ TopCat.homOfElement y = ConcreteCategory.ofHom (.const X y) := by
  ext; simp [Hom.hom]

end TopCat
