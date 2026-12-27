import Mathlib.Tactic.Simps.Generalized
import Mathlib.CategoryTheory.Limits.Shapes.Equalizers

/-! # `simps!!` and `@[implicit_reducible]` bundled objects

Generalized projections apply to morphisms between `A.X` and `B.X`, where `A` and `B` are
`@[implicit_reducible]` definitions of bundled objects whose underlying objects are (co)limits. -/

open CategoryTheory Limits

namespace SimpsGenImplicitTest

variable {C : Type*} [Category* C] {X Y X' Y' : C} (f g : X ⟶ Y) (f' g' : X' ⟶ Y')

structure Obj (C : Type*) [Category* C] where
  X : C

structure Hom (A B : Obj C) where
  hom : A.X ⟶ B.X

section Coequalizer
variable [HasCoequalizers C] (p : X ⟶ X') (q : Y ⟶ Y') (wf : f ≫ q = p ≫ f') (wg : g ≫ q = p ≫ g')

@[implicit_reducible] noncomputable def coeq : Obj C := ⟨coequalizer f g⟩

@[simps!!]
noncomputable def map : Hom (coeq f g) (coeq f' g') :=
  ⟨colimMap (parallelPairHom f g f' g' p q wf wg)⟩

example : coequalizer.π f g ≫ (map f g f' g' p q wf wg).hom = q ≫ coequalizer.π f' g' :=
  map_π_hom f g f' g' p q wf wg
example : coequalizer.π f g ≫ (map f g f' g' p q wf wg).hom = q ≫ coequalizer.π f' g' := by simp
example {W : C} (k : Y' ⟶ W) (h : f' ≫ k = g' ≫ k) :
    (map f g f' g' p q wf wg).hom ≫ coequalizer.desc k h =
      coequalizer.desc (q ≫ k) (by rw [reassoc_of% wf, reassoc_of% wg, h]) :=
  map_hom_desc f g f' g' p q wf wg k h

/-- Not unfolded, as it is not `@[implicit_reducible]`. -/
noncomputable def coeq' : Obj C := ⟨coequalizer f g⟩

@[simps!!]
noncomputable def map' : Hom (coeq' f g) (coeq' f' g') :=
  ⟨colimMap (parallelPairHom f g f' g' p q wf wg)⟩

example : (map' f g f' g' p q wf wg).hom = colimMap (parallelPairHom f g f' g' p q wf wg) :=
  map'_hom f g f' g' p q wf wg

end Coequalizer

section Equalizer
variable [HasEqualizers C]

@[implicit_reducible] noncomputable def eq₁ : Obj C := ⟨equalizer f g⟩
@[implicit_reducible] noncomputable def eq₂ : Obj C := eq₁ f g

/-- Several unfolding steps are needed. -/
@[simps!!]
noncomputable def swap : Hom (eq₂ f g) (eq₂ g f) :=
  ⟨equalizer.lift (equalizer.ι f g) (equalizer.condition f g).symm⟩

example : (swap f g).hom ≫ equalizer.ι g f = equalizer.ι f g := swap_hom_ι f g

end Equalizer

end SimpsGenImplicitTest
