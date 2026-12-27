import Mathlib.Tactic.Simps.Generalized
import Mathlib.CategoryTheory.Limits.Shapes.Kernels
import Mathlib.CategoryTheory.Limits.Shapes.Pullback.HasPullback
import Mathlib.CategoryTheory.Limits.Shapes.Products
import Mathlib.CategoryTheory.Limits.Shapes.WideEqualizers

/-! # `simps!!` with the generalized projections registered in Mathlib -/

open CategoryTheory Limits

namespace SimpsGenMathlibTest

variable {C : Type*} [Category* C]

section Prod
variable {X Y : C} [HasBinaryProduct X Y] [HasBinaryProduct Y X]

@[simps!!]
noncomputable def braid : X ⨯ Y ≅ Y ⨯ X := prod.braiding X Y

@[simps!!]
def fan {W : C} (a : W ⟶ X) (b : W ⟶ Y) : BinaryFan X Y := BinaryFan.mk a b

@[simps!!]
noncomputable def fanIsLimit : IsLimit (BinaryFan.mk (prod.fst : X ⨯ Y ⟶ X) prod.snd) :=
  prodIsProd X Y

example : (braid (X := X) (Y := Y)).hom ≫ prod.fst = prod.snd := braid_hom_fst
example : (braid (X := X) (Y := Y)).inv ≫ prod.snd = prod.fst := braid_inv_snd
example {W : C} (a : W ⟶ X) (b : W ⟶ Y) : prod.lift a b ≫ braid.hom = prod.lift b a :=
  braid_lift_hom a b
example {W : C} (a : W ⟶ X) (b : W ⟶ Y) : (fan a b).fst = a := fan_fst a b
#guard_msgs (drop error) in #check fan_π_app
-- `prod.lift f g` unfolds to the right-hand side, which `simps!!` doesn't fold back
example {W : C} (f : W ⟶ X) (g : W ⟶ Y) : BinaryFan.IsLimit.lift fanIsLimit f g = prod.lift f g :=
  fanIsLimit_lift f g
end Prod

section Coprod
variable {X Y : C} [HasBinaryCoproduct X Y] [HasBinaryCoproduct Y X]

@[simps!!]
noncomputable def cobraid : X ⨿ Y ≅ Y ⨿ X := coprod.braiding X Y

example : coprod.inl ≫ (cobraid (X := X) (Y := Y)).hom = coprod.inr := cobraid_inl_hom
example {W : C} (a : Y ⟶ W) (b : X ⟶ W) : cobraid.hom ≫ coprod.desc a b = coprod.desc b a :=
  cobraid_hom_desc a b
end Coprod

section Pi
variable {β : Type*} [HasProductsOfShape β C] {f g : β → C}

@[simps!!]
noncomputable def toPi {W : C} (p : ∀ b, W ⟶ f b) : W ⟶ ∏ᶜ f := Pi.lift p

@[simps!!]
noncomputable def piIso (p : ∀ b, f b ≅ g b) : ∏ᶜ f ≅ ∏ᶜ g := Pi.mapIso p

example {W : C} (p : ∀ b, W ⟶ f b) (b : β) : toPi p ≫ Pi.π f b = p b := toPi_π p b
example (p : ∀ b, f b ≅ g b) (b : β) : (piIso p).hom ≫ Pi.π g b = Pi.π f b ≫ (p b).hom :=
  piIso_hom_π p b
example (p : ∀ b, f b ≅ g b) {W : C} (q : ∀ b, W ⟶ f b) :
    Pi.lift q ≫ (piIso p).hom = Pi.lift fun b => q b ≫ (p b).hom :=
  piIso_lift_hom p q
end Pi

section Sigma
variable {β : Type*} [HasCoproductsOfShape β C] {f g : β → C}

@[simps!!]
noncomputable def fromSigma {W : C} (p : ∀ b, f b ⟶ W) : ∐ f ⟶ W := Sigma.desc p

@[simps!!]
noncomputable def sigmaIso (p : ∀ b, f b ≅ g b) : ∐ f ≅ ∐ g := Sigma.mapIso p

example {W : C} (p : ∀ b, f b ⟶ W) (b : β) : Sigma.ι f b ≫ fromSigma p = p b := ι_fromSigma p b
example (p : ∀ b, f b ≅ g b) (b : β) : Sigma.ι f b ≫ (sigmaIso p).hom = (p b).hom ≫ Sigma.ι g b :=
  sigmaIso_ι_hom p b
example (p : ∀ b, f b ≅ g b) {W : C} (q : ∀ b, g b ⟶ W) :
    (sigmaIso p).hom ≫ Sigma.desc q = Sigma.desc fun b => (p b).hom ≫ q b :=
  sigmaIso_hom_desc p q
end Sigma

section PullbackCone
variable {X Y Z : C} (f : X ⟶ Z) (g : Y ⟶ Z) [HasPullback f g]

@[simps!!]
noncomputable def pbIsLimit :
    IsLimit (PullbackCone.mk (pullback.fst f g) (pullback.snd f g) pullback.condition) :=
  pullbackIsPullback f g

example {W : C} (h : W ⟶ X) (k : W ⟶ Y) (w : h ≫ f = k ≫ g) :
    PullbackCone.IsLimit.lift (pbIsLimit f g) h k w = pullback.lift h k w :=
  pbIsLimit_lift f g h k w
end PullbackCone

section Cokernel
variable [HasZeroMorphisms C] {X Y Z : C} (f : X ⟶ Y) (g : Y ⟶ Z) [Epi f] [HasCokernel g]

@[simps!!]
noncomputable def ckIso [HasCokernel (f ≫ g)] : cokernel (f ≫ g) ≅ cokernel g :=
  cokernelEpiComp g f

example [HasCokernel (f ≫ g)] : cokernel.π (f ≫ g) ≫ (ckIso f g).hom = cokernel.π g :=
  ckIso_π_hom f g
example [HasCokernel (f ≫ g)] {W : C} (k : Z ⟶ W) (w : g ≫ k = 0) :
    (ckIso f g).hom ≫ cokernel.desc g k w = cokernel.desc (f ≫ g) k (by simp [w]) :=
  ckIso_hom_desc f g k w
-- the lemmas are about `cokernel.π`, not `coequalizer.π _ 0`, which it unfolds to
#guard_msgs (drop error) in #check ckIso_π_hom_1
end Cokernel

section WideEqualizer
variable {J : Type*} [Nonempty J] {X Y X' Y' : C} {f : J → (X ⟶ Y)} {f' : J → (X' ⟶ Y')}
  (p : X ⟶ X') (q : Y ⟶ Y') (w : ∀ j, f j ≫ q = p ≫ f' j)

@[simps!!]
noncomputable def tri {W : C} (k : W ⟶ X) (h : ∀ j₁ j₂, k ≫ f j₁ = k ≫ f j₂) : Trident f := Trident.ofι k h

example {W : C} (k : W ⟶ X) (h : ∀ j₁ j₂, k ≫ f j₁ = k ≫ f j₂) : (tri k h).ι = k := tri_ι k h
-- `π` is replaced by `ι`
#guard_msgs (drop error) in #check tri_π_app

variable [HasWideEqualizer f] [HasWideEqualizer f']

@[simps!!]
noncomputable def weqMap : wideEqualizer f ⟶ wideEqualizer f' :=
  wideEqualizer.lift (wideEqualizer.ι f ≫ p) fun j₁ j₂ => by
    simp only [Category.assoc, ← w, wideEqualizer.condition_assoc f j₁ j₂]

example : weqMap p q w ≫ wideEqualizer.ι f' = wideEqualizer.ι f ≫ p := weqMap_ι p q w
example {W : C} (k : X' ⟶ W) :
    weqMap p q w ≫ wideEqualizer.ι f' ≫ k = wideEqualizer.ι f ≫ p ≫ k := by simp
end WideEqualizer

section WideCoequalizer
variable {J : Type*} [Nonempty J] {X Y X' Y' : C} {f : J → (X ⟶ Y)} {f' : J → (X' ⟶ Y')}
  (p : X ⟶ X') (q : Y ⟶ Y') (w : ∀ j, f j ≫ q = p ≫ f' j)
  [HasWideCoequalizer f] [HasWideCoequalizer f']

@[simps!!]
noncomputable def wcoeqMap : wideCoequalizer f ⟶ wideCoequalizer f' :=
  wideCoequalizer.desc (q ≫ wideCoequalizer.π f') fun j₁ j₂ => by
    simp only [reassoc_of% w, wideCoequalizer.condition f' j₁ j₂]

@[simps!!]
noncomputable def wcoeqIso (e : wideCoequalizer f ≅ wideCoequalizer f') :
    wideCoequalizer f ≅ wideCoequalizer f' := e ≪≫ Iso.refl _

example : wideCoequalizer.π f ≫ wcoeqMap p q w = q ≫ wideCoequalizer.π f' := π_wcoeqMap p q w
example {W : C} (k : Y' ⟶ W) (h : ∀ j₁ j₂, f' j₁ ≫ k = f' j₂ ≫ k) :
    wcoeqMap p q w ≫ wideCoequalizer.desc k h =
      wideCoequalizer.desc (q ≫ k) (fun j₁ j₂ => by simp only [reassoc_of% w, h j₁ j₂]) :=
  wcoeqMap_desc p q w k h
example (e : wideCoequalizer f ≅ wideCoequalizer f') :
    wideCoequalizer.π f ≫ (wcoeqIso e).hom = wideCoequalizer.π f ≫ e.hom :=
  wcoeqIso_π_hom e
end WideCoequalizer

/-! ### Duals, from the registrations generated by `to_dual` -/

section Pushout
variable {X Y Z : C} {f : X ⟶ Y} {g : X ⟶ Z}

@[simps!!]
def cocone {W : C} (a : Y ⟶ W) (b : Z ⟶ W) (w : f ≫ a = g ≫ b) : PushoutCocone f g :=
  PushoutCocone.mk a b w

example {W : C} (a : Y ⟶ W) (b : Z ⟶ W) (w : f ≫ a = g ≫ b) : (cocone a b w).inl = a :=
  cocone_inl a b w
-- `ι` is replaced by `inl` and `inr`
#guard_msgs (drop error) in #check cocone_ι_app

variable [HasPushout f g] [HasPushout g f]

@[simps!!]
noncomputable def poSwap : pushout f g ≅ pushout g f := pushoutSymmetry f g

example : pushout.inl f g ≫ poSwap.hom = pushout.inr g f := poSwap_inl_hom
example {W : C} (a : Z ⟶ W) (b : Y ⟶ W) (w : g ≫ a = f ≫ b) :
    poSwap.hom ≫ pushout.desc a b w = pushout.desc b a w.symm :=
  poSwap_hom_desc a b w
end Pushout

/-! ### `to_dual (attr := simps!!)` -/

section ToDual
variable {X Y Z : C} {f : X ⟶ Z} {g : Y ⟶ Z} [HasPullback f g] [HasPullback g f]

/-- An isomorphism between pullbacks. -/
@[to_dual (attr := simps!!) pushoutSwap /-- An isomorphism between pushouts. -/]
noncomputable def pbSwap : pullback f g ≅ pullback g f := pullbackSymmetry f g

example : pbSwap.hom ≫ pullback.fst g f = pullback.snd f g := pbSwap_hom_fst

open Lean in
run_meta do
  for (src, tgt) in [(``pbSwap_hom_fst, ``pushoutSwap_inl_inv),
      (``pbSwap_lift_hom, ``pushoutSwap_inv_desc)]
    do
    let some tgt' := Mathlib.Tactic.Translate.findTranslationName? (← getEnv)
      Mathlib.Tactic.ToDual.data src | throwError "{src} has no translation"
    unless tgt' == tgt do throwError "{src} is translated to {tgt'}, not {tgt}"
end ToDual

end SimpsGenMathlibTest
