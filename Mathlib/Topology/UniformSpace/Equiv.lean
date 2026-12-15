/-
Copyright (c) 2022 Anatole Dedecker. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Patrick Massot, Sébastien Gouëzel, Zhouhang Zhou, Reid Barton,
Anatole Dedecker
-/
module

public import Mathlib.Topology.UniformSpace.Pi

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Uniform isomorphisms

This file defines uniform isomorphisms between two uniform spaces. They are bijections with both
directions uniformly continuous. We denote uniform isomorphisms with the notation `≃ᵤ`.

## Main definitions

* `UniformEquiv X β`: The type of uniform isomorphisms from `X` to `β`.
  This type can be denoted using the following notation: `X ≃ᵤ β`.
-/

@[expose] public section

open Set Filter

universe u v

variable {X : Type u} {Y : Type*} {Z : Type*} {W : Type*}

-- not all spaces are homeomorphic to each other
/-- Uniform isomorphism between `X` and `Y` -/
structure UniformEquiv (X : Type*) (Y : Type*) [UniformSpace X] [UniformSpace Y] extends
  X ≃ Y where
  /-- Uniform continuity of the function -/
  uniformContinuous_toFun : UniformContinuous toFun
  /-- Uniform continuity of the inverse -/
  uniformContinuous_invFun : UniformContinuous invFun

/-- Uniform isomorphism between `X` and `Y` -/
infixl:25 " ≃ᵤ " => UniformEquiv

namespace UniformEquiv

variable [UniformSpace X] [UniformSpace Y] [UniformSpace Z] [UniformSpace W]

theorem toEquiv_injective : Function.Injective (toEquiv : X ≃ᵤ Y → X ≃ Y)
  | ⟨e, h₁, h₂⟩, ⟨e', h₁', h₂'⟩, h => by simpa only [mk.injEq]

@[macro_inline]
instance : EquivLike (X ≃ᵤ Y) X Y where
  coe h := h.toEquiv
  inv h := h.toEquiv.symm
  left_inv h := h.left_inv
  right_inv h := h.right_inv
  coe_injective' _ _ H _ := toEquiv_injective <| DFunLike.ext' H

@[simp]
theorem uniformEquiv_mk_coe (a : Equiv X Y) (b c) : (UniformEquiv.mk a b c : X → Y) = a :=
  rfl

/-- Inverse of a uniform isomorphism. -/
protected def symm (h : X ≃ᵤ Y) : Y ≃ᵤ X where
  uniformContinuous_toFun := h.uniformContinuous_invFun
  uniformContinuous_invFun := h.uniformContinuous_toFun
  toEquiv := h.toEquiv.symm

/-- See {library_note}`custom simps projection`. We need to specify this projection explicitly
  in this case, because it is a composition of multiple projections. -/
def Simps.apply (h : X ≃ᵤ Y) : X → Y :=
  h

/-- See {library_note}`custom simps projection` -/
def Simps.symm_apply (h : X ≃ᵤ Y) : Y → X :=
  h.symm

initialize_simps_projections UniformEquiv (toFun → apply, invFun → symm_apply)

@[simp]
theorem coe_toEquiv (h : X ≃ᵤ Y) : ⇑h.toEquiv = h :=
  rfl

@[simp]
theorem coe_symm_toEquiv (h : X ≃ᵤ Y) : ⇑h.toEquiv.symm = h.symm :=
  rfl

@[ext]
theorem ext {h h' : X ≃ᵤ Y} (H : ∀ x, h x = h' x) : h = h' :=
  toEquiv_injective <| Equiv.ext H

/-- Identity map as a uniform isomorphism. -/
@[simps! -fullyApplied apply]
protected def refl (X : Type*) [UniformSpace X] : X ≃ᵤ X where
  uniformContinuous_toFun := uniformContinuous_id
  uniformContinuous_invFun := uniformContinuous_id
  toEquiv := Equiv.refl X

/-- Composition of two uniform isomorphisms. -/
protected def trans (h₁ : X ≃ᵤ Y) (h₂ : Y ≃ᵤ Z) : X ≃ᵤ Z where
  uniformContinuous_toFun := h₂.uniformContinuous_toFun.comp h₁.uniformContinuous_toFun
  uniformContinuous_invFun := h₁.uniformContinuous_invFun.comp h₂.uniformContinuous_invFun
  toEquiv := Equiv.trans h₁.toEquiv h₂.toEquiv

@[simp]
theorem trans_apply (h₁ : X ≃ᵤ Y) (h₂ : Y ≃ᵤ Z) (a : X) : h₁.trans h₂ a = h₂ (h₁ a) :=
  rfl

@[simp]
theorem uniformEquiv_mk_coe_symm (a : Equiv X Y) (b c) :
    ((UniformEquiv.mk a b c).symm : Y → X) = a.symm :=
  rfl

@[simp]
theorem refl_symm : (UniformEquiv.refl X).symm = UniformEquiv.refl X :=
  rfl

protected theorem uniformContinuous (h : X ≃ᵤ Y) : UniformContinuous h :=
  h.uniformContinuous_toFun

@[continuity]
protected theorem continuous (h : X ≃ᵤ Y) : Continuous h :=
  h.uniformContinuous.continuous

protected theorem uniformContinuous_symm (h : X ≃ᵤ Y) : UniformContinuous h.symm :=
  h.uniformContinuous_invFun

-- otherwise `by continuity` can't prove continuity of `h.to_equiv.symm`
@[continuity]
protected theorem continuous_symm (h : X ≃ᵤ Y) : Continuous h.symm :=
  h.uniformContinuous_symm.continuous

/-- A uniform isomorphism as a homeomorphism. -/
protected def toHomeomorph (e : X ≃ᵤ Y) : X ≃ₜ Y :=
  { e.toEquiv with
    continuous_toFun := e.continuous
    continuous_invFun := e.continuous_symm }

lemma toHomeomorph_apply (e : X ≃ᵤ Y) : (e.toHomeomorph : X → Y) = e := rfl

lemma toHomeomorph_symm_apply (e : X ≃ᵤ Y) : (e.toHomeomorph.symm : Y → X) = e.symm := rfl

@[simp]
theorem apply_symm_apply (h : X ≃ᵤ Y) (y : Y) : h (h.symm y) = y :=
  h.toEquiv.apply_symm_apply y

@[simp]
theorem symm_apply_apply (h : X ≃ᵤ Y) (x : X) : h.symm (h x) = x :=
  h.toEquiv.symm_apply_apply x

protected theorem bijective (h : X ≃ᵤ Y) : Function.Bijective h :=
  h.toEquiv.bijective

protected theorem injective (h : X ≃ᵤ Y) : Function.Injective h :=
  h.toEquiv.injective

protected theorem surjective (h : X ≃ᵤ Y) : Function.Surjective h :=
  h.toEquiv.surjective

/-- Change the uniform equiv `f` to make the inverse function definitionally equal to `g`. -/
def changeInv (f : X ≃ᵤ Y) (g : Y → X) (hg : Function.RightInverse g f) : X ≃ᵤ Y :=
  have : g = f.symm :=
    funext fun x => calc
      g x = f.symm (f (g x)) := (f.left_inv (g x)).symm
      _ = f.symm x := by rw [hg x]
  { toFun := f
    invFun := g
    left_inv := by convert! f.left_inv
    right_inv := by convert! f.right_inv using 1
    uniformContinuous_toFun := f.uniformContinuous
    uniformContinuous_invFun := by convert f.symm.uniformContinuous }

@[simp]
theorem symm_comp_self (h : X ≃ᵤ Y) : (h.symm : Y → X) ∘ h = id :=
  funext h.symm_apply_apply

@[simp]
theorem self_comp_symm (h : X ≃ᵤ Y) : (h : X → Y) ∘ h.symm = id :=
  funext h.apply_symm_apply

theorem range_coe (h : X ≃ᵤ Y) : range h = univ := by simp

theorem image_symm (h : X ≃ᵤ Y) : image h.symm = preimage h :=
  funext h.symm.toEquiv.image_eq_preimage_symm

theorem preimage_symm (h : X ≃ᵤ Y) : preimage h.symm = image h :=
  (funext h.toEquiv.image_eq_preimage_symm).symm

@[simp]
theorem image_preimage (h : X ≃ᵤ Y) (s : Set Y) : h '' h ⁻¹' s = s :=
  h.toEquiv.image_preimage s

@[simp]
theorem preimage_image (h : X ≃ᵤ Y) (s : Set X) : h ⁻¹' h '' s = s :=
  h.toEquiv.preimage_image s

theorem isUniformInducing (h : X ≃ᵤ Y) : IsUniformInducing h :=
  IsUniformInducing.of_comp h.uniformContinuous h.symm.uniformContinuous <| by
    simp only [symm_comp_self, IsUniformInducing.id]

@[simp]
theorem comp_uniformContinuous_iff (h : X ≃ᵤ Y) {f : Z → X} :
    UniformContinuous (h ∘ f) ↔ UniformContinuous f :=
  h.isUniformInducing.uniformContinuous_iff.symm

@[simp]
theorem comp_uniformContinuous_iff' (h : X ≃ᵤ Y) {f : Y → Z} :
    UniformContinuous (f ∘ h) ↔ UniformContinuous f :=
  ⟨fun hf ↦ by simpa [Function.comp_assoc, self_comp_symm] using hf.comp h.uniformContinuous_symm,
    fun hf ↦ hf.comp h.uniformContinuous⟩

theorem comp_uniformContinuousOn_iff (h : X ≃ᵤ Y) (f : Z → X) (s : Set Z) :
    UniformContinuousOn (h ∘ f) s ↔ UniformContinuousOn f s :=
  h.isUniformInducing.uniformContinuousOn_iff.symm

theorem comap_eq (h : X ≃ᵤ Y) : UniformSpace.comap h ‹_› = ‹_› :=
  h.isUniformInducing.comap_uniformSpace

lemma isUniformEmbedding (h : X ≃ᵤ Y) : IsUniformEmbedding h := ⟨h.isUniformInducing, h.injective⟩

theorem completeSpace_iff (h : X ≃ᵤ Y) : CompleteSpace X ↔ CompleteSpace Y :=
  completeSpace_congr h.isUniformEmbedding

/-- Uniform equiv given a uniform embedding. -/
noncomputable def ofIsUniformEmbedding (f : X → Y) (hf : IsUniformEmbedding f) :
    X ≃ᵤ Set.range f where
  uniformContinuous_toFun := hf.isUniformInducing.uniformContinuous.subtype_mk _
  uniformContinuous_invFun := by
    rw [hf.isUniformInducing.uniformContinuous_iff, Equiv.invFun_as_coe,
      Equiv.self_comp_ofInjective_symm]
    exact uniformContinuous_subtypeVal
  toEquiv := Equiv.ofInjective f hf.injective

/-- If two sets are equal, then they are uniformly equivalent. -/
def setCongr {s t : Set X} (h : s = t) : s ≃ᵤ t where
  uniformContinuous_toFun := uniformContinuous_subtypeVal.subtype_mk _
  uniformContinuous_invFun := uniformContinuous_subtypeVal.subtype_mk _
  toEquiv := Set.equivOfEq h

/-- Product of two uniform isomorphisms. -/
def prodCongr (h₁ : X ≃ᵤ Y) (h₂ : Z ≃ᵤ W) : X × Z ≃ᵤ Y × W where
  uniformContinuous_toFun :=
    (h₁.uniformContinuous.comp uniformContinuous_fst).prodMk
      (h₂.uniformContinuous.comp uniformContinuous_snd)
  uniformContinuous_invFun :=
    (h₁.symm.uniformContinuous.comp uniformContinuous_fst).prodMk
      (h₂.symm.uniformContinuous.comp uniformContinuous_snd)
  toEquiv := h₁.toEquiv.prodCongr h₂.toEquiv

@[simp]
theorem prodCongr_symm (h₁ : X ≃ᵤ Y) (h₂ : Z ≃ᵤ W) :
    (h₁.prodCongr h₂).symm = h₁.symm.prodCongr h₂.symm :=
  rfl

@[simp]
theorem coe_prodCongr (h₁ : X ≃ᵤ Y) (h₂ : Z ≃ᵤ W) : ⇑(h₁.prodCongr h₂) = Prod.map h₁ h₂ :=
  rfl

section

variable (X Y Z)

/-- `X × Y` is uniformly isomorphic to `Y × X`. -/
def prodComm : X × Y ≃ᵤ Y × X where
  uniformContinuous_toFun := uniformContinuous_snd.prodMk uniformContinuous_fst
  uniformContinuous_invFun := uniformContinuous_snd.prodMk uniformContinuous_fst
  toEquiv := Equiv.prodComm X Y

@[simp]
theorem prodComm_symm : (prodComm X Y).symm = prodComm Y X :=
  rfl

@[simp]
theorem coe_prodComm : ⇑(prodComm X Y) = Prod.swap :=
  rfl

@[simp]
theorem prodComm_trans_prodComm : (prodComm X Y).trans (prodComm Y X) = .refl _ := rfl

/-- `(X × Y) × Z` is uniformly isomorphic to `X × (Y × Z)`. -/
def prodAssoc : (X × Y) × Z ≃ᵤ X × Y × Z where
  uniformContinuous_toFun :=
    (uniformContinuous_fst.comp uniformContinuous_fst).prodMk
      ((uniformContinuous_snd.comp uniformContinuous_fst).prodMk uniformContinuous_snd)
  uniformContinuous_invFun :=
    (uniformContinuous_fst.prodMk (uniformContinuous_fst.comp
      uniformContinuous_snd)).prodMk (uniformContinuous_snd.comp uniformContinuous_snd)
  toEquiv := Equiv.prodAssoc X Y Z

/-- `X × {*}` is uniformly isomorphic to `X`. -/
@[simps! -fullyApplied apply]
def prodPUnit : X × PUnit ≃ᵤ X where
  toEquiv := Equiv.prodPUnit X
  uniformContinuous_toFun := uniformContinuous_fst
  uniformContinuous_invFun := uniformContinuous_id.prodMk uniformContinuous_const

/-- `{*} × X` is uniformly isomorphic to `X`. -/
def punitProd : PUnit × X ≃ᵤ X :=
  (prodComm _ _).trans (prodPUnit _)

@[simp]
theorem coe_punitProd : ⇑(punitProd X) = Prod.snd :=
  rfl

/-- `Equiv.piCongrLeft` as a uniform isomorphism: this is the natural isomorphism
`Π i, X (e i) ≃ᵤ Π j, X j` obtained from a bijection `ι ≃ ι'`. -/
@[simps toEquiv, simps! -isSimp apply]
def piCongrLeft {ι ι' : Type*} {X : ι' → Type*} [∀ j, UniformSpace (X j)]
    (e : ι ≃ ι') : (∀ i, X (e i)) ≃ᵤ ∀ j, X j where
  uniformContinuous_toFun := uniformContinuous_pi.mpr <| e.forall_congr_right.mp fun i ↦ by
    simpa only [Equiv.toFun_as_coe, Equiv.piCongrLeft_apply_apply] using
      Pi.uniformContinuous_proj _ i
  uniformContinuous_invFun := Pi.uniformContinuous_precomp' _ e
  toEquiv := Equiv.piCongrLeft _ e

@[simp]
lemma piCongrLeft_refl {ι : Type*} {X : ι → Type*} [∀ i, UniformSpace (X i)] :
    piCongrLeft (.refl ι) = .refl (∀ i, X i) :=
  rfl

@[simp]
lemma piCongrLeft_symm_apply {ι ι' : Type*} {X : ι' → Type*} [∀ j, UniformSpace (X j)]
    (e : ι ≃ ι') : ⇑(piCongrLeft (X := X) e).symm = (· <| e ·) :=
  rfl

@[simp]
lemma piCongrLeft_apply_apply {ι ι' : Type*} {X : ι' → Type*} [∀ j, UniformSpace (X j)]
    (e : ι ≃ ι') (x : ∀ i, X (e i)) i : piCongrLeft e x (e i) = x i :=
  Equiv.piCongrLeft_apply_apply ..

/-- `Equiv.piCongrRight` as a uniform isomorphism: this is the natural isomorphism
`Π i, Y₁ i ≃ᵤ Π j, Y₂ i` obtained from uniform isomorphisms `Y₁ i ≃ᵤ Y₂ i` for each `i`. -/
@[simps! apply toEquiv]
def piCongrRight {ι : Type*} {Y₁ Y₂ : ι → Type*} [∀ i, UniformSpace (Y₁ i)]
    [∀ i, UniformSpace (Y₂ i)] (F : ∀ i, Y₁ i ≃ᵤ Y₂ i) : (∀ i, Y₁ i) ≃ᵤ ∀ i, Y₂ i where
  uniformContinuous_toFun := Pi.uniformContinuous_postcomp' _ fun i ↦ (F i).uniformContinuous
  uniformContinuous_invFun := Pi.uniformContinuous_postcomp' _ fun i ↦ (F i).symm.uniformContinuous
  toEquiv := Equiv.piCongrRight fun i => (F i).toEquiv

@[simp]
theorem piCongrRight_symm {ι : Type*} {Y₁ Y₂ : ι → Type*} [∀ i, UniformSpace (Y₁ i)]
    [∀ i, UniformSpace (Y₂ i)] (F : ∀ i, Y₁ i ≃ᵤ Y₂ i) :
    (piCongrRight F).symm = piCongrRight fun i => (F i).symm :=
  rfl

@[simp]
theorem piCongrRight_refl {ι : Type*} {X : ι → Type*} [∀ i, UniformSpace (X i)] :
    piCongrRight (fun i ↦ .refl (X i)) = .refl (∀ i, X i) :=
  rfl

/-- `Equiv.piCongr` as a uniform isomorphism: this is the natural isomorphism
`Π i₁, Y₁ i ≃ᵤ Π i₂, Y₂ i₂` obtained from a bijection `ι₁ ≃ ι₂` and isomorphisms
`Y₁ i₁ ≃ᵤ Y₂ (e i₁)` for each `i₁ : ι₁`. -/
@[simps! apply toEquiv]
def piCongr {ι₁ ι₂ : Type*} {Y₁ : ι₁ → Type*} {Y₂ : ι₂ → Type*}
    [∀ i₁, UniformSpace (Y₁ i₁)] [∀ i₂, UniformSpace (Y₂ i₂)]
    (e : ι₁ ≃ ι₂) (F : ∀ i₁, Y₁ i₁ ≃ᵤ Y₂ (e i₁)) : (∀ i₁, Y₁ i₁) ≃ᵤ ∀ i₂, Y₂ i₂ :=
  (UniformEquiv.piCongrRight F).trans (UniformEquiv.piCongrLeft e)

/-- Uniform equivalence between `ULift X` and `X`. -/
def ulift : ULift.{v, u} X ≃ᵤ X :=
  { Equiv.ulift with
    uniformContinuous_toFun := uniformContinuous_comap
    uniformContinuous_invFun := by
      have hf : IsUniformInducing (@Equiv.ulift.{v, u} X).toFun := ⟨rfl⟩
      simp_rw [hf.uniformContinuous_iff]
      exact uniformContinuous_id }

variable {X} in
/-- `MulOpposite.op` as a uniform equivalence. -/
@[to_additive (attr := simps! apply symm_apply toEquiv)
/-- `AddOpposite.op` as a uniform equivalence. -/]
def _root_.MulOpposite.opUniformEquiv : X ≃ᵤ Xᵐᵒᵖ where
  toEquiv := MulOpposite.opEquiv
  uniformContinuous_toFun := MulOpposite.uniformContinuous_op
  uniformContinuous_invFun := MulOpposite.uniformContinuous_unop

variable {X} in
@[to_additive (attr := simp)]
theorem _root_.completeSpace_mulOpposite_iff : CompleteSpace Xᵐᵒᵖ ↔ CompleteSpace X :=
  MulOpposite.opUniformEquiv.symm.completeSpace_iff

@[to_additive]
instance _root_.CompleteSpace.mulOpposite [CompleteSpace X] : CompleteSpace Xᵐᵒᵖ :=
  completeSpace_mulOpposite_iff.2 ‹CompleteSpace X›

end

/-- If `ι` has a unique element, then `ι → X` is uniformly isomorphic to `X`. -/
@[simps! -fullyApplied]
def funUnique (ι X : Type*) [Unique ι] [UniformSpace X] : (ι → X) ≃ᵤ X where
  toEquiv := Equiv.funUnique ι X
  uniformContinuous_toFun := Pi.uniformContinuous_proj _ _
  uniformContinuous_invFun := uniformContinuous_pi.mpr fun _ => uniformContinuous_id

/-- Uniform isomorphism between dependent functions `Π i : Fin 2, X i` and `X 0 × X 1`. -/
@[simps! -fullyApplied]
def piFinTwo (X : Fin 2 → Type u) [∀ i, UniformSpace (X i)] : (∀ i, X i) ≃ᵤ X 0 × X 1 where
  toEquiv := piFinTwoEquiv X
  uniformContinuous_toFun := (Pi.uniformContinuous_proj _ 0).prodMk (Pi.uniformContinuous_proj _ 1)
  uniformContinuous_invFun :=
    uniformContinuous_pi.mpr <| Fin.forall_fin_two.2 ⟨uniformContinuous_fst, uniformContinuous_snd⟩

/-- Uniform isomorphism between `X² = Fin 2 → X` and `X × X`. -/
@[simps! -fullyApplied]
def finTwoArrow (X : Type*) [UniformSpace X] : (Fin 2 → X) ≃ᵤ X × X :=
  { piFinTwo fun _ => X with toEquiv := finTwoArrowEquiv X }

/-- A subset of a uniform space is uniformly isomorphic to its image under a uniform isomorphism.
-/
def image (e : X ≃ᵤ Y) (s : Set X) : s ≃ᵤ e '' s where
  uniformContinuous_toFun := (e.uniformContinuous.comp uniformContinuous_subtypeVal).subtype_mk _
  uniformContinuous_invFun :=
    (e.symm.uniformContinuous.comp uniformContinuous_subtypeVal).subtype_mk _
  toEquiv := e.toEquiv.image s

/-- A uniform isomorphism `e : X ≃ᵤ Y` lifts to subtypes `{ a : X // p a } ≃ᵤ { b : Y // q b }`
provided `p = q ∘ e`. -/
@[simps!]
def subtype {p : X → Prop} {q : Y → Prop} (e : X ≃ᵤ Y) (h : ∀ a, p a ↔ q (e a)) :
    { a : X // p a } ≃ᵤ { b : Y // q b } where
  uniformContinuous_toFun := by
    simpa [Equiv.coe_subtypeEquiv_eq_map] using e.uniformContinuous.subtype_map _
  uniformContinuous_invFun := by
    simpa [Equiv.coe_subtypeEquiv_eq_map] using e.symm.uniformContinuous.subtype_map _
  __ := e.subtypeEquiv h

end UniformEquiv

/-- A uniform inducing equiv between uniform spaces is a uniform isomorphism. -/
def Equiv.toUniformEquivOfIsUniformInducing [UniformSpace X] [UniformSpace Y] (f : X ≃ Y)
    (hf : IsUniformInducing f) : X ≃ᵤ Y :=
  { f with
    uniformContinuous_toFun := hf.uniformContinuous
    uniformContinuous_invFun := hf.uniformContinuous_iff.2 <| by simpa using uniformContinuous_id }
