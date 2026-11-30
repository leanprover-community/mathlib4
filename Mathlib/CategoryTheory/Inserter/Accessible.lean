/-
Copyright (c) 2026 Robin Carlier. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Robin Carlier
-/
module

public import Mathlib.CategoryTheory.Inserter.Basic
public import Mathlib.CategoryTheory.Presentable.LocallyPresentable
public import Mathlib.CategoryTheory.Presentable.PreservesCardinalPresentable

import Mathlib.CategoryTheory.Inserter.Limits
import Mathlib.CategoryTheory.Presentable.Dense
import Mathlib.CategoryTheory.SmallObject.Iteration.ExtendToSucc
import Mathlib.CategoryTheory.SmallObject.Iteration.FunctorOfCocone
import Mathlib.CategoryTheory.SmallObject.WellOrderInductionData

/-! # Inserter categories are accessible

In this file, we show that categories of inserters are accessible in good situations.

More precisely, let `F G : K ⥤ L` be two `κ`-accessible functors between two κ-accessible
categories, such that `F` preserves `κ`-presentable objects.
Assuming there exists an ordinal `Λ < κ` such that `K` and `L` admit Λ-indexed colimits and such
that `F` and `G` preserve `Λ`-indexed colimits, we show that the category `Inserter F G`
is κ-accessible and that its κ-presentable objects are exactly objects `E : Inserter F G` such that
`E.obj` is a κ-presentable object of `K`.

This is [L. Positselski, *Notes On Limits of Accessible Categories*, Theorem 4.1][positselski2024].
We follow the proof from this reference.

## References

- [L. Positselski, *Notes On Limits of Accessible Categories*][positselski2024]

## TODOs

This file is still in active WIP

-/

namespace CategoryTheory.Inserter

universe w

open Limits

namespace Accessible

variable {K L : Type*} [Category* K] [Category* L] {F G : K ⥤ L} (κ : Cardinal.{w})
    [Fact κ.IsRegular]

/-- If the underlying object of an inserter `X` is κ-presentable, then `X` is κ-presentable. -/
public instance (X : Inserter F G)
    [IsCardinalPresentable X.obj κ] [HasCardinalFilteredColimits K κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ] [F.PreservesCardinalPresentable κ] :
    IsCardinalPresentable X κ := by
  refine IsCardinalPresentable.mk fun I _ _ B b hb ↦ ?_
  have : HasColimitsOfShape I K := HasCardinalFilteredColimits.hasColimitsOfShape _ κ I
  have : PreservesColimitsOfShape I F := F.preservesColimitsOfShape_of_isCardinalAccessible κ I
  have : PreservesColimitsOfShape I G := G.preservesColimitsOfShape_of_isCardinalAccessible κ I
  let hcolimG := isColimitOfPreserves (proj F G ⋙ G) hb
  let hcolim := isColimitOfPreserves (proj F G) hb
  refine ⟨fun f ↦ ?_, fun i f₁ f₂ h ↦ ?_⟩
  · obtain ⟨i, f', hf'⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcolim f.hom
    dsimp at f' hf'
    obtain ⟨j, u, h⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcolimG
      (f₁ := F.map f' ≫ (B.obj i).hom) (f₂ := X.hom ≫ G.map f') (by dsimp; grind)
    refine ⟨j, ⟨f' ≫ (B.map u).hom, by grind⟩, ?_⟩
    ext
    simp [dsimp% congr($(b.ι.naturality u).hom), hf']
  · obtain ⟨j, u, hu⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcolim
      (f₁ := f₁.hom) (f₂ := f₂.hom) congr($(h).hom)
    exact ⟨j, u, by grind⟩

/-
Below, we prove one of the main lemma to prove the main theorem:
this is Lemma 4.5 in [positselski2024].

The lemma says that given a diagram,
```
     F(u)      F(v)
F(S) --> F(T) ---> F(K)
 |                  | Φ
 v                  v
G(T) ------------> G(K)
        G(v)
```
where S and T are κ-presentable objects and u : S → T and v : T ⟶ K are morphisms,
one can find a factorization
```
F(S) --> F(T) ---> F(U) --> F(K)
 |          F(v')   | σ      | Φ
 v                  v        v
G(T) ------------> G(U) --> F(K)
         G(v')
```
where U is κ-presentable.

The main technical difficulty is that if one uses κ-presentability naively, one
only produces a diagram of shape
```
F(S) --> F(T) ---> F(ξ₀) --> F(K)
 |          F(v')   | ψ₀       | Φ
 v                  v          v
G(T) ------------> G(ξ₁) --> F(K)
```
where `ξ₀` and `ξ₁` are not necessarily the same object.

To turn the middle vertical map into an inserter, one must iterate the construction of such diagrams
to construct a chain `ξ₀ ⟶ ξ₁ ⟶ …` by transfinite induction, equipped with natural structure maps
`ψᵢ : F(ξᵢ) ⟶ G(ξᵢ₊₁)`.
Once the chain becomes long enough, one can take its colimit to stabilize those maps:
the ordinal Λ that appears in the hypothesis of the main theorem quantifies this "long enough".

Setting up and carrying out this transfinite induction occupies most of the material below,
the strategy is to encode the partial stages of the induction as a presheaf of types
(`PartialChainUpTo.functor` below) and to record the induction
steps as a `Functor.WellOrderInductionData`, which will let us extract a section
of the presheaf from which we can extract the desired chain. -/

/- In the following, we are going to move very frequently between `Λ`, `Set.Iio _` and `Set.Iic _`.
Most of the time, this requires term annotations and rather boring grind-able proof obligations
so we provide a small discharge tactic that handle all of these and
elaborators to write terms more easily
- `iio% i j` for `⟨i, …⟩ : Set.Iio j`,
- `iic% i j` for `⟨i, _⟩ : Set.Iic j`. -/

/-- Macro for a quick discharger tactic that we will repeatedly use. This is an
optimized grind call for our use case. -/
local macro "valid" : tactic =>
  `(tactic| grind (ematch := 3) (gen := 3)
    +order -ext -etaStruct -extAll -ring +lia -inj -ac -funCC -linarith -mbtc only
      [Subtype.mk_le_mk, Subtype.mk_lt_mk, Order.le_succ_iff_eq_or_le, Order.lt_succ_iff,
        Set.mem_Iic, Set.mem_Iio, Order.IsSuccLimit.succ_lt, → Order.succ_lt_succ, → bot_unique,
        not_lt_bot])

/-- `iio% i j` builds i as a term of `Set.Iio j` using `valid` to discharge the side goal. -/
local macro "iio% " i:term:max j:term:max : term => `((⟨$i, by valid⟩ : Set.Iio $j))

/-- `iic% i j` builds i as a term of `Set.Iic j` using `valid` to discharge the side goal. -/
local macro "iic% " i:term:max j:term:max : term => `((⟨$i, by valid⟩ : Set.Iic $j))

/-- A structure that partially encodes the chain to be constructed for the proof of
Lemma 4.5 from [positselski2024], with its requirements.

Given an inserter `F(E) ⟶ G(E)`, a regular cardinal κ and an element `i` in a `SuccOrder Λ`,
the structure `PartialChainUpTo κ Λ E j` encodes the data of a
functorial assignment `j ↦ ξⱼ` (for `j ≤ i`) of κ-presentable objects of `K`
equipped with a structure map to `E`.

This assignment is equipped with a structure map `ψⱼₖ : F(ξⱼ) ⟶ G(ξₖ)` for all
`j < k ≤ i`, such that

- the square
  ```
    F(ξⱼ) --> F(E)
  ψⱼᵢ |        |
      v        v
    G(ξᵢ) --> G(E)
  ```
  commutes for all `j < i`;
- the triangle
  ```
          ψⱼₖ
    F(ξⱼ) --> G(ξₖ)
      \      /
    ψⱼₗ\    / ψₖₗ
        v  v
        G(ξₗ)
  ```
  commutes for all `j ≤ k < l ≤ i`;
- the triangle
  ```
          ψⱼₖ
    F(ξⱼ) --> G(ξₖ)
      \      /
    ψⱼₗ\    / G(ξ(k ≤ l))
        v  v
        G(ξₗ)
  ```
  commutes for all `j < k ≤ l ≤ i`.

Later, we transform the assignment `j ↦ PartialChainUpTo κ Λ E j` into a
presheaf of types on `Λ` so that we can use `Functor.WellOrderInductionData`.
From a section of that presheaf, we will extract the chain out of `Λ`. -/
@[ext]
structure PartialChainUpTo (Λ : Type*) [Preorder Λ] [SuccOrder Λ]
    (E : Inserter F G) (i : Λ) where
  /-- A functorial assignment `j ↦ ξⱼ` (for `j ≤ i`) of κ-presentable objects of `K`
  equipped with a structure map to the underlying object of the inserter `E`. -/
  ξ : Set.Iic i ⥤ CostructuredArrow (isCardinalPresentable K κ).ι E.obj
  /-- A structure map `ψⱼₖ : F(ξⱼ) ⟶ G(ξₖ) for all `j < k ≤ i`. -/
  ψ (j k : Λ) (hj : j < k := by valid) (hk : k ≤ i := by valid) :
    F.obj (ξ.obj (iic% j i)).left.obj ⟶ G.obj (ξ.obj (iic% k i)).left.obj
  sq₁ (j : Λ) (hj : j < i := by valid) :
    ψ j i ≫ G.map (ξ.obj (iic% i i)).hom = F.map (ξ.obj (iic% j i)).hom ≫ E.hom
  t₁ (j k l : Λ) (hjk : j ≤ k := by valid) (hkl : k < l := by valid) (hl : l ≤ i := by valid) :
    ψ j l = F.map (ξ.map (homOfLE hjk)).left.hom ≫ ψ k l
  t₂ (j k l : Λ) (hjk : j < k := by valid) (hkl : k ≤ l := by valid) (hl : l ≤ i := by valid) :
    ψ j l = ψ j k ≫ G.map (ξ.map (homOfLE hkl)).left.hom

variable (Λ : Type*)

namespace PartialChainUpTo

open Order (succ)

variable [LinearOrder Λ] [SuccOrder Λ]

lemma eqToHom_ext {E : Inserter F G} {i : Λ} {b b' : PartialChainUpTo κ Λ E i}
    (h_obj : ∀ (j : Set.Iic i), b.ξ.obj j = b'.ξ.obj j)
    (h_map : ∀ (j k : Λ) (hjk : j ≤ k) (hki : k ≤ i),
      b.ξ.map (homOfLE hjk : iic% j i ⟶ iic% k i) =
      eqToHom (h_obj _) ≫ b'.ξ.map (homOfLE hjk) ≫ eqToHom (h_obj _).symm)
    (h_ψ : ∀ (j k : Λ) (hjk : j < k) (hki : k ≤ i),
      b.ψ j k = F.map (eqToHom (congr($(h_obj _).left.obj))) ≫ b'.ψ j k ≫
        G.map (eqToHom (congr($(h_obj _).left.obj)).symm)) :
    b = b' := by
  ext
  · exact Functor.ext h_obj (fun j k f ↦ h_map j.val k.val (leOfHom f) k.property)
  · refine Function.hfunext rfl fun a a' haa' ↦
      Function.hfunext rfl fun b b' hbb' ↦  ?_
    rw [heq_iff_eq] at haa' hbb'
    subst haa' hbb'
    refine Function.hfunext rfl fun _ _ _ ↦ Function.hfunext rfl fun _ _ _ ↦ ?_
    simp (discharger := valid) [h_ψ, eqToHom_map]

lemma congr_ψ {E : Inserter F G} {i : Λ} {b b' : PartialChainUpTo κ Λ E i}
    (h : b = b') (j k : Λ) (hjk : j < k := by valid) (hki : k ≤ i := by valid) :
    b.ψ j k = F.map (eqToHom congr((($h).ξ.obj _).left.obj)) ≫ b'.ψ j k hjk hki ≫
      G.map (eqToHom congr((($h).ξ.obj _).left.obj).symm) := by
  subst h
  simp

lemma sq₂ {i : Λ} {E : Inserter F G} (d : PartialChainUpTo κ Λ E i) (j k l m : Λ)
    (hjk : j < k := by valid) (hkm : k ≤ m := by valid) (hjl : j ≤ l := by valid)
    (hlm : l < m := by valid) (hm : m ≤ i := by valid) :
    F.map (d.ξ.map (homOfLE hjl)).left.hom ≫ d.ψ l m =
    d.ψ j k ≫ G.map (d.ξ.map (homOfLE hkm)).left.hom := by
  rw [← d.t₂ j k m, ← d.t₁ j l m]

/-- Restricts a `PartialChainUpTo` to a lower index, turning `PartialChainUpTo` into a presheaf. -/
@[implicit_reducible]
def trunc (E : Inserter F G)
    {i i' : Λ} (hii' : i ≤ i') (d : PartialChainUpTo κ Λ E i') :
    PartialChainUpTo κ Λ E i where
  ξ := SmallObject.restrictionLE d.ξ hii'
  ψ j k hjk hk := d.ψ j k
  sq₁ j hj := by
    have := d.sq₁ j |>.symm
    obtain rfl | hii' := hii'.eq_or_lt
    · exact this.symm
    · dsimp
      rw [this]
      grind [→ @d.t₂]
  t₁ j k l hjk hkl hl := d.t₁ j k l
  t₂ j k l hjk hkl hl := d.t₂ j k l

/-- Turning `i ↦ PartialChainUpTo κ Λ E i` into a functor. A section of this functor bundles an
extension of the `ξ` and `ψ` fields to all indices in `Λ`. -/
abbrev functor (E : Inserter F G) : Λᵒᵖ ⥤ Type _ where
  obj i := PartialChainUpTo κ Λ E i.unop
  map f := TypeCat.ofHom <| trunc κ Λ E (leOfHom f.unop)

section succ

/- This section sets up the successor case of the induction extending a partial
chain to a section of `PartialChainUpTo`. -/

open SmallObject.SuccStruct

variable {κ} {Λ} in
/-- The main technical induction step, where we pick an index large enough
to ensure a set of properties. This crucially uses that `Λ` is small enough. -/
lemma exists_succ_of_hasCardinalLT [IsCardinalAccessibleCategory K κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    {E : Inserter F G} {i : Λ}
    (b : PartialChainUpTo κ Λ E i) (hΛ : HasCardinalLT Λ κ) :
    ∃ (ξ₂ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
      (ν : b.ξ.obj (iic% i i) ⟶ ξ₂)
      (ψ : F.obj (b.ξ.obj (iic% i i)).left.obj ⟶ G.obj ξ₂.left.obj),
      F.map (b.ξ.obj (iic% i i)).hom ≫ E.hom = ψ ≫ G.map ξ₂.hom ∧
      ∀ (j : Λ) (hj : j < i),
        b.ψ j i hj le_rfl ≫ G.map ν.left.hom =
        F.map (b.ξ.map <| homOfLE <| hj.le).left.hom ≫ ψ := by
  let ξ₁ := b.ξ.obj (iic% i i)
  -- First, we summon a diagram to write E.obj as a κ-filtered colimits of κ-presentable objects.
  let O₀ := isCardinalPresentable K κ -- for shorter notations
  have : IsFiltered (CostructuredArrow O₀.ι E.obj) := isFiltered_of_isCardinalFiltered _ κ
  let hcolimT := O₀.ι.denseAt E.obj -- E.obj ≅ colim_ξ T_ξ
  have (X : K) : Limits.PreservesColimitsOfShape (CostructuredArrow O₀.ι X) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  have (X : K) : Limits.PreservesColimitsOfShape (CostructuredArrow O₀.ι X) F :=
    F.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hcolimGT := Limits.isColimitOfPreserves G (O₀.ι.denseAt E.obj) -- G(E.obj) ≅ colim_ξ G(T_ξ)
  obtain ⟨ξ₂₁, v₀, v₁, hv₀⟩ := IsCardinalPresentable.exists_hom_above_of_isColimit κ hcolimGT
    (F.map ξ₁.hom ≫ E.hom) ξ₁
  /- At this point, the squares required to make the (to-be) ψ into a natural transformation are not
  necessarily commutative, so we must pick a new index large enough to coequalize everything. -/
  have Uspec (j : Set.Iio i) :
    ∃ (uji : CostructuredArrow O₀.ι E.obj) (vji : ξ₂₁ ⟶ uji),
      b.ψ j.val i j.property le_rfl ≫ G.map v₀.left.hom ≫ G.map vji.left.hom =
      F.map (b.ξ.map <| homOfLE <| j.property.le).left.hom ≫ v₁ ≫
        G.map vji.left.hom := by
    obtain ⟨uij, vij, h⟩ := IsCardinalPresentable.exists_eq_of_isColimit' κ hcolimGT
      (b.ψ j.val i j.property le_rfl ≫ G.map v₀.left.hom)
      (F.map (b.ξ.map <| homOfLE <| j.property.le).left.hom ≫ v₁) (by
        dsimp at hv₀
        simp only [Category.id_comp] at hv₀
        simp [hv₀, ← Functor.map_comp, ξ₁, b.sq₁ j j.prop, ← Functor.map_comp_assoc])
    exact ⟨uij, vij, by simpa using h⟩
  choose u ν huν using Uspec
  have h' : HasCardinalLT (Set.Iio i) κ := hΛ.of_injective _ Subtype.val_injective
  obtain ⟨ξ₂, ν₂, μ₀, h₂⟩ := IsCardinalFiltered.wideSpan ν h'
  -- Now, we check that we have obtained all the conditions we want:
  refine ⟨ξ₂, v₀ ≫ μ₀, v₁ ≫ G.map μ₀.left.hom, ?_, fun j hj ↦ ?_⟩
  · dsimp [ψ, ξ₁] at *
    simp only [Category.id_comp] at hv₀
    simp [← Functor.map_comp, hv₀]
  · simp [← h₂ ⟨j, hj⟩, reassoc_of% huν (iio% j i)]

namespace extend

variable [NoMaxOrder Λ] {κ} {Λ} {E : Inserter F G} {i : Λ} (b : PartialChainUpTo κ Λ E i)
    (ξₙ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (ν : b.ξ.obj (iic% i i) ⟶ ξₙ)
    (ψ₀ : F.obj (b.ξ.obj <| iic% i i).left.obj ⟶ G.obj ξₙ.left.obj)
    (h₁ : F.map (b.ξ.obj <| iic% i i).hom ≫ E.hom = ψ₀ ≫ G.map ξₙ.hom)
    (h₂ : ∀ (j : Λ) (hj : j < i), F.map (b.ξ.map <| homOfLE hj.le).left.hom ≫ ψ₀ =
      b.ψ j i hj le_rfl ≫ G.map ν.left.hom)

/-- The to-be `ξ` field of the extension. -/
abbrev ξ := extendToSucc (not_isMax _) b.ξ ν

lemma ξ_map_le (j k : Λ) (hjk : j ≤ k := by valid) (hk : k ≤ i := by valid) :
    (ξ b ξₙ ν).map (homOfLE (by valid) : iic% j (succ i) ⟶ iic% k (succ i)) =
    (extendToSuccObjIso (not_isMax _) b.ξ ν j (by valid)).hom ≫
      b.ξ.map (homOfLE (by valid)) ≫ (extendToSuccObjIso (not_isMax _) b.ξ ν k (by valid)).inv :=
  extendToSucc_map ..

lemma ξ_map_le_succ (j : Λ) (hj : j ≤ i := by valid) :
    (ξ b ξₙ ν).map (homOfLE (by valid) : iic% j (succ i) ⟶ iic% (succ i) (succ i)) =
    (extendToSuccObjIso (not_isMax _) b.ξ ν j (by valid)).hom ≫
      b.ξ.map (homOfLE hj) ≫ ν ≫ (extendToSuccObjSuccIso (not_isMax _) b.ξ ν).inv := by
  have := (extendToSucc (not_isMax _) b.ξ ν).map_comp
    (X := iic% j (succ i)) (Y := iic% i (succ i)) (Z := iic% (succ i) (succ i))
    (homOfLE <| by valid) (homOfLE <| by valid)
  simp [dsimp% this, extendToSucc_map_le_succ (not_isMax _) b.ξ ν,
    extendToSuccObjIso_hom_naturality_assoc]

/-- The to-be `ψ` field of the extension. -/
abbrev ψ (j k : Λ) (hjk : j < k := by valid) (hk : k ≤ succ i := by valid) :
    F.obj ((extend.ξ b ξₙ ν).obj (iic% j (succ i))).left.obj ⟶
      G.obj ((extend.ξ b ξₙ ν).obj (iic% k (succ i))).left.obj :=
  if hk' : k ≤ i then
    F.map (extendToSuccObjIso (not_isMax _) b.ξ ν j (by valid)).hom.left.hom ≫
      b.ψ j k ≫
      G.map (extendToSuccObjIso (not_isMax _) b.ξ ν k hk').inv.left.hom
  else
    F.map ((extend.ξ b ξₙ ν).map <| homOfLE (by valid)).left.hom ≫
      (F.map (extendToSuccObjIso (not_isMax _) b.ξ ν _ _).hom.left.hom ≫ ψ₀ ≫
      G.map (extendToSuccObjSuccIso (not_isMax _) b.ξ ν).inv.left.hom) ≫
      G.map ((extend.ξ b ξₙ ν).map <| homOfLE (by valid)).left.hom

lemma ψ_of_le (j k : Λ) (hjk : j < k := by valid) (hk : k ≤ i := by valid) :
    ψ b ξₙ ν ψ₀ j k =
    F.map (extendToSuccObjIso (not_isMax _) b.ξ ν j (by valid)).hom.left.hom ≫
      b.ψ j k ≫
      G.map (extendToSuccObjIso (not_isMax _) b.ξ ν k hk).inv.left.hom := by
  simp [ψ, hk]

lemma ψ_succ (j : Λ) (hjk : j < succ i := by valid) :
    ψ b ξₙ ν ψ₀ j (succ i) =
      F.map ((extend.ξ b ξₙ ν).map <| homOfLE (by valid)).left.hom ≫
        (F.map (extendToSuccObjIso (not_isMax _) b.ξ ν _ _).hom.left.hom ≫ ψ₀ ≫
        G.map (extendToSuccObjSuccIso (not_isMax _) b.ξ ν).inv.left.hom) ≫
        G.map ((extend.ξ b ξₙ ν).map <| homOfLE (by valid)).left.hom := by
  simp [ψ]

include h₁ in
lemma sq₁ (j : Λ) (hj : j < succ i := by valid) :
    extend.ψ b ξₙ ν ψ₀ j (succ i) ≫
      G.map ((extend.ξ b ξₙ ν).obj (iic% (succ i) (succ i))).hom =
    F.map ((extend.ξ b ξₙ ν).obj (iic% j (succ i))).hom ≫ E.hom := by
  simp (discharger := valid) only [ψ_succ, Category.assoc,
    ← G.map_comp, ObjectProperty.CostructuredArrow.left_hom_comp_hom,
    ← h₁, ← F.map_comp_assoc]

lemma t₁ (j k l : Λ)
    (hjk : j ≤ k := by valid) (hkl : k < l := by valid) (hl : l ≤ succ i := by valid) :
    extend.ψ b ξₙ ν ψ₀ j l =
    F.map ((extend.ξ b ξₙ ν).map (homOfLE hjk)).left.hom ≫ extend.ψ b ξₙ ν ψ₀ k l := by
  obtain hl' | ⟨hki, rfl⟩ : l ≤ i ∨ (k ≤ i ∧ l = succ i) := by valid
  · have := congr(F.map
      $(extendToSuccObjIso_hom_naturality (not_isMax _) b.ξ ν j k (by valid) (by valid)).left.hom)
    simp only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
      Functor.map_comp] at this
    simp (discharger := valid) [ψ_of_le, b.t₁ j k l, reassoc_of% this]
  · simp [ψ_succ b ξₙ ν ψ₀ j, ψ_succ b ξₙ ν ψ₀ k, ← CostructuredArrow.comp_left,
      ← ObjectProperty.FullSubcategory.comp_hom, ← Functor.map_comp_assoc]

include h₂ in
lemma t₂ (j k l : Λ)
    (hjk : j < k := by valid) (hkl : k ≤ l := by valid) (hl : l ≤ succ i := by valid) :
    extend.ψ b ξₙ ν ψ₀ j l =
    extend.ψ b ξₙ ν ψ₀ j k ≫ G.map ((extend.ξ b ξₙ ν).map (homOfLE hkl)).left.hom := by
  obtain hl' | ⟨rfl, rfl⟩ | ⟨hk', rfl⟩ :
      l ≤ i ∨ (k = succ i ∧ l = succ i) ∨ (k ≤ i ∧ l = succ i) := by valid
  · obtain rfl | hkl := hkl.eq_or_lt
    · simp
    · have := congr(G.map
        $(extendToSuccObjIso_inv_naturality (not_isMax _) b.ξ ν k l (by valid) (by valid)).left.hom)
      simp only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
        Functor.map_comp] at this
      simp (discharger := valid) [ψ_of_le, b.t₂ j k l, this]
  · simp
  · simp (discharger := valid) only [homOfLE_refl,
      Functor.map_id, CostructuredArrow.id_left, ψ_succ, ψ_of_le,
      ObjectProperty.FullSubcategory.id_hom, Category.comp_id, Category.assoc]
    simp_rw [← F.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom,
      ← CostructuredArrow.comp_left, extendToSuccObjIso_hom_naturality]
    simp (discharger := valid) [ξ_map_le_succ, reassoc_of% h₂ j, b.t₂ j k i]

end extend

open SmallObject.SuccStruct in
/-- Extend a `PartialChainUpTo κ Λ E i` to a `PartialChainUpTo κ Λ E (succ i)` from the data of
compatible objects and maps -/
@[implicit_reducible]
noncomputable def extend [NoMaxOrder Λ] {E : Inserter F G} {i : Λ}
    (b : PartialChainUpTo κ Λ E i)
    (ξₙ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (ν : b.ξ.obj (iic% i i) ⟶ ξₙ)
    (ψ : F.obj (b.ξ.obj <| iic% i i).left.obj ⟶ G.obj ξₙ.left.obj)
    (h₁ : F.map (b.ξ.obj <| iic% i i).hom ≫ E.hom = ψ ≫ G.map ξₙ.hom)
    (h₂ : ∀ (j : Λ) (hj : j < i), F.map (b.ξ.map <| homOfLE hj.le).left.hom ≫ ψ =
      b.ψ j i hj le_rfl ≫ G.map ν.left.hom) :
    PartialChainUpTo κ Λ E (succ i) where
  ξ := extend.ξ b ξₙ ν
  ψ j k hj hk := extend.ψ b ξₙ ν ψ j k
  sq₁ j hj := extend.sq₁ b ξₙ ν ψ h₁ j
  t₁ j k l hjk hkl hl := extend.t₁ b ξₙ ν ψ j k l
  t₂ j k l hjk hkl hl := extend.t₂ b ξₙ ν ψ h₂ j k l

lemma trunc_extend [NoMaxOrder Λ]
    {E : Inserter F G} {i : Λ} (b : PartialChainUpTo κ Λ E i)
    (ξₙ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (ν : b.ξ.obj ⟨i, Set.mem_Iic.mpr le_rfl⟩ ⟶ ξₙ)
    (ψ : F.obj (b.ξ.obj (iic% i i)).left.obj ⟶ G.obj ξₙ.left.obj)
    (h₁ : F.map (b.ξ.obj (iic% i i)).hom ≫ E.hom = ψ ≫ G.map ξₙ.hom)
    (h₂ : ∀ (j : Λ) (hj : j < i), F.map (b.ξ.map <| homOfLE hj.le).left.hom ≫ ψ =
      b.ψ j i hj le_rfl ≫ G.map ν.left.hom) :
    (b.extend κ Λ ξₙ ν ψ h₁ h₂).trunc κ Λ E (Order.le_succ i) = b := by
  refine eqToHom_ext _ _ (fun j ↦ ?_) (fun j k hjk hki ↦ ?_) (fun j k hjk hki ↦ ?_)
  · simpa [trunc, extend, SmallObject.restrictionLE] using! extendToSucc_obj_eq ..
  · simp (discharger := valid) [trunc, extend, extend.ξ_map_le b ξₙ _ j k,
      SmallObject.SuccStruct.extendToSuccObjIso]
  · simp [trunc, extend, extend.ψ, hki, SmallObject.SuccStruct.extendToSuccObjIso]

theorem surjective_trunc_le_succ [NoMaxOrder Λ] [IsCardinalAccessibleCategory K κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (i : Λ) :
    Function.Surjective (PartialChainUpTo.trunc κ Λ E (Order.le_succ i)) := by
  intro b
  obtain ⟨ξ₂, ν, ψ, h₁, h₂⟩ := exists_succ_of_hasCardinalLT b hΛ
  use b.extend _ _ ξ₂ ν ψ h₁ fun _ _ ↦ (h₂ ..).symm
  exact trunc_extend ..

end succ

section limit

/- This section sets up the limit case of the transfinite induction extending a partial
chain to a section of `PartialChainUpTo.functor`. -/

/-- A wrapper type around sections of the restriction of `PartialChainUpTo.functor` to
`Set.Iio j`.

Terms of this types are (strictly) compatible systems `i ↦ Sᵢ : PartialChainUpTo κ Λ E i`
for `i < j`. For `S : ISeg κ Λ E j`, and `i < j`, we’ll write `Sᵢ` in docstrings
to denote the value of `S` at `i`.

Wrapping this type in a `def` is useful as directly using sections yields very poor typing at
`implicit_reducible` transparency. -/
@[implicit_reducible]
def ISeg (E : Inserter F G) (j : Λ) : Type _ :=
  ((OrderHom.Subtype.val (· ∈ Set.Iio j)).monotone.functor.op ⋙
      PartialChainUpTo.functor κ Λ E).sections

namespace ISeg

open Opposite

variable {κ Λ} {E : Inserter F G} {j : Λ}

/-- Wrapper around the first projection of an `ISeg`, with better typing.
For `S : ISeg κ Λ E j`, and `i < j`, we’ll write `Sᵢ` in docstrings instead of
`S.val i`. -/
nonrec def val (S : ISeg κ Λ E j) (t : Λ) (ht : t < j := by valid) : PartialChainUpTo κ Λ E t :=
  S.val (op <| iio% t j)

lemma prop (S : ISeg κ Λ E j) (t t' : Λ)
    (ht : t ≤ t' := by valid) (ht' : t' < j := by valid) :
    PartialChainUpTo.trunc κ Λ E ht (S.val t') = S.val t :=
  S.property (homOfLE ht : (iio% t j) ⟶ (iio% t' j)).op

/-- Auxiliary definition for `ISeg.ξ`. -/
abbrev ξ' (S : ISeg κ Λ E j) (t : Set.Iio j) :
    CostructuredArrow (isCardinalPresentable K κ).ι E.obj :=
  (S.val t).ξ.obj (iic% t.val t.val)

/-- Isomorphism (in fact equality) between `ξ'` and the `ξ` field of any component
of the `ISeg` (provided the indices make sense). -/
abbrev ξ'ObjIso (S : ISeg κ Λ E j) (i k : Λ) (hi : i ≤ k) (hij : k < j) :
    S.ξ' (iio% i j) ≅ (S.val k).ξ.obj (iic% i k) :=
  eqToIso <| congr($(S.prop i k hi hij).ξ.obj _).symm

/-- Repackage the `ξ` fields of all the `PartialChainUpTo`s constituting an `ISeg κ Λ E j`
into a functor out of `Set.Iio j`.

More precisely, `S : ISeg κ Λ E j` encodes a strictly compatible system (for indices `< j`) of
`PartialChainUpTo κ Λ E`s. Given `k < j`, each component `Sₖ` of `S` bundles a compatible
system of κ-presentable objects over `E.obj` (via `Sₖ.ξ : Set.Iic k ⥤ …`), so the
construction `k ↦ Sₖ.ξ k` extracts a functor
`Set.Iio j ⥤ CostructuredArrow (isCardinalPresentable K κ).ι E.obj`. -/
@[implicit_reducible]
def ξ (S : ISeg κ Λ E j) :
    Set.Iio j ⥤ CostructuredArrow (isCardinalPresentable K κ).ι E.obj where
  obj t := S.ξ' t
  map {s t} f :=
    (S.ξ'ObjIso s.val t.val (leOfHom f) t.property).hom ≫
      (S.val t).ξ.map (homOfLE (leOfHom f)) ≫
      (S.ξ'ObjIso t.val t.val le_rfl t.property).inv
  map_comp {u v w} f g := by
    have := (S.val w).ξ.map_comp
      (homOfLE (leOfHom f : ⟨u, by simpa using (leOfHom (f ≫ g))⟩ ≤ ⟨v, by simpa using leOfHom g⟩))
      (homOfLE (leOfHom g : (⟨v, by simpa using (leOfHom g)⟩ : Set.Iic w.val) ≤ iic% w.val w.val))
    simp only [homOfLE_comp] at this
    simp [ξ'ObjIso, ξ', Set.Iio, this,
      Functor.congr_hom congr($(S.prop v.val w.val (leOfHom g) w.prop).ξ).symm, trunc]

lemma ξ_obj_eq (S : ISeg κ Λ E j) (i k : Λ)
    (hi : i ≤ k := by valid) (hij : k < j := by valid) :
    S.ξ.obj (iio% i j) = (S.val k).ξ.obj (iic% i k) :=
  congr($(S.property (homOfLE hi : iio% i j ⟶ iio% k j).op).ξ.obj (iic% i i)).symm

/-- Characterizing isomorphism of the extracted functor out of `Set.Iio j`:
`S.ξ i` is isomorphic to `Sₖ.ξ i` for all `i ≤ k < j`. -/
def ξObjIso (S : ISeg κ Λ E j) (i k : Λ) (hi : i ≤ k := by valid) (hij : k < j := by valid) :
    S.ξ.obj (iio% i j) ≅ (S.val k).ξ.obj (iic% i k) :=
  eqToIso <| S.ξ_obj_eq i k hi hij

lemma ξ_map_eq (S : ISeg κ Λ E j) (i i' i'' : Λ)
    (hi : i ≤ i' := by valid) (hi' : i' ≤ i'' := by valid)
    (hi'' : i'' < j := by valid) :
    S.ξ.map (homOfLE hi : iio% i j ⟶ iio% i' j) =
    (S.ξObjIso ..).hom ≫
      (S.val i'').ξ.map (homOfLE hi : iic% i i'' ⟶ iic% i' i'') ≫
      (S.ξObjIso ..).inv := by
  rw [← Iso.inv_comp_eq, Iso.eq_comp_inv, Eq.comm]
  have := Functor.congr_hom
    congr($(S.prop i' i'' hi' hi'').ξ).symm (homOfLE hi : iic% i i' ⟶ iic% i' i')
  simp [ξ, this, ξObjIso, eqToIso, trunc]

section
open Opposite

variable (S : ISeg κ Λ E j)

/-- Given, `S : ISeg κ Λ E j` and `u < v`,
this is the map `F (S.ξ u) ⟶ G (S.ξ v)` corresponding to `Sᵥ.ψᵤᵥ`
(recall that `S.ξ u` is `Sᵥ.ξ u` for all `u ≤ v < i`). -/
def ψ (u v : Λ) (huv : u < v := by valid) (hv : v < j := by valid) :
    F.obj (S.ξ.obj ⟨u, huv.trans hv⟩).left.obj ⟶ G.obj (S.ξ.obj ⟨v, hv⟩).left.obj :=
  F.map (S.ξObjIso u v huv.le hv).hom.left.hom ≫
    (S.val v).ψ u v huv le_rfl ≫
    G.map (S.ξObjIso v v le_rfl hv).inv.left.hom

lemma sq₁ (k k' : Λ) (hk₁ : k < k' := by valid) (hk₂ : k' < j := by valid) :
    S.ψ k k' ≫ G.map (S.ξ.obj (iio% k' j)).hom = F.map (S.ξ.obj (iio% k j)).hom ≫ E.hom := by
  dsimp [ψ, ξ]
  simp only [Category.assoc, ← G.map_comp]
  have ψ' : (S.val k').ψ k k' hk₁ _ ≫ G.map ((S.val k').ξ.obj (iic% k' k')).hom = _ :=
    dsimp% (S.val k').sq₁ k hk₁
  simp [ψ', ← F.map_comp_assoc]

lemma t₁ (k₁ k₂ k₃ : Λ)
    (h₁₂ : k₁ ≤ k₂ := by valid) (h₂₃ : k₂ < k₃ := by valid) (h₃ : k₃ < j := by valid) :
    S.ψ k₁ k₃ = F.map (S.ξ.map (homOfLE h₁₂)).left.hom ≫ S.ψ k₂ k₃ := by
  have := Functor.congr_hom congr($(S.prop k₂ k₃ h₂₃.le h₃).ξ).symm
    (homOfLE h₁₂ : iic% k₁ k₂ ⟶ iic% k₂ k₂)
  simp (discharger := valid) [ψ, ξ, (S.val k₃).t₁ k₁ k₂ k₃, this, ξObjIso, eqToIso, trunc]

lemma t₂ (k₁ k₂ k₃ : Λ) (h₁₂ : k₁ < k₂) (h₂₃ : k₂ ≤ k₃) (h₃ : k₃ < j) :
    S.ψ k₁ k₃ = S.ψ k₁ k₂ ≫ G.map (S.ξ.map (homOfLE h₂₃)).left.hom := by
  simp (discharger := valid) [(S.val k₃).t₂ k₁ k₂ k₃ h₁₂ h₂₃ le_rfl, ψ, ISeg.ξ,
    congr_ψ _ _ congr($(S.prop k₂ k₃ h₂₃ h₃)).symm k₁ k₂, trunc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, ξObjIso]

lemma sq₂ (j' k l m : Λ)
    (hjk : j' < k := by valid) (hkm : k ≤ m := by valid)
    (hjl : j' ≤ l := by valid) (hlm : l < m := by valid) (hm : m < j := by valid) :
    F.map (S.ξ.map (homOfLE hjl)).left.hom ≫ S.ψ l m =
    S.ψ j' k ≫ G.map (S.ξ.map (homOfLE hkm)).left.hom := by
  rwa [← S.t₂, ← @S.t₁]

namespace extend
variable [IsCardinalAccessibleCategory K κ]

/-- An arbitrary cocone over `S.ξ`, which exists as the diagram shape `Set.Iio j` is small enough
and takes value in a κ-filtered category. -/
@[irreducible] noncomputable def c (hΛ : HasCardinalLT Λ κ) : Limits.Cocone S.ξ :=
  IsCardinalFiltered.cocone (κ := κ) S.ξ <| by
    rw [hasCardinalLT_arrow_iff_of_isThin]
    exacts [hΛ.of_injective _ Subtype.val_injective,
      Cardinal.IsRegular.aleph0_le <| Fact.out]

/-- Extend `S.ξ : Set.Iio j ⥤ CostructuredArrow (isCardinalPresentable K κ).ι E.obj` to
a functor out of `Set.Iic j` by using an arbitrary cocone. -/
@[irreducible] noncomputable def ξ (hΛ : HasCardinalLT Λ κ) :
    Set.Iic j ⥤ CostructuredArrow (isCardinalPresentable K κ).ι E.obj :=
  SmallObject.SuccStruct.ofCocone (c S hΛ)

section
unseal ξ

/- To avoid running into transparency issues we have to provide a thin wrapper around the
`SmallObject.SuccStruct.ofCocone API`, with the correct prescribed types -/
variable (hΛ : HasCardinalLT Λ κ)

lemma ξ_obj_of_lt (i : Λ) (hi : i < j := by valid) :
    (extend.ξ S hΛ).obj (iic% i j) = S.ξ.obj (iio% i j) :=
  SmallObject.SuccStruct.ofCocone_obj_eq ..

lemma ξ_obj_top :
    (extend.ξ S hΛ).obj (iic% j j) = (c S hΛ).pt :=
  SmallObject.SuccStruct.ofCocone_obj_eq_pt ..

/-- Isomorphism characterizing `extend.ξ` on values less than the limit element. -/
noncomputable def ξObjIso (i : Λ) (hi : i < j := by valid) :
   (extend.ξ S hΛ).obj (iic% i j) ≅ S.ξ.obj (iio% i j) :=
  eqToIso <| extend.ξ_obj_of_lt S hΛ i hi

/-- Isomorphism characterizing `extend.ξ` on the limit element. -/
noncomputable def ξObjTopIso :
   (extend.ξ S hΛ).obj (iic% j j) ≅ (c S hΛ).pt :=
  eqToIso <| extend.ξ_obj_top S hΛ

@[reassoc]
lemma ξ_map (i₁ i₂ : Λ)
    (hi : i₁ ≤ i₂ := by valid) (hi₂ : i₂ < j := by valid) :
    (ξ S hΛ).map (homOfLE hi : iic% i₁ j ⟶ iic% i₂ j) =
    (ξObjIso S hΛ i₁).hom ≫ S.ξ.map (homOfLE (by valid)) ≫ (ξObjIso S hΛ i₂).inv :=
  SmallObject.SuccStruct.ofCocone_map ..

lemma ξ_map_to_top (i : Λ) (hi : i < j := by valid) :
    (ξ S hΛ).map (homOfLE hi.le) =
      (ξObjIso S hΛ i).hom ≫ (c S hΛ).ι.app (iio% i j) ≫ (ξObjTopIso S hΛ).inv :=
  SmallObject.SuccStruct.ofCocone_map_to_top ..

@[reassoc]
lemma ξObjIso_hom_naturality (i₁ i₂ : Λ) (hi : i₁ ≤ i₂ := by valid) (hi₂ : i₂ < j := by valid) :
    (ξ S hΛ).map (homOfLE hi : iic% i₁ j ⟶ iic% i₂ j) ≫
      (ξObjIso S hΛ i₂ hi₂).hom =
    (ξObjIso S hΛ i₁).hom ≫ S.ξ.map (homOfLE hi) :=
  SmallObject.SuccStruct.ofCoconeObjIso_hom_naturality ..

@[reassoc]
lemma ξObjIso_inv_naturality (i₁ i₂ : Λ) (hi : i₁ ≤ i₂ := by valid) (hi₂ : i₂ < j := by valid) :
    (ξObjIso S hΛ i₁).inv ≫ (ξ S hΛ).map (homOfLE hi : iic% i₁ j ⟶ iic% i₂ j) =
    S.ξ.map (homOfLE hi) ≫ (ξObjIso S hΛ i₂).inv :=
  SmallObject.SuccStruct.ofCoconeObjIso_inv_naturality ..

end

variable [NoMaxOrder Λ] (hΛ : HasCardinalLT Λ κ) (hj : Order.IsSuccLimit j)

/-- Extend `S.ψ` for a limit element. -/
noncomputable abbrev ψ
    (j' k : Λ) (hj' : j' < k := by valid) (hk : k ≤ j := by valid) :
    F.obj ((ξ S hΛ).obj (iic% j' j)).left.obj ⟶ G.obj ((ξ S hΛ).obj (iic% k j)).left.obj :=
  if hk' : k = j then
    F.map (ξObjIso S hΛ j').hom.left.hom ≫
    S.ψ j' (succ j') ≫
      G.map ((c S hΛ).ι.app (iio% (succ j') j)).left.hom ≫
      G.map (ξObjTopIso S hΛ).inv.left.hom ≫
        eqToHom (by subst hk'; rfl)
  else
    F.map (ξObjIso S hΛ _).hom.left.hom ≫
    S.ψ j' k ≫ G.map (ξObjIso S hΛ _).inv.left.hom

lemma sq₁ (i : Λ) (i' : i < j) :
    ψ S hΛ hj i j i' ≫ G.map ((ξ S hΛ).obj (iic% j j)).hom =
    F.map ((ξ S hΛ).obj (iic% i j)).hom ≫ E.hom := by
  dsimp [ψ, ξ]
  split_ifs with hj
  · simp [← Functor.map_comp, S.sq₁ i (succ i), ← Functor.map_comp_assoc]
  · simp at hj

lemma t₁ (i i' i'' : Λ) (hi : i ≤ i') (hi' : i' < i'') (hi'' : i'' ≤ j) :
    extend.ψ S hΛ hj i i'' =
    F.map ((extend.ξ S hΛ).map (homOfLE hi)).left.hom ≫ extend.ψ S hΛ hj i' i'' hi' := by
  dsimp [ψ]
  obtain rfl | hi'' := hi''.eq_or_lt
  · simp (discharger := valid) only [ ↓reduceDIte, eqToHom_refl, Category.comp_id,
      ← Functor.map_comp_assoc, ← ObjectProperty.FullSubcategory.comp_hom,
      ← CostructuredArrow.comp_left, ξObjIso_hom_naturality]
    simp only [CostructuredArrow.comp_left, ObjectProperty.FullSubcategory.comp_hom,
      Functor.map_comp, Category.assoc]
    obtain rfl | hi' := hi.eq_or_lt
    · simp
    simp [reassoc_of% S.sq₂ i (succ i) i' (succ i'),
      ← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom,
      ← CostructuredArrow.comp_left, (c S hΛ).ι.naturality_assoc]
  · simp only [show ¬(i'' = j) by valid, ↓reduceDIte,
      S.t₁ i i' i'' (by valid) (by valid) (by valid), ← Category.assoc, ← F.map_comp]
    congr 3
    simp_rw [← ObjectProperty.FullSubcategory.comp_hom, ← CostructuredArrow.comp_left,
      ξObjIso_hom_naturality]

lemma t₂ (i i' i'' : Λ) (hi : i < i') (hi' : i' ≤ i'') (hi'' : i'' ≤ j) :
    extend.ψ S hΛ hj i i'' =
    extend.ψ S hΛ hj i i' ≫ G.map ((extend.ξ S hΛ).map (homOfLE hi')).left.hom := by
  dsimp [ψ]
  obtain hi'' | ⟨rfl, hi'⟩ | ⟨rfl, rfl⟩ :
      i'' < j ∨ (i'' = j ∧ i' < i'') ∨ (i' = j ∧ i'' = j) := by valid
  · simp (discharger := valid) [↓reduceDIte, show ¬ (i'' = j) by valid, show ¬ (i' = j) by valid,
      S.t₂ i i' i'',
      ← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom, ← CostructuredArrow.comp_left,
      ← ξObjIso_inv_naturality]
  · simp (discharger := valid) [↓reduceDIte, show ¬(i' = i'') by valid,
      S.t₂ i (succ i) i', ← Functor.map_comp, ← ObjectProperty.FullSubcategory.comp_hom,
      ← CostructuredArrow.comp_left, ξ_map_to_top]
  · simp

end extend

end

open Opposite in
/-- Extend an `ISeg κ Λ E j` (for a limit element j) into a `PartialChainUpTo κ Λ E j`. -/
@[implicit_reducible]
noncomputable def extend [NoMaxOrder Λ] [IsCardinalAccessibleCategory K κ]
    {E : Inserter F G} {j : Λ}
    (S : ISeg κ Λ E j) (hΛ : HasCardinalLT Λ κ) (hj : Order.IsSuccLimit j) :
    PartialChainUpTo κ Λ E j where
  ξ := extend.ξ S hΛ
  ψ i k hi hk := extend.ψ S hΛ hj i k hi hk
  sq₁ i i' := extend.sq₁ S hΛ hj i i'
  t₁ i i' i'' hi hi' hi'' := extend.t₁ S hΛ hj i i' i'' hi hi' hi''
  t₂ i i' i'' hi hi' hi'' := extend.t₂ S hΛ hj i i' i'' hi hi' hi''

open Opposite in
lemma exists_extension_isSuccLimit [NoMaxOrder Λ] [IsCardinalAccessibleCategory K κ]
    (E : Inserter F G) (j : Λ) (hj : Order.IsSuccLimit j)
    (S : ISeg κ Λ E j) (hΛ : HasCardinalLT Λ κ) :
    ∃ (y : (PartialChainUpTo.functor ..).obj (op j)), ∀ (i : Λ) (hi : i < j),
      (PartialChainUpTo.functor κ Λ E).map (homOfLE hi.le).op y = S.val i hi := by
  use S.extend hΛ hj
  intro i hi
  refine eqToHom_ext _ _ (fun j' ↦ ?_) (fun j' k hj' hki ↦ ?_) (fun j₁ k₁ hjk hki ↦ ?_)
  · change (extend.ξ _ _).obj (iic% j'.val _) = _
    rw [extend.ξ_obj_of_lt _ _ j'.val (by valid), S.ξ_obj_eq j' i]
  · change (extend.ξ S hΛ).map (homOfLE hj' : iic% j' j ⟶ iic% k j) = _
    simp (discharger := valid) [trunc, S.ξ_map_eq j' k i, extend.ξ_map, extend.ξObjIso, ξObjIso]
  · simp [extend, trunc, extend.ψ, show k₁ ≠ j by valid, extend.ξObjIso,
      dsimp% [trunc] PartialChainUpTo.congr_ψ κ Λ (S.prop k₁ i hki hi) j₁ k₁,
      ψ, ξObjIso, ξ]

end ISeg

/-- A wrapper around sections of `PartialChainUpTo.functor`.

Terms of this types are (strictly) compatible systems `i ↦ Sᵢ : PartialChainUpTo κ Λ E i`.
For `S : Seg κ Λ E j`, we’ll write `Sᵢ` in docstrings to denote the value of `S` at `i`.

Again, this is mostly needed to provide good typing where direct use of `Sections.val` would
lead to transparency issues. -/
@[implicit_reducible]
def Seg (E : Inserter F G) : Type _ := (PartialChainUpTo.functor κ Λ E).sections

namespace Seg

variable {κ Λ} {E : Inserter F G} {j : Λ}

section

open Opposite

variable (S : Seg κ Λ E)

/-- Auxiliary definiton for `S.functor`. Given `i : Λ`, `S.ξ i` is `Sᵢ.ξ i`. -/
@[implicit_reducible]
def ξ (i : Λ) : CostructuredArrow (isCardinalPresentable K κ).ι E.obj :=
  (S.val (op i)).ξ.obj <| iic% i i

lemma ξ_obj_eq (i k : Λ) (hi : i ≤ k) :
    S.ξ i = (S.val (op k)).ξ.obj (iic% i k) :=
  congr($(S.property (homOfLE hi : i ⟶ k).op).ξ.obj (iic% i i)).symm

/-- Characterizing isomorphism for `Seg.ξ`. -/
def ξObjIso (i k : Λ) (hi : i ≤ k) :
    S.ξ i ≅ (S.val (op k)).ξ.obj (iic% i k) :=
  eqToIso <| S.ξ_obj_eq i k hi

/-- Given `S : Seg κ Λ E`, extract the `ξ` fields of the components of `S` and packages them into a
a functor out of Λ. This is similar to the construction `ISeg.ξ`: the value at `i : Λ` is `Sᵢ.ξ i`
(recall that `Sᵢ` is a `PartialChainUpTo κ Λ E i`).

Functors constructed this way are going to be the chains that we use for the proof of
[positselski2024], 4.5. -/
@[implicit_reducible]
def functor : Λ ⥤ CostructuredArrow (isCardinalPresentable K κ).ι E.obj where
  obj := S.ξ
  map {s t} f :=
    (S.ξObjIso s t (leOfHom f)).hom ≫
      (S.val (op t)).ξ.map (homOfLE (leOfHom f)) ≫
      (S.ξObjIso t t le_rfl).inv
  map_comp {u v w} f g := by
    have e := (S.val (Opposite.op w)).ξ.map_comp
      (homOfLE (leOfHom f : ⟨u, by simpa using (leOfHom (f ≫ g))⟩ ≤ ⟨v, by simpa using leOfHom g⟩))
      (homOfLE (leOfHom g : (⟨v, by simpa using (leOfHom g)⟩ : Set.Iic w) ≤ iic% w w))
    simp only [homOfLE_comp] at e
    have :
        (S.val (op v)).ξ = ((PartialChainUpTo.functor κ Λ E).map (homOfLE _).op (S.val (op w))).ξ :=
      congr($(S.property (homOfLE (leOfHom g) :
        (⟨v, by simpa using (leOfHom g)⟩ : Set.Iic w) ⟶ iic% w w).op).ξ).symm
    simp [ξObjIso, ξ, e, Functor.congr_hom this, trunc]

/-- Given, `S : Seg κ Λ E` and `u < v`,
this is the map `F (S.ξ u) ⟶ G (S.ξ v)` corresponding to `Sᵥ.ψᵤᵥ`
(recall that `S.ξ u is `Sᵥ.ξ u` for all `u ≤ v`). -/
def ψ (u v : Λ) (huv : u < v) :
    F.obj (S.functor.obj u).left.obj ⟶ G.obj (S.functor.obj v).left.obj :=
  F.map (S.ξObjIso u v huv.le).hom.left.hom ≫
    (S.val (op _)).ψ u v huv le_rfl ≫
    G.map (S.ξObjIso v v le_rfl).inv.left.hom

lemma sq₁ (k k' : Λ) (hk₁ : k < k') :
    S.ψ k k' hk₁ ≫ G.map (S.functor.obj k').hom =
    F.map (S.functor.obj k).hom ≫ E.hom := by
  have ψ' : (S.val (op k')).ψ k k' hk₁ _ ≫ G.map ((S.val (op k')).ξ.obj (iic% k' k')).hom = _ :=
    dsimp% (S.val (op k')).sq₁ k hk₁
  simp [ψ, functor, ξ, ← G.map_comp, ψ', ← F.map_comp_assoc]

lemma t₁ (k₁ k₂ k₃ : Λ) (h₁₂ : k₁ ≤ k₂) (h₂₃ : k₂ < k₃) :
    S.ψ k₁ k₃ (by valid) =
    F.map (S.functor.map (homOfLE h₁₂)).left.hom ≫ S.ψ k₂ k₃ h₂₃ := by
  have :
      (S.val (op k₂)).ξ = ((PartialChainUpTo.functor κ Λ E).map (homOfLE _).op (S.val (op k₃))).ξ :=
    congr($(S.property (homOfLE h₂₃.le : iic% k₂ k₃ ⟶ iic% k₃ k₃).op).ξ).symm
  simp [ψ, functor, ξ, dsimp% (S.val (Opposite.op k₃)).t₁ k₁ k₂ k₃ h₁₂ h₂₃ le_rfl,
    Functor.congr_hom this,
    ξObjIso, eqToIso, trunc]

lemma t₂ (k₁ k₂ k₃ : Λ) (h₁₂ : k₁ < k₂) (h₂₃ : k₂ ≤ k₃) :
    S.ψ k₁ k₃ (by valid) =
    S.ψ k₁ k₂ h₁₂ ≫ G.map (S.functor.map (homOfLE h₂₃)).left.hom := by
  simp [dsimp% (S.val <| op k₃).t₂ k₁ k₂ k₃ h₁₂ h₂₃, ψ, Seg.ξ,
    congr_ψ _ _ (congr($(S.property (homOfLE h₂₃ : k₂ ⟶ k₃).op)).symm) k₁ k₂,
    trunc, ← Functor.map_comp,
    ← Functor.map_comp_assoc, ξObjIso, functor]

/-- Given `S : Seg κ Λ E`, bundle `i ↦ (F (S.ξ i) ⟶ G (S.ξ (succ i)))` as
a natural transformation. -/
@[simps]
def ψNatTrans [NoMaxOrder Λ] :
    S.functor ⋙ CostructuredArrow.proj _ _ ⋙ ObjectProperty.ι _ ⋙ F ⟶
    Order.succ_mono.functor ⋙ S.functor ⋙ CostructuredArrow.proj _ _ ⋙ ObjectProperty.ι _ ⋙ G where
  app x := S.ψ x (succ x) (Order.lt_succ x)
  naturality {i j} f := by
    simp only [Functor.comp_obj, CostructuredArrow.proj_obj, ObjectProperty.ι_obj, Monotone.functor,
      Functor.comp_map, CostructuredArrow.proj_map, ObjectProperty.ι_map]
    rw [← S.t₂ i, S.t₁ i j (succ j)]
    rfl

end

end Seg

end limit

section constructor

variable {κ} in
/-- Construct a `PartialChainUpTo κ Λ E ⊥` from the data of an object `ξ₀`. -/
noncomputable def mkBot [OrderBot Λ] {E : Inserter F G}
    (ξ₀ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) :
    PartialChainUpTo κ Λ E ⊥ where
  ξ := Functor.const _ |>.obj ξ₀
  ψ i j hij hk := False.elim <| by valid
  t₁ j k l hjk hkl hl := False.elim <| by valid
  t₂ j k l hjk hkl hl := False.elim <| by valid
  sq₁ j hj := False.elim <| by valid

variable {κ} in
/-- Characterization of `mkBot`. -/
noncomputable def mkBotObjBotIso [OrderBot Λ] {E : Inserter F G}
    (c : CostructuredArrow (isCardinalPresentable K κ).ι E.obj) :
  (mkBot Λ c).ξ.obj (iic% ⊥ ⊥) ≅ c := .refl _

variable {κ} in
/-- Construct a `PartialChainUpTo κ Λ E (succ ⊥)` from the data
of `ξ₀ ⟶ ξ₁` equipped with a map `F.obj ξ₀ ⟶ G.map ξ₁` -/
noncomputable def mkSuccBot [NoMaxOrder Λ] [OrderBot Λ] {E : Inserter F G}
    (ξ₀ ξ₁ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (ν₀ : ξ₀ ⟶ ξ₁) (ψ₀ : F.obj ξ₀.left.obj ⟶ G.obj ξ₁.left.obj)
    (h : F.map ξ₀.hom ≫ E.hom = ψ₀ ≫ G.map ξ₁.hom) :
    PartialChainUpTo κ Λ E (succ ⊥) :=
  (mkBot Λ ξ₀).extend κ Λ ξ₁ ν₀ ψ₀ h (by valid)

section

variable {κ} [NoMaxOrder Λ] [OrderBot Λ] {E : Inserter F G}
    (ξ₀ ξ₁ : CostructuredArrow (isCardinalPresentable K κ).ι E.obj)
    (ν₀ : ξ₀ ⟶ ξ₁) (ψ₀ : F.obj ξ₀.left.obj ⟶ G.obj ξ₁.left.obj)
    (h : F.map ξ₀.hom ≫ E.hom = ψ₀ ≫ G.map ξ₁.hom)

lemma mkSuccBot_bot_eq : (mkSuccBot Λ ξ₀ ξ₁ ν₀ ψ₀ h).ξ.obj (iic% ⊥ (succ ⊥)) = ξ₀ :=
  SmallObject.SuccStruct.extendToSucc_obj_eq (hi := le_rfl) ..

lemma mkSuccBot_succ_bot_eq : (mkSuccBot Λ ξ₀ ξ₁ ν₀ ψ₀ h).ξ.obj (iic% (succ ⊥) (succ ⊥)) = ξ₁ :=
  SmallObject.SuccStruct.extendToSucc_obj_succ_eq ..

lemma mkSuccBot_map_homOfLE_eq :
    (mkSuccBot Λ ξ₀ ξ₁ ν₀ ψ₀ h).ξ.map
      (homOfLE (Order.le_succ _) : iic% ⊥ (succ ⊥) ⟶ iic% (succ ⊥) (succ ⊥)) =
    eqToHom (mkSuccBot_bot_eq ..) ≫ ν₀ ≫ eqToHom (mkSuccBot_succ_bot_eq ..).symm :=
  SmallObject.SuccStruct.extendToSucc_map_le_succ ..

lemma mkSuccBot_ψ :
    (mkSuccBot Λ ξ₀ ξ₁ ν₀ ψ₀ h).ψ ⊥ (succ ⊥) (by valid) (by valid) =
      F.map (eqToHom (mkSuccBot_bot_eq ..)).left.hom ≫ ψ₀ ≫
      G.map (eqToHom (mkSuccBot_succ_bot_eq ..).symm).left.hom := by
  dsimp [mkSuccBot, extend]
  rw [extend.ψ_succ (mkBot Λ ξ₀) ξ₁ ν₀ ψ₀ _]
  simp only [homOfLE_refl, Functor.map_id, CostructuredArrow.id_left,
    ObjectProperty.FullSubcategory.id_hom, Category.comp_id, Category.id_comp]
  rfl

end

end constructor

end PartialChainUpTo

/-- Shorthand for the object property that we will eventually prove to be equal to
the class of κ-presentable objects of the Inserter category -/
abbrev O₁ (F G : K ⥤ L) : ObjectProperty (Inserter F G) :=
  (isCardinalPresentable K κ).inverseImage (Inserter.proj F G)

/-- Shorthand for the index type of the canonical diagram to write any
inserter as a κ-filtered colimit of κ-presentable inserters. -/
abbrev Δ (E : Inserter F G) := CostructuredArrow (O₁ κ F G).ι E

instance {E : Inserter F G} (x : Δ κ E) : IsCardinalPresentable x.left.obj.obj κ :=
  x.left.property

instance {E : Inserter F G} (x : Δ κ E) : IsCardinalPresentable ((O₁ κ F G).ι.obj x.left).obj κ :=
  x.left.property

open PartialChainUpTo Order Limits in
/--
Given an inserter `Φ : F(E) ⟶ G(E)` and a diagram
```
     F(u)      F(v)
F(S) --> F(T) ---> F(E)
 | σ                | Φ
 v                  v
G(T) ------------> G(E)
        G(v)
```
where S and T are κ-presentable objects and u : S → T and v : T ⟶ K are morphisms,
There exists a functor `ξ : Λ ⥤ CostructuredArrow (isCardinalPresentable K κ).ι E.obj`
equipped with natural maps `ψᵢⱼ : F(ξᵢ) ⟶ G(ξⱼ)` for all `i < j` and a commutative diagram
```
F(S) --> F(T) ---> F(ξᵢ) --> F(E)
 | σ        F(v')   | Ψᵢⱼ    | Φ
 v                  v        v
G(T) ------------> G(ξⱼ) --> G(E)
         G(v')
```
commutes for all `i < j`.

The data of `ξ` and its natural structure maps is encoded as a `PartialChainUpTo.Seg`, for this
reason, the second condition is expressed as commutativity of
```
F(S) --> F(T) ---> F(ξ₀) --> F(E)
 | σ        F(v')   | Ψ₀₁    | Φ
 v                  v        v
G(T) ------------> G(ξ₁) --> G(E)
         G(v')
```
-/
lemma exists_seg_of_pentagon
    [IsCardinalAccessibleCategory K κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [LinearOrder Λ] [OrderBot Λ] [SuccOrder Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (S T : K)
    [IsCardinalPresentable S κ] [IsCardinalPresentable T κ]
    [HasColimitsOfShape Λ K] [HasColimitsOfShape Λ L]
    [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G]
    (σ : F.obj S ⟶ G.obj T)
    (u : S ⟶ T) (v : T ⟶ E.obj)
    (h : σ ≫ G.map v = F.map u ≫ F.map v ≫ E.hom) :
    ∃ (S : Seg κ Λ E)
      (v₀ : T ⟶ (S.functor.obj ⊥).left.obj),
      σ ≫ G.map v₀ ≫ G.map (S.functor.map (homOfLE (le_succ ⊥))).left.hom =
        F.map u ≫ F.map v₀ ≫ S.ψ ⊥ (succ ⊥) (lt_succ ⊥) ∧
      v₀ ≫ (S.functor.obj ⊥).hom = v := by
  let O₀ := isCardinalPresentable K κ -- shorthand to make things a bit more compact
  -- First, we summon a diagram to write T as a κ-filtered colimits of κ-filtered objects.
  have : IsFiltered (CostructuredArrow O₀.ι E.obj) := isFiltered_of_isCardinalFiltered _ κ
  let hcolimT := O₀.ι.denseAt E.obj -- E.obj ≅ colim_ξ T_ξ
  have (X : K) : PreservesColimitsOfShape (CostructuredArrow O₀.ι X) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hcolimGT := isColimitOfPreserves G (O₀.ι.denseAt E.obj) -- G(E.obj) ≅ colim_ξ G(T_ξ)
  -- Now we get a first factorization corresponding to ψ₀₁
  obtain ⟨ξ₀, v₀, hv₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcolimT v
  dsimp at v₀ hv₀
  simp only [Category.id_comp] at hv₀
  obtain ⟨ξ₁₀, ψ₀₀, hψ₀₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcolimGT
    (F.map ξ₀.hom ≫ E.hom)
  dsimp at ψ₀₀ hψ₀₀
  obtain ⟨ξ₁, u₀, ψ₀, hψ₀₁, hψ₀₁'⟩ := IsCardinalPresentable.exists_of_square κ hcolimGT
    (F.map u ≫ F.map v₀) (F.map ξ₀.hom ≫ E.hom) (σ ≫ G.map v₀) (by dsimp; grind)
  dsimp at u₀ ψ₀ hψ₀₁ hψ₀₁'
  -- Now, we construct a chain by iterating.
  -- This requires a fair amount of setup: first the induction data,
  have data : CategoryTheory.Functor.WellOrderInductionData (functor κ Λ E) :=
    Functor.WellOrderInductionData.ofExists
      (fun i hi ↦ surjective_trunc_le_succ κ Λ hΛ E i)
      (fun j hj S ↦ ISeg.exists_extension_isSuccLimit E j hj S hΛ)
  -- then the initial segment of the chain, corresponding to our `u₀ : ξ₀ ⟶ ξ₁`,
  let D₀ : PartialChainUpTo κ Λ E (succ ⊥) := .mkSuccBot Λ ξ₀ ξ₁ u₀ ψ₀ (by
    have he2 : ψ₀ ≫ G.map ξ₁.hom = F.map u₀.left.hom ≫ F.map ξ₁.hom ≫ E.hom := by
      simp [← Functor.map_comp_assoc, hψ₀₁']
    rwa [← dsimp% CostructuredArrow.w u₀, Functor.map_comp, Category.assoc, Eq.comm])
  let S : Seg κ Λ E := (data.surjective' (succ ⊥) (not_isSuccLimit_succ ⊥) D₀).choose
  -- Now some shorthands around S.val with pinned types to ease automation:
  have S_val : S.val (Opposite.op <| succ ⊥) = D₀ :=
    (data.surjective' (succ ⊥) (not_isSuccLimit_succ ⊥) D₀).choose_spec
  have e₀ : S.functor.obj ⊥ = ξ₀ :=
    (S.ξ_obj_eq ⊥ (succ ⊥) (le_succ _)).trans <|
      congr($(S_val).ξ.obj ⟨⊥, le_succ ⊥⟩).trans <| mkSuccBot_bot_eq ..
  have e₁ : S.functor.obj (succ ⊥) = ξ₁ :=
    (S.ξ_obj_eq (succ ⊥) (succ ⊥) le_rfl).trans <|
      congr($(S_val).ξ.obj ⟨succ ⊥, le_rfl⟩).trans <| mkSuccBot_succ_bot_eq ..
  have e₂ : S.functor.map (homOfLE <| le_succ ⊥) = eqToHom e₀ ≫ u₀ ≫ eqToHom e₁.symm := by
    dsimp [ξ, Seg.functor]
    rw [Functor.congr_hom congr($(S_val).ξ), mkSuccBot_map_homOfLE_eq]
    simp [Seg.ξObjIso, Seg.ξ]
  have eψ :
      S.ψ ⊥ (succ ⊥) (by valid) =
      F.map (eqToHom e₀).left.hom ≫ ψ₀ ≫ G.map (eqToHom e₁.symm).left.hom := by
    dsimp [Seg.ψNatTrans, Seg.ψ]
    rw [congr_ψ _ _ S_val _ _, mkSuccBot_ψ]
    simp [Seg.ξObjIso, Seg.ξ]
  refine ⟨S, v₀ ≫ (eqToHom e₀.symm).left.hom, ⟨?_, ?_⟩⟩
  · simp [eψ, reassoc_of% hψ₀₁, e₂]
  · rw! [e₀]
    simp [hv₀]



open PartialChainUpTo Order Limits in
/-- The key technical ingredient in the proof that inserters are accessible: given a diagram
```
     F(u)      F(v)
F(S) --> F(T) ---> F(E)
 | σ                | Φ
 v                  v
G(T) ------------> G(E)
        G(v)
```
where S and T are κ-presentable objects and u : S → T and v : T ⟶ K are morphisms,
one can find a factorization
```
F(S) --> F(T) ---> F(U) --> F(E)
 |σ         F(v')   | ψ      | Φ
 v                  v        v
G(T) ------------> G(U) --> F(E)
         G(v')
```
where U is κ-presentable.

This is Lemma 4.5 in [positselski2024]
-/
lemma exists_Δ_of_pentagon
    [IsCardinalAccessibleCategory K κ]
    [F.IsCardinalAccessible κ] [G.IsCardinalAccessible κ]
    [F.PreservesCardinalPresentable κ]
    [LinearOrder Λ] [OrderBot Λ] [SuccOrder Λ] [NoMaxOrder Λ] [WellFoundedLT Λ]
    (hΛ : HasCardinalLT Λ κ) (E : Inserter F G) (S T : K)
    [IsCardinalPresentable S κ] [IsCardinalPresentable T κ]
    [HasColimitsOfShape Λ K] [HasColimitsOfShape Λ L]
    [PreservesColimitsOfShape Λ F] [PreservesColimitsOfShape Λ G]
    (σ : F.obj S ⟶ G.obj T)
    (u : S ⟶ T) (v : T ⟶ E.obj)
    (h : σ ≫ G.map v = F.map u ≫ F.map v ≫ E.hom) :
    ∃ (B : Δ κ E) (g : T ⟶ B.left.obj.obj),
      σ ≫ G.map g = F.map u ≫ F.map g ≫ B.left.obj.hom ∧
      g ≫ B.hom.hom = v := by
  let O₀ := isCardinalPresentable K κ -- shorthand to make things a bit more compact
  -- First, we summon a diagram to write T as a κ-filtered colimits of κ-filtered objects.
  have : IsFiltered (CostructuredArrow O₀.ι E.obj) := isFiltered_of_isCardinalFiltered _ κ
  let hcolimT := O₀.ι.denseAt E.obj -- E.obj ≅ colim_ξ T_ξ
  have (X : K) : PreservesColimitsOfShape (CostructuredArrow O₀.ι X) G :=
    G.preservesColimitsOfShape_of_isCardinalAccessible_of_essentiallySmall κ _
  let hcolimGT := isColimitOfPreserves G (O₀.ι.denseAt E.obj) -- G(E.obj) ≅ colim_ξ G(T_ξ)
  -- Now we get a first factorization for σ
  obtain ⟨ξ₀, v₀, hv₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcolimT v
  dsimp at v₀ hv₀
  simp only [Category.id_comp] at hv₀
  obtain ⟨ξ₁₀, ψ₀₀, hψ₀₀⟩ := IsCardinalPresentable.exists_hom_of_isColimit κ hcolimGT
    (F.map ξ₀.hom ≫ E.hom)
  dsimp at ψ₀₀ hψ₀₀
  obtain ⟨ξ₁, u₀, ψ₀, hψ₀₁⟩ := IsCardinalPresentable.exists_of_square κ hcolimGT
    (F.map u ≫ F.map v₀) (F.map ξ₀.hom ≫ E.hom) (σ ≫ G.map v₀) (by dsimp; grind)
  dsimp at u₀ ψ₀ hψ₀₁
  -- Now, we construct a chain by iterating.
  -- This requires a fair amount of setup: first the induction data,
  let data : CategoryTheory.Functor.WellOrderInductionData (functor κ Λ E) :=
    Functor.WellOrderInductionData.ofExists
      (fun i hi ↦ surjective_trunc_le_succ κ Λ hΛ E i)
      (fun j hj S ↦ ISeg.exists_extension_isSuccLimit E j hj S hΛ)
  -- then the initial segment of the chain, corresponding to our `u₀ : ξ₀ ⟶ ξ₁`,
  let D₀ : PartialChainUpTo κ Λ E (succ ⊥) := .mkSuccBot Λ ξ₀ ξ₁ u₀ ψ₀ (by
    have he2 : ψ₀ ≫ G.map ξ₁.hom = F.map u₀.left.hom ≫ F.map ξ₁.hom ≫ E.hom := by
      simp [← Functor.map_comp_assoc, hψ₀₁.right]
    rwa [← dsimp% CostructuredArrow.w u₀, Functor.map_comp, Category.assoc, Eq.comm])
  -- then its extension to a full `Seg`, from which we extract the chain ξ
  let S : Seg κ Λ E := (data.surjective' (succ ⊥) (not_isSuccLimit_succ ⊥) D₀).choose
  let ξ : Λ ⥤ CostructuredArrow O₀.ι E.obj := S.functor
  -- Ψ : F ξ_i ⟶ G ξᵢ₊₁ as a natural transformation
  let Ψ :
      ξ ⋙ CostructuredArrow.proj (isCardinalPresentable K κ).ι E.obj ⋙
          (isCardinalPresentable K κ).ι ⋙ F ⟶
        _ ⋙ ξ ⋙ CostructuredArrow.proj (isCardinalPresentable K κ).ι E.obj ⋙
          (isCardinalPresentable K κ).ι ⋙ G :=
    S.ψNatTrans
  -- Now some shorthands around S.val with pinned types to ease automation:
  have S_val : S.val (Opposite.op <| succ ⊥) = D₀ :=
    (data.surjective' (succ ⊥) (not_isSuccLimit_succ ⊥) D₀).choose_spec
  have e₀ : ξ.obj ⊥ = ξ₀ :=
    (S.ξ_obj_eq ⊥ (succ ⊥) (le_succ _)).trans <|
      congr($(S_val).ξ.obj ⟨⊥, le_succ ⊥⟩).trans <| mkSuccBot_bot_eq ..
  have e₁ : ξ.obj (succ ⊥) = ξ₁ :=
    (S.ξ_obj_eq (succ ⊥) (succ ⊥) le_rfl).trans <|
      congr($(S_val).ξ.obj ⟨succ ⊥, le_rfl⟩).trans <| mkSuccBot_succ_bot_eq ..
  have e₂ : ξ.map (homOfLE <| le_succ ⊥) = eqToHom e₀ ≫ u₀ ≫ eqToHom e₁.symm := by
    dsimp [ξ, Seg.functor]
    rw [Functor.congr_hom congr($(S_val).ξ), mkSuccBot_map_homOfLE_eq]
    simp [Seg.ξObjIso, Seg.ξ]
  have e₁ : Ψ.app ⊥ = F.map (eqToHom e₀).left.hom ≫ ψ₀ ≫ G.map (eqToHom e₁.symm).left.hom := by
    dsimp [Ψ, Seg.ψNatTrans, Seg.ψ]
    rw [congr_ψ _ _ S_val _ _, mkSuccBot_ψ]
    simp [Seg.ξObjIso, Seg.ξ]
  -- We use the chain ξ: its colimit U exists and is κ-presentable,
  have : O₀.IsClosedUnderColimitsOfShape Λ :=
    have : Small.{w} Λ := hΛ.small
    CategoryTheory.isClosedUnderColimitsOfShape_isCardinalPresentable K (by
      rwa [hasCardinalLT_arrow_iff_of_isThin _ κ (Cardinal.IsRegular.aleph0_le Fact.out)])
  have : HasColimitsOfShape Λ O₀.FullSubcategory := hasColimitsOfShape_of_closedUnderColimits ..
  let U := colimit ξ
  -- the map t := colim_i (Ψ : F ξ_i ⟶ G ξᵢ₊₁) identifies to a map `t1 : F U ⟶ G U`
  let t := colimMap Ψ
  have : (succ_mono (α := Λ)).functor.Final :=
    (Monotone.final_functor_iff _).mpr fun j ↦ ⟨j, le_succ j⟩
  let t1 : F.obj U.left.obj ⟶ G.obj U.left.obj :=
    (preservesColimitIso (CostructuredArrow.proj O₀.ι E.obj ⋙ O₀.ι ⋙ F) ξ).hom ≫ t ≫
    (Functor.Final.colimitIso succ_mono.functor _).hom ≫ (preservesColimitIso _ _).inv
  -- Finally, we bundle `t1` as an object of Δ κ E
  let B₀ : (O₁ κ F G).FullSubcategory :=
    ⟨⟨t1⟩, by simp only [ObjectProperty.prop_inverseImage_iff, proj_obj]; infer_instance⟩
  let B : Δ κ E :=
    CostructuredArrow.mk (Y := B₀) ⟨U.hom, by
      apply isColimitOfPreserves (CostructuredArrow.proj O₀.ι E.obj ⋙ O₀.ι ⋙ F)
        (colimit.isColimit ξ) |>.hom_ext
      intro j
      simp [U, B₀, t1, ← Functor.map_comp_assoc,
        reassoc_of% dsimp% ι_preservesColimitIso_hom
          (CostructuredArrow.proj O₀.ι E.obj ⋙ O₀.ι ⋙ F) ξ j, t,
        ← G.map_comp, Ψ, ξ, (S.sq₁ j (succ j) (lt_succ j)).symm]⟩
  refine ⟨B, v₀ ≫ (eqToHom e₀.symm).left.hom ≫ (colimit.ι ξ ⊥).left.hom, ?_, ?_⟩
  · have := ι_preservesColimitIso_hom (CostructuredArrow.proj O₀.ι E.obj ⋙ O₀.ι ⋙ F) ξ ⊥
    have he1 : σ ≫ G.map v₀ ≫ G.map u₀.left.hom = F.map u ≫ F.map v₀ ≫ ψ₀ := by grind
    simp [B, B₀, U, t1, t, reassoc_of% dsimp% this]
    simp [e₁, ← reassoc_of% he1, ← colimit.w ξ (homOfLE (le_succ ⊥) : ⊥ ⟶ _), -colimit.w, e₂]
  · simp only [B, B₀, U, Functor.comp_obj, CostructuredArrow.proj_obj, ObjectProperty.ι_obj,
      Category.assoc, t1, t, ← colimit.w ξ (homOfLE (le_succ ⊥) : ⊥ ⟶ _), e₂]
    simp [-CostructuredArrow.eqToHom_left, -ObjectProperty.eqToHom_hom, hv₀]

/- TODOs (@robin-carlier):
  - Use the lemma `exists_Δ_of_pentagon` to show that given an inserter E, the canonical functor
    ```
      CostructuredArrow ((isCardinalPresentable K κ).inverseImage (Inserter.proj F G)).ι E ⥤
        CostructuredArrow (isCardinalPresentable K κ).ι E.obj
    ```
  - Use the finality of the functor above to show that inserters are accessible
    is final and that its source category is κ-filtered.
-/

end CategoryTheory.Inserter.Accessible
