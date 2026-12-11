/-
Copyright (c) 2026 Joël Riou. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joël Riou
-/
module

public import Mathlib.CategoryTheory.ObjectProperty.ColimitsCardinalClosure
public import Mathlib.CategoryTheory.Presentable.CardinalDirectedPoset
public import Mathlib.CategoryTheory.Presentable.Dense
public import Mathlib.CategoryTheory.Presentable.Directed

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Sharply smaller regular cardinals

In this file, we introduce the predicate `Cardinal.SharplyLT`. Given two regular
cardinals `κ₁ < κ₂`, this condition can be described in different ways:
(i) the category `CardinalDirectedPoset κ₁` (of `κ₁`-directed partially ordered
  types, with order embeddings as morphisms), is `κ₂`-accessible;
(ii) any `κ₁`-accessible category is `κ₂`-accessible.
(iii) for any type `X` of cardinality `< κ₂`, there exists a cofinal set of
  cardinality `< κ₂` in the subtype of subsets of `X` of cardinality `< κ₁`;
(iv) for any `κ₁`-directed partially ordered type `X` and any subset `A` of `X`
  of cardinality `< κ₂`, there exists a `κ₁`-directed subset `B` of `X` containing `A`
  that is of cardinality `< κ₂`.
The equivalence of these conditions (i)-(iv) is Theorem 2.11 in the book by Adámek and Rosický.
Here, we take (i) as the definition, and the equivalence between the various definitions
is obtained in the lemma `Cardinal.SharplyLT.tfae`. In particular, using (ii),
we show that `Cardinal.SharplyLT` is transitive.

This notion is used in the file `Mathlib/CategoryTheory/Presentable/Uniformization.lean`
in the proof of the uniformization theorem for accessible categories.

## References

* {cite "Adamek_Rosicky_1994"}[Adámek, J. and Rosický, J., _Locally presentable and accessible
  categories_]
-/

universe w v u

open CategoryTheory Limits

namespace Cardinal

variable {κ₁ κ₂ : Cardinal.{w}} [Fact κ₁.IsRegular] [Fact κ₂.IsRegular]

variable (κ₁ κ₂) in
/-- If `κ₁ < κ₂` are two regular cardinals, we say that `κ₁` is sharply
smaller than `κ₂` if the category `CardinalDirectedPoset κ₁`
is `κ₂`-accessible. There are other characterizations (TODO @joelriou),
including the property that any `κ₁`-accessible category is
also `κ₂`-accessible. -/
public structure SharplyLT : Prop where
  lt : κ₁ < κ₂
  isCardinalAccessible_cardinalDirectedPoset :
    IsCardinalAccessibleCategory (CardinalDirectedPoset κ₁) κ₂

namespace SharplyLT

public lemma le (h : SharplyLT κ₁ κ₂) : κ₁ ≤ κ₂ := h.lt.le

open CardinalDirectedPoset in
/-- This is the implication (i) → (iii) in the characterizations
of `SharplyLT κ₁ κ₂` in the docstring of this file. -/
public lemma exists_cofinal_of_isCardinalAccessibleCategory_cardinalDirectedPoset
    (h : κ₁ ≤ κ₂) [IsCardinalAccessibleCategory (CardinalDirectedPoset κ₁) κ₂]
    {X : Type w} (hX : HasCardinalLT X κ₂) :
    ∃ (Y : Set (SetCardinalLT κ₁ X)), HasCardinalLT Y κ₂ ∧ IsCofinal Y := by
  -- We write the partially ordered type `SetCardinalLT κ₁ X` of subsets
  -- of `X` of cardinality `< κ₁` as a `κ₂`-filtered colimit (with index
  -- category `J`) of `κ₂`-presentable objects (i.e. partially ordered
  -- types of cardinality `< κ₂`.)
  obtain ⟨J, _, _, ⟨p⟩⟩ := (isCardinalFilteredGenerator_isCardinalPresentable
    (CardinalDirectedPoset κ₁) κ₂).exists_colimitsOfShape (setCardinalLT κ₁ X)
  have : IsCardinalFiltered J κ₁ := .of_le _ h
  have hp (j : J) : HasCardinalLT (p.diag.obj j).obj κ₂ := by
    rw [← CardinalDirectedPoset.isCardinalPresentable_iff _ h]
    exact p.prop_diag_obj j
  -- For each `x : X`, we choose `j : J` in such a way that the singleton
  -- `{x}` belongs to the image of `p.diag.obj j` in `SetCardinalLT κ₁ X`.
  choose j y hy using fun x ↦ Types.jointly_surjective_of_isColimit
    (isColimitOfPreserves (forget (CardinalDirectedPoset κ₁)) p.isColimit)
    (SetCardinalLT.singleton κ₁ x)
  dsimp at y hy
  -- The expected cofinal set `A` will be the range of `p.ι.app j'`
  -- where `j' : J` is such that for any `x : X`, there is a map `j x ⟶ j'`
  let j' := IsCardinalFiltered.max j hX
  let y' (x : X) : (p.diag.obj j').obj :=
    p.diag.map (IsCardinalFiltered.toMax j hX x) (y x)
  have hy' (x : X) : p.ι.app j' (y' x) = SetCardinalLT.singleton κ₁ x := by
    rw [← hy, ← p.w (IsCardinalFiltered.toMax j hX x)]
    rfl
  refine ⟨Set.range (p.ι.app j'), (hp j').of_surjective _
    (Set.rangeFactorization_surjective (f := p.ι.app j')), fun ⟨B, hB⟩ ↦ ?_⟩
  let j'' := IsCardinalFiltered.max (fun b ↦ y' b.val) hB
  refine ⟨_, ⟨j'', rfl⟩, fun b hb ↦ ?_⟩
  have : y' b ≤ j'' := (leOfHom (IsCardinalFiltered.toMax (fun b ↦ y' b.val) hB ⟨b, hb⟩) :)
  refine (p.ι.app j').hom.hom.monotone this ?_
  convert Set.mem_singleton b
  exact Subtype.ext_iff.1 (hy' b)

section

open CardinalDirectedPoset

namespace existsIsCardinalFilteredSetOfExistsCofinal

/-! The definitions in this section are part of the proof of the
lemma `exists_isCardinalFiltered_set_of_exists_cofinal` below,
which is the implication (iii) → (iv) in the characterizations
of `SharplyLT κ₁ κ₂` which appear in the docstring of this file. -/

variable (h₀ : κ₁ < κ₂)
  {X : Type w} [PartialOrder X]
  -- The variables `Y`, `hY` and `hY'` below can be obtained by applying
  -- the `choose` tactic to an assumption of the form
  -- `∃ (Y : Set (SetCardinalLT κ₁ X)), HasCardinalLT Y κ₂ ∧ IsCofinal Y`
  -- e.g. when the condition (iii) in the docstring of this file is satisfied
  (Y : ∀ (B : Set X) (_ : HasCardinalLT B κ₂), Set (SetCardinalLT κ₁ B))
  (hY : ∀ (B : Set X) (hB : HasCardinalLT B κ₂), HasCardinalLT (Y B hB) κ₂)
  (hY' : ∀ (B : Set X) (hB : HasCardinalLT B κ₂), IsCofinal (Y B hB))
  -- In the proof of `exists_isCardinalFiltered_set_of_exists_cofinal` below,
  -- we shall show that we can find such `m` and `hm`, i.e.
  -- for any `B : Set X`, `hB : HasCardinalLT B κ₂`, `C : SetCardinalLT κ₁ B`,
  -- if `C ∈ Y B hB`, then there exists `m : X` such that all the elements
  -- of `C` are less than or equal to `m`.
  (m : ∀ (B : Set X) (hB : HasCardinalLT B κ₂) (C : SetCardinalLT κ₁ B),
    C ∈ Y B hB → X)
  (hm : ∀ (B : Set X) (hB : HasCardinalLT B κ₂) (C : SetCardinalLT κ₁ B)
    (hC : C ∈ Y B hB) (b : B), b ∈ C.val → b ≤ m B hB C hC)
  (A : Set X) (hA : HasCardinalLT A κ₂)

/-- The subset of `X` given by the union over all `C : Y B hB` of
`C` and `{m B hB C _}`. -/
def φ₀ (B : Set X) (hB : HasCardinalLT B κ₂) : Set X :=
    ⋃ (C : Y B hB), Subtype.val '' C.val.val ∪ {m B hB C C.prop}

omit [Fact κ₁.IsRegular] [Fact κ₂.IsRegular] in
include hY' hm in
lemma hφ₀ (B : Set X) (hB : HasCardinalLT B κ₂) {T : Type w} (f : T → B)
    (hT : HasCardinalLT T κ₁) :
    ∃ (a : φ₀ Y m B hB), ∀ (t : T), f t ≤ a.val := by
  let C₀ : SetCardinalLT κ₁ B :=
    ⟨Set.range f, hT.of_surjective _ Set.rangeFactorization_surjective⟩
  obtain ⟨C, hC, hC'⟩ := hY' B hB C₀
  exact ⟨⟨m B hB C hC, Set.subset_iUnion _ ⟨C, hC⟩ (Or.inr (by simp))⟩,
    fun t ↦ hm B hB C hC (f t) (hC' (by simp [C₀]))⟩

open scoped Classical in
/-- This coincides with `φ₀` when `HasCardinalLT B κ₂` holds. -/
-- Note: `Set` has no computational content, but Lean still attempts to compile it.
-- See https://github.com/leanprover/lean4/issues/14084.
noncomputable def φ (B : Set X) : Set X :=
  if hB : HasCardinalLT B κ₂ then φ₀ Y m B hB else B

omit [Fact κ₁.IsRegular] [Fact κ₂.IsRegular] [PartialOrder X] in
lemma φ_eq (B : Set X) (hB : HasCardinalLT B κ₂) :
  φ Y m B = φ₀ Y m B hB := dite_eq_left hB

include hY' in
omit [Fact κ₂.IsRegular] [PartialOrder X] in
lemma le_φ (B : Set X) : B ≤ φ Y m B := by
  dsimp [φ]
  split_ifs with hB
  · intro b hb
    obtain ⟨C, hC, hC'⟩ := hY' B hB ⟨{⟨b, hb⟩},
      hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out)⟩
    refine Set.subset_iUnion _ ⟨C, hC⟩ (Or.inl ?_)
    simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right]
    exact ⟨hb, @hC' ⟨b, hb⟩ (by simp)⟩
  · simp

include h₀ hA hY in
omit [PartialOrder X] in
/-- By iterating `φ` to the power `j : κ₁.ord.ToType` and evaluating
on `A`, we get a subset that is of cardinality `< κ₂`. -/
lemma hasCardinalLT_supTransfiniteIterate_φ (j : κ₁.ord.ToType) :
    HasCardinalLT (supTransfiniteIterate (φ Y m) j A :) κ₂ := by
  induction j using SuccOrder.limitRecOn with
  | isMin j hj =>
    have := Cardinal.nonempty_ord_toType (c := κ₁) (IsRegular.ne_zero Fact.out)
    let := WellFoundedLT.toOrderBot κ₁.ord.ToType
    simpa [hj.eq_bot]
  | succ j hj hj' =>
    have hκ₂ : κ₂.IsRegular := Fact.out
    rw [supTransfiniteIterate_succ_of_not_isMax _ _ hj, φ_eq _ _ _ hj']
    refine hasCardinalLT_iUnion _ (hY _ _)
      (fun ⟨C, hC⟩ ↦ hasCardinalLT_union hκ₂.aleph0_le ?_
        (hasCardinalLT_of_finite _ _ hκ₂.aleph0_le))
    refine (C.prop.of_le h₀.le).of_injective (fun ⟨c, hc⟩ ↦ ?_)
      (fun c₁ c₂ hc ↦ ?_)
    · simp only [Set.mem_image, Subtype.exists, exists_and_right, exists_eq_right] at hc
      exact ⟨⟨c, hc.choose⟩, hc.choose_spec⟩
    · simpa only [Subtype.ext_iff] using hc
  | isSuccLimit j hj hj' =>
    rw [supTransfiniteIterate_limit _ _ hj, Set.iSup_eq_iUnion]
    refine hasCardinalLT_iUnion _
      (HasCardinalLT.of_injective ?_ _ Subtype.val_injective) (fun ⟨k, hk⟩ ↦ hj' _ hk)
    simpa [hasCardinalLT_iff_cardinal_mk_lt]

@[deprecated (since := "2026-09-15")]
alias hasCardinalLT_transfiniteIterate_φ := hasCardinalLT_supTransfiniteIterate_φ

include hY' in
omit [Fact κ₂.IsRegular] [PartialOrder X] in
lemma supTransfiniteIterate_φ_monotone :
    Monotone (fun j : κ₁.ord.ToType ↦ supTransfiniteIterate (φ Y m) j A) :=
  supTransfiniteIterate_monotone _ (le_φ _ hY' _)

@[deprecated (since := "2026-09-15")]
alias monotone_transfiniteIterate_φ := supTransfiniteIterate_φ_monotone

omit [PartialOrder X] [Fact κ₂.IsRegular] in
lemma subset_iUnion : A ⊆ ⋃ (j : κ₁.ord.ToType), supTransfiniteIterate (φ Y m) j A := by
  have := Cardinal.nonempty_ord_toType (c := κ₁) (IsRegular.ne_zero Fact.out)
  let := WellFoundedLT.toOrderBot κ₁.ord.ToType
  exact subset_trans (by simp) (Set.subset_iUnion _ ⊥)

include h₀ hY hY' hm hA in
lemma isCardinalFiltered_iUnion :
    IsCardinalFiltered (⋃ j : κ₁.ord.ToType, supTransfiniteIterate (φ Y m) j A) κ₁ := by
  suffices ∀ ⦃K : Type w⦄ (j : κ₁.ord.ToType) (f : K → (supTransfiniteIterate (φ Y m) j A : Set _))
      (hK : HasCardinalLT K κ₁),
      ∃ (x : (supTransfiniteIterate (φ Y m) (Order.succ j) A : Set _)),
          ∀ (k : K), (f k).val ≤ x.val by
    refine isCardinalFiltered_preorder _ _ (fun K f hK ↦ ?_)
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    have (k : K) : ∃ (j : κ₁.ord.ToType), (f k).val ∈ supTransfiniteIterate (φ Y m) j A := by
      simpa only [Set.mem_iUnion] using (f k).prop
    choose a ha using this
    obtain ⟨⟨z, hz⟩, hz'⟩ := this (IsCardinalFiltered.max a hK) (fun k ↦
      ⟨(f k).val, supTransfiniteIterate_φ_monotone Y hY' m A
          (leOfHom (IsCardinalFiltered.toMax a hK k)) (ha k)⟩) hK
    exact ⟨⟨z, Set.subset_iUnion _ _ hz⟩, hz'⟩
  intro K j f hK
  obtain ⟨⟨x, hx⟩, hx'⟩ := hφ₀ Y hY' m hm _
    (hasCardinalLT_supTransfiniteIterate_φ h₀ Y hY m A hA _) f hK
  refine ⟨⟨x, ?_⟩, hx'⟩
  have : NoMaxOrder κ₁.ord.ToType := noMaxOrder (IsRegular.aleph0_le Fact.out)
  rwa [supTransfiniteIterate_succ,
    φ_eq _ _ _ (hasCardinalLT_supTransfiniteIterate_φ h₀ Y hY m A hA _)]

end existsIsCardinalFilteredSetOfExistsCofinal

open existsIsCardinalFilteredSetOfExistsCofinal in
/-- This is the implication (iii) → (iv) in the characterizations
of `SharplyLT κ₁ κ₂` in the docstring of this file. -/
public lemma exists_isCardinalFiltered_set_of_exists_cofinal (h₀ : κ₁ < κ₂)
    (h : ∀ (X : Type w) (_ : HasCardinalLT X κ₂),
      ∃ (Y : Set (SetCardinalLT κ₁ X)), HasCardinalLT Y κ₂ ∧ IsCofinal Y)
    {X : Type w} [PartialOrder X] [IsCardinalFiltered X κ₁]
    (A : Set X) (hA : HasCardinalLT A κ₂) :
    ∃ (B : Set X), A ⊆ B ∧ IsCardinalFiltered B κ₁ ∧ HasCardinalLT B κ₂ := by
  choose Y hY hY' using fun (B : Set X) hB ↦ h B hB
  have hY'' (B : Set X) (hB : HasCardinalLT B κ₂)
      (C : SetCardinalLT κ₁ B) (hC : C ∈ Y B hB) :
    ∃ (m : X), ∀ (b : B), b ∈ C.val → b ≤ m :=
      ⟨IsCardinalFiltered.max (fun (c : C.val) ↦ c.val.val) C.prop,
        fun b hb ↦ leOfHom (IsCardinalFiltered.toMax
          (fun (c : C.val) ↦ c.val.val) C.prop ⟨_, hb⟩)⟩
  choose m hm using hY''
  -- The expected subset `B` is obtained as the union over
  -- all `j : κ₁.ord.ToType` of the transfinite iterations
  -- of the map `φ`
  exact ⟨⋃ j, supTransfiniteIterate (φ Y m) j A, subset_iUnion Y m A,
    isCardinalFiltered_iUnion h₀ Y hY hY' m hm A hA,
    hasCardinalLT_iUnion _ (by simpa [hasCardinalLT_iff_cardinal_mk_lt])
      (hasCardinalLT_supTransfiniteIterate_φ h₀ Y hY m A hA)⟩

end

section

variable (hκ : κ₁ < κ₂)
  (hκ' : ∀ {X : Type w} [PartialOrder X] [IsCardinalFiltered X κ₁]
    (A : Set X) (_ : HasCardinalLT A κ₂),
    ∃ (B : Set X), A ⊆ B ∧ IsCardinalFiltered B κ₁ ∧ HasCardinalLT B κ₂)

variable (κ₁ κ₂) in
/-- Given a partially ordered type `J`, this is the property
of subsets of `J` that are `κ₁`-directed and of cardinality `< κ₂`. -/
@[implicit_reducible, expose]
public def IsCardinalFilteredAndHasCardinalLT
    (J : Type w) [PartialOrder J] (A : Set J) : Prop :=
  IsCardinalFiltered A κ₁ ∧ HasCardinalLT A κ₂

namespace IsCardinalFilteredAndHasCardinalLT

variable (κ₁ κ₂) {C : Type u} [Category.{v} C] {X : C}
  {J : Type w} [PartialOrder J]
  (p : (isCardinalPresentable C κ₁).ColimitOfShape J X)

variable [IsCardinalAccessibleCategory C κ₁]

public instance (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    HasColimit (A.val.subtypeVal_monotone.functor ⋙ p.diag) := by
  have : IsCardinalFiltered A.val κ₁ := A.prop.1
  have := HasCardinalFilteredColimits.hasColimitsOfShape  C κ₁
  infer_instance

/-- The singleton `{j}`, as a term in
`IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J`. -/
abbrev singleton (j : J) : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j}, by
    let : OrderTop ({j} : Set J) :=
      { top := ⟨j, by simp⟩
        le_top := by simp }
    exact isCardinalFiltered_of_hasTerminal _ _,
    hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out)⟩

/-- A pair `{j ≤ j'}`, as a term in
`IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J`. -/
abbrev pair {j j' : J} (h : j ≤ j') :
    Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) :=
  ⟨{j, j'}, by
    let : OrderTop ({j, j'} : Set J) :=
      { top := ⟨j', by simp⟩
        le_top := by aesop }
    apply isCardinalFiltered_of_hasTerminal,
    hasCardinalLT_of_finite _ _ (IsRegular.aleph0_le Fact.out)⟩

lemma le_pair {j j' : J} (h : j ≤ j') :
    singleton κ₁ κ₂ j ≤ pair κ₁ κ₂ h := by
  simp

lemma le_pair' {j j' : J} (h : j ≤ j') :
    singleton κ₁ κ₂ j' ≤ pair κ₁ κ₂ h := by
  simp

/-- Given a presentation `p` of `X : C` as a colimit indexed by a partially
ordered type `J` of `κ₁`-presentable objects and `A` a subset of `J`
that is `κ₁`-directed and of cardinality `< κ₂`, this is
the colimit of the restriction of the diagram `p.diag` to `A`. -/
public noncomputable abbrev colimit
    (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) : C :=
  Limits.colimit (A.val.subtypeVal_monotone.functor ⋙ p.diag)

/-- The inclusions in `colimit`. -/
public noncomputable abbrev colimit.ι
    (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) (a : J) (ha : a ∈ A.val) :
    p.diag.obj a ⟶ colimit κ₁ κ₂ p A :=
  Limits.colimit.ι (A.val.subtypeVal_monotone.functor ⋙ p.diag) ⟨a, ha⟩

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
lemma colimit.w (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J))
    {a b : J} (hab : a ≤ b) (ha : a ∈ A.val) (hb : b ∈ A.val) :
    p.diag.map (homOfLE hab) ≫ colimit.ι κ₁ κ₂ p A b hb = colimit.ι κ₁ κ₂ p A a ha :=
  Limits.colimit.w (A.val.subtypeVal_monotone.functor ⋙ p.diag)
    (j' := ⟨a, ha⟩) (j := ⟨b, hb⟩) (homOfLE hab)

/-- The functoriality of `colimit` with respect to the subset `A`. -/
public noncomputable def colimit.map
    {A₁ A₂ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)} (hA : A₁ ≤ A₂) :
    colimit κ₁ κ₂ p A₁ ⟶ colimit κ₁ κ₂ p A₂ :=
  colimit.desc _ (Cocone.mk _
    { app j := colimit.ι κ₁ κ₂ p A₂ j.val (hA j.prop)
      naturality j₁ j₂ f := by
        simpa using! colimit.w κ₁ κ₂ p A₂ (leOfHom f) (hA j₁.prop) (hA j₂.prop) })

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
public lemma colimit.ι_map {A₁ A₂ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)}
    (hA : A₁ ≤ A₂) (j : J) (hj : j ∈ A₁.val) :
    colimit.ι κ₁ κ₂ p A₁ j hj ≫ colimit.map κ₁ κ₂ p hA = colimit.ι κ₁ κ₂ p A₂ j (hA hj) :=
  colimit.ι_desc ..

omit [Fact κ₂.IsRegular] in
@[ext]
public lemma colimit.hom_ext
    {A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)} {T : C}
    {φ₁ φ₂ : colimit κ₁ κ₂ p A ⟶ T}
    (h : ∀ (j : J) (hj : j ∈ A.val), colimit.ι κ₁ κ₂ p A j hj ≫ φ₁ =
      colimit.ι κ₁ κ₂ p A j hj ≫ φ₂) :
    φ₁ = φ₂ := by
  ext
  apply h

/-- As `X` is the colimit of a diagram `p.diag`, this is the induced morphism
`colimit κ₁ κ₂ p A ⟶ X` from the colimit of the restriction of this diagram to `A`. -/
public noncomputable def colimit.π
    (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) : colimit κ₁ κ₂ p A ⟶ X :=
  colimit.desc _ (Cocone.mk _ { app a := by exact p.ι.app a })

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
public lemma colimit.ι_π
    (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) (a : J) (ha : a ∈ A.val) :
    colimit.ι κ₁ κ₂ p A a ha ≫ colimit.π κ₁ κ₂ p A = p.ι.app a :=
  colimit.ι_desc ..

omit [Fact κ₂.IsRegular] in
@[reassoc (attr := simp)]
public lemma colimit.map_π
    {A₁ A₂ : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)} (hA : A₁ ≤ A₂) :
    colimit.map κ₁ κ₂ p hA ≫ colimit.π κ₁ κ₂ p A₂ = colimit.π κ₁ κ₂ p A₁ := by
  ext
  simp

/-- Given a presentation `p` of `X : C` as a colimit indexed by a partially
ordered type `J` of `κ₁`-presentable objects, this is the functor which sends
a subset `A` of `J` that is `κ₁`-directed and of cardinality `< κ₂` to the
colimit of the restriction to `A` of the diagram `p.diag`. -/
@[expose, simps]
public noncomputable def functor :
    Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J) ⥤ C where
  obj A := colimit κ₁ κ₂ p A
  map f := colimit.map κ₁ κ₂ p f.le
  map_id _ := by ext; simp
  map_comp f g := by ext; simp

set_option backward.defeqAttrib.useBackward true in
/-- The cocone for `functor κ₁ κ₂ p` with point `X`. -/
@[expose, simps]
public noncomputable def cocone : Cocone (functor κ₁ κ₂ p) where
  pt := X
  ι.app j := colimit.π κ₁ κ₂ p j

namespace isColimit

variable {κ₁ κ₂ p} (s : Cocone (functor κ₁ κ₂ p))

set_option backward.isDefEq.respectTransparency false in
/-- Auxiliary definition for `isColimit`. -/
@[simps]
noncomputable def coconeDesc : Cocone p.diag where
  pt := s.pt
  ι.app j := colimit.ι _ _ _ _ _ (by simp) ≫ s.ι.app (singleton κ₁ κ₂ j)
  ι.naturality j j' f := by
    simpa [← s.w (homOfLE (le_pair κ₁ κ₂ (leOfHom f))),
        ← s.w (homOfLE (le_pair' κ₁ κ₂ (leOfHom f)))]
      using! colimit.w_assoc ..

/-- Auxiliary definition for `isColimit`. -/
noncomputable def desc : X ⟶ s.pt := p.isColimit.desc (coconeDesc s)

@[reassoc (attr := simp)]
lemma fac (j : J) :
    dsimp% p.ι.app j ≫ desc s =
      colimit.ι _ _ _ _ _ (by simp) ≫ s.ι.app (singleton κ₁ κ₂ j) :=
  p.isColimit.fac (coconeDesc s) j

set_option backward.isDefEq.respectTransparency false in
@[reassoc]
lemma fac' (A : Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) :
    colimit.π κ₁ κ₂ p A ≫ desc s = s.ι.app A := by
  ext j hj
  let φ : singleton κ₁ κ₂ j ⟶ A := homOfLE (by
    rw [Subtype.mk_le_mk]
    simpa)
  simp [colimit.ι_π_assoc, fac, ← s.w φ]

end isColimit

open isColimit in
set_option backward.isDefEq.respectTransparency false in
/-- Given a presentation `p` of `X : C` as a colimit indexed by a partially
ordered type `J` of `κ₁`-presentable objects, `X` is also the colimit
of all the colimits of the restrictions of the diagram `p.diag`
to the subsets `A` of `J` that are `κ₁`-directed and of cardinality `< κ₂`. -/
public noncomputable def isColimit : IsColimit (cocone κ₁ κ₂ p) where
  desc s := desc s
  fac s A := fac' s A
  uniq s m hm := p.isColimit.hom_ext (fun j ↦ by simp [fac s j, ← hm])

variable {κ₁ κ₂} in
include hκ' in
public lemma isCardinalFiltered_subtype [IsCardinalFiltered J κ₁] :
    IsCardinalFiltered (Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J)) κ₂ :=
  isCardinalFiltered_preorder _ _ (fun K f hK ↦ by
    rw [← hasCardinalLT_iff_cardinal_mk_lt] at hK
    obtain ⟨B, hB₁, hB₂, hB₃⟩ := hκ' (⋃ (k : K), (f k).val)
      (hasCardinalLT_iUnion _ hK (fun k ↦ (f k).prop.2))
    exact ⟨⟨B, hB₂, hB₃⟩, fun k ↦ (Set.subset_iUnion _ k).trans hB₁⟩)

end IsCardinalFilteredAndHasCardinalLT

variable (C : Type u) [Category.{v} C]

variable (κ₁ κ₂) in
/-- This is the closure of `κ₁`-presentable objects in the category `C` with respect
to colimits indexed by categories `J` such that `Arrow J` is of cardinality < `κ₂`.
When `C` is `κ₁`-accessible and `κ₁` is sharply smaller than `κ₂`, then any
object of `C` is a `κ₂`-filtered colimit of objects in this closure,
see `Cardinal.SharplyLT.isCardinalFilteredGenerator` below. -/
public abbrev generator : ObjectProperty C :=
  (isCardinalPresentable C κ₁).colimitsCardinalClosure κ₂

include hκ in
lemma generator_le_isCardinalPresentable [LocallySmall.{w} C] :
    generator κ₁ κ₂ C ≤ isCardinalPresentable C κ₂ :=
  ObjectProperty.colimitsCardinalClosure_le _ _
    (fun _ _ hJ ↦ isClosedUnderColimitsOfShape_isCardinalPresentable C hJ)
    (isCardinalPresentable_monotone _ hκ.le)

open IsCardinalFilteredAndHasCardinalLT in
include hκ hκ' in
/-- This is part of the proof of the implication (iv) → (ii) in the
characterizations of `SharplyLT κ₁ κ₂` in the docstring of this file.
See the lemma `Cardinal.SharplyLT.isCardinalFilteredGenerator` for the
version of this lemma with the assumption `SharplyLT κ₁ κ₂` instead of the
condition (iv). -/
lemma isCardinalFilteredGenerator'
    [IsCardinalAccessibleCategory C κ₁] :
    (generator κ₁ κ₂ C).IsCardinalFilteredGenerator κ₂ where
  le_isCardinalPresentable := generator_le_isCardinalPresentable hκ C
  exists_colimitsOfShape X := by
    have hκ₁ := isCardinalFilteredGenerator_isCardinalPresentable C κ₁
    obtain ⟨J, _, _, ⟨p⟩⟩ :
        ∃ (J : Type w) (_ : PartialOrder J) (_ : IsCardinalFiltered J κ₁),
      Nonempty ((isCardinalPresentable C κ₁).ColimitOfShape J X) := by
        obtain ⟨J₀, _, _, ⟨p₀⟩⟩ := hκ₁.exists_colimitsOfShape X
        obtain ⟨J, _, _, F, _⟩ := IsCardinalFiltered.exists_cardinal_directed J₀ κ₁
        exact ⟨_, _, inferInstance, ⟨p₀.reindex F⟩⟩
    refine ⟨Subtype (IsCardinalFilteredAndHasCardinalLT κ₁ κ₂ J), inferInstance,
      isCardinalFiltered_subtype hκ',
      ⟨{ diag := _, ι := _, isColimit := isColimit κ₁ κ₂ p, prop_diag_obj A := ?_ }⟩⟩
    have : (generator κ₁ κ₂ C).IsClosedUnderColimitsOfShape A.val := by
      apply ObjectProperty.isClosedUnderColimitsOfShape_colimitsCardinalClosure
      rw [hasCardinalLT_arrow_iff_of_isThin _ _ (IsRegular.aleph0_le Fact.out)]
      exact A.prop.2
    exact ObjectProperty.prop_colimit _ _
      (fun ⟨a, ha⟩ ↦ ObjectProperty.le_colimitsCardinalClosure _ _ _
        (p.prop_diag_obj a))

include hκ hκ' in
/-- This is the implication (iv) → (ii) in the characterizations
of `SharplyLT κ₁ κ₂` in the docstring of this file.
See the lemma `Cardinal.SharplyLT.isCardinalAccessibleCategory`
for the version of the lemma with the assumption `SharplyLT κ₁ κ₂`
instead of the condition (iv). -/
lemma isCardinalAccessibleCategory'
    (C : Type u) [Category.{v} C] [IsCardinalAccessibleCategory C κ₁] :
    IsCardinalAccessibleCategory C κ₂ where
  toHasCardinalFilteredColimits := .of_le hκ.le
  exists_generator := ⟨_, inferInstance, isCardinalFilteredGenerator' hκ hκ' C⟩

end

public lemma tfae (h : κ₁ < κ₂) :
    List.TFAE [SharplyLT κ₁ κ₂,
      /- (i) -/ IsCardinalAccessibleCategory (CardinalDirectedPoset κ₁) κ₂,
      /- (ii) -/ ∀ (C : Type (w + 1)) [Category.{w} C] [IsCardinalAccessibleCategory C κ₁],
        IsCardinalAccessibleCategory C κ₂,
      /- (iii) -/ ∀ (X : Type w) (_ : HasCardinalLT X κ₂),
        ∃ (A : Set (CardinalDirectedPoset.SetCardinalLT κ₁ X)), HasCardinalLT A κ₂ ∧ IsCofinal A,
      /- (iv) -/ ∀ ⦃X : Type w⦄ [PartialOrder X] [IsCardinalFiltered X κ₁] (A : Set X)
          (_ : HasCardinalLT A κ₂),
        ∃ (B : Set X), A ⊆ B ∧ IsCardinalFiltered B κ₁ ∧ HasCardinalLT B κ₂] := by
  tfae_have 1 ↔ 2 :=
    ⟨fun h ↦ h.isCardinalAccessible_cardinalDirectedPoset, fun _ ↦ ⟨h, inferInstance⟩⟩
  tfae_have 3 → 2 := fun h' ↦ h' _
  tfae_have 2 → 4 := fun _ X hX ↦
    exists_cofinal_of_isCardinalAccessibleCategory_cardinalDirectedPoset h.le hX
  tfae_have 4 → 5 := fun h' X _ _ A hA ↦
    exists_isCardinalFiltered_set_of_exists_cofinal h h' _ hA
  tfae_have 5 → 3 := fun h' C _ _ ↦ isCardinalAccessibleCategory' h (fun A hA ↦ h' A hA) C
  tfae_finish

public lemma exists_cofinal (h : SharplyLT κ₁ κ₂)
    {X : Type w} (hX : HasCardinalLT X κ₂) :
    ∃ (A : Set (CardinalDirectedPoset.SetCardinalLT κ₁ X)),
      HasCardinalLT A κ₂ ∧ IsCofinal A := by
  have := (tfae h.lt).out 2 4
  exact this.1 h.isCardinalAccessible_cardinalDirectedPoset X hX

public lemma of_exists_cofinal (h₀ : κ₁ < κ₂)
    (h : ∀ (X : Type w) (_ : HasCardinalLT X κ₂),
      ∃ (A : Set (CardinalDirectedPoset.SetCardinalLT κ₁ X)),
      HasCardinalLT A κ₂ ∧ IsCofinal A) :
    SharplyLT κ₁ κ₂ :=
  ((tfae h₀).out 4 1).1 h

public lemma exists_isCardinalFiltered_set (h : SharplyLT κ₁ κ₂)
    {X : Type w} [PartialOrder X] [IsCardinalFiltered X κ₁]
    (A : Set X) (hA : HasCardinalLT A κ₂) :
    ∃ (B : Set X), A ⊆ B ∧ IsCardinalFiltered B κ₁ ∧ HasCardinalLT B κ₂ := by
  have := (tfae h.lt).out 2 5
  exact this.1 h.isCardinalAccessible_cardinalDirectedPoset A hA

public lemma isCardinalFilteredGenerator (h : SharplyLT κ₁ κ₂)
    (C : Type u) [Category.{v} C] [IsCardinalAccessibleCategory C κ₁] :
    (generator κ₁ κ₂ C).IsCardinalFilteredGenerator κ₂ :=
  isCardinalFilteredGenerator' h.lt (h.exists_isCardinalFiltered_set) C

public lemma isCardinalAccessibleCategory (h : SharplyLT κ₁ κ₂)
    (C : Type u) [Category.{v} C] [IsCardinalAccessibleCategory C κ₁] :
    IsCardinalAccessibleCategory C κ₂ where
  toHasCardinalFilteredColimits := .of_le h.le
  exists_generator := ⟨_, inferInstance, h.isCardinalFilteredGenerator C⟩

public lemma trans (h₁₂ : SharplyLT κ₁ κ₂) {κ₃ : Cardinal.{w}} [Fact κ₃.IsRegular]
    (h₂₃ : SharplyLT κ₂ κ₃) :
    SharplyLT κ₁ κ₃ where
  lt := h₁₂.lt.trans h₂₃.lt
  isCardinalAccessible_cardinalDirectedPoset := by
    have := h₁₂.isCardinalAccessible_cardinalDirectedPoset
    exact h₂₃.isCardinalAccessibleCategory _

end SharplyLT

end Cardinal
