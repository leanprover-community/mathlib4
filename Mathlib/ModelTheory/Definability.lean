/-
Copyright (c) 2021 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson
-/
module

public import Mathlib.Basic.Rel
public import Mathlib.ModelTheory.Semantics

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Definable Sets

This file defines what it means for a set over a first-order structure to be definable.

## Main Definitions

* `Set.Definable` is defined so that `A.Definable L s` indicates that the
  set `s` of a finite Cartesian power of `M` is definable with parameters in `A`.
* `Set.Definable₁` is defined so that `A.Definable₁ L s` indicates that
  `(s : Set M)` is definable with parameters in `A`.
* `Set.Definable₂` is defined so that `A.Definable₂ L s` indicates that
  `(s : Set (M × M))` is definable with parameters in `A`.
* A `FirstOrder.Language.DefinableSet` is defined so that `L.DefinableSet A α` is the Boolean
  algebra of subsets of `α → M` defined by formulas with parameters in `A`.
* `Set.TermDefinable` functions are those equivalent to some term expressible in the language.
* `Set.TermDefinable₁` specialize this to case of unary functions.

## Main Results

* `L.DefinableSet A α` forms a `BooleanAlgebra`
* `Set.Definable.image_comp` shows that definability is closed under projections in finite
  dimensions.
* The `Set.TermDefinable` property is transitive, and `TermDefinable` functions are closed under
  composition.
- `FirstOrder.Language.Formula.definable_withConstants` and
  `FirstOrder.Language.BoundedFormula.definable` show that the set of realizations of a formula is
  definable, giving a syntax-to-definability bridge for concrete sets.
-/

@[expose] public section

universe u v w u₁

namespace Set

variable {M : Type w} (A : Set M) (L : FirstOrder.Language.{u, v}) [L.Structure M]

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

variable {α : Type u₁} {β : Type*}

/-- A subset of a finite Cartesian product of a structure is definable over a set `A` when
  membership in the set is given by a first-order formula with parameters from `A`. -/
def Definable (s : Set (α → M)) : Prop :=
  ∃ φ : L[[A]].Formula α, s = Set.ofPred φ.Realize

variable {L} {A} {B : Set M} {s : Set (α → M)}

theorem Definable.map_expansion {L' : FirstOrder.Language} [L'.Structure M] (h : A.Definable L s)
    (φ : L →ᴸ L') [φ.IsExpansionOn M] : A.Definable L' s := by
  obtain ⟨ψ, rfl⟩ := h
  refine ⟨(φ.addConstants A).onFormula ψ, ?_⟩
  ext x
  simp only [mem_ofPred_eq, LHom.realize_onFormula]

theorem definable_iff_exists_formula_sum :
    A.Definable L s ↔ ∃ φ : L.Formula (A ⊕ α), s = {v | φ.Realize (Sum.elim (↑) v)} := by
  rw [Definable, Equiv.exists_congr_left (BoundedFormula.constantsVarsEquiv)]
  congr! with φ x
  simp only [BoundedFormula.constantsVarsEquiv, constantsOn, Formula.Realize]
  refine BoundedFormula.realize_mapTermRel_id ?_ (fun _ _ _ => rfl)
  intros
  simp only [Term.constantsVarsEquivLeft_symm_apply, Term.realize_varsToConstants,
    coe_con, Term.realize_relabel]
  congr 1 with a
  rcases a with (_ | _) | _ <;> rfl

set_option backward.isDefEq.respectTransparency false in
theorem empty_definable_iff :
    (∅ : Set M).Definable L s ↔ ∃ φ : L.Formula α, s = Set.ofPred φ.Realize := by
  rw [Definable, Equiv.exists_congr_left (LEquiv.addEmptyConstants L (∅ : Set M)).onFormula]
  simp

theorem definable_iff_empty_definable_with_params :
    A.Definable L s ↔ (∅ : Set M).Definable L[[A]] s :=
  empty_definable_iff.symm

theorem Definable.mono (hAs : A.Definable L s) (hAB : A ⊆ B) : B.Definable L s := by
  rw [definable_iff_empty_definable_with_params] at *
  exact hAs.map_expansion (L.lhomWithConstantsMap (Set.inclusion hAB))

end Set

namespace FirstOrder.Language

open Set

variable {L : Language.{u, v}} {M : Type w} [L.Structure M]

variable {A : Set M} {α : Type u₁}

namespace Formula

/-- A formula with parameters from `A` defines the set of its realizations. -/
theorem definable_withConstants (φ : L[[A]].Formula α) :
    A.Definable L {v | φ.Realize v} :=
  ⟨φ, rfl⟩

/-- A formula without parameters defines the set of its realizations, over any parameter set. -/
theorem definable (φ : L.Formula α) :
    A.Definable L {v | φ.Realize v} :=
  (empty_definable_iff.mpr ⟨φ, rfl⟩).mono (empty_subset A)

end Formula

namespace BoundedFormula

variable {n : ℕ}

/-- A bounded formula with parameters from `A` defines the set of its realizations, viewed as a set
of functions on `α ⊕ Fin n`. -/
theorem definable_withConstants (φ : L[[A]].BoundedFormula α n) :
    A.Definable L {v | φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr)} := by
  simpa using φ.toFormula.definable_withConstants

/-- A bounded formula without parameters defines the set of its realizations, viewed as a set of
functions on `α ⊕ Fin n`, over any parameter set. -/
theorem definable (φ : L.BoundedFormula α n) :
    A.Definable L {v | φ.Realize (v ∘ Sum.inl) (v ∘ Sum.inr)} := by
  simpa using φ.toFormula.definable

/-- A bounded formula with parameters from `A` and no free variables defines the set of tuples of
values of its bound variables that satisfy it. -/
theorem definable_emptyVars_withConstants (φ : L[[A]].BoundedFormula Empty n) :
    A.Definable L {xs | φ.Realize default xs} := by
  convert (φ.toFormula.relabel (Sum.elim Empty.elim id)).definable_withConstants using 1
  ext xs
  simp only [Formula.realize_relabel, realize_toFormula]
  congr!

/-- A bounded formula without parameters and no free variables defines the set of tuples of values
of its bound variables that satisfy it, over any parameter set. -/
theorem definable_emptyVars (φ : L.BoundedFormula Empty n) :
    A.Definable L {xs | φ.Realize default xs} := by
  convert (φ.toFormula.relabel (Sum.elim Empty.elim id)).definable using 1
  ext xs
  simp only [Formula.realize_relabel, realize_toFormula]
  congr!

end BoundedFormula

end FirstOrder.Language

namespace Set

open FirstOrder FirstOrder.Language

variable {M : Type w} {A : Set M} {L : FirstOrder.Language.{u, v}} [L.Structure M]

variable {α : Type u₁} {β : Type*} {s : Set (α → M)}

@[simp]
theorem definable_empty : A.Definable L (∅ : Set (α → M)) :=
  (⊥ : L[[A]].Formula α).definable_withConstants

@[simp]
theorem definable_univ : A.Definable L (univ : Set (α → M)) := by
  simpa using (⊤ : L[[A]].Formula α).definable_withConstants

@[simp]
theorem Definable.inter {f g : Set (α → M)} (hf : A.Definable L f) (hg : A.Definable L g) :
    A.Definable L (f ∩ g) := by
  rcases hf with ⟨φ, rfl⟩
  rcases hg with ⟨θ, rfl⟩
  exact ⟨φ ⊓ θ, by ext x; simp⟩

@[simp]
theorem Definable.union {f g : Set (α → M)} (hf : A.Definable L f) (hg : A.Definable L g) :
    A.Definable L (f ∪ g) := by
  rcases hf with ⟨φ, rfl⟩
  rcases hg with ⟨θ, rfl⟩
  exact ⟨φ ⊔ θ, by ext x; simp⟩

theorem definable_finset_inf {ι : Type*} {f : ι → Set (α → M)} (hf : ∀ i, A.Definable L (f i))
    (s : Finset ι) : A.Definable L (s.inf f) := by
  classical
    refine Finset.induction definable_univ (fun i s _ h => ?_) s
    rw [Finset.inf_insert]
    exact (hf i).inter h

theorem definable_finset_sup {ι : Type*} {f : ι → Set (α → M)} (hf : ∀ i, A.Definable L (f i))
    (s : Finset ι) : A.Definable L (s.sup f) := by
  classical
    refine Finset.induction definable_empty (fun i s _ h => ?_) s
    rw [Finset.sup_insert]
    exact (hf i).union h

theorem definable_biInter_finset {ι : Type*} {f : ι → Set (α → M)}
    (hf : ∀ i, A.Definable L (f i)) (s : Finset ι) : A.Definable L (⋂ i ∈ s, f i) := by
  rw [← Finset.inf_set_eq_iInter]
  exact definable_finset_inf hf s

theorem definable_biUnion_finset {ι : Type*} {f : ι → Set (α → M)}
    (hf : ∀ i, A.Definable L (f i)) (s : Finset ι) : A.Definable L (⋃ i ∈ s, f i) := by
  rw [← Finset.sup_set_eq_biUnion]
  exact definable_finset_sup hf s

theorem definable_iInter_of_finite {ι : Type*} [Finite ι] {f : ι → Set (α → M)}
    (hf : ∀ i, A.Definable L (f i)) : A.Definable L (⋂ i, f i) := by
  have := Fintype.ofFinite ι
  convert definable_finset_inf hf Finset.univ using 1
  simp

theorem definable_iUnion_of_finite {ι : Type*} [Finite ι] {f : ι → Set (α → M)}
    (hf : ∀ i, A.Definable L (f i)) : A.Definable L (⋃ i, f i) := by
  have := Fintype.ofFinite ι
  convert definable_finset_sup hf Finset.univ using 1
  simp

@[simp]
theorem Definable.compl {s : Set (α → M)} (hf : A.Definable L s) : A.Definable L sᶜ := by
  rcases hf with ⟨φ, rfl⟩
  exact ⟨φ.not, by ext x; simp⟩

@[simp]
theorem Definable.sdiff {s t : Set (α → M)} (hs : A.Definable L s) (ht : A.Definable L t) :
    A.Definable L (s \ t) :=
  hs.inter ht.compl

@[simp] lemma Definable.himp {s t : Set (α → M)} (hs : A.Definable L s) (ht : A.Definable L t) :
    A.Definable L (s ⇨ t) := by rw [himp_eq]; exact ht.union hs.compl

theorem Definable.preimage_comp (f : α → β) {s : Set (α → M)} (h : A.Definable L s) :
    A.Definable L ((fun g : β → M => g ∘ f) ⁻¹' s) := by
  obtain ⟨φ, rfl⟩ := h
  simpa using (φ.relabel f).definable_withConstants

theorem Definable.image_comp_equiv {s : Set (β → M)} (h : A.Definable L s) (f : α ≃ β) :
    A.Definable L ((fun g : β → M => g ∘ f) '' s) := by
  refine (congr rfl ?_).mp (h.preimage_comp f.symm)
  rw [image_eq_preimage_of_inverse]
  · intro i
    ext b
    simp only [Function.comp_apply, Equiv.apply_symm_apply]
  · intro i
    ext a
    simp

theorem definable_iff_finitely_definable :
    A.Definable L s ↔ ∃ (A0 : Finset M), (A0 : Set M) ⊆ A ∧
      (A0 : Set M).Definable L s := by
  classical
  constructor
  · simp only [definable_iff_exists_formula_sum]
    rintro ⟨φ, rfl⟩
    let A0 := (φ.freeVarFinset.toLeft).image Subtype.val
    refine ⟨A0, by simp [A0], (φ.restrictFreeVar <| fun x => Sum.casesOn x.val
        (fun x hx => Sum.inl ⟨x, by simp [A0, hx]⟩) (fun x _ => Sum.inr x) x.property), ?_⟩
    ext
    simp only [Formula.Realize, mem_ofPred_eq, Finset.coe_sort_coe]
    exact iff_comm.1 <| BoundedFormula.realize_restrictFreeVar _ (by simp)
  · rintro ⟨A0, hA0, hd⟩
    exact Definable.mono hd hA0

/-- This lemma is only intended as a helper for `Definable.image_comp`. -/
theorem Definable.image_comp_sumInl_fin (m : ℕ) {s : Set (Sum α (Fin m) → M)}
    (h : A.Definable L s) : A.Definable L ((fun g : Sum α (Fin m) → M => g ∘ Sum.inl) '' s) := by
  obtain ⟨φ, rfl⟩ := h
  refine ⟨(BoundedFormula.relabel id φ).exs, ?_⟩
  ext x
  simp only [Set.mem_image, mem_ofPred_eq, BoundedFormula.realize_exs,
    BoundedFormula.realize_relabel, Function.comp_id, Fin.castAdd_zero, Fin.cast_refl]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact
      ⟨y ∘ Sum.inr, (congr (congr rfl (Sum.elim_comp_inl_inr y).symm) (funext finZeroElim)).mp hy⟩
  · rintro ⟨y, hy⟩
    exact ⟨Sum.elim x y, (congr rfl (funext finZeroElim)).mp hy, Sum.elim_comp_inl _ _⟩

/-- Shows that definability is closed under finite projections. -/
theorem Definable.image_comp_embedding {s : Set (β → M)} (h : A.Definable L s) (f : α ↪ β)
    [Finite β] : A.Definable L ((fun g : β → M => g ∘ f) '' s) := by
  classical
    cases nonempty_fintype β
    refine
      (congr rfl (ext fun x => ?_)).mp
        (((h.image_comp_equiv (Equiv.Set.sumCompl (range f))).image_comp_equiv
              (Equiv.sumCongr (Equiv.ofInjective f f.injective)
                (Fintype.equivFin (↥(range f)ᶜ)).symm)).image_comp_sumInl_fin
          _)
    simp only [mem_image, exists_exists_and_eq_and]
    refine exists_congr fun y => and_congr_right fun _ => Eq.congr_left (funext fun a => ?_)
    simp

/-- Shows that definability is closed under finite projections. -/
theorem Definable.image_comp {s : Set (β → M)} (h : A.Definable L s) (f : α → β) [Finite α]
    [Finite β] : A.Definable L ((fun g : β → M => g ∘ f) '' s) := by
  classical
    cases nonempty_fintype α
    cases nonempty_fintype β
    have h :=
      (((h.image_comp_equiv (Equiv.Set.sumCompl (range f))).image_comp_equiv
                (Equiv.sumCongr (_root_.Equiv.refl _)
                  (Fintype.equivFin _).symm)).image_comp_sumInl_fin
            _).preimage_comp
        (rangeSplitting f)
    have h' :
      A.Definable L { x : α → M | ∀ a, x a = x (rangeSplitting f (rangeFactorization f a)) } := by
      have h' : ∀ a,
        A.Definable L { x : α → M | x a = x (rangeSplitting f (rangeFactorization f a)) } := by
          refine fun a => ⟨(var a).equal (var (rangeSplitting f (rangeFactorization f a))), ext ?_⟩
          simp
      refine (congr rfl (ext ?_)).mp (definable_biInter_finset h' Finset.univ)
      simp
    refine (congr rfl (ext fun x => ?_)).mp (h.inter h')
    simp only [mem_inter_iff, mem_preimage, mem_image, exists_exists_and_eq_and,
      mem_ofPred_eq]
    constructor
    · rintro ⟨⟨y, ys, hy⟩, hx⟩
      refine ⟨y, ys, ?_⟩
      ext a
      rw [hx a, ← Function.comp_apply (f := x), ← hy]
      simp
    · rintro ⟨y, ys, rfl⟩
      refine ⟨⟨y, ys, ?_⟩, fun a => ?_⟩
      · ext
        simp [Set.apply_rangeSplitting f]
      · rw [Function.comp_apply, Function.comp_apply, apply_rangeSplitting f,
          subtypeVal_rangeFactorization]

/-- Finite existential quantifiers preserve definablity. -/
lemma Definable.exists_of_finite [Finite β] {S : Set ((α ⊕ β) → M)}
    (hS : A.Definable L S) :
    A.Definable L { v : α → M | ∃ u : β → M, Sum.elim v u ∈ S } := by
  obtain ⟨φ, rfl⟩ := hS
  simpa using (φ.iExs β).definable_withConstants

/-- Finite universal quantifiers preserve definablity. -/
lemma Definable.forall_of_finite [Finite β] {S : Set ((α ⊕ β) → M)}
    (hS : A.Definable L S) :
    A.Definable L { v : α → M | ∀ u : β → M, Sum.elim v u ∈ S } := by
  obtain ⟨φ, rfl⟩ := hS
  simpa using (φ.iAlls β).definable_withConstants

variable (L A)

/-- A 1-dimensional version of `Definable`, for `Set M`. -/
def Definable₁ (s : Set M) : Prop :=
  A.Definable L { x : Fin 1 → M | x 0 ∈ s }

/-- A 2-dimensional version of `Definable`, for `Set (M × M)`. -/
def Definable₂ (s : Set (M × M)) : Prop :=
  A.Definable L { x : Fin 2 → M | (x 0, x 1) ∈ s }

/-- A singleton is definable by parameter as itself. -/
theorem Definable.singleton (a : M) :
    ({a} : Set M).Definable₁ L {a} := by
  exists (Term.var 0).equal (L.con (⟨a, rfl⟩ : ↑({a} : Set M))).term

/-- A singleton `{a}` is definable over any set `A` that contains `a`. -/
theorem Definable.singleton_of_mem {a : M} {A : Set M} (ha : a ∈ A) :
    A.Definable₁ L {a} :=
  (Definable.singleton L a).mono (Set.singleton_subset_iff.mpr ha)

/-- The 2-dimensional diagonal is definable independent from parameters. -/
theorem Definable.diagonal (A : Set M) :
    A.Definable₂ L (diagonal M) := by
  exists (Term.var 0).equal (Term.var 1)

end Set

namespace FirstOrder

namespace Language

open Set

variable (L : FirstOrder.Language.{u, v}) {M : Type w} [L.Structure M] (A : Set M) (α : Type u₁)

/-- Definable sets are subsets of finite Cartesian products of a structure such that membership is
  given by a first-order formula. -/
def DefinableSet :=
  { s : Set (α → M) // A.Definable L s }

namespace DefinableSet

variable {L A α}
variable {s t : L.DefinableSet A α} {x : α → M}

instance instSetLike : SetLike (L.DefinableSet A α) (α → M) where
  coe := Subtype.val
  coe_injective := Subtype.val_injective

instance : PartialOrder (L.DefinableSet A α) := .ofSetLike (L.DefinableSet A α)

instance instTop : Top (L.DefinableSet A α) :=
  ⟨⟨⊤, definable_univ⟩⟩

instance instBot : Bot (L.DefinableSet A α) :=
  ⟨⟨⊥, definable_empty⟩⟩

instance instSup : Max (L.DefinableSet A α) :=
  ⟨fun s t => ⟨s ∪ t, s.property.union t.property⟩⟩

instance instInf : Min (L.DefinableSet A α) :=
  ⟨fun s t => ⟨s ∩ t, s.property.inter t.property⟩⟩

instance instCompl : Compl (L.DefinableSet A α) :=
  ⟨fun s => ⟨sᶜ, s.property.compl⟩⟩

instance instSDiff : SDiff (L.DefinableSet A α) :=
  ⟨fun s t => ⟨s \ t, s.property.sdiff t.property⟩⟩

-- Why does it complain that `s ⇨ t` is noncomputable?
noncomputable instance instHImp : HImp (L.DefinableSet A α) where
  himp s t := ⟨s ⇨ t, s.property.himp t.property⟩

instance instInhabited : Inhabited (L.DefinableSet A α) :=
  ⟨⊥⟩

theorem le_iff : s ≤ t ↔ (s : Set (α → M)) ≤ (t : Set (α → M)) :=
  Iff.rfl

@[simp]
theorem mem_top : x ∈ (⊤ : L.DefinableSet A α) :=
  mem_univ x

@[simp]
theorem notMem_bot {x : α → M} : x ∉ (⊥ : L.DefinableSet A α) :=
  notMem_empty x

@[simp]
theorem mem_sup : x ∈ s ⊔ t ↔ x ∈ s ∨ x ∈ t :=
  Iff.rfl

@[simp]
theorem mem_inf : x ∈ s ⊓ t ↔ x ∈ s ∧ x ∈ t :=
  Iff.rfl

@[simp]
theorem mem_compl : x ∈ sᶜ ↔ x ∉ s :=
  Iff.rfl

@[simp]
theorem mem_sdiff : x ∈ s \ t ↔ x ∈ s ∧ x ∉ t :=
  Iff.rfl

@[simp, norm_cast]
theorem coe_top : ((⊤ : L.DefinableSet A α) : Set (α → M)) = univ :=
  rfl

@[simp, norm_cast]
theorem coe_bot : ((⊥ : L.DefinableSet A α) : Set (α → M)) = ∅ :=
  rfl

@[simp, norm_cast]
theorem coe_sup (s t : L.DefinableSet A α) :
    ((s ⊔ t : L.DefinableSet A α) : Set (α → M)) = (s : Set (α → M)) ∪ (t : Set (α → M)) :=
  rfl

@[simp, norm_cast]
theorem coe_inf (s t : L.DefinableSet A α) :
    ((s ⊓ t : L.DefinableSet A α) : Set (α → M)) = (s : Set (α → M)) ∩ (t : Set (α → M)) :=
  rfl

@[simp, norm_cast]
theorem coe_compl (s : L.DefinableSet A α) :
    ((sᶜ : L.DefinableSet A α) : Set (α → M)) = (s : Set (α → M))ᶜ :=
  rfl

@[simp, norm_cast]
theorem coe_sdiff (s t : L.DefinableSet A α) :
    ((s \ t : L.DefinableSet A α) : Set (α → M)) = (s : Set (α → M)) \ (t : Set (α → M)) :=
  rfl

@[simp, norm_cast]
lemma coe_himp (s t : L.DefinableSet A α) : ↑(s ⇨ t) = (s ⇨ t : Set (α → M)) := rfl

noncomputable instance instBooleanAlgebra : BooleanAlgebra (L.DefinableSet A α) :=
  Function.Injective.booleanAlgebra _ Subtype.coe_injective .rfl .rfl
    coe_sup coe_inf coe_top coe_bot coe_compl coe_sdiff coe_himp

end DefinableSet

end Language

end FirstOrder

section

open FirstOrder FirstOrder.Language Set Function

variable {M : Type*} (L : Language) [L.Structure M]
variable {α β : Type*} (A : Set M)

namespace Set

/-- A function from tuples of elements of `M` to `M` is definable if its graph is definable. -/
@[fun_prop]
def DefinableFun (f : (α → M) → M) : Prop :=
  A.Definable L f.tupleGraph

/-- A family of functions is definable when each coordinate is definable. -/
def DefinableMap (F : (α → M) → (β → M)) : Prop :=
  ∀ i : β, A.DefinableFun L (fun x => F x i)

variable {L A} {f : (α → M) → M}

@[fun_prop, gcongr]
theorem DefinableFun.mono {B : Set M} (hAs : A.DefinableFun L f) (hAB : A ⊆ B) :
    B.DefinableFun L f :=
  Set.Definable.mono hAs hAB

@[fun_prop]
theorem DefinableFun.of_empty (hAs : (∅ : Set M).DefinableFun L f) :
    A.DefinableFun L f := Set.Definable.mono hAs (empty_subset A)

theorem empty_definableFun_iff :
    (∅ : Set M).DefinableFun L f ↔
      ∃ φ : L.Formula (Option α), f.tupleGraph = Set.ofPred φ.Realize := by
  simp [DefinableFun, Set.empty_definable_iff]

theorem definableFun_iff_empty_definableFun_with_params :
    A.DefinableFun L f ↔ (∅ : Set M).DefinableFun (L[[A]]) f :=
  empty_definable_iff.symm

/-- A term is a definable function. -/
@[fun_prop]
theorem _root_.FirstOrder.Language.Term.definableFun_realize (t : L.Term α) :
    (∅ : Set M).DefinableFun L (t.realize) := by
  simpa [DefinableFun, Function.tupleGraph] using
    ((t.relabel some).equal (Term.var none)).definable

/-- A function symbol is a definable function. -/
@[fun_prop]
theorem DefinableFun.fun_symbol {n : ℕ} (f : L.Functions n) :
    (∅ : Set M).DefinableFun L (Structure.funMap f) :=
  (Term.func f Term.var).definableFun_realize

variable (L)

/-- A coordinate projection is a definable function. -/
@[fun_prop]
theorem _root_.FirstOrder.Language.definableFun_var (i : α) :
    (∅ : Set M).DefinableFun L (fun v => v i) :=
  (Term.var i).definableFun_realize

@[fun_prop]
theorem DefinableFun.proj {i : α} : A.DefinableFun L fun v => v i :=
  of_empty <| L.definableFun_var i

/-- A constant function is a definable function. -/
@[fun_prop]
theorem _root_.FirstOrder.Language.definableFun_const {A : Set M} {a : M}
    (γ : Type*) (ha : a ∈ A) :
    A.DefinableFun L (fun _ : γ → M => a) := by
  rw [definableFun_iff_empty_definableFun_with_params]
  exact ((L.con (⟨a,ha⟩ : ↑A)).term).definableFun_realize

variable {L}

/-- The preimage of a definable set under a definable map is definable. -/
lemma _root_.Set.Definable.preimage_map
    {α β : Type*} [Finite β] {F : (α → M) → (β → M)} (hF : A.DefinableMap L F)
    {S : Set (β → M)} (hS : A.Definable L S) :
    A.Definable L (F ⁻¹' S) := by
  have h_graph : A.Definable L { w : α ⊕ β → M | ∀ i, F (w ∘ Sum.inl) i = w (Sum.inr i) } := by
    rw [ofPred_forall]
    refine definable_iInter_of_finite fun i => ?_
    simpa [tupleGraph] using!
      (hF i).preimage_comp (fun | none => Sum.inr i | some j => Sum.inl j)
  have h_cyl : A.Definable L { w : α ⊕ β → M | w ∘ Sum.inr ∈ S } :=
    hS.preimage_comp Sum.inr
  convert Definable.exists_of_finite (Definable.inter h_graph h_cyl) using 1
  ext v
  simp [← funext_iff]

@[fun_prop]
theorem DefinableFun.comp [Finite α] {g : (β → M) → α → M}
    (hg : A.DefinableMap L g) (hf : A.DefinableFun L f) :
    A.DefinableFun L fun v => f (g v) := by
  let G : (Option β → M) → Option α → M := fun w j =>
    match j with
    | none => w none
    | some i => g (w ∘ some) i
  have hG : A.DefinableMap L G := by
    intro i
    cases i with
    | none => fun_prop
    | some j =>
      simpa [tupleGraph] using!
        ((hg j).preimage_comp fun | none => none | some i => some (some i))
  simpa [DefinableFun, G, tupleGraph] using! hf.preimage_map hG

@[fun_prop]
theorem DefinableFun.ite {p : (α → M) → Prop} {g} [DecidablePred p]
    (hp : A.Definable L (Set.ofPred p)) (hf : DefinableFun L A f) (hg : DefinableFun L A g) :
    DefinableFun L A fun v => if p v then f v else g v := by
  let P : Set (Option α → M) := {w | p (w ∘ some)}
  have hP : A.Definable L P := hp.preimage_comp some
  simp only [DefinableFun]
  convert (hP.inter hf).union (hP.compl.inter hg)
  ext w
  by_cases h : p (w ∘ some) <;> simp [tupleGraph, P, h]

/-- The set where two definable functions agree is definable. -/
lemma DefinableFun.ofPred_eq {f g : (α → M) → M}
    (hf : A.DefinableFun L f) (hg : A.DefinableFun L g) :
    A.Definable L {v : α → M | f v = g v} := by
  have hF : A.DefinableMap L (fun v => ![f v, g v]) := by
    simp [DefinableMap, *]
  exact (Definable.diagonal L A).preimage_map hF

@[deprecated (since := "2026-07-09")]
alias DefinableFun.setOf_eq := DefinableFun.ofPred_eq

/-- The preimage of a constant under a definable function is definable. -/
lemma DefinableFun.ofPred_eq_const {f : (α → M) → M} (hf : A.DefinableFun L f) {a : M}
    (ha : a ∈ A) :
    A.Definable L {v : α → M | f v = a} :=
  hf.ofPred_eq (L.definableFun_const α ha)

@[deprecated (since := "2026-07-09")]
alias DefinableFun.setOf_eq_const := DefinableFun.ofPred_eq_const

end Set

end

namespace Set

variable {M : Type w} (A : Set M) (L : FirstOrder.Language.{u, v}) {L' : FirstOrder.Language}
variable [L.Structure M] [L'.Structure M]

variable {α : Type u₁} {β : Type*}

open FirstOrder FirstOrder.Language FirstOrder.Language.Structure

/-- A function from a Cartesian power of a structure to that structure is term-definable over
a set `A` when the value of the function is given by a term with constants `A`. -/
@[fun_prop]
def TermDefinable (f : (α → M) → M) : Prop :=
  ∃ φ : L[[A]].Term α, f = φ.realize

/-- Every TermDefinable function has a tupleGraph that is definable. -/
theorem TermDefinable.definable_tupleGraph {f : (α → M) → M} (h : A.TermDefinable L f) :
    A.Definable L f.tupleGraph := by
  obtain ⟨φ, rfl⟩ := h
  simpa [Function.tupleGraph] using
    ((φ.relabel some).equal (Term.var none)).definable_withConstants

variable {L} {A B} {f : (α → M) → M}

@[fun_prop]
theorem TermDefinable.map_expansion (h : A.TermDefinable L f) (φ : L →ᴸ L') [φ.IsExpansionOn M] :
    A.TermDefinable L' f := by
  obtain ⟨ψ, rfl⟩ := h
  use (φ.addConstants A).onTerm ψ
  simp

set_option backward.isDefEq.respectTransparency false in
theorem termDefinable_empty_iff :
    (∅ : Set M).TermDefinable L f ↔ ∃ φ : L.Term α, f = φ.realize := by
  rw [TermDefinable, Equiv.exists_congr_left (LEquiv.addEmptyConstants L (∅ : Set M)).onTerm]
  simp

theorem termDefinable_empty_withConstants_iff :
    (∅ : Set M).TermDefinable L[[A]] f ↔ A.TermDefinable L f :=
  termDefinable_empty_iff

@[fun_prop]
theorem TermDefinable.mono {f : (α → M) → M} (h : A.TermDefinable L f) (hAB : A ⊆ B) :
    B.TermDefinable L f := by
  rw [← termDefinable_empty_withConstants_iff] at h ⊢
  exact h.map_expansion (L.lhomWithConstantsMap (Set.inclusion hAB))

/-- TermDefinable is transitive. If f is TermDefinable in a structure S on L, and all of the
functions' realizations on S are TermDefinable on a structure T on L', then f is
TermDefinable on T in L'. -/
@[fun_prop]
theorem TermDefinable.trans {f : (β → M) → M} (h₁ : A.TermDefinable L f)
    (h₂ : ∀ {n} (g : L[[A]].Functions n), A.TermDefinable L' g.term.realize) :
    A.TermDefinable L' f := by
  obtain ⟨x, rfl⟩ := h₁
  choose c hc using @h₂
  simp only [funext_iff] at hc
  use x.substFunc c
  simp_rw [Term.realize_substFunc hc]

variable (L) in
/-- A function from a structure to itself is term-definable over a set `A` when the
value of the function is given by a term with constants `A`. Like `TermDefinable`
but specialized for unary functions in order to write `M → M` instead of `(Unit → M) → M`. -/
@[fun_prop]
def TermDefinable₁ (f : M → M) : Prop :=
  A.TermDefinable L fun x ↦ (f (x ()))

/-- `TermDefinable₁` is defined as `TermDefinable` on the `Unit` index type. -/
theorem termDefinable₁_iff_termDefinable (f : M → M) : A.TermDefinable₁ L f ↔
    A.TermDefinable L (fun v ↦ f (v ())) := by
  rfl

alias ⟨TermDefinable₁.termDefinable, TermDefinable.termDefinable₁⟩ :=
  termDefinable₁_iff_termDefinable

attribute [fun_prop] TermDefinable.termDefinable₁

theorem termDefinable₁_iff_exists_term {f : M → M} : A.TermDefinable₁ L f ↔
    ∃ φ : L[[A]].Term Unit, f = φ.realize ∘ Function.const _ := by
  refine exists_congr fun φ ↦ ?_
  rw [funext_iff, funext_iff, (Equiv.funUnique Unit M).forall_congr']
  simp only [Equiv.funUnique_symm_apply, uniqueElim_const, Function.comp_apply]
  congr!

/-- A `TermDefinable₁` function has a graph that's `Definable₂`. -/
theorem TermDefinable₁.definable₂_graph {f : M → M} (h : A.TermDefinable₁ L f) :
    A.Definable₂ L f.graph := by
  obtain ⟨t, h⟩ := h.termDefinable.definable_tupleGraph A L
  use t.relabel (Option.elim · 1 (fun _ ↦ 0))
  ext v
  convert! Set.ext_iff.1 h (v ∘ (Option.elim · 1 (fun _ ↦ 0)))
  simp

/-- The identity function is `TermDefinable₁` -/
@[fun_prop]
theorem TermDefinable₁.id : A.TermDefinable₁ L id :=
  ⟨Term.var (), rfl⟩

/-- Constant functions are `TermDefinable`, assuming the constant value is a language constant. -/
@[fun_prop]
theorem TermDefinable.const (C : L[[A]].Constants) : A.TermDefinable L (Function.const (α → M) C) :=
  ⟨C.term, by simp only [Term.realize_constants]; rfl⟩

/-- Constant functions are `TermDefinable₁`, assuming the constant value is a language constant. -/
@[fun_prop]
theorem TermDefinable₁.const (C : L[[A]].Constants) : A.TermDefinable₁ L (Function.const M C) :=
  (TermDefinable.const C).termDefinable₁

/-- A k-ary `TermDefinable` function composed with k `TermDefinable` others is `TermDefinable`. -/
theorem TermDefinable.comp {f : (α → M) → M} {g : α → (β → M) → M} (hf : A.TermDefinable L f)
    (hg : ∀ i, A.TermDefinable L (g i)) : A.TermDefinable L (fun b ↦ f (g · b)) := by
  obtain ⟨φ, rfl⟩ := hf
  choose ψ hψ using hg
  use φ.subst ψ
  simp [hψ]

/-- `TermDefinable₁` functions are closed under composition. -/
@[fun_prop]
theorem TermDefinable₁.comp {f g : M → M} (hf : A.TermDefinable₁ L f) (hg : A.TermDefinable₁ L g) :
    A.TermDefinable₁ L (f ∘ g) :=
  (hf.termDefinable.comp fun _ ↦ hg.termDefinable).termDefinable₁

/-- A `TermDefinable` function postcomposed with `TermDefinable₁` is `TermDefinable`. -/
@[fun_prop]
theorem TermDefinable₁.comp_termDefinable {f : M → M} {g : (α → M) → M}
    (hf : A.TermDefinable₁ L f) (hg : A.TermDefinable L g) : A.TermDefinable L (f ∘ g) :=
  hf.termDefinable.comp fun _ ↦ hg

end Set
