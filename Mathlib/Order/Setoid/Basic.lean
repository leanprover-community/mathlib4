/-
Copyright (c) 2019 Amelia Livingston. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Amelia Livingston, Bryan Gin-ge Chen
-/
module

public import Mathlib.Logic.Function.Const
public import Mathlib.Order.CompleteLattice.Basic

import Mathlib.Order.GaloisConnection.Basic

set_option doc.verso true
set_option doc.verso.suggestions false

/-!
# Equivalence relations

This file defines the complete lattice of equivalence relations on a type, results about the
inductively defined equivalence closure of a binary relation, and the analogues of some isomorphism
theorems for quotients of arbitrary types.

## Implementation notes

The complete lattice instance for equivalence relations could have been defined by lifting
the Galois insertion of equivalence relations on α into binary relations on α, and then using
`CompleteLattice.copy` to define a complete lattice instance with more appropriate
definitional equalities (a similar example is `Filter.CompleteLattice` in
`Mathlib/Order/Filter/Basic.lean`). This does not save space, however, and is less clear.

Partitions are not defined as a separate structure here; users are encouraged to
reason about them using the existing `Setoid` and its infrastructure.

## Tags

setoid, equivalence, iseqv, relation, equivalence relation
-/

@[expose] public section

attribute [refl, simp] Setoid.refl
attribute [symm] Setoid.symm
attribute [trans] Setoid.trans

variable {α β γ : Type*}

namespace Setoid

attribute [ext] ext

/-- Two equivalence relations are equal iff their underlying binary operations are equal. -/
theorem eq_iff_rel_eq {r₁ r₂ : Setoid α} : r₁ = r₂ ↔ ⇑r₁ = ⇑r₂ :=
  ⟨fun h => h ▸ rfl, fun h => Setoid.ext fun _ _ => h ▸ Iff.rfl⟩

/-- Defining `≤` for equivalence relations. -/
instance : LE (Setoid α) :=
  ⟨fun r s => ∀ ⦃x y⦄, r x y → s x y⟩

theorem le_def {r s : Setoid α} : r ≤ s ↔ ∀ {x y}, r x y → s x y :=
  Iff.rfl

theorem le_iff_rel_le {r₁ r₂ : Setoid α} : r₁ ≤ r₂ ↔ ⇑r₁ ≤ ⇑r₂ := Iff.rfl

@[refl]
theorem refl' (r : Setoid α) (x) : r x x := r.iseqv.refl x

@[symm]
theorem symm' (r : Setoid α) : ∀ {x y}, r x y → r y x := r.iseqv.symm

@[trans]
theorem trans' (r : Setoid α) : ∀ {x y z}, r x y → r y z → r x z := r.iseqv.trans

theorem comm' (s : Setoid α) {x y} : s x y ↔ s y x :=
  ⟨s.symm', s.symm'⟩

theorem comm [Setoid α] {x y : α} : x ≈ y ↔ y ≈ x :=
  ⟨Setoid.symm, Setoid.symm⟩

open scoped Function -- required for scoped `on` notation

/-- The kernel of a function is an equivalence relation. -/
@[instance_reducible]
def ker (f : α → β) : Setoid α :=
  ⟨(· = ·) on f, eq_equivalence.comap f⟩

/-- The kernel of the quotient map induced by an equivalence relation r equals r. -/
@[simp]
theorem ker_mk_eq (r : Setoid α) : ker (@Quotient.mk'' _ r) = r :=
  ext fun _ _ => Quotient.eq

theorem ker_apply_mk_out {f : α → β} (a : α) : f (⟦a⟧ : Quotient (Setoid.ker f)).out = f a :=
  @Quotient.mk_out _ (Setoid.ker f) a

@[simp]
theorem ker_def {f : α → β} {x y : α} : ker f x y ↔ f x = f y :=
  Iff.rfl

/-- Given types `α`, `β`, the product of two equivalence relations `r` on `α` and `s` on `β`:
`(x₁, x₂), (y₁, y₂) ∈ α × β` are related by `r.prod s` iff `x₁` is related to `y₁`
by `r` and `x₂` is related to `y₂` by `s`. -/
@[instance_reducible]
protected def prod (r : Setoid α) (s : Setoid β) :
    Setoid (α × β) where
  r x y := r x.1 y.1 ∧ s x.2 y.2
  iseqv :=
    ⟨fun x => ⟨r.refl' x.1, s.refl' x.2⟩, fun h => ⟨r.symm' h.1, s.symm' h.2⟩,
      fun h₁ h₂ => ⟨r.trans' h₁.1 h₂.1, s.trans' h₁.2 h₂.2⟩⟩

lemma prod_apply {r : Setoid α} {s : Setoid β} {x₁ x₂ : α} {y₁ y₂ : β} :
    @Setoid.r _ (r.prod s) (x₁, y₁) (x₂, y₂) ↔ (@Setoid.r _ r x₁ x₂ ∧ @Setoid.r _ s y₁ y₂) :=
  Iff.rfl

lemma piSetoid_apply {ι : Sort*} {α : ι → Sort*} {r : ∀ i, Setoid (α i)} {x y : ∀ i, α i} :
    @Setoid.r _ (@piSetoid _ _ r) x y ↔ ∀ i, @Setoid.r _ (r i) (x i) (y i) :=
  Iff.rfl

/-- A bijection between the product of two quotients and the quotient by the product of the
equivalence relations. -/
@[simps]
def prodQuotientEquiv (r : Setoid α) (s : Setoid β) :
    Quotient r × Quotient s ≃ Quotient (r.prod s) where
  toFun | (x, y) => Quotient.map₂ Prod.mk (fun _ _ hx _ _ hy ↦ ⟨hx, hy⟩) x y
  invFun q := Quotient.liftOn' q (fun xy ↦ (Quotient.mk'' xy.1, Quotient.mk'' xy.2))
    fun x y hxy ↦ Prod.ext (by simpa [Quotient.eq] using hxy.1) (by simpa [Quotient.eq] using hxy.2)
  left_inv q := by
    rcases q with ⟨qa, qb⟩
    induction qa, qb using Quotient.inductionOn₂
    rfl
  right_inv q := by induction q using Quotient.inductionOn; rfl

/-- A bijection between an indexed product of quotients and the quotient by the product of the
equivalence relations. -/
@[simps]
noncomputable def piQuotientEquiv {ι : Sort*} {α : ι → Sort*} (r : ∀ i, Setoid (α i)) :
    (∀ i, Quotient (r i)) ≃ Quotient (@piSetoid _ _ r) where
  toFun x := Quotient.mk'' fun i ↦ (x i).out
  invFun q := Quotient.liftOn' q (fun x i ↦ Quotient.mk'' (x i)) fun x y hxy ↦ by
    ext i
    simpa [Quotient.eq] using hxy i
  left_inv q := by
    ext i
    simp
  right_inv q := by
    induction q using Quotient.inductionOn
    simp only [Quotient.liftOn'_mk'', Quotient.eq'']
    intro i
    change Setoid.r _ _
    rw [← Quotient.eq'']
    simp

/-- The infimum of two equivalence relations. -/
instance : Min (Setoid α) :=
  ⟨fun r s =>
    ⟨fun x y => r x y ∧ s x y,
      ⟨fun x => ⟨r.refl' x, s.refl' x⟩, fun h => ⟨r.symm' h.1, s.symm' h.2⟩, fun h1 h2 =>
        ⟨r.trans' h1.1 h2.1, s.trans' h1.2 h2.2⟩⟩⟩⟩

/-- The infimum of 2 equivalence relations r and s is the same relation as the infimum
of the underlying binary operations. -/
theorem inf_def {r s : Setoid α} : ⇑(r ⊓ s) = ⇑r ⊓ ⇑s :=
  rfl

theorem inf_iff_and {r s : Setoid α} {x y} : (r ⊓ s) x y ↔ r x y ∧ s x y :=
  Iff.rfl

/-- The infimum of a set of equivalence relations. -/
instance : InfSet (Setoid α) :=
  ⟨fun S =>
    { r := fun x y => ∀ r ∈ S, r x y
      iseqv := ⟨fun x r _ => r.refl' x, fun h r hr => r.symm' <| h r hr, fun h1 h2 r hr =>
        r.trans' (h1 r hr) <| h2 r hr⟩ }⟩

/-- The underlying binary operation of the infimum of a set of equivalence relations
is the infimum of the set's image under the map to the underlying binary operation. -/
theorem sInf_def {s : Set (Setoid α)} : ⇑(sInf s) = sInf ((⇑) '' s) := by
  ext
  simp only [sInf_image, iInf_apply, iInf_Prop_eq]
  rfl

instance : PartialOrder (Setoid α) where
  lt r s := r ≤ s ∧ ¬s ≤ r
  le_refl _ _ _ := id
  le_trans _ _ _ hr hs _ _ h := hs <| hr h
  lt_iff_le_not_ge _ _ := Iff.rfl
  le_antisymm _ _ h1 h2 := Setoid.ext fun _ _ => ⟨fun h => h1 h, fun h => h2 h⟩

/-- The complete lattice of equivalence relations on a type, with bottom element `=`
and top element the trivial equivalence relation. -/
instance completeLattice : CompleteLattice (Setoid α) :=
  { (completeLatticeOfInf (Setoid α)) fun _ =>
      ⟨fun _ hr _ _ h => h _ hr, fun _ hr _ _ h _ hr' => hr hr' h⟩ with
    inf := Min.min
    inf_le_left := fun _ _ _ _ h => h.1
    inf_le_right := fun _ _ _ _ h => h.2
    le_inf := fun _ _ _ h1 h2 _ _ h => ⟨h1 h, h2 h⟩
    top := ⟨fun _ _ => True, ⟨fun _ => trivial, fun h => h, fun h1 _ => h1⟩⟩
    le_top := fun _ _ _ _ => trivial
    bot := ⟨(· = ·), ⟨fun _ => rfl, fun h => h.symm, fun h1 h2 => h1.trans h2⟩⟩
    bot_le := fun r x _ h => h ▸ r.iseqv.refl x }

@[simp, grind =]
theorem top_def : ⇑(⊤ : Setoid α) = ⊤ :=
  rfl

@[simp, grind =]
theorem bot_def : ⇑(⊥ : Setoid α) = (· = ·) :=
  rfl

@[simp] lemma mk_eq_top {r : α → α → Prop} (iseqv) : mk r iseqv = ⊤ ↔ r = ⊤ := by
  simp [eq_iff_rel_eq]

@[simp] lemma mk_eq_bot {r : α → α → Prop} (iseqv) : mk r iseqv = ⊥ ↔ r = (· = ·) := by
  simp [eq_iff_rel_eq]

theorem eq_top_iff {s : Setoid α} : s = (⊤ : Setoid α) ↔ ∀ x y : α, s x y := by
  rw [_root_.eq_top_iff, Setoid.le_def, Setoid.top_def]
  simp only [Pi.top_apply, Prop.top_eq_true, forall_true_left]

@[simp]
theorem ker_eq_bot_iff {f : α → β} : ker f = ⊥ ↔ f.Injective := le_bot_iff.symm

@[simp]
theorem ker_eq_top_iff {f : α → β} : ker f = ⊤ ↔ f.IsConst := eq_top_iff

@[deprecated (since := "2026-11-10")] alias ker_eq_top := ker_eq_top_iff

lemma sInf_equiv {S : Set (Setoid α)} {x y : α} :
    letI := sInf S
    x ≈ y ↔ ∀ s ∈ S, s x y := Iff.rfl

lemma sInf_iff {S : Set (Setoid α)} {x y : α} :
    sInf S x y ↔ ∀ s ∈ S, s x y := Iff.rfl

lemma quotient_mk_sInf_eq {S : Set (Setoid α)} {x y : α} :
    Quotient.mk (sInf S) x = Quotient.mk (sInf S) y ↔ ∀ s ∈ S, s x y := by
  simp [sInf_iff, Quotient.eq]

/-- The map induced between quotients by a setoid inequality. -/
def map_of_le {s t : Setoid α} (h : s ≤ t) : Quotient s → Quotient t :=
  Quotient.map' id h

/-- The map from the quotient of the infimum of a set of setoids into the quotient
by an element of this set. -/
def map_sInf {S : Set (Setoid α)} {s : Setoid α} (h : s ∈ S) :
    Quotient (sInf S) → Quotient s :=
  Setoid.map_of_le fun _ _ a ↦ a s h

/-- The quotient by the trivial equivalence relation is equivalent to the original space. -/
def quotientTrivialEquiv (s : Setoid α) (h : ∀ ⦃x y⦄, s x y → x = y) : Quotient s ≃ α where
  toFun := Quotient.lift id h
  invFun := Quotient.mk s
  left_inv := Quotient.ind fun _ ↦ rfl

@[simp] lemma coe_quotientTrivialEquiv (s : Setoid α) (h) :
    ⇑(quotientTrivialEquiv s h) = Quotient.lift id h := rfl

@[simp] lemma coe_symm_quotientTrivialEquiv (s : Setoid α) (h) :
    ⇑(quotientTrivialEquiv s h).symm = Quotient.mk s := rfl

/-- The quotient by the trivial relation is equivalent to the original space. -/
def quotientBotEquiv : Quotient (⊥ : Setoid α) ≃ α := quotientTrivialEquiv _ <| by simp

@[simp]
lemma coe_quotientBotEquiv : ⇑(quotientBotEquiv (α := α)) = Quotient.lift id (by simp) := rfl

@[simp]
lemma coe_symm_quotientBotEquiv : ⇑(quotientBotEquiv (α := α)).symm = Quotient.mk ⊥ := rfl

section Collapse

/-- The equivalence relation identifying all points of `s` with each other. -/
def collapse (s : Set α) : Setoid α where
  r a b := a = b ∨ a ∈ s ∧ b ∈ s
  iseqv := ⟨by simp, by grind, by grind⟩

@[simp]
theorem collapse_iff {s : Set α} {a b : α} : collapse s a b ↔ a = b ∨ a ∈ s ∧ b ∈ s :=
  Iff.rfl

theorem injOn_mk_collapse (s : Set α) : Set.InjOn (Quotient.mk (collapse s)) sᶜ := by
  simp [Set.InjOn, Quotient.eq]
  grind

theorem isConst_on_mk_collapse (s : Set α) : Function.IsConstOn (Quotient.mk (collapse s)) s := by
  simp only [Function.IsConstOn, Quotient.eq, collapse_iff]
  grind

open scoped Classical in
theorem preimage_image_mk_collapse (s t : Set α) :
    Quotient.mk (collapse s) ⁻¹' (Quotient.mk (collapse s) '' t) =
      if Disjoint s t then t else s ∪ t := by
  grind [Quotient.eq, collapse_iff]

theorem preimage_image_mk_collapse_of_disjoint {s t : Set α} (h : Disjoint s t) :
    Quotient.mk (collapse s) ⁻¹' (Quotient.mk (collapse s) '' t) = t := by
  simp [preimage_image_mk_collapse, h]

theorem preimage_image_mk_collapse_of_subset {s t : Set α} (h : s ⊆ t) :
    Quotient.mk (collapse s) ⁻¹' (Quotient.mk (collapse s) '' t) = t := by
  simp [preimage_image_mk_collapse, h]

theorem preimage_image_mk_collapse_eq_iff {s t : Set α} :
    Quotient.mk (collapse s) ⁻¹' (Quotient.mk (collapse s) '' t) = t ↔ Disjoint s t ∨ s ⊆ t := by
  refine ⟨fun h ↦ ?_, fun h ↦ h.elim (fun h ↦  preimage_image_mk_collapse_of_disjoint h)
    (fun h ↦ preimage_image_mk_collapse_of_subset h)⟩
  by_cases st : Disjoint s t
  · exact Or.inl st
  · simp_all [preimage_image_mk_collapse]

@[simp]
theorem collapse_le_iff {s : Set α} {r : Setoid α} : collapse s ≤ r ↔ ∀ a ∈ s, ∀ b ∈ s, r a b := by
  simp_rw [le_def, collapse_iff]
  refine ⟨by grind, fun h a b ↦ ?_⟩
  rcases eq_or_ne a b with rfl | ab
  · simp
  · grind

theorem collapse_le_ker_iff {s : Set α} {f : α → β} :
    collapse s ≤ ker f ↔ Function.IsConstOn f s := by
  simp [Function.IsConstOn]

theorem collapse_monotone : Monotone (collapse (α := α)) := by
  intro
  grind [collapse_le_iff, collapse_iff]

theorem collapse_strictMonoOn : StrictMonoOn (collapse (α := α)) {s | s.Nonempty} := by
  rintro s ⟨a, ha⟩ t - st
  refine (collapse_monotone st.le).lt_of_not_ge fun h ↦ ?_
  obtain ⟨c, hct, hcs⟩ := Set.exists_of_ssubset st
  grind [collapse_le_iff.mp h a (st.le ha) c hct, collapse_iff]

@[simp]
theorem collapse_eq_bot_iff (s : Set α) :
    collapse s = ⊥ ↔ s.Subsingleton := by
  simp only [Setoid.ext_iff, collapse_iff, ker_def, or_iff_left_iff_imp, and_imp, Set.Subsingleton]
  grind

@[simp]
theorem collapse_univ : collapse (@Set.univ α) = ⊤ := by
  simp [Setoid.ext_iff]

@[simp]
theorem collapse_eq_top_iff [Nontrivial α] (s : Set α) :
    collapse s = ⊤ ↔ s = Set.univ := by
  simp only [Setoid.ext_iff, collapse_iff, top_def, Pi.top_apply, «Prop».top_eq_true, iff_true,
    Set.ext_iff, Set.mem_univ]
  refine ⟨fun h' x ↦ ?_, by grind⟩
  obtain ⟨y, hy⟩ := (nontrivial_iff_exists_ne x).mp inferInstance
  grind [h' x y]

end Collapse

section EqvGen

open Relation

/-- The inductively defined equivalence closure of a binary relation r is the infimum
of the set of all equivalence relations containing r. -/
theorem eqvGen_eq (r : α → α → Prop) :
    EqvGen.setoid r = sInf { s : Setoid α | ∀ ⦃x y⦄, r x y → s x y } :=
  le_antisymm
    (fun _ _ H =>
      EqvGen.rec (fun _ _ h _ hs => hs h) (refl' _) (fun _ _ _ => symm' _)
        (fun _ _ _ _ _ => trans' _) H)
    (sInf_le fun _ _ h => EqvGen.rel _ _ h)

/-- The supremum of two equivalence relations r and s is the equivalence closure of the binary
relation `x is related to y by r or s`. -/
theorem sup_eq_eqvGen (r s : Setoid α) :
    r ⊔ s = EqvGen.setoid fun x y => r x y ∨ s x y := by
  rw [eqvGen_eq]
  apply congr_arg sInf
  simp only [le_def, or_imp, ← forall_and]

/-- The supremum of 2 equivalence relations r and s is the equivalence closure of the
supremum of the underlying binary operations. -/
theorem sup_def {r s : Setoid α} : r ⊔ s = EqvGen.setoid (⇑r ⊔ ⇑s) := by
  rw [sup_eq_eqvGen]; rfl

/-- The supremum of a set S of equivalence relations is the equivalence closure of the binary
relation `there exists r ∈ S relating x and y`. -/
theorem sSup_eq_eqvGen (S : Set (Setoid α)) :
    sSup S = EqvGen.setoid fun x y => ∃ r : Setoid α, r ∈ S ∧ r x y := by
  rw [eqvGen_eq]
  apply congr_arg sInf
  simp only [upperBounds, le_def, and_imp, exists_imp]
  ext
  exact ⟨fun H x y r hr => H hr, fun H r hr x y => H r hr⟩

/-- The supremum of a set of equivalence relations is the equivalence closure of the
supremum of the set's image under the map to the underlying binary operation. -/
theorem sSup_def {s : Set (Setoid α)} : sSup s = EqvGen.setoid (sSup ((⇑) '' s)) := by
  rw [sSup_eq_eqvGen, sSup_image]
  congr with (x y)
  simp only [iSup_apply, iSup_Prop_eq, exists_prop]

/-- The equivalence closure of an equivalence relation r is r. -/
@[simp]
theorem eqvGen_of_setoid (r : Setoid α) : EqvGen.setoid r.r = r :=
  le_antisymm (by rw [eqvGen_eq]; exact sInf_le fun _ _ => id) EqvGen.rel

/-- Equivalence closure is idempotent. -/
theorem eqvGen_idem (r : α → α → Prop) : EqvGen.setoid (EqvGen.setoid r) = EqvGen.setoid r :=
  eqvGen_of_setoid _

/-- The equivalence closure of a binary relation r is contained in any equivalence
relation containing r. -/
theorem eqvGen_le {r : α → α → Prop} {s : Setoid α} (h : ∀ x y, r x y → s x y) :
    EqvGen.setoid r ≤ s := by rw [eqvGen_eq]; exact sInf_le h

/-- Equivalence closure of binary relations is monotone. -/
theorem eqvGen_mono {r s : α → α → Prop} (h : ∀ x y, r x y → s x y) :
    EqvGen.setoid r ≤ EqvGen.setoid s :=
  eqvGen_le fun _ _ hr => EqvGen.rel _ _ <| h _ _ hr

/-- There is a Galois insertion of equivalence relations on α into binary relations
on α, with equivalence closure the lower adjoint. -/
def gi : @GaloisInsertion (α → α → Prop) (Setoid α) _ _ EqvGen.setoid (⇑) where
  choice r hr := { r, iseqv := le_antisymm hr EqvGen.rel ▸ (EqvGen.setoid r).iseqv }
  gc _ s := ⟨fun H _ _ h => H <| EqvGen.rel _ _ h, fun H => eqvGen_of_setoid s ▸ eqvGen_mono H⟩
  le_l_u x := (eqvGen_of_setoid x).symm ▸ le_refl x
  choice_eq _ _ := (eqvGen_of_setoid _).symm

end EqvGen

open Function

/-- A function from α to β is injective iff its kernel is the bottom element of the complete lattice
of equivalence relations on α. -/
theorem injective_iff_ker_bot (f : α → β) : Injective f ↔ ker f = ⊥ :=
  (@eq_bot_iff (Setoid α) _ _ (ker f)).symm

/-- The elements related to x ∈ α by the kernel of f are those in the preimage of f(x) under f. -/
theorem ker_iff_mem_preimage {f : α → β} {x y} : ker f x y ↔ x ∈ f ⁻¹' {f y} :=
  Iff.rfl

/-- Equivalence between functions `α → β` such that `r x y → f x = f y` and functions
`quotient r → β`. -/
def liftEquiv (r : Setoid α) : { f : α → β // r ≤ ker f } ≃ (Quotient r → β) where
  toFun f := Quotient.lift (f : α → β) f.property
  invFun f := ⟨f ∘ Quotient.mk'', fun x y h => by simp [ker_def, Quotient.sound' h]⟩
  right_inv _ := funext fun x => Quotient.inductionOn x fun _ => rfl

/-- The uniqueness part of the universal property for quotients of an arbitrary type. -/
theorem lift_unique {r : Setoid α} {f : α → β} (H : r ≤ ker f) (g : Quotient r → β)
    (Hg : f = g ∘ Quotient.mk'') : Quotient.lift f H = g := by
  ext ⟨x⟩
  rw [← Quotient.mk, Quotient.lift_mk f H, Hg, Function.comp_apply, Quotient.mk''_eq_mk]

/-- Given a function `f`, lift it to the quotient by its kernel. -/
def kerLift (f : α → β) : Quotient (ker f) → β :=
  Quotient.lift f fun _ _ ↦ id

@[simp]
theorem kerLift_mk (f : α → β) (x : α) : kerLift f ⟦x⟧ = f x :=
  rfl

/-- Given a map f from α to β, the natural map from the quotient of α by the kernel of f is
injective. -/
theorem kerLift_injective (f : α → β) : Injective <| kerLift f :=
  fun x y => Quotient.inductionOn₂ x y fun _ _ h => Quotient.sound' h

/-- Given a map f from α to β, the kernel of f is the unique equivalence relation on α whose
induced map from the quotient of α to β is injective. -/
theorem ker_eq_lift_of_injective {r : Setoid α} (f : α → β) (H : r ≤ ker f)
    (h : Injective (Quotient.lift f H)) : ker f = r :=
  le_antisymm
    (fun x y hk =>
      Quotient.exact <| h <| show Quotient.lift f H ⟦x⟧ = Quotient.lift f H ⟦y⟧ from hk)
    H

theorem lift_injective_iff_ker_eq_of_le {r : Setoid α} {f : α → β}
    (hle : r ≤ ker f) : Injective (Quotient.lift f hle) ↔ ker f = r :=
  ⟨ker_eq_lift_of_injective f hle, fun h ↦ h ▸ kerLift_injective _⟩

variable (r : Setoid α) (f : α → β)

/-- The image of `f` lifted to the quotient by its kernel is equal to the image of `f` itself. -/
@[simp] theorem range_kerLift_eq_range : Set.range (kerLift f) = Set.range f :=
  Set.range_quotient_lift (s := ker f) _

/-- The quotient of `α` by the kernel of a function `f`
bijects with the image of `f` lifted to the quotient. -/
noncomputable def quotientKerEquivRangeKerLift : Quotient (ker f) ≃ Set.range (kerLift f) :=
  .ofInjective _ <| kerLift_injective _

/-- The first isomorphism theorem for sets: the quotient of α by the kernel of a function f
bijects with f's image. -/
noncomputable def quotientKerEquivRange : Quotient (ker f) ≃ Set.range f :=
  quotientKerEquivRangeKerLift _ |>.trans <| Set.equivOfEq <| range_kerLift_eq_range _

/-- If `f` has a computable right-inverse, then the quotient by its kernel is equivalent to its
domain. -/
@[simps]
def quotientKerEquivOfRightInverse (g : β → α) (hf : Function.RightInverse g f) :
    Quotient (ker f) ≃ β where
  toFun := kerLift f
  invFun b := Quotient.mk'' (g b)
  left_inv a := Quotient.inductionOn a fun a => Quotient.sound' <| hf (f a)
  right_inv := hf

/--
The quotient of α by the kernel of a surjective function f bijects with f's codomain.

If a specific right-inverse of `f` is known, `Setoid.quotientKerEquivOfRightInverse` can be
definitionally more useful.
-/
noncomputable def quotientKerEquivOfSurjective (hf : Surjective f) : Quotient (ker f) ≃ β :=
  quotientKerEquivOfRightInverse _ (Function.surjInv hf) (rightInverse_surjInv hf)

variable {r f}

/-- Given a function `f : α → β` and equivalence relation `r` on `α`, the equivalence
closure of the relation on `f`'s image defined by '`x ≈ y` iff the elements of `f⁻¹(x)` are
related to the elements of `f⁻¹(y)` by `r`.' -/
@[instance_reducible]
def map (r : Setoid α) (f : α → β) : Setoid β :=
  Relation.EqvGen.setoid (Relation.Map r f f)

theorem coe_map_of_ker_le (r : Setoid α) (f : α → β) (hf : ker f ≤ r) :
    ⇑(map r f) = Relation.Map r f f ⊔ (· = ·) := by
  refine le_antisymm ?_ (sup_le Relation.EqvGen.rel (by rintro _ _ rfl; exact .refl _))
  rintro _ _ hxy
  induction hxy with
  | rel _ _ hab => exact .inl hab
  | refl _ => exact .inr rfl
  | symm _ _ _ ih => exact ih.imp (Std.Symm.symm _ _) (Std.Symm.symm _ _)
  | trans _ _ _ _ _ ih1 ih2 =>
    rcases ih1 with ih1 | rfl
    · rcases ih2 with ih2 | rfl
      · exact .inl <| r.iseqv.isTrans.map hf |>.trans _ _ _ ih1 ih2
      · exact .inl ih1
    · exact ih2

theorem collapse_eq_map_coe (s : Set α) : collapse s = map ⊤ ((↑) : s → α) := by
  ext
  simp [coe_map_of_ker_le _ _ le_top, Relation.Map, or_comm]

/-- Given a surjective function f whose kernel is contained in an equivalence relation r, the
equivalence relation on f's codomain defined by x ≈ y ↔ the elements of f⁻¹(x) are related to
the elements of f⁻¹(y) by r. -/
@[instance_reducible]
def mapOfSurjective (r : Setoid α) (f : α → β) (h : ker f ≤ r) (hf : Surjective f) : Setoid β :=
  ⟨Relation.Map r f f, Relation.map_equivalence r.iseqv f hf h⟩

/-- A special case of the equivalence closure of an equivalence relation r equaling r. -/
theorem mapOfSurjective_eq_map (h : ker f ≤ r) (hf : Surjective f) :
    map r f = mapOfSurjective r f h hf := by
  rw [← eqvGen_of_setoid (mapOfSurjective r f h hf)]; rfl

/-- Given a function `f : α → β`, an equivalence relation `r` on `β` induces an equivalence
relation on `α` defined by '`x ≈ y` iff `f(x)` is related to `f(y)` by `r`'.

See {library_note}`reducible non-instances`. -/
abbrev comap (f : α → β) (r : Setoid β) : Setoid α :=
  ⟨r on f, r.iseqv.comap _⟩

theorem comap_rel_eq (f : α → β) (r : Setoid β) : ⇑(comap f r) = (⇑r on f) :=
  rfl

theorem comap_rel (f : α → β) (r : Setoid β) (x y : α) : comap f r x y ↔ r (f x) (f y) :=
  Iff.rfl

/-- Given a map `f : N → M` and an equivalence relation `r` on `β`, the equivalence relation
induced on `α` by `f` equals the kernel of `r`'s quotient map composed with `f`. -/
theorem comap_eq {f : α → β} {r : Setoid β} : comap f r = ker (@Quotient.mk'' _ r ∘ f) :=
  ext fun x y => show _ ↔ ⟦_⟧ = ⟦_⟧ by rw [Quotient.eq]; rfl

@[simp]
theorem comap_id (c : Setoid α) : c.comap id = c := rfl

@[simp]
theorem comap_comp (c : Setoid γ) (g : β → γ) (f : α → β) : c.comap (g ∘ f) = (c.comap g).comap f :=
  rfl

theorem gc_map_comap {f : α → β} :
    GaloisConnection (fun s => Setoid.map s f) (Setoid.comap f) :=
  fun _ _ => Setoid.gi.gc.le_iff_le.trans (gc_map_bicompl f f).le_iff_le

@[simp]
theorem map_id (s : Setoid α) : s.map id = s :=
  Setoid.gc_map_comap.l_unique GaloisConnection.id Setoid.comap_id

theorem map_map (f : α → β) (g : β → γ) (s : Setoid α) :
    (s.map f).map g = s.map (g ∘ f) :=
  (Setoid.gc_map_comap.compose Setoid.gc_map_comap).l_unique
    Setoid.gc_map_comap (fun c => (Setoid.comap_comp c g f).symm)

theorem map_le_comap_of_inverse
    {f : α → β} {g : β → α} (I : Function.LeftInverse g f)
    (s : Setoid α) : s.map f ≤ s.comap g := by
  rw [Setoid.gc_map_comap.le_iff_le, ← Setoid.comap_comp, I.comp_eq_id, Setoid.comap_id]

theorem comap_le_map_of_inverse
    {f : α → β} {g : β → α} (I : Function.LeftInverse g f)
    (s : Setoid β) : s.comap f ≤ s.map g :=
  fun x y hxy => Relation.EqvGen.rel x y ⟨f x, f y, hxy, I x, I y⟩

theorem map_eq_comap_of_inverse {f : α → β} {g : β → α}
    (hl : Function.LeftInverse g f) (hr : Function.RightInverse g f)
    (s : Setoid α) : s.map f = s.comap g :=
  le_antisymm
    (Setoid.map_le_comap_of_inverse hl s)
    (Setoid.comap_le_map_of_inverse hr s)

theorem map_equiv_eq_comap_symm (e : α ≃ β)
    (s : Setoid α) : s.map e = s.comap e.symm :=
  le_antisymm
    (Setoid.map_le_comap_of_inverse e.left_inv s)
    (Setoid.comap_le_map_of_inverse e.right_inv s)

theorem comap_equiv_eq_map_symm (e : α ≃ β)
    (s : Setoid β) : s.comap e = s.map e.symm :=
  le_antisymm
    (Setoid.comap_le_map_of_inverse e.left_inv s)
    (Setoid.map_le_comap_of_inverse e.right_inv s)

theorem map_monotone (f : α → β) : Monotone (fun s => Setoid.map s f) :=
  Setoid.gc_map_comap.monotone_l

theorem comap_monotone (f : α → β) : Monotone (Setoid.comap f) :=
  Setoid.gc_map_comap.monotone_u

theorem comap_injective (f : α → β) (hf : Function.Surjective f) :
    Function.Injective (comap f) :=
  fun _ _ h => ext <| hf.forall₂.2 <| Setoid.ext_iff.1 h

theorem le_comap_map {r : Setoid α} {f : α → β} : r ≤ comap f (r.map f) :=
  fun _ _ h => Relation.EqvGen.rel _ _ ⟨_, _, h, rfl, rfl⟩

@[simp]
theorem comap_bot (f : α → β) : comap f ⊥ = ker f := rfl

@[simp]
theorem comap_top (f : α → β) : comap f ⊤ = ⊤ := rfl

theorem ker_comp (g : β → γ) (f : α → β) : ker (g ∘ f) = comap f (ker g) := rfl

theorem ker_le_comap (f : α → β) (s : Setoid β) : ker f ≤ comap f s := by
  rw [← comap_bot]
  exact comap_monotone f bot_le

theorem comap_map_of_ker_le (f : α → β) (r : Setoid α) (hf : ker f ≤ r) :
    comap f (r.map f) = r := by
  apply le_antisymm _ le_comap_map
  rw [le_iff_rel_le, comap_rel_eq, coe_map_of_ker_le _ _ hf]
  rintro x y (⟨a, b, h, ha, hb⟩ | h)
  · replace ha := hf ha
    replace hb := hf hb
    exact trans (symm ha) (trans h hb)
  · exact hf h

theorem comap_map_eq (f : α → β) (r : Setoid α) (hf : f.Injective) : comap f (r.map f) = r :=
  comap_map_of_ker_le f r <| ker_eq_bot_iff.2 hf ▸ bot_le

theorem comap_surjective (f : α → β) (hf : Function.Injective f) :
    Function.Surjective (Setoid.comap f) :=
  fun r => ⟨_, comap_map_eq f r hf⟩

/-- The second isomorphism theorem for sets. -/
noncomputable def comapQuotientEquiv (f : α → β) (r : Setoid β) :
    Quotient (comap f r) ≃ Set.range (@Quotient.mk'' _ r ∘ f) :=
  (Quotient.congrRight <| Setoid.ext_iff.1 comap_eq).trans <| quotientKerEquivRange <|
    Quotient.mk'' ∘ f

variable (r f)

/-- The third isomorphism theorem for sets. -/
def quotientQuotientEquivQuotient (s : Setoid α) (h : r ≤ s) :
    Quotient (ker (Quot.mapRight h)) ≃ Quotient s where
  toFun x :=
    (Quotient.liftOn' x fun w =>
        (Quotient.liftOn' w (@Quotient.mk'' _ s)) fun _ _ H => Quotient.sound <| h H)
      fun x y => Quotient.inductionOn₂ x y fun _ _ H => show @Quot.mk _ _ _ = @Quot.mk _ _ _ from H
  invFun x :=
    (Quotient.liftOn' x fun w => @Quotient.mk'' _ (ker <| Quot.mapRight h) <| @Quotient.mk'' _ r w)
      fun _ _ H => Quotient.sound' <| show @Quot.mk _ _ _ = @Quot.mk _ _ _ from Quotient.sound H
  left_inv x :=
    Quotient.inductionOn x fun y => Quotient.inductionOn y fun w => by change ⟦_⟧ = _; rfl
  right_inv x := Quotient.inductionOn x fun y => by change ⟦_⟧ = _; rfl

variable {r f}

open Quotient

/-- Given an equivalence relation `r` on `α`, the order-preserving bijection between the set of
equivalence relations containing `r` and the equivalence relations on the quotient of `α` by `r`. -/
def correspondence (r : Setoid α) : { s // r ≤ s } ≃o Setoid (Quotient r) where
  toFun s := ⟨Quotient.lift₂ s.val.r fun _ _ _ _ h₁ h₂ ↦ Eq.propIntro
      (fun h ↦ s.val.trans' (s.val.trans' (s.val.symm' (s.property h₁)) h) (s.property h₂))
      (fun h ↦ s.val.trans' (s.val.trans' (s.property h₁) h) (s.val.symm' (s.property h₂))),
    ⟨Quotient.ind s.val.iseqv.refl,
      fun {x y} ↦ Quotient.inductionOn₂ x y fun _ _ ↦ s.val.iseqv.symm,
      fun {x y z} ↦ Quotient.inductionOn₃ x y z fun _ _ _ ↦ s.val.iseqv.trans⟩⟩
  invFun s := ⟨comap Quotient.mk' s, fun x y h => by rw [comap_rel, Quotient.eq'.2 h]⟩
  right_inv _ := ext fun x y ↦ Quotient.inductionOn₂ x y fun _ _ ↦ Iff.rfl
  map_rel_iff' :=
    ⟨fun h x y hs ↦ @h ⟦x⟧ ⟦y⟧ hs, fun h x y ↦ Quotient.inductionOn₂ x y fun _ _ hs ↦ h hs⟩

/-- Given two equivalence relations with `r ≤ s`, a bijection between the sum of the quotients by
`r` on each equivalence class by `s` and the quotient by `r`. -/
def sigmaQuotientEquivOfLe {r s : Setoid α} (hle : r ≤ s) :
    (Σ q : Quotient s, Quotient (r.comap (Subtype.val : Quotient.mk s ⁻¹' {q} → α))) ≃
      Quotient r :=
  .trans (.symm <| .sigmaCongrRight fun _ ↦ .subtypeQuotientEquivQuotientSubtype
      (s₁ := r) (s₂ := r.comap Subtype.val) _ _ (fun _ ↦ Iff.rfl) fun _ _ ↦ Iff.rfl)
    (.sigmaFiberEquiv fun a ↦ a.lift (Quotient.mk s) fun _ _ h ↦ Quotient.sound <| hle h)

end Setoid

@[simp]
theorem Quotient.subsingleton_iff {s : Setoid α} : Subsingleton (Quotient s) ↔ s = ⊤ := by
  simp only [_root_.subsingleton_iff, eq_top_iff, Setoid.le_def, Setoid.top_def, Pi.top_apply]
  refine Quotient.mk'_surjective.forall.trans (forall_congr' fun a => ?_)
  refine Quotient.mk'_surjective.forall.trans (forall_congr' fun b => ?_)
  simp_rw [Prop.top_eq_true, true_implies, Quotient.eq']

theorem Quot.subsingleton_iff (r : α → α → Prop) :
    Subsingleton (Quot r) ↔ Relation.EqvGen r = ⊤ := by
  simp only [_root_.subsingleton_iff, _root_.eq_top_iff, Pi.le_def, Pi.top_apply]
  refine Quot.mk_surjective.forall.trans (forall_congr' fun a => ?_)
  refine Quot.mk_surjective.forall.trans (forall_congr' fun b => ?_)
  rw [Quot.eq]
  simp
