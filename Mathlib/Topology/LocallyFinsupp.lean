/-
Copyright (c) 2025 Stefan Kebekus. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Stefan Kebekus
-/
module

public import Mathlib.Algebra.BigOperators.Finprod
public import Mathlib.Algebra.Group.Subgroup.Defs
public import Mathlib.Algebra.Group.Support
public import Mathlib.Algebra.Order.Group.PosPart
public import Mathlib.Algebra.Order.Hom.Monoid
public import Mathlib.Tactic.Peel
public import Mathlib.Topology.Separation.Hausdorff

import Mathlib.Algebra.Order.Monoid.Unbundled.Pow
import Mathlib.Algebra.Order.Pi

/-!
# Type of functions with locally finite support

This file defines functions with locally finite support, provides supporting API. For suitable
targets, it establishes functions with locally finite support as an instance of a lattice ordered
commutative group.

Throughout the present file, `X` denotes a topologically space and `U` a subset of `X`.
-/

@[expose] public section

open Filter Function Set

open scoped Topology

variable
  {X : Type*} [TopologicalSpace X] {U : Set X}
  {Y : Type*}

/-!
## Definition, coercion to functions and basic extensionality lemmas

A function with locally finite support within `U` is a function `X → Y` whose support is locally
finite within `U` and entirely contained in `U`.  For T1-spaces, the theorem
`supportDiscreteWithin_iff_locallyFiniteWithin` shows that the first condition is equivalent to the
condition that the support `f` is discrete within `U`.
-/

variable (U Y) in
/-- A function with locally finite support within `U` is a triple as specified below. -/
structure Function.locallyFinsuppWithin [Zero Y] where
  /-- A function `X → Y` -/
  toFun : X → Y
  /-- A proof that the support of `toFun` is contained in `U` -/
  supportWithinDomain' : toFun.support ⊆ U
  /-- A proof that the support is locally finite within `U` -/
  supportLocallyFiniteWithinDomain' : ∀ z ∈ U, ∃ t ∈ 𝓝 z, Set.Finite (t ∩ toFun.support)

variable (X Y) in
/--
A function with locally finite support is a function with locally finite support within
`⊤ : Set X`.
-/
abbrev Function.locallyFinsupp [Zero Y] := locallyFinsuppWithin (Set.univ : Set X) Y

/--
Function with locally finite support have a zero.
-/
instance [Zero Y] : Zero (locallyFinsuppWithin U Y) where
  zero :=
    { toFun := fun _ ↦ 0
      supportWithinDomain' := by simp
      supportLocallyFiniteWithinDomain' z hz := by
        simp_rw [support_fun_zero, inter_empty, finite_empty, and_true]
        use Set.univ, univ_mem }

/--
For T1 spaces, the condition `supportLocallyFiniteWithinDomain'` is equivalent to saying that the
support is codiscrete within `U`.
-/
theorem supportDiscreteWithin_iff_locallyFiniteWithin [T1Space X] [Zero Y] {f : X → Y}
    (h : f.support ⊆ U) :
    f =ᶠ[codiscreteWithin U] 0 ↔ ∀ z ∈ U, ∃ t ∈ 𝓝 z, Set.Finite (t ∩ f.support) := by
  have : f.support = (U \ {x | f x = (0 : X → Y) x}) := by
    ext x
    simp only [mem_support, ne_eq, Pi.zero_apply, Set.mem_sdiff, mem_ofPred_eq, iff_and_self]
    exact (h ·)
  rw [EventuallyEq, Filter.Eventually, codiscreteWithin_iff_locallyFiniteComplementWithin, this]

/--
A function `f : X → Y` has locally finite support if for every `z : X`, there is a
neighbourhood `t` around `z` such that `t ∩ f.support` is finite.
-/
def LocallyFiniteSupport [Zero Y] (f : X → Y) : Prop :=
  ∀ z : X, ∃ t ∈ 𝓝 z, Set.Finite (t ∩ f.support)

lemma LocallyFiniteSupport.iff_locallyFinite_support [Zero Y] (f : X → Y) :
    LocallyFinite (fun s : f.support ↦ ({s.val} : Set X)) ↔ LocallyFiniteSupport f := by
  dsimp only [LocallyFinite, LocallyFiniteSupport]
  congr! with z t ht
  have aux1 : t ∩ f.support = {i : f.support | ↑i ∈ t} := by aesop
  have aux2 : InjOn Subtype.val {i : f.support | ↑i ∈ t} := by aesop
  simp only [singleton_inter_nonempty, aux1, finite_image_iff aux2]

lemma LocallyFiniteSupport.locallyFinite_support [Zero Y] (f : X → Y) (h : LocallyFiniteSupport f) :
    LocallyFinite (fun s : f.support ↦ ({s.val} : Set X)) :=
  (LocallyFiniteSupport.iff_locallyFinite_support f).mpr h

lemma LocallyFiniteSupport.finite_inter_support_of_isCompact {W : Set X}
   [Zero Y] {f : X → Y} (h : LocallyFiniteSupport f)
   (hW : IsCompact W) : (W ∩ f.support).Finite := by
  have := LocallyFinite.finite_nonempty_inter_compact
    (LocallyFiniteSupport.locallyFinite_support f h) hW
  have lem {α : Type u_1} (s t : Set α) : {i : s | ({↑i} ∩ t).Nonempty} = (t ∩ s) := by aesop
  rw [← lem f.support W]
  exact Finite.image Subtype.val this

lemma Function.locallyFinsupp.locallyFiniteSupport [Zero Y] (f : locallyFinsupp X Y) :
    LocallyFiniteSupport f.toFun :=
  (f.supportLocallyFiniteWithinDomain' · (by trivial))

namespace Function.locallyFinsuppWithin

/--
Functions with locally finite support within `U` are `FunLike`: the coercion to functions is
injective.
-/
@[macro_inline]
instance [Zero Y] : FunLike (locallyFinsuppWithin U Y) X Y where
  coe D := D.toFun
  coe_injective := fun ⟨_, _, _⟩ ⟨_, _, _⟩ ↦ by simp

@[simp]
lemma toFun_eq_coe [Zero Y] (c : locallyFinsuppWithin U Y) : c.toFun = ⇑c := rfl

@[simp]
lemma coe_mk [Zero Y] (f : X → Y) (h : f.support ⊆ U)
    (h' : ∀ z ∈ U, ∃ t ∈ 𝓝 z, Set.Finite (t ∩ f.support)) :
    ⇑(Function.locallyFinsuppWithin.mk f h h') = f := rfl

/-- This allows writing `D.support` instead of `Function.support D` -/
abbrev support [Zero Y] (D : locallyFinsuppWithin U Y) := Function.support D

lemma supportWithinDomain [Zero Y] (D : locallyFinsuppWithin U Y) :
    D.support ⊆ U := D.supportWithinDomain'

lemma supportLocallyFiniteWithinDomain [Zero Y] (D : locallyFinsuppWithin U Y) :
    ∀ z ∈ U, ∃ t ∈ 𝓝 z, Set.Finite (t ∩ D.support) := D.supportLocallyFiniteWithinDomain'

lemma _root_.Function.locallyFinsupp.finite_support
    [Zero Y] [CompactSpace X] (f : locallyFinsupp X Y) : f.support.Finite := by
  simpa using LocallyFiniteSupport.finite_inter_support_of_isCompact f.locallyFiniteSupport
      CompactSpace.isCompact_univ

@[ext]
lemma ext [Zero Y] {D₁ D₂ : locallyFinsuppWithin U Y} (h : ∀ a, D₁ a = D₂ a) :
    D₁ = D₂ := DFunLike.ext _ _ h

lemma coe_injective [Zero Y] :
    Injective (· : locallyFinsuppWithin U Y → X → Y) := DFunLike.coe_injective

/-!
## Singleton Indicators as Functions with Locally Finite Support
-/

/--
Is analogy to `Finsupp.single`, this definition presents the indicator function
of a single point as a function with locally finite support.
-/
noncomputable def single [DecidableEq X] [Zero Y] (x : X) (y : Y) : locallyFinsupp X Y where
  toFun := Pi.single x y
  supportWithinDomain' z hz := by tauto
  supportLocallyFiniteWithinDomain' _ _ :=
    ⟨Set.univ, univ_mem, by simpa using (finite_singleton x).subset Pi.support_single_subset⟩

/--
Simplifier lemma: `single x y` takes the value `y` at `x` and is zero otherwise.
-/
@[simp] lemma single_apply [DecidableEq X] [Zero Y] {x₁ x₂ : X} {y : Y} :
    single x₁ y x₂ = if x₂ = x₁ then y else 0 := by
  simp_rw [DFunLike.coe, single, Pi.single_apply]

/--
Simplifier lemma: `single x 0` is zero.
-/
@[simp] lemma single_zero [DecidableEq X] [Zero Y] {x : X} :
    single x (0 : Y) = 0 := by aesop

/--
Simplifier lemma: coercion of `single x y` to a function.
-/
@[simp] lemma coe_single [DecidableEq X] [Zero Y] {x : X} {y : Y} :
    (single x y : X → Y) = Pi.single x y := by
  ext
  simp [Pi.single_apply]

/-!
## Elementary properties of the support
-/

/--
Simplifier lemma: Functions with locally finite support within `U` evaluate to zero outside of `U`.
-/
@[simp]
lemma apply_eq_zero_of_notMem [Zero Y] {z : X} (D : locallyFinsuppWithin U Y)
    (hz : z ∉ U) :
    D z = 0 := by grind [D.supportWithinDomain]

/--
On a T1 space, the support of a function with locally finite support within `U` is discrete within
`U`.
-/
theorem eq_zero_codiscreteWithin [Zero Y] [T1Space X] (D : locallyFinsuppWithin U Y) :
    D =ᶠ[Filter.codiscreteWithin U] 0 := by
  apply codiscreteWithin_iff_locallyFiniteComplementWithin.2
  have : D.support = (U \ {x | D x = (0 : X → Y) x}) := by
    ext x
    simp only [mem_support, ne_eq, Pi.zero_apply, Set.mem_sdiff, Set.mem_ofPred_eq, iff_and_self]
    exact (support_subset_iff.1 D.supportWithinDomain) x
  rw [← this]
  exact D.supportLocallyFiniteWithinDomain

/--
On a T1 space, the support of a function with locally finite support within `U` is discrete.
-/
theorem discreteSupport [Zero Y] [T1Space X] (D : locallyFinsuppWithin U Y) :
    IsDiscrete D.support := by
  have : D.support = {x | D x = 0}ᶜ ∩ U := by
    ext x
    constructor
    · exact fun hx ↦ ⟨by tauto, D.supportWithinDomain hx⟩
    · intro hx
      rw [mem_inter_iff, mem_compl_iff, mem_ofPred_eq] at hx
      tauto
  rw [this]
  apply isDiscrete_of_codiscreteWithin
  rw [compl_compl]
  apply (supportDiscreteWithin_iff_locallyFiniteWithin D.supportWithinDomain).2
  exact D.supportLocallyFiniteWithinDomain

/--
If `X` is T1 and if `U` is closed, then the support of support of a function with locally finite
support within `U` is also closed.
-/
theorem closedSupport [T1Space X] [Zero Y] (D : locallyFinsuppWithin U Y)
    (hU : IsClosed U) :
    IsClosed D.support := by
  convert
    isClosed_sdiff_of_codiscreteWithin
      ((supportDiscreteWithin_iff_locallyFiniteWithin D.supportWithinDomain).2
        D.supportLocallyFiniteWithinDomain)
      hU
  ext x
  constructor <;> intro hx
  · simp_all [D.supportWithinDomain hx]
  · simp_all

/--
If `X` is T2 and if `U` is compact, then the support of a function with locally finite support
within `U` is finite.
-/
theorem finiteSupport [T2Space X] [Zero Y] (D : locallyFinsuppWithin U Y)
    (hU : IsCompact U) :
    Set.Finite D.support :=
  (hU.of_isClosed_subset (D.closedSupport hU.isClosed)
    D.supportWithinDomain).finite D.discreteSupport

/-!
## Lattice ordered group structure

If `X` is a suitable instance, this section equips functions with locally finite support within `U`
with the standard structure of a lattice ordered group, where addition, comparison, min and max are
defined pointwise.
-/

variable (U) in
/--
Functions with locally finite support within `U` form an additive submonoid of functions `X → Y`.
-/
protected def addSubmonoid [AddMonoid Y] : AddSubmonoid (X → Y) where
  carrier := {f | f.support ⊆ U ∧ ∀ z ∈ U, ∃ t ∈ 𝓝 z, Set.Finite (t ∩ f.support)}
  zero_mem' := by
    simp only [support_subset_iff, ne_eq, mem_ofPred_eq, Pi.zero_apply, not_true_eq_false,
      IsEmpty.forall_iff, implies_true, support_zero, inter_empty, finite_empty, and_true,
      true_and]
    exact fun _ _ ↦ ⟨⊤, univ_mem⟩
  add_mem' {f g} hf hg := by
    constructor
    · intro x hx
      contrapose hx
      simp [notMem_support.1 fun a ↦ hx (hf.1 a), notMem_support.1 fun a ↦ hx (hg.1 a)]
    · intro z hz
      obtain ⟨t₁, ht₁⟩ := hf.2 z hz
      obtain ⟨t₂, ht₂⟩ := hg.2 z hz
      use t₁ ∩ t₂, inter_mem ht₁.1 ht₂.1
      apply Set.Finite.subset (s := (t₁ ∩ f.support) ∪ (t₂ ∩ g.support)) (ht₁.2.union ht₂.2)
      intro a ha
      simp only [ne_eq, mem_inter_iff, mem_support, mem_union]
      by_contra! hCon
      simp_all

protected lemma memAddSubmonoid [AddMonoid Y] (D : locallyFinsuppWithin U Y) :
    (D : X → Y) ∈ locallyFinsuppWithin.addSubmonoid U :=
  ⟨D.supportWithinDomain, D.supportLocallyFiniteWithinDomain⟩

variable (U) in
/--
Functions with locally finite support within `U` form an additive subgroup of functions `X → Y`.
-/
protected def addSubgroup [AddGroup Y] : AddSubgroup (X → Y) where
  carrier := {f | f.support ⊆ U ∧ ∀ z ∈ U, ∃ t ∈ 𝓝 z, Set.Finite (t ∩ f.support)}
  __ := locallyFinsuppWithin.addSubmonoid U
  neg_mem' {f} hf := by simp_all

protected lemma memAddSubgroup [AddGroup Y] (D : locallyFinsuppWithin U Y) :
    (D : X → Y) ∈ locallyFinsuppWithin.addSubgroup U :=
  ⟨D.supportWithinDomain, D.supportLocallyFiniteWithinDomain⟩

/--
Assign a function with locally finite support within `U` to a function in the subgroup.
-/
@[simps]
def mkOfMemAddSubmonoid [AddMonoid Y] (f : X → Y)
    (hf : f ∈ locallyFinsuppWithin.addSubmonoid U) :
    locallyFinsuppWithin U Y := ⟨f, hf.1, hf.2⟩

@[deprecated (since := "2026-12-21")]
alias mk_of_mem_addSubmonoid := mkOfMemAddSubmonoid

@[deprecated (since := "2026-12-21")]
alias mk_of_mem_addSubmonoid_toFun := mkOfMemAddSubmonoid_toFun

instance [AddMonoid Y] : Add (locallyFinsuppWithin U Y) where
  add D₁ D₂ := mkOfMemAddSubmonoid (D₁ + D₂) <| add_mem D₁.memAddSubmonoid D₂.memAddSubmonoid

instance [AddMonoid Y] : SMul ℕ (locallyFinsuppWithin U Y) where
  smul n D := mkOfMemAddSubmonoid (n • D) <| nsmul_mem D.memAddSubmonoid n

/--
Assign a function with locally finite support within `U` to a function in the subgroup.
-/
@[simps]
def mkOfMemAddSubgroup [AddGroup Y] (f : X → Y) (hf : f ∈ locallyFinsuppWithin.addSubgroup U) :
    locallyFinsuppWithin U Y := ⟨f, hf.1, hf.2⟩

@[deprecated (since := "2026-12-21")]
alias mk_of_mem_addSubgroup := mkOfMemAddSubgroup

@[deprecated (since := "2026-12-21")]
alias mk_of_mem_addSubgroup_toFun := mkOfMemAddSubgroup_toFun

instance [AddGroup Y] : Neg (locallyFinsuppWithin U Y) where
  neg D := mkOfMemAddSubgroup (-D) <| neg_mem D.memAddSubgroup

instance [AddGroup Y] : Sub (locallyFinsuppWithin U Y) where
  sub D₁ D₂ := mkOfMemAddSubgroup (D₁ - D₂) <| sub_mem D₁.memAddSubgroup D₂.memAddSubgroup

instance [AddGroup Y] : SMul ℤ (locallyFinsuppWithin U Y) where
  smul n D := mkOfMemAddSubgroup (n • D) <| zsmul_mem D.memAddSubgroup n

@[simp] lemma coe_zero [AddMonoid Y] :
    ((0 : locallyFinsuppWithin U Y) : X → Y) = 0 := rfl
@[simp] lemma coe_add [AddMonoid Y] (D₁ D₂ : locallyFinsuppWithin U Y) :
    (↑(D₁ + D₂) : X → Y) = D₁ + D₂ := rfl
@[simp] lemma coe_neg [AddGroup Y] (D : locallyFinsuppWithin U Y) :
    (↑(-D) : X → Y) = -(D : X → Y) := rfl
@[simp] lemma coe_sub [AddGroup Y] (D₁ D₂ : locallyFinsuppWithin U Y) :
    (↑(D₁ - D₂) : X → Y) = D₁ - D₂ := rfl
@[simp] lemma coe_nsmul [AddMonoid Y] (D : locallyFinsuppWithin U Y) (n : ℕ) :
    (↑(n • D) : X → Y) = n • (D : X → Y) := rfl
@[simp] lemma coe_zsmul [AddGroup Y] (D : locallyFinsuppWithin U Y) (n : ℤ) :
    (↑(n • D) : X → Y) = n • (D : X → Y) := rfl

instance [AddMonoid Y] : AddMonoid (locallyFinsuppWithin U Y) :=
  Injective.addMonoid (M₁ := locallyFinsuppWithin U Y) (M₂ := X → Y)
    _ coe_injective coe_zero coe_add coe_nsmul

instance [AddCommMonoid Y] : AddCommMonoid (locallyFinsuppWithin U Y) :=
  Injective.addCommMonoid (M₁ := locallyFinsuppWithin U Y) (M₂ := X → Y)
    _ coe_injective coe_zero coe_add coe_nsmul

@[simp] lemma coe_sum [AddCommMonoid Y] {ι : Type*} {s : Finset ι}
    {F : ι → locallyFinsuppWithin U Y} :
    (↑(∑ n ∈ s, F n) : X → Y) = ∑ n ∈ s, (F n : X → Y) := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert => simp_all

@[simp] lemma coe_finsum {ι : Type*} {F : ι → locallyFinsuppWithin U ℤ} :
    (↑(∑ᶠ i, F i) : X → ℤ) = ∑ᶠ i, (F i : X → ℤ) := by
  have : F.support = (fun i ↦ (F i : X → ℤ)).support := by
    simp [Set.ext_iff, DFunLike.ext_iff, funext_iff]
  by_cases h : F.support.Finite
  · rw [finsum_eq_sum F h, Function.locallyFinsuppWithin.coe_sum]
    have h₂ : (fun i ↦ (F i : X → ℤ)).support.Finite := by simp_all
    simp_all [finsum_eq_sum _ h₂]
  · simp_all [finsum_of_infinite_support]

instance [AddGroup Y] : AddGroup (locallyFinsuppWithin U Y) :=
  Injective.addGroup (M₁ := locallyFinsuppWithin U Y) (M₂ := X → Y)
    _ coe_injective coe_zero coe_add coe_neg coe_sub coe_nsmul coe_zsmul

/--
Simplifier lemma: Support does not change when replacing a function with locally finite support by
its negative.
-/
@[simp] lemma support_neg [AddGroup Y] (D : locallyFinsuppWithin U Y) :
    (-D).support = D.support := by rw [support, coe_neg, Function.support_neg]

instance [AddCommGroup Y] : AddCommGroup (locallyFinsuppWithin U Y) :=
  Injective.addCommGroup (M₁ := locallyFinsuppWithin U Y) (M₂ := X → Y)
    _ coe_injective coe_zero coe_add coe_neg coe_sub coe_nsmul coe_zsmul

variable (Y) in
/--
`supported Y U s` is the additive subgroup of those functions with locally finite support
within `U` whose support is contained in `s`.

This is the analogue of `Finsupp.supported`, which cannot be used here: it is a `Submodule` of
`α →₀ M` and so requires a semiring acting on a commutative `M`, whereas `Y` is an arbitrary
additive group.
-/
def supported [AddGroup Y] (U s : Set X) : AddSubgroup (locallyFinsuppWithin U Y) where
  carrier := {D | D.support ⊆ s}
  zero_mem' := by simp
  add_mem' ha hb := (support_add _ _).trans (Set.union_subset ha hb)
  neg_mem' ha := by simpa [support_neg] using ha

@[simp] lemma mem_supported [AddGroup Y] {s : Set X} {D : locallyFinsuppWithin U Y} :
    D ∈ supported Y U s ↔ D.support ⊆ s := Iff.rfl

instance [LE Y] [Zero Y] : LE (locallyFinsuppWithin U Y) where
  le := fun D₁ D₂ ↦ (D₁ : X → Y) ≤ D₂

lemma le_def [LE Y] [Zero Y] {D₁ D₂ : locallyFinsuppWithin U Y} :
    D₁ ≤ D₂ ↔ (D₁ : X → Y) ≤ (D₂ : X → Y) := ⟨(·),(·)⟩

lemma single_nonneg [DecidableEq X] [Zero Y] [Preorder Y] {x : X} {y : Y} :
    0 ≤ single x y ↔ 0 ≤ y := by
  simp only [le_def, coe_single]
  apply Pi.single_nonneg

instance [Preorder Y] [Zero Y] : LT (locallyFinsuppWithin U Y) where
  lt := fun D₁ D₂ ↦ (D₁ : X → Y) < D₂

lemma lt_def [Preorder Y] [Zero Y] {D₁ D₂ : locallyFinsuppWithin U Y} :
    D₁ < D₂ ↔ (D₁ : X → Y) < (D₂ : X → Y) := ⟨(·),(·)⟩

lemma single_pos [DecidableEq X] [Zero Y] [Preorder Y] {x : X} {y : Y} :
    0 < single x y ↔ 0 < y := by
  rw [lt_def, coe_single]
  exact Pi.single_pos

@[simp] lemma single_pos_nat_one [DecidableEq X] {x : X} :
    0 < single x 1 := single_pos.2 Nat.one_pos

@[simp] lemma single_pos_int_one [DecidableEq X] {x : X} :
    0 < single x (1 : ℤ) := single_pos.2 Int.one_pos

instance [SemilatticeSup Y] [Zero Y] : Max (locallyFinsuppWithin U Y) where
  max D₁ D₂ :=
  { toFun z := max (D₁ z) (D₂ z)
    supportWithinDomain' := by
      intro x
      contrapose
      intro hx
      simp [notMem_support.1 fun a ↦ hx (D₁.supportWithinDomain a),
        notMem_support.1 fun a ↦ hx (D₂.supportWithinDomain a)]
    supportLocallyFiniteWithinDomain' := by
      intro z hz
      obtain ⟨t₁, ht₁⟩ := D₁.supportLocallyFiniteWithinDomain z hz
      obtain ⟨t₂, ht₂⟩ := D₂.supportLocallyFiniteWithinDomain z hz
      use t₁ ∩ t₂, inter_mem ht₁.1 ht₂.1
      apply Set.Finite.subset (s := (t₁ ∩ D₁.support) ∪ (t₂ ∩ D₂.support)) (ht₁.2.union ht₂.2)
      intro a ha
      simp only [mem_inter_iff, mem_support, ne_eq, mem_union]
      by_contra! hCon
      simp_all }

@[simp]
lemma max_apply [SemilatticeSup Y] [Zero Y] {D₁ D₂ : locallyFinsuppWithin U Y} {x : X} :
    max D₁ D₂ x = max (D₁ x) (D₂ x) := rfl

instance [SemilatticeInf Y] [Zero Y] : Min (locallyFinsuppWithin U Y) where
  min D₁ D₂ :=
  { toFun z := min (D₁ z) (D₂ z)
    supportWithinDomain' := by
      intro x
      contrapose
      intro hx
      simp [notMem_support.1 fun a ↦ hx (D₁.supportWithinDomain a),
        notMem_support.1 fun a ↦ hx (D₂.supportWithinDomain a)]
    supportLocallyFiniteWithinDomain' := by
      intro z hz
      obtain ⟨t₁, ht₁⟩ := D₁.supportLocallyFiniteWithinDomain z hz
      obtain ⟨t₂, ht₂⟩ := D₂.supportLocallyFiniteWithinDomain z hz
      use t₁ ∩ t₂, inter_mem ht₁.1 ht₂.1
      apply Set.Finite.subset (s := (t₁ ∩ D₁.support) ∪ (t₂ ∩ D₂.support)) (ht₁.2.union ht₂.2)
      intro a ha
      simp only [mem_inter_iff, mem_support, ne_eq, mem_union]
      by_contra! hCon
      simp_all }

@[simp]
lemma min_apply [SemilatticeInf Y] [Zero Y] {D₁ D₂ : locallyFinsuppWithin U Y} {x : X} :
    min D₁ D₂ x = min (D₁ x) (D₂ x) := rfl

section Lattice
variable [Lattice Y]

instance [Zero Y] : Lattice (locallyFinsuppWithin U Y) where
  le_refl := by simp [le_def]
  le_trans D₁ D₂ D₃ h₁₂ h₂₃ := fun x ↦ (h₁₂ x).trans (h₂₃ x)
  le_antisymm D₁ D₂ h₁₂ h₂₁ := by
    ext x
    exact le_antisymm (h₁₂ x) (h₂₁ x)
  sup := max
  le_sup_left D₁ D₂ := fun x ↦ by simp
  le_sup_right D₁ D₂ := fun x ↦ by simp
  sup_le D₁ D₂ D₃ h₁₃ h₂₃ := fun x ↦ by simp [h₁₃ x, h₂₃ x]
  inf := min
  inf_le_left D₁ D₂ := fun x ↦ by simp
  inf_le_right D₁ D₂ := fun x ↦ by simp
  le_inf D₁ D₂ D₃ h₁₃ h₂₃ := fun x ↦ by simp [h₁₃ x, h₂₃ x]

variable [AddCommGroup Y]

@[simp] lemma posPart_apply (a : locallyFinsuppWithin U Y) (x : X) : a⁺ x = (a x)⁺ := rfl
@[simp] lemma negPart_apply (a : locallyFinsuppWithin U Y) (x : X) : a⁻ x = (a x)⁻ := rfl

end Lattice

section LinearOrder
variable [AddCommGroup Y] [LinearOrder Y] [IsOrderedAddMonoid Y]

/--
Functions with locally finite support within `U` form an ordered commutative group.
-/
instance : IsOrderedAddMonoid (locallyFinsuppWithin U Y) where
  add_le_add_left := fun _ _ _ _ ↦ by simpa [le_def]

/--
The positive part of a sum is less than or equal to the sum of the positive parts.
-/
theorem posPart_add (f₁ f₂ : Function.locallyFinsuppWithin U Y) :
    (f₁ + f₂)⁺ ≤ f₁⁺ + f₂⁺ := by
  repeat rw [posPart_def]
  intro x
  simp only [Function.locallyFinsuppWithin.max_apply, Function.locallyFinsuppWithin.coe_add,
    Pi.add_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, sup_le_iff]
  constructor
  · simp [add_le_add]
  · simp [add_nonneg]

/--
The negative part of a sum is less than or equal to the sum of the negative parts.
-/
theorem negPart_add (f₁ f₂ : Function.locallyFinsuppWithin U Y) :
    (f₁ + f₂)⁻ ≤ f₁⁻ + f₂⁻ := by
  repeat rw [negPart_def]
  intro x
  simp only [neg_add_rev, Function.locallyFinsuppWithin.max_apply,
    Function.locallyFinsuppWithin.coe_add, Function.locallyFinsuppWithin.coe_neg, Pi.add_apply,
    Pi.neg_apply, Function.locallyFinsuppWithin.coe_zero, Pi.zero_apply, sup_le_iff]
  constructor
  · simp [add_comm, add_le_add]
  · simp [add_nonneg]

/--
Taking the positive part of a function with locally finite support commutes with
scalar multiplication by a natural number.
-/
@[simp]
theorem nsmul_posPart (n : ℕ) (f : locallyFinsuppWithin U Y) : (n • f)⁺ = n • f⁺ := by
  ext x
  simp only [posPart, max_apply, coe_nsmul, Pi.smul_apply, coe_zero, Pi.zero_apply]
  by_cases h : f x < 0
  · simpa [max_eq_right_of_lt h] using nsmul_le_nsmul_right h.le n
  · simpa [not_lt.1 h] using nsmul_nonneg (not_lt.1 h) n

/--
Taking the negative part of a function with locally finite support commutes with
scalar multiplication by a natural number.
-/
@[simp]
theorem nsmul_negPart (n : ℕ) (f : locallyFinsuppWithin U Y) : (n • f)⁻ = n • f⁻ := by
  ext x
  simp only [negPart, max_apply, coe_neg, coe_nsmul, Pi.neg_apply, Pi.smul_apply, coe_zero,
    Pi.zero_apply]
  by_cases h : -f x < 0
  · simpa [max_eq_right_of_lt h] using nsmul_le_nsmul_right h.le n
  · simpa [not_lt.1 h] using nsmul_nonneg (not_lt.1 h) n

/--
Every positive function with locally finite supports dominates a singleton indicator.
-/
lemma exists_single_le_pos [DecidableEq X] {D : locallyFinsupp X ℤ} (h : 0 < D) :
    ∃ e, single e 1 ≤ D := by
  obtain ⟨z, hz⟩ : ∃ z, D z ≠ 0 := by simpa [D.ext_iff] using! (ne_of_lt h).symm
  refine ⟨z, fun e ↦ ?_⟩
  obtain (rfl | he) := eq_or_ne e z
  · simpa [single_apply] using! Int.lt_iff_le_and_ne.mpr ⟨h.le e, hz.symm⟩
  · simpa [he, single_apply] using! h.le e

end LinearOrder

/-!
## Filtering

Setting a function with locally finite support to zero outside of a given set, without changing its
domain. This is the analogue of `Finsupp.filter`; see `Function.locallyFinsuppWithin.restrict` for
the operation that also shrinks the domain.
-/

/--
`D.filter t` is the function with locally finite support that agrees with `D` on `t` and is zero
outside of `t`.

In contrast to `Function.locallyFinsuppWithin.restrict`, the domain `U` is unchanged, so the result
still has locally finite support within all of `U`.
-/
noncomputable def filter [Zero Y] (D : locallyFinsuppWithin U Y) (t : Set X) :
    locallyFinsuppWithin U Y where
  toFun := t.indicator D
  supportWithinDomain' :=
    (Set.support_indicator (s := t) (f := (D : X → Y))).le.trans <|
      inter_subset_right.trans D.supportWithinDomain
  supportLocallyFiniteWithinDomain' z hz := by
    obtain ⟨V, hV⟩ := D.supportLocallyFiniteWithinDomain z hz
    exact ⟨V, hV.1, hV.2.subset <| inter_subset_inter_right _ (by simp)⟩

lemma coe_filter [Zero Y] (D : locallyFinsuppWithin U Y) (t : Set X) :
    ⇑(D.filter t) = t.indicator D := rfl

open scoped Classical in
lemma filter_apply [Zero Y] (D : locallyFinsuppWithin U Y) (t : Set X) (z : X) :
    D.filter t z = if z ∈ t then D z else 0 := Set.indicator_apply t D z

@[simp]
lemma filter_apply_of_mem [Zero Y] (D : locallyFinsuppWithin U Y) {t : Set X} {z : X}
    (hz : z ∈ t) : D.filter t z = D z := Set.indicator_of_mem hz D

@[simp]
lemma filter_apply_of_notMem [Zero Y] (D : locallyFinsuppWithin U Y) {t : Set X} {z : X}
    (hz : z ∉ t) : D.filter t z = 0 := Set.indicator_of_notMem hz D

@[simp]
lemma filter_apply_eq_zero_iff [Zero Y] (D : locallyFinsuppWithin U Y) (t : Set X) {z : X} :
    D.filter t z = 0 ↔ z ∈ t → D z = 0 := Set.indicator_apply_eq_zero

lemma filter_eqOn [Zero Y] (D : locallyFinsuppWithin U Y) (t : Set X) :
    Set.EqOn (D.filter t) D t := Set.eqOn_indicator

lemma filter_eqOn_compl [Zero Y] (D : locallyFinsuppWithin U Y) (t : Set X) :
    Set.EqOn (D.filter t) 0 tᶜ := Set.eqOn_indicator'

@[simp]
lemma support_filter [Zero Y] (D : locallyFinsuppWithin U Y) (t : Set X) :
    (D.filter t).support = D.support ∩ t := by
  rw [support, coe_filter, Set.support_indicator, inter_comm]

@[simp]
lemma filter_univ [Zero Y] (D : locallyFinsuppWithin U Y) : D.filter univ = D :=
  DFunLike.coe_injective <| Set.indicator_univ _

@[simp]
lemma filter_zero [Zero Y] (t : Set X) : (0 : locallyFinsuppWithin U Y).filter t = 0 :=
  DFunLike.coe_injective (Set.indicator_zero' Y)

/-!
## Restriction
-/

/--
If `V` is a subset of `U`, then functions with locally finite support within `U` restrict to
functions with locally finite support within `V`, by setting their values to zero outside of `V`.
-/
noncomputable def restrict [Zero Y] {V : Set X} (D : locallyFinsuppWithin U Y) (h : V ⊆ U) :
    locallyFinsuppWithin V Y where
  toFun := by
    classical
    exact fun z ↦ if hz : z ∈ V then D z else 0
  supportWithinDomain' := by
    intro x hx
    simp_rw [dite_eq_ite, mem_support, ne_eq, ite_eq_right_iff, Classical.not_imp] at hx
    exact hx.1
  supportLocallyFiniteWithinDomain' := by
    intro z hz
    obtain ⟨t, ht⟩ := D.supportLocallyFiniteWithinDomain z (h hz)
    use t, ht.1
    apply Set.Finite.subset (s := t ∩ D.support) ht.2
    intro _ _
    simp_all

open scoped Classical in
lemma restrict_apply [Zero Y] {V : Set X} (D : locallyFinsuppWithin U Y) (h : V ⊆ U) (z : X) :
    (D.restrict h) z = if z ∈ V then D z else 0 := rfl

lemma restrict_eqOn [Zero Y] {V : Set X} (D : locallyFinsuppWithin U Y) (h : V ⊆ U) :
    Set.EqOn (D.restrict h) D V := by
  intro _ _
  simp_all [restrict_apply]

lemma restrict_eqOn_compl [Zero Y] {V : Set X} (D : locallyFinsuppWithin U Y) (h : V ⊆ U) :
    Set.EqOn (D.restrict h) 0 Vᶜ := by
  intro _ hx
  simp_all

/--
Restriction of the zero function is the zero function.
-/
@[simp] lemma restrict_zero [Zero Y] {U V : Set X} (hV : V ⊆ U) :
    restrict (0 : Function.locallyFinsuppWithin U Y) hV = 0 := by
  ext
  rw [restrict_apply]
  aesop

/-- Restriction is monotone -/
lemma restrict_mono [Zero Y] [LinearOrder Y] {A B : locallyFinsuppWithin U Y} {V : Set X}
    (hVU : V ⊆ U) (hAB : A ≤ B) :
    A.restrict hVU ≤ B.restrict hVU := by
  intro z
  by_cases hz : z ∈ V
  · simp_all [restrict_apply, hAB z]
  · simp_all

/-- Restriction as a group morphism -/
noncomputable def restrictMonoidHom [AddCommGroup Y] {V : Set X} (h : V ⊆ U) :
    locallyFinsuppWithin U Y →+ locallyFinsuppWithin V Y where
  toFun D := D.restrict h
  map_zero' := by
    ext x
    simp
  map_add' D₁ D₂ := by
    ext x
    by_cases hx : x ∈ V
    <;> simp [restrict_apply, hx]

@[simp]
lemma restrictMonoidHom_apply [AddCommGroup Y] {V : Set X} (D : locallyFinsuppWithin U Y)
    (h : V ⊆ U) :
    restrictMonoidHom h D = D.restrict h := by rfl

/-- Restriction as an ordered group morphism -/
noncomputable def restrictOrderMonoidHom [AddCommGroup Y] [LinearOrder Y] {V : Set X} (h : V ⊆ U) :
    locallyFinsuppWithin U Y →+o locallyFinsuppWithin V Y where
  toFun D := D.restrict h
  map_zero' := by
    ext x
    simp
  map_add' D₁ D₂ := by
    ext x
    by_cases hx : x ∈ V
    <;> simp [restrict_apply, hx]
  monotone' _ _ hAB z := by
    apply restrict_mono h hAB

@[simp]
lemma restrictOrderMonoidHom_apply [AddCommGroup Y] [LinearOrder Y] {V : Set X}
    (D : locallyFinsuppWithin U Y) (h : V ⊆ U) :
    restrictOrderMonoidHom h D = D.restrict h := by rfl

/--
Present a function with finite support as a finsum of singleton indicator functions.
-/
@[simp] lemma sum_apply_smul_single_eq_self [DecidableEq X] [AddCommMonoid Y] {U : Set X}
    {F : Function.locallyFinsuppWithin U Y} (h : F.support.Finite) :
    ∑ᶠ x, ((single x (F x)).restrict (subset_univ U)) = F := by
  have : (fun x ↦ (single x (F x)).restrict (subset_univ U)).support ⊆ h.toFinset := by
    intro
    contrapose
    aesop
  rw [finsum_eq_sum_of_support_subset _ this]
  ext z
  by_cases hz : z ∉ U
  · aesop
  simp [restrict_apply]
  by_cases hz : z ∈ F.support
  · aesop
  · aesop

/--
Represent a function (of locally finite support) that in fact has finite support as a `finsum` of
singleton indicator functions.
-/
@[simp] lemma sum_apply_smul_single_eq_self_on_univ [DecidableEq X] {D : locallyFinsupp X ℤ}
    (h : D.support.Finite) :
    ∑ z ∈ h.toFinset, single z (D z) = D := by
  ext w
  simp only [coe_sum, Finset.sum_apply, single_apply, Finset.sum_ite_eq]
  set s := h.toFinset with hs
  by_cases hw : w ∈ s
  · simp [hw]
  · simp only [hw, ite_false]
    have : w ∉ support D := by simpa only [hs, Set.Finite.mem_toFinset] using hw
    exact (notMem_support.mp this).symm

/-- Restriction as a lattice morphism -/
noncomputable def restrictLatticeHom [AddCommGroup Y] [Lattice Y] {V : Set X} (h : V ⊆ U) :
    LatticeHom (locallyFinsuppWithin U Y) (locallyFinsuppWithin V Y) where
  toFun D := D.restrict h
  map_sup' D₁ D₂ := by
    ext x
    by_cases hx : x ∈ V
    <;> simp [locallyFinsuppWithin.restrict_apply, hx]
  map_inf' D₁ D₂ := by
    ext x
    by_cases hx : x ∈ V
    <;> simp [locallyFinsuppWithin.restrict_apply, hx]

@[simp]
lemma restrictLatticeHom_apply [AddCommGroup Y] [Lattice Y] {V : Set X}
    (D : locallyFinsuppWithin U Y) (h : V ⊆ U) :
    restrictLatticeHom h D = D.restrict h := by rfl
/--
Restriction commutes with taking positive parts.
-/
lemma restrict_posPart {V : Set X} (D : locallyFinsuppWithin U ℤ) (h : V ⊆ U) :
    D⁺.restrict h = (D.restrict h)⁺ := by
  ext x
  simp only [locallyFinsuppWithin.restrict_apply, locallyFinsuppWithin.posPart_apply]
  aesop

/--
Restriction commutes with taking negative parts.
-/
lemma restrict_negPart {V : Set X} (D : locallyFinsuppWithin U ℤ) (h : V ⊆ U) :
    D⁻.restrict h = (D.restrict h)⁻ := by
  ext x
  simp only [locallyFinsuppWithin.restrict_apply, locallyFinsuppWithin.negPart_apply]
  aesop

lemma disjoint_nhdsWithin_cofinite_of_mem [Zero Y]
    (f : locallyFinsuppWithin U Y) (p : X) (hp : p ∈ U) :
    Disjoint (𝓝[f.support] p) cofinite := by
  rw [disjoint_cofinite_right]
  obtain ⟨t, h₁t, h₂t⟩ := f.supportLocallyFiniteWithinDomain p hp
  refine ⟨t ∩ f.support, ?_, h₂t⟩
  rw [mem_nhdsWithin_iff_exists_mem_nhds_inter]
  grind

lemma _root_.Function.locallyFinsupp.disjoint_nhdsWithin_cofinite
    [Zero Y] (f : locallyFinsupp X Y) (p : X) :
    Disjoint (𝓝[f.support] p) cofinite :=
  disjoint_nhdsWithin_cofinite_of_mem f p (mem_univ _)

/-!
### Composition a.k.a. `mapRange`

See the documentation of `Finsupp.mapRange` for further explanation and a list of similar
definitions.
-/

section MapRange

variable {Y Z : Type*} [Zero Y] [Zero Z]

/--
The composition of `f : Y → Z` and `g : locallyFinsuppWithin` is `mapRange f hf g :
locallyFinsuppWithin`, which is well-defined when `f 0 = 0`.
-/
def mapRange (f : Y → Z) (hf : f 0 = 0) (g : locallyFinsuppWithin U Y) :
    locallyFinsuppWithin U Z where
  toFun := f ∘ g
  supportWithinDomain' := by grw [support_comp_subset hf g, ← g.supportWithinDomain]
  supportLocallyFiniteWithinDomain' := by
    grw [support_comp_subset hf g]
    exact g.supportLocallyFiniteWithinDomain

@[simp, grind =]
theorem mapRange_apply {f : Y → Z} {hf : f 0 = 0} {g : locallyFinsuppWithin U Y} {a : X} :
    mapRange f hf g a = f (g a) :=
  rfl

theorem support_mapRange_subset (f : Y → Z) (hf : f 0 = 0) (g : locallyFinsuppWithin U Y) :
    (g.mapRange f hf).support ⊆ g.support := support_comp_subset hf g

end MapRange

section Truncation

/-!
## Truncation of a Function with Locally Finite Support
-/

variable {Y : Type*} {y : Y} [Zero Y] [LinearOrder Y]

/--
Truncation of a function with locally finite support: the pointwise minimum with a non-negative
constant `y`.
-/
noncomputable abbrev truncate (D : locallyFinsuppWithin U Y) (y : Y) (hy : 0 ≤ y) :
    locallyFinsuppWithin U Y := D.mapRange (min · y) (min_eq_left hy)

/--
Truncation of a function with locally finite support: the pointwise minimum with the constant `1`.

This is an `abbrev` for `D.truncate 1 zero_le_one`, so all lemmas about `truncate` apply directly.
For instance, `D.truncate_le 1 _ : D.truncate₁ ≤ D`, where Lean infers the proof of `0 ≤ 1` from
the expected type.
-/
noncomputable abbrev truncate₁ [One Y] [ZeroLEOneClass Y] (D : locallyFinsuppWithin U Y) :
    locallyFinsuppWithin U Y := D.truncate 1 zero_le_one

/-- Evaluation of the truncation. -/
lemma truncate_apply (D : locallyFinsuppWithin U Y) (y : Y) (hy : 0 ≤ y) (z : X) :
    D.truncate y hy z = min (D z) y := by simp

/-- Truncation of the zero function. -/
@[simp] lemma truncate_zero {hy : 0 ≤ y} : (0 : locallyFinsuppWithin U Y).truncate y hy = 0 := by
  ext z
  exact min_eq_left hy

/-- Truncation decreases functions. -/
lemma truncate_le (D : locallyFinsuppWithin U Y) (y : Y) (hy : 0 ≤ y) : D.truncate y hy ≤ D :=
  fun z ↦ min_le_left (D z) y

/-- Truncation is monotone. -/
@[gcongr]
lemma truncate_mono {D₁ D₂ : locallyFinsuppWithin U Y} (y : Y) (hy : 0 ≤ y) (h : D₁ ≤ D₂) :
    D₁.truncate y hy ≤ D₂.truncate y hy := by
  intro z
  simpa using min_le_min_right y ((le_def.1 h) z)

/-- Truncation preserves non-negativity. -/
lemma truncate_nonneg {D : locallyFinsuppWithin U Y} (y : Y) (hy : 0 ≤ y) (h : 0 ≤ D) :
    0 ≤ D.truncate y hy := by
  intro z
  simpa using le_min ((le_def.1 h) z) hy

/-- Repeated truncation is truncation at minimum. -/
@[simp] lemma truncate_truncate (D : locallyFinsuppWithin U Y) (y₁ y₂ : Y) (hy₁ : 0 ≤ y₁)
    (hy₂ : 0 ≤ y₂) :
    (D.truncate y₁ hy₁).truncate y₂ hy₂ = D.truncate (min y₁ y₂) (le_min hy₁ hy₂) := by
  ext z
  simp [min_assoc]

/-- Truncation is idempotent. -/
lemma truncate_idempotent (D : locallyFinsuppWithin U Y) (y : Y) (hy : 0 ≤ y) :
    (D.truncate y hy).truncate y hy = D.truncate y hy := by simp

/-- Truncation does not change the support. -/
lemma support_truncate (D : locallyFinsuppWithin U Y) (y : Y) (hy : 0 < y) :
    (D.truncate y hy.le).support = D.support :=
  le_antisymm (D.support_mapRange_subset _ _) <| by grind

/--
For non-negative integer-valued functions, adding a multiple of the truncation at level one does not
change the truncation at level one.
-/
theorem truncate_add_nsmul_truncate {D : locallyFinsuppWithin U ℤ} (hD : 0 ≤ D) (k : ℕ) :
    (D + k • D.truncate₁).truncate₁ = D.truncate₁ := by
  ext z
  have h₀ : 0 ≤ D z := hD z
  simp only [truncate_apply, coe_add, Pi.add_apply, coe_nsmul, Pi.smul_apply]
  obtain h | h : D z = 0 ∨ 1 ≤ D z := by lia
  · simp [h]
  · simp only [min_eq_right h]
    lia

variable (U) in
/-- Truncation as an order homomorphism. -/
noncomputable def truncateOrderHom (y : Y) (hy : 0 ≤ y) :
    locallyFinsuppWithin U Y →o locallyFinsuppWithin U Y where
  toFun D := D.truncate y hy
  monotone' _ _ := truncate_mono y hy

/-- Evaluation of the order homomorphism `truncateOrderHom`. -/
@[simp] lemma truncateOrderHom_apply (y : Y) (hy : 0 ≤ y) (D : locallyFinsuppWithin U Y) :
    truncateOrderHom U y hy D = D.truncate y hy := rfl

variable (U) in
/-- Truncation as a lattice homomorphism. -/
noncomputable def truncateLatticeHom (y : Y) (hy : 0 ≤ y) :
    LatticeHom (locallyFinsuppWithin U Y) (locallyFinsuppWithin U Y) where
  toFun D := D.truncate y hy
  map_sup' D₁ D₂ := by
    ext z
    simp only [truncate_apply, max_apply]
    exact min_max_distrib_right ..
  map_inf' D₁ D₂ := by
    ext z
    simp only [truncate_apply, min_apply]
    conv_lhs => rw [← min_self y]
    exact min_min_min_comm ..

/-- Evaluation of the lattice homomorphism `truncateLatticeHom`. -/
@[simp] lemma truncateLatticeHom_apply (y : Y) (hy : 0 ≤ y) (D : locallyFinsuppWithin U Y) :
    truncateLatticeHom U y hy D = D.truncate y hy := rfl

end Truncation

end Function.locallyFinsuppWithin
