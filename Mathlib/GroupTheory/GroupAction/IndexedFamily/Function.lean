/-
Copyright (c) 2026 Joseph Myers. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Joseph Myers
-/
module

public import Mathlib.Algebra.Group.Action.Pointwise.Set.Basic
public import Mathlib.Algebra.Group.Action.Prod
public import Mathlib.Algebra.Group.Subgroup.Lattice
public import Mathlib.GroupTheory.GroupAction.Defs

/-!
# Functions on indexed families respecting group action and reindexing

This file defines bundled functions on indexed families acted on by a group.

## Main definitions

* `CompSMulInvarFn X α H`: A bundled function from `ιₜ → X` to `α` that is invariant under change
or permutation of index type `ιₜ` and under the action of group elements in `H`.

* `VarCompSMulInvarFn Y X α H`: A bundled function from `Y` (acted on by `G`) and `ιₜ → X` to `α`
that is invariant under change or permutation of index type `ιₜ` and under the action of group
elements in `H` on both the value from `Y` and the family of values in `X`.
-/

@[expose] public section


noncomputable section

namespace IndexedFamily

open Function
open scoped Pointwise

variable {G Y X Z : Type*} [Group G] [MulAction G X] [MulAction G Y] [MulAction G Z]

universe u
variable {ιᵤ ιᵤ' : Type u} {ι ι' Eᵤ α β γ : Type*}
variable {H : Subgroup G}
variable [EquivLike Eᵤ ιᵤ' ιᵤ]

section

variable (X α H) in
/-- A `CompSMulInvarFn X α H` is a function from `ι → X` to `α` that is invariant under change or
permutation of index type `ι` (within the same universe) and under the action of group elements
in `H`. -/
@[ext] structure CompSMulInvarFn where
  /-- The function.  Use the coercion to a function rather than writing `toFun` directly. -/
  toFun : {ι : Type u} → (ι → X) → α
  /-- The function is invariant under reindexing. -/
  comp_eq : ∀ {ι ι' : Type u} (f : ι' ≃ ι) (t : ι → X), toFun (t ∘ f) = toFun t
  /-- The function is invariant under the group action within the subgroup `H`. -/
  smul_eq : ∀ {ι : Type u} {g : G} (t : ι → X), g ∈ H → toFun (g • t) = toFun t

variable (Y X α H) in
/-- A `VarCompSMulInvarFn Y X α H` is a function from `Y` and `ι → X` to `α` that is invariant under
change or permutation of index type `ι` (within the same universe) and under the action (on both
arguments) of group elements in `H`. -/
@[ext] structure VarCompSMulInvarFn where
  /-- The function.  Use the coercion to a function rather than using `toFun` directly. -/
  toFun : {ι : Type u} → Y → (ι → X) → α
  /-- The function is invariant under reindexing. -/
  comp_eq : ∀ {ι ι' : Type u} (f : ι' ≃ ι) (y : Y) (t : ι → X), toFun y (t ∘ f) = toFun y t
  /-- The function is invariant under the group action within the subgroup `H`. -/
  smul_eq : ∀ {ι : Type u} {g : G} (y : Y) (t : ι → X), g ∈ H → toFun (g • y) (g • t) = toFun y t

end

namespace CompSMulInvarFn

instance : CoeFun (CompSMulInvarFn X α H) (fun _ ↦ {ι : Type*} → (ι → X) → α) where
  coe := toFun

attribute [coe] toFun

attribute [simp] comp_eq

attribute [simp] smul_eq

@[simp] lemma comp_eq_of_bijective (f : CompSMulInvarFn X α H) (t : ιᵤ → X) {e : ιᵤ' → ιᵤ}
    (h : Bijective e) : f (t ∘ e) = f t :=
  f.comp_eq (Equiv.ofBijective e h) t

lemma coe_mk (f : {ι : Type*} → (ι → X) → α) (hr hs) : (⟨f, hr, hs⟩ : CompSMulInvarFn X α H) = @f :=
  rfl

@[simp, norm_cast] lemma coe_inj {f₁ f₂ : CompSMulInvarFn X α H} :
    (@f₁ : {ι : Type*} → (ι → X) → α) = f₂ ↔ f₁ = f₂ :=
  CompSMulInvarFn.ext_iff.symm

lemma coe_injective :
    Injective (CompSMulInvarFn.toFun : CompSMulInvarFn X α H → {ι : Type*} → (ι → X) → α) :=
  fun _ _ ↦ coe_inj.1

@[simp] lemma comp_iff {f : CompSMulInvarFn X Prop H} {t : ιᵤ → X} (e : Eᵤ) : f (t ∘ e) ↔ f t := by
  rw [f.comp_eq_of_bijective t (EquivLike.bijective e)]

lemma comp_iff_of_bijective {f : CompSMulInvarFn X Prop H} {t : ιᵤ → X} {e : ιᵤ' → ιᵤ}
    (h : Bijective e) : f (t ∘ e) ↔ f t :=
  by simp [h]

lemma smul_iff {f : CompSMulInvarFn X Prop H} {g : G} {t : ι → X} (hg : g ∈ H) : f (g • t) ↔ f t :=
  by simp [hg]

lemma eq_of_range_eq_of_injective (f : CompSMulInvarFn X α H) {t₁ : ιᵤ → X} {t₂ : ιᵤ' → X}
    (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁) (h₂ : Injective t₂) : f t₁ = f t₂ := by
  rw [← Equiv.comp_ofInjectiveRange h₂ h₁ h.symm]
  exact (comp_eq _ _ _).symm

lemma iff_of_range_eq_of_injective (f : CompSMulInvarFn X Prop H) {t₁ : ιᵤ → X} {t₂ : ιᵤ' → X}
    (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁) (h₂ : Injective t₂) : f t₁ ↔ f t₂ := by
  simpa using f.eq_of_range_eq_of_injective h h₁ h₂

variable (X H) in
/-- The constant `CompSMulInvarFn`. -/
protected def const (a : α) : CompSMulInvarFn X α H where
  toFun {ι} := const (ι → X) a
  comp_eq := by simp
  smul_eq := by simp

variable (H) in
@[simp] lemma const_apply (a : α) (t : ι → X) : CompSMulInvarFn.const X H a t = a :=
  rfl

instance [Nonempty α] : Nonempty (CompSMulInvarFn X α H) :=
  ⟨CompSMulInvarFn.const X H <| Classical.arbitrary _⟩

/-- A `CompSMulInvarFn` for whether a given property holds for all values in the indexed family. -/
def ForallValues (p : X → Prop) (h : ∀ g ∈ H, ∀ x, p x → p (g • x)) : CompSMulInvarFn X Prop H where
  toFun {ι} t := ∀ i, p (t i)
  comp_eq := by
    intro ι ι' f t
    simp only [comp_apply, eq_iff_iff]
    convert f.forall_congr_right
    rfl
  smul_eq := by
    intro ι g t hg
    rw [eq_iff_iff]
    refine ⟨fun hi i ↦ ?_, fun hi i ↦ h g hg (t i) (hi i)⟩
    convert h g⁻¹ (inv_mem hg) (g • t i) (hi i)
    simp

lemma forallValues_apply (p : X → Prop) (h : ∀ g ∈ H, ∀ x, p x → p (g • x)) (t : ι → X) :
    ForallValues p h t ↔ ∀ i, p (t i) :=
  Iff.rfl

/-- Composing a `CompSMulInvarFn` with a function on the result type. -/
protected def comp (f : CompSMulInvarFn X α H) (fab : α → β) : CompSMulInvarFn X β H where
  toFun := fab ∘ f.toFun
  comp_eq := by simp
  smul_eq _ hg := by simp [hg]

@[simp] lemma comp_apply (f : CompSMulInvarFn X α H) (fab : α → β) (t : ι → X) :
    f.comp fab t = fab (f t) :=
  rfl

lemma comp_comp (f : CompSMulInvarFn X α H) (fab : α → β) (fbg : β → γ) :
    f.comp (fbg ∘ fab) = (f.comp fab).comp fbg :=
  rfl

/-- Combining two `CompSMulInvarFn`s with a function on their result types. -/
protected def comp₂ (f : CompSMulInvarFn X α H) (f' : CompSMulInvarFn X β H) (fabg : α → β → γ) :
    CompSMulInvarFn X γ H where
  toFun {ι} t := fabg (f t) (f' t)
  comp_eq := by simp
  smul_eq _ hg := by simp [hg]

@[simp] lemma comp₂_apply (f : CompSMulInvarFn X α H) (f' : CompSMulInvarFn X β H)
    (fabg : α → β → γ) (t : ι → X) : f.comp₂ f' fabg t = fabg (f t) (f' t) :=
  rfl

/-- Converting a `CompSMulInvarFn X α H` to one using a subgroup of `H`. -/
protected def ofLE {H' : Subgroup G} (h : H' ≤ H) :
    CompSMulInvarFn X α H ↪ CompSMulInvarFn X α H' where
  toFun f := ⟨f.toFun, by simp, fun _ hg ↦ by simp [IsMemLE.le_iff_mem_imp_mem.1 h hg]⟩
  inj' f f' h := by simpa using h

@[simp] lemma ofLE_apply (f : CompSMulInvarFn X α H) {H' : Subgroup G} (h : H' ≤ H) (t : ι → X) :
    f.ofLE h t = f t :=
  rfl

variable (X) in
@[simp] lemma ofLE_const (a : α) {H' : Subgroup G} (h : H' ≤ H) :
    (CompSMulInvarFn.const X H a).ofLE h = CompSMulInvarFn.const X H' a :=
  rfl

lemma ofLE_comp (f : CompSMulInvarFn X α H) (fab : α → β) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp fab).ofLE h = (f.ofLE h).comp fab :=
  rfl

lemma ofLE_comp₂ (f : CompSMulInvarFn X α H) (f' : CompSMulInvarFn X β H) (fabg : α → β → γ)
    {H' : Subgroup G} (h : H' ≤ H) : (f.comp₂ f' fabg).ofLE h = (f.ofLE h).comp₂ (f'.ofLE h) fabg :=
  rfl

end CompSMulInvarFn

namespace VarCompSMulInvarFn

instance : CoeFun (VarCompSMulInvarFn Y X α H) (fun _ ↦ {ι : Type*} → Y → (ι → X) → α) where
  coe := toFun

attribute [coe] toFun

attribute [simp] comp_eq

attribute [simp] smul_eq

@[simp] lemma comp_eq_of_bijective (f : VarCompSMulInvarFn Y X α H) (y : Y) (t : ιᵤ → X)
    {e : ιᵤ' → ιᵤ} (h : Bijective e) : f y (t ∘ e) = f y t :=
  f.comp_eq (Equiv.ofBijective e h) y t

lemma coe_mk (f : {ι : Type*} → Y → (ι → X) → α) (hr hs) :
    (⟨f, hr, hs⟩ : VarCompSMulInvarFn Y X α H) = @f :=
  rfl

@[simp, norm_cast] lemma coe_inj {f₁ f₂ : VarCompSMulInvarFn Y X α H} :
    (@f₁ : {ι : Type*} → Y → (ι → X) → α) = f₂ ↔ f₁ = f₂ :=
  VarCompSMulInvarFn.ext_iff.symm

lemma coe_injective :
    Injective (VarCompSMulInvarFn.toFun :
      VarCompSMulInvarFn Y X α H → {ι : Type*} → Y → (ι → X) → α) :=
  fun _ _ ↦ coe_inj.1

@[simp] lemma comp_iff {f : VarCompSMulInvarFn Y X Prop H} {y : Y} {t : ιᵤ → X} (e : Eᵤ) :
    f y (t ∘ e) ↔ f y t := by
  rw [f.comp_eq_of_bijective y t (EquivLike.bijective e)]

lemma comp_iff_of_bijective {f : VarCompSMulInvarFn Y X Prop H} {y : Y} {t : ιᵤ → X} {e : ιᵤ' → ιᵤ}
    (h : Bijective e) : f y (t ∘ e) ↔ f y t :=
  by simp [h]

lemma smul_iff {f : VarCompSMulInvarFn Y X Prop H} {g : G} {y : Y} {t : ι → X} (hg : g ∈ H) :
    f (g • y) (g • t) ↔ f y t :=
  by simp [hg]

lemma eq_of_range_eq_of_injective (f : VarCompSMulInvarFn Y X α H) (y : Y) {t₁ : ιᵤ → X}
    {t₂ : ιᵤ' → X} (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁) (h₂ : Injective t₂) :
    f y t₁ = f y t₂ := by
  rw [← Equiv.comp_ofInjectiveRange h₂ h₁ h.symm]
  exact (comp_eq _ _ _ _).symm

lemma iff_of_range_eq_of_injective (f : VarCompSMulInvarFn Y X Prop H) {y : Y} {t₁ : ιᵤ → X}
    {t₂ : ιᵤ' → X} (h : Set.range t₁ = Set.range t₂) (h₁ : Injective t₁) (h₂ : Injective t₂) :
    f y t₁ ↔ f y t₂ := by
  simpa using f.eq_of_range_eq_of_injective y h h₁ h₂

variable (Y X H) in
/-- The constant `VarCompSMulInvarFn`. -/
protected def const (a : α) : VarCompSMulInvarFn Y X α H where
  toFun {ι} := const Y (const (ι → X) a)
  comp_eq := by simp
  smul_eq := by simp

variable (H) in
@[simp] lemma const_apply (a : α) (y : Y) (t : ι → X) : VarCompSMulInvarFn.const Y X H a y t = a :=
  rfl

instance [Nonempty α] : Nonempty (VarCompSMulInvarFn Y X α H) :=
  ⟨VarCompSMulInvarFn.const Y X H <| Classical.arbitrary _⟩

/-- Composing a `VarCompSMulInvarFn` with a function on the result type. -/
protected def comp (f : VarCompSMulInvarFn Y X α H) (fab : α → β) : VarCompSMulInvarFn Y X β H where
  toFun y := fab ∘ (f.toFun y)
  comp_eq := by simp
  smul_eq _ _ hg := by simp [hg]

@[simp] lemma comp_apply (f : VarCompSMulInvarFn Y X α H) (fab : α → β) (y : Y) (t : ι → X) :
    f.comp fab y t = fab (f y t) :=
  rfl

lemma comp_comp (f : VarCompSMulInvarFn Y X α H) (fab : α → β) (fbg : β → γ) :
    f.comp (fbg ∘ fab) = (f.comp fab).comp fbg :=
  rfl

/-- Combining two `VarCompSMulInvarFn`s with a function on their result types. -/
protected def comp₂ (f : VarCompSMulInvarFn Y X α H) (f' : VarCompSMulInvarFn Y X β H)
    (fabg : α → β → γ) : VarCompSMulInvarFn Y X γ H where
  toFun {ι} y t := fabg (f y t) (f' y t)
  comp_eq := by simp
  smul_eq _ _ hg := by simp [hg]

@[simp] lemma comp₂_apply (f : VarCompSMulInvarFn Y X α H) (f' : VarCompSMulInvarFn Y X β H)
    (fabg : α → β → γ) (y : Y) (t : ι → X) :
    f.comp₂ f' fabg y t = fabg (f y t) (f' y t) :=
  rfl

/-- Converting a `VarCompSMulInvarFn Y X α H` to one using a subgroup of `H`. -/
protected def ofLE {H' : Subgroup G} (h : H' ≤ H) :
    VarCompSMulInvarFn Y X α H ↪ VarCompSMulInvarFn Y X α H' where
  toFun f := ⟨f.toFun, by simp, fun _ _ hg ↦ by simp [IsMemLE.le_iff_mem_imp_mem.1 h hg]⟩
  inj' f f' h := by simpa using h

@[simp] lemma ofLE_apply (f : VarCompSMulInvarFn Y X α H) {H' : Subgroup G} (h : H' ≤ H)
    (y : Y) (t : ι → X) : f.ofLE h y t = f y t :=
  rfl

variable (Y X) in
@[simp] lemma ofLE_const (a : α) {H' : Subgroup G} (h : H' ≤ H) :
    (VarCompSMulInvarFn.const Y X H a).ofLE h = VarCompSMulInvarFn.const Y X H' a :=
  rfl

lemma ofLE_comp (f : VarCompSMulInvarFn Y X α H) (fab : α → β) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp fab).ofLE h = (f.ofLE h).comp fab :=
  rfl

lemma ofLE_comp₂ (f : VarCompSMulInvarFn Y X α H) (f' : VarCompSMulInvarFn Y X β H)
    (fabg : α → β → γ) {H' : Subgroup G} (h : H' ≤ H) :
    (f.comp₂ f' fabg).ofLE h = (f.ofLE h).comp₂ (f'.ofLE h) fabg :=
  rfl

/-- Converting a `VarCompSMulInvarFn Y X α H`, acting at `y`, to a
`CompSMulInvarFn X α (H ⊓ MulAction.stabilizer G y)`. -/
def toCompSMulInvarFn (f : VarCompSMulInvarFn Y X α H) (y : Y) :
    CompSMulInvarFn X α (H ⊓ MulAction.stabilizer G y) where
  toFun := f.toFun y
  comp_eq := by simp
  smul_eq {ι g} t hg := by
    nth_rewrite 1 [← MulAction.mem_stabilizer_iff.1 (Subgroup.mem_inf.1 hg).2]
    rw [smul_eq _ _ _ (Subgroup.mem_inf.1 hg).1]

@[simp] lemma toCompSMulInvarFn_apply (f : VarCompSMulInvarFn Y X α H) (y : Y) (t : ι → X) :
    f.toCompSMulInvarFn y t = f y t :=
  rfl

variable (X H) in
@[simp] lemma toCompSMulInvarFn_const (a : α) (y : Y) :
    (VarCompSMulInvarFn.const Y X H a).toCompSMulInvarFn y = CompSMulInvarFn.const X _ a :=
  rfl

lemma toCompSMulInvarFn_comp (f : VarCompSMulInvarFn Y X α H) (fab : α → β) (y : Y) :
    (f.comp fab).toCompSMulInvarFn y = (f.toCompSMulInvarFn y).comp fab :=
  rfl

lemma toCompSMulInvarFn_comp₂ (f : VarCompSMulInvarFn Y X α H) (f' : VarCompSMulInvarFn Y X β H)
    (fabg : α → β → γ) (y : Y) : (f.comp₂ f' fabg).toCompSMulInvarFn y =
      (f.toCompSMulInvarFn y).comp₂ (f'.toCompSMulInvarFn y) fabg :=
  rfl

/-- Converting a `VarCompSMulInvarFn Y X Prop H` to a `CompSMulInvarFn` for whether the given
`VarCompSMulInvarFn` is true for all `y ∈ s`. -/
protected def Forall (f : VarCompSMulInvarFn Y X Prop H) (s : Set Y) :
    CompSMulInvarFn X Prop (H ⊓ MulAction.stabilizer G s) where
  toFun t := ∀ y ∈ s, f y t
  comp_eq := by simp
  smul_eq {ι g} t hg := by
    rw [eq_iff_iff]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · replace h := h (g • y) ?_
      · rwa [smul_iff (Subgroup.mem_inf.1 hg).1] at h
      · rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
        rw [← hg.2]
        exact Set.smul_mem_smul_set hy
    · replace h := h (g⁻¹ • y) ?_
      · rwa [← one_smul G y, ← mul_inv_cancel g, mul_smul, smul_iff (Subgroup.mem_inf.1 hg).1]
      · rw [← Subgroup.inv_mem_iff, Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
        rw [← hg.2]
        exact Set.smul_mem_smul_set hy

@[simp] lemma forall_apply {f : VarCompSMulInvarFn Y X Prop H} {s : Set Y} {t : ι → X} :
    f.Forall s t ↔ ∀ y ∈ s, f y t :=
  Iff.rfl

lemma forall_ofLE (f : VarCompSMulInvarFn Y X Prop H) (s : Set Y) {H' : Subgroup G} (h : H' ≤ H) :
    (f.ofLE h).Forall s = (f.Forall s).ofLE (inf_le_inf_right _ h) :=
  rfl

lemma forall_comp₂_and (f f' : VarCompSMulInvarFn Y X Prop H) (s : Set Y) :
    (f.comp₂ f' (· ∧ ·)).Forall s = (f.Forall s).comp₂ (f'.Forall s) (· ∧ ·) := by
  ext
  simp [forall_and]

/-- Converting a `VarCompSMulInvarFn (Y × Z) X Prop H` to a `VarCompSMulInvarFn Z X Prop H` for
whether the given `VarCompSMulInvarFn` is true for all `y ∈ s`. -/
def ForallVar (f : VarCompSMulInvarFn (Y × Z) X Prop H) (s : Set Y) :
    VarCompSMulInvarFn Z X Prop (H ⊓ MulAction.stabilizer G s) where
  toFun z t := ∀ y ∈ s, f (y, z) t
  comp_eq := by simp
  smul_eq {ι g} z t hg := by
    rw [eq_iff_iff]
    refine ⟨fun h y hy ↦ ?_, fun h y hy ↦ ?_⟩
    · replace h := h (g • y) ?_
      · rwa [← Prod.smul_mk, smul_iff (Subgroup.mem_inf.1 hg).1] at h
      · rw [Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
        rw [← hg.2]
        exact Set.smul_mem_smul_set hy
    · replace h := h (g⁻¹ • y) ?_
      · rwa [← one_smul G y, ← mul_inv_cancel g, mul_smul, ← Prod.smul_mk,
          smul_iff (Subgroup.mem_inf.1 hg).1]
      · rw [← Subgroup.inv_mem_iff, Subgroup.mem_inf, MulAction.mem_stabilizer_iff] at hg
        rw [← hg.2]
        exact Set.smul_mem_smul_set hy

@[simp] lemma forallVar_apply {f : VarCompSMulInvarFn (Y × Z) X Prop H} {s : Set Y} {z : Z}
    {t : ι → X} :
    f.ForallVar s z t ↔ ∀ y ∈ s, f (y, z) t :=
  Iff.rfl

lemma forallVar_comp₂_and (f f' : VarCompSMulInvarFn (Y × Z) X Prop H) (s : Set Y) :
    (f.comp₂ f' (· ∧ ·)).ForallVar s = (f.ForallVar s).comp₂ (f'.ForallVar s) (· ∧ ·) := by
  ext
  simp [forall_and]

end VarCompSMulInvarFn

namespace CompSMulInvarFn

variable (Y) in
/-- Converting a `CompSMulInvarFn X α H` to a `VarCompSMulInvarFn Y X α H` that ignores its
first argument. -/
def toVarCompSMulInvarFn (f : CompSMulInvarFn X α H) : VarCompSMulInvarFn Y X α H where
  toFun {ι} := const Y f.toFun
  comp_eq := by simp
  smul_eq _ _ hg := by simp [hg]

@[simp] lemma toVarCompSMulInvarFn_apply (f : CompSMulInvarFn X α H) (y : Y) (t : ι → X) :
    f.toVarCompSMulInvarFn Y y t = f t :=
  rfl

variable (Y X H) in
@[simp] lemma toVarCompSMulInvarFn_const (a : α) :
    (CompSMulInvarFn.const X H a).toVarCompSMulInvarFn Y = VarCompSMulInvarFn.const Y X H a :=
  rfl

variable (Y) in
lemma toVarCompSMulInvarFn_comp (f : CompSMulInvarFn X α H) (fab : α → β) :
    (f.comp fab).toVarCompSMulInvarFn Y = (f.toVarCompSMulInvarFn Y).comp fab :=
  rfl

variable (Y) in
lemma toVarCompSMulInvarFn_comp₂ (f : CompSMulInvarFn X α H) (f' : CompSMulInvarFn X β H)
    (fabg : α → β → γ) : (f.comp₂ f' fabg).toVarCompSMulInvarFn Y =
      (f.toVarCompSMulInvarFn Y).comp₂ (f'.toVarCompSMulInvarFn Y) fabg :=
  rfl

variable (Y) in
lemma toVarCompSMulInvarFn_ofLE (f : CompSMulInvarFn X α H) {H' : Subgroup G} (h : H' ≤ H) :
    (f.ofLE h).toVarCompSMulInvarFn Y = (f.toVarCompSMulInvarFn Y).ofLE h :=
  rfl

@[simp] lemma toVarCompSMulInvarFn_toCompSMulInvarFn (f : CompSMulInvarFn X α H) (y : Y) :
    (f.toVarCompSMulInvarFn Y).toCompSMulInvarFn y = f.ofLE inf_le_left :=
  rfl

end CompSMulInvarFn

end IndexedFamily
