/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Kim Morrison
-/
module

public import Mathlib.Algebra.Group.Equiv.Defs
public import Mathlib.Algebra.Group.FunLike
public import Mathlib.Algebra.Group.Pi.Lemmas
public import Mathlib.Data.Finset.Max
public import Mathlib.Data.Finsupp.Single

/-!
# Additive monoid structure on `ι →₀ M`
-/

@[expose] public section

assert_not_exists MonoidWithZero

open Finset

noncomputable section

variable {ι F M N O G H : Type*}

namespace Finsupp
section Zero
variable [Zero M] [Zero N] [Zero O]

lemma apply_single [FunLike F M N] [ZeroHomClass F M N] (e : F) (i : ι) (m : M) (b : ι) :
    e (single i m b) = single i (e m) b := apply_single' e (map_zero e) i m b

/-- Composition with a fixed zero-preserving homomorphism is itself a zero-preserving homomorphism
on functions. -/
@[simps]
def mapRange.zeroHom (f : ZeroHom M N) : ZeroHom (ι →₀ M) (ι →₀ N) where
  toFun := Finsupp.mapRange f f.map_zero
  map_zero' := mapRange_zero

@[simp] lemma mapRange.zeroHom_id : mapRange.zeroHom (.id M) = .id (ι →₀ M) := by ext; simp

lemma mapRange.zeroHom_comp (f : ZeroHom N O) (f₂ : ZeroHom M N) :
    mapRange.zeroHom (ι := ι) (f.comp f₂) = (mapRange.zeroHom f).comp (mapRange.zeroHom f₂) := by
  ext; simp

end Zero

section AddZeroClass
variable [AddZeroClass M] [AddZeroClass N] {f : M → N} {g₁ g₂ : ι →₀ M}

instance instAdd : Add (ι →₀ M) where add := zipWith (· + ·) (add_zero 0)

instance : IsAddApply (ι →₀ M) where

@[deprecated FunLike.coe_add +typeChanged (since := "2026-12-11")]
lemma coe_add (f g : ι →₀ M) : ⇑(f + g) = f + g := rfl

@[deprecated add_apply +typeChanged (since := "2026-12-11")]
protected lemma add_apply (g₁ g₂ : ι →₀ M) (a : ι) : (g₁ + g₂) a = g₁ a + g₂ a := rfl

lemma support_add [DecidableEq ι] : (g₁ + g₂).support ⊆ g₁.support ∪ g₂.support := support_zipWith

/-- The support of a sum is the union of the supports when the supports are disjoint.

In the case where the coefficients satisfy `CanonicallyOrderedAdd`, there is also
`Finsupp.support_add_eq_union`, which holds without any disjointness assumption. -/
lemma support_add_eq [DecidableEq ι] (h : Disjoint g₁.support g₂.support) :
    (g₁ + g₂).support = g₁.support ∪ g₂.support :=
  le_antisymm support_zipWith fun a ha => by
    cases (Finset.mem_union_of_disjoint h).mp ha <;> simp_all

instance instAddZeroClass : AddZeroClass (ι →₀ M) :=
  fast_instance% FunLike.addZeroClass

instance instIsLeftCancelAdd [IsLeftCancelAdd M] : IsLeftCancelAdd (ι →₀ M) :=
  FunLike.isLeftCancelAdd

/-- When ι is finite and M is an AddMonoid,
  then Finsupp.equivFunOnFinite gives an AddEquiv -/
noncomputable def addEquivFunOnFinite {ι : Type*} [Finite ι] :
    (ι →₀ M) ≃+ (ι → M) where
  __ := Finsupp.equivFunOnFinite
  map_add' _ _ := rfl

/-- If `M` is the trivial monoid, then the monoid of finitely supported functions `ι →₀ M`
is isomorphic to `M`. -/
@[simps! apply symm_apply]
noncomputable def uniqueAddEquiv (i : ι) [Subsingleton ι] : (ι →₀ M) ≃+ M where
  toEquiv := uniqueEquiv i
  map_add' _ _ := rfl

-- We want this lemma to fire before `uniqueAddEquiv_symm_apply`.
@[simp↓ high] lemma uniqueAddEquiv_symm_apply_apply (i : ι) [Subsingleton ι] (m : M) (j : ι) :
    (uniqueAddEquiv i).symm m j = m := by simp [Subsingleton.elim j i]

instance instIsRightCancelAdd [IsRightCancelAdd M] : IsRightCancelAdd (ι →₀ M) :=
  FunLike.isRightCancelAdd

instance instIsCancelAdd [IsCancelAdd M] : IsCancelAdd (ι →₀ M) where

/-- Evaluation of a function `f : ι →₀ M` at a point as an additive monoid homomorphism.

See `Finsupp.lapply` in `Mathlib/LinearAlgebra/Finsupp/Defs.lean` for the stronger version as a
linear map. -/
@[deprecated FunLike.evalAddMonoidHom +typeChanged (since := "2026-12-11")]
def applyAddHom (a : ι) : (ι →₀ M) →+ M where
  toFun g := g a
  map_zero' := Finsupp.zero_apply
  map_add' _ _ := Finsupp.add_apply _ _ _

@[deprecated FunLike.evalAddMonoidHom_apply +typeChanged (since := "2026-12-11")]
lemma applyAddHom_apply (a : ι) (g : ι →₀ M) : (applyAddHom a) g = g a := rfl

/-- Coercion from a `Finsupp` to a function type is an `AddMonoidHom`. -/
@[deprecated FunLike.coeAddMonoidHom +typeChanged (since := "2026-12-11")]
noncomputable def coeFnAddHom : (ι →₀ M) →+ ι → M where
  toFun := (⇑)
  map_zero' := coe_zero
  map_add' := coe_add

@[deprecated FunLike.coeAddMonoidHom_apply +typeChanged (since := "2026-12-11")]
lemma coeFnAddHom_apply (f : ι →₀ M) (a : ι) : coeFnAddHom f a = f a := rfl

lemma mapRange_add {hf : f 0 = 0} (hf' : ∀ x y, f (x + y) = f x + f y) (v₁ v₂ : ι →₀ M) :
    mapRange f hf (v₁ + v₂) = mapRange f hf v₁ + mapRange f hf v₂ :=
  ext fun _ => by simp only [hf', add_apply, mapRange_apply]

lemma mapRange_add' [FunLike F M N] [AddMonoidHomClass F M N] {f : F} (g₁ g₂ : ι →₀ M) :
    mapRange f (map_zero f) (g₁ + g₂) = mapRange f (map_zero f) g₁ + mapRange f (map_zero f) g₂ :=
  mapRange_add (map_add f) g₁ g₂

/-- Bundle `Finsupp.embDomain f` as an additive map from `ι →₀ M` to `F →₀ M`. -/
@[simps]
def embDomain.addMonoidHom (f : ι ↪ F) : (ι →₀ M) →+ F →₀ M where
  toFun v := embDomain f v
  map_zero' := by simp
  map_add' v w := by
    ext b
    by_cases h : b ∈ Set.range f
    · rcases h with ⟨a, rfl⟩
      simp
    · simp [embDomain_of_notMem_range _ _ _ h]

@[simp]
lemma embDomain_add (f : ι ↪ F) (v w : ι →₀ M) :
    embDomain f (v + w) = embDomain f v + embDomain f w := (embDomain.addMonoidHom f).map_add v w

@[simp]
lemma single_add (a : ι) (b₁ b₂ : M) : single a (b₁ + b₂) = single a b₁ + single a b₂ :=
  (zipWith_single_single ..).symm

lemma single_add_apply (a : ι) (m₁ m₂ : M) (b : ι) :
    single a (m₁ + m₂) b = single a m₁ b + single a m₂ b := by simp

lemma support_single_add {a : ι} {b : M} {f : ι →₀ M} (ha : a ∉ f.support) (hb : b ≠ 0) :
    support (single a b + f) = cons a f.support ha := by
  classical
  have H := support_single a hb
  rw [support_add_eq, H, cons_eq_insert, insert_eq]
  rwa [H, disjoint_singleton_left]

lemma support_add_single {a : ι} {b : M} {f : ι →₀ M} (ha : a ∉ f.support) (hb : b ≠ 0) :
    support (f + single a b) = cons a f.support ha := by
  classical
  have H := support_single a hb
  rw [support_add_eq, H, union_comm, cons_eq_insert, insert_eq]
  rwa [H, disjoint_singleton_right]

lemma support_single_add_single [DecidableEq ι] {f₁ f₂ : ι} {g₁ g₂ : M}
    (H : f₁ ≠ f₂) (hg₁ : g₁ ≠ 0) (hg₂ : g₂ ≠ 0) :
    (single f₁ g₁ + single f₂ g₂).support = {f₁, f₂} := by
  rw [support_add_eq, support_single _ hg₁, support_single _ hg₂]
  · simp
  · simp [support_single, *]

lemma support_single_add_single_subset [DecidableEq ι] {f₁ f₂ : ι} {g₁ g₂ : M} :
    (single f₁ g₁ + single f₂ g₂).support ⊆ {f₁, f₂} := by
  refine subset_trans Finsupp.support_add <| union_subset_iff.mpr ⟨?_, ?_⟩ <;>
  exact subset_trans Finsupp.support_single_subset (by simp)

theorem disjoint_support_single {f : ι →₀ M} {a : ι} {b : M} (hf : a ∉ f.support) :
    Disjoint (single a b).support f.support := by
  intro s ha
  grw [support_single_subset] at ha
  grind

theorem addCommute_iff_inter [DecidableEq ι] {f g : ι →₀ M} :
    AddCommute f g ↔ ∀ x ∈ f.support ∩ g.support, AddCommute (f x) (g x) where
  mp h := fun x _ ↦ Finsupp.ext_iff.1 h x
  mpr h := by
    ext x
    by_cases hf : x ∈ f.support
    · by_cases hg : x ∈ g.support
      · exact h _ (mem_inter_of_mem hf hg)
      · simp_all
    · simp_all

theorem addCommute_of_disjoint {f g : ι →₀ M} (h : Disjoint f.support g.support) :
    AddCommute f g := by
  classical simp_all [addCommute_iff_inter, Finset.disjoint_iff_inter_eq_empty]

theorem mapRange_add_of_disjoint {f : M → N} {hf : f 0 = 0} {g₁ g₂ : ι →₀ M}
    (hg : Disjoint g₁.support g₂.support) :
    mapRange f hf (g₁ + g₂) = mapRange f hf g₁ + mapRange f hf g₂ := by
  ext e
  by_cases he : e ∈ g₁.support
  · have := hg.notMem_of_mem_left_finset he
    simp_all
  · simp_all

theorem mapRange_single_add_of_notMem {f : M → N} {hf : f 0 = 0} {g : ι →₀ M} {a : ι} {b : M}
    (hg : a ∉ g.support) : mapRange f hf (single a b + g) = single a (f b) + mapRange f hf g := by
  rw [mapRange_add_of_disjoint (disjoint_support_single hg), mapRange_single]

theorem mapRange_add_single_of_notMem {f : M → N} {hf : f 0 = 0} {g : ι →₀ M} {a : ι} {b : M}
    (hg : a ∉ g.support) : mapRange f hf (g + single a b) = mapRange f hf g + single a (f b) := by
  rw [mapRange_add_of_disjoint (disjoint_support_single hg).symm, mapRange_single]

/-- `Finsupp.single` as an `AddMonoidHom`.

See `Finsupp.lsingle` in `Mathlib/LinearAlgebra/Finsupp/Defs.lean` for the stronger version as a
linear map. -/
@[simps]
def singleAddHom (a : ι) : M →+ ι →₀ M where
  toFun := single a
  map_zero' := single_zero a
  map_add' := single_add a

lemma update_eq_single_add_erase (f : ι →₀ M) (a : ι) (b : M) :
    f.update a b = single a b + f.erase a := by
  classical
    ext j
    rcases eq_or_ne j a with (rfl | h)
    · simp
    · simp [h, erase_ne]

lemma update_eq_erase_add_single (f : ι →₀ M) (a : ι) (b : M) :
    f.update a b = f.erase a + single a b := by
  classical
    ext j
    rcases eq_or_ne j a with (rfl | h)
    · simp
    · simp [h, erase_ne]

lemma update_eq_single_add {f : ι →₀ M} {a : ι} (h : f a = 0) (b : M) :
    f.update a b = single a b + f := by
  rw [update_eq_single_add_erase, erase_of_notMem_support (by simpa)]

lemma update_eq_add_single {f : ι →₀ M} {a : ι} (h : f a = 0) (b : M) :
    f.update a b = f + single a b := by
  rw [update_eq_erase_add_single, erase_of_notMem_support (by simpa)]

lemma single_add_erase (a : ι) (f : ι →₀ M) : single a (f a) + f.erase a = f := by
  rw [← update_eq_single_add_erase, update_self]

lemma erase_add_single (a : ι) (f : ι →₀ M) : f.erase a + single a (f a) = f := by
  rw [← update_eq_erase_add_single, update_self]

@[simp]
lemma erase_add (a : ι) (f f' : ι →₀ M) : erase a (f + f') = erase a f + erase a f' := by
  ext s; by_cases hs : s = a
  · rw [hs, add_apply, erase_same, erase_same, erase_same, add_zero]
  rw [add_apply, erase_ne hs, erase_ne hs, erase_ne hs, add_apply]

/-- `Finsupp.erase` as an `AddMonoidHom`. -/
@[simps]
def eraseAddHom (a : ι) : (ι →₀ M) →+ ι →₀ M where
  toFun := erase a
  map_zero' := erase_zero a
  map_add' := erase_add a

@[elab_as_elim]
protected lemma induction {motive : (ι →₀ M) → Prop} (f : ι →₀ M) (zero : motive 0)
    (single_add : ∀ (a b) (f : ι →₀ M),
      a ∉ f.support → b ≠ 0 → motive f → motive (single a b + f)) : motive f :=
  suffices ∀ (s) (f : ι →₀ M), f.support = s → motive f from this _ _ rfl
  fun s =>
  Finset.cons_induction_on s (fun f hf => by rwa [support_eq_empty.1 hf]) fun a s has ih f hf => by
    suffices motive (single a (f a) + f.erase a) by rwa [single_add_erase] at this
    classical
      apply single_add
      · rw [support_erase, mem_erase]
        exact fun H => H.1 rfl
      · rw [← mem_support_iff, hf]
        exact mem_cons_self _ _
      · apply ih _ _
        rw [support_erase, hf, Finset.erase_cons]

@[elab_as_elim]
lemma induction₂ {motive : (ι →₀ M) → Prop} (f : ι →₀ M) (zero : motive 0)
    (add_single : ∀ (a b) (f : ι →₀ M),
      a ∉ f.support → b ≠ 0 → motive f → motive (f + single a b)) : motive f := by
  refine f.induction zero ?_
  convert! add_single using 7
  apply (addCommute_of_disjoint _).eq
  simp_all

@[elab_as_elim]
lemma induction_linear {motive : (ι →₀ M) → Prop} (f : ι →₀ M) (zero : motive 0)
    (add : ∀ f g : ι →₀ M, motive f → motive g → motive (f + g))
    (single : ∀ a b, motive (single a b)) : motive f :=
  induction₂ f zero fun _a _b _f _ _ w => add _ _ w (single _ _)

section LinearOrder

variable [LinearOrder ι] {motive : (ι →₀ M) → Prop}

/-- A finitely supported function can be built by adding up `single a b` for increasing `a`.

The lemma `induction_on_max₂` swaps the argument order in the sum. -/
lemma induction_on_max (f : ι →₀ M) (zero : motive 0)
    (single_add : ∀ a b (f : ι →₀ M), (∀ c ∈ f.support, c < a) → b ≠ 0 →
      motive f → motive (single a b + f)) : motive f := by
  suffices ∀ (s) (f : ι →₀ M), f.support = s → motive f from this _ _ rfl
  refine fun s => s.induction_on_max (fun f h => ?_) (fun a s hm hf f hs => ?_)
  · rwa [support_eq_empty.1 h]
  · have hs' : (erase a f).support = s := by
      rw [support_erase, hs, erase_insert (fun ha => (hm a ha).false)]
    rw [← single_add_erase a f]
    refine single_add _ _ _ (fun c hc => hm _ <| hs'.symm ▸ hc) ?_ (hf _ hs')
    rw [← mem_support_iff, hs]
    exact mem_insert_self a s

/-- A finitely supported function can be built by adding up `single a b` for decreasing `a`.

The lemma `induction_on_min₂` swaps the argument order in the sum. -/
lemma induction_on_min (f : ι →₀ M) (zero : motive 0)
    (single_add : ∀ a b (f : ι →₀ M), (∀ c ∈ f.support, a < c) → b ≠ 0 →
      motive f → motive (single a b + f)) : motive f :=
  induction_on_max (ι := ιᵒᵈ) f zero single_add

/-- A finitely supported function can be built by adding up `single a b` for increasing `a`.

The lemma `induction_on_max` swaps the argument order in the sum. -/
lemma induction_on_max₂ (f : ι →₀ M) (zero : motive 0)
    (add_single : ∀ a b (f : ι →₀ M), (∀ c ∈ f.support, c < a) → b ≠ 0 →
      motive f → motive (f + single a b)) : motive f := by
  refine f.induction_on_max zero ?_
  convert! add_single using 7 with _ _ _ H
  have := fun c hc ↦ (H c hc).ne
  apply (addCommute_of_disjoint _).eq
  simp_all [not_imp_not]

/-- A finitely supported function can be built by adding up `single a b` for decreasing `a`.

The lemma `induction_on_min` swaps the argument order in the sum. -/
lemma induction_on_min₂ (f : ι →₀ M) (zero : motive 0)
    (add_single : ∀ a b (f : ι →₀ M), (∀ c ∈ f.support, a < c) → b ≠ 0 →
      motive f → motive (f + single a b)) : motive f :=
  induction_on_max₂ (ι := ιᵒᵈ) f zero add_single

end LinearOrder

end AddZeroClass

section AddMonoid
variable [AddMonoid M]

/-- Note the general `SMul` instance for `Finsupp` doesn't apply as `ℕ` is not distributive
unless `F i`'s addition is commutative. -/
instance instNatSMul : SMul ℕ (ι →₀ M) where smul n v := v.mapRange (n • ·) (nsmul_zero _)

instance : IsSMulApply ℕ (ι →₀ M) where

@[deprecated FunLike.coe_smul +typeChanged (since := "2026-12-11")]
lemma coe_nsmul (n : ℕ) (f : ι →₀ M) : ⇑(n • f) = n • ⇑f := rfl

@[deprecated smul_apply +typeChanged (since := "2026-12-11")]
lemma nsmul_apply (n : ℕ) (f : ι →₀ M) (x : ι) : (n • f) x = n • f x := rfl

instance instAddMonoid : AddMonoid (ι →₀ M) :=
  fast_instance% FunLike.addMonoid

instance instIsAddTorsionFree [IsAddTorsionFree M] : IsAddTorsionFree (ι →₀ M) :=
  FunLike.isAddTorsionFree

instance [HasUniqueDiv M] : HasUniqueDiv (ι →₀ M) :=
  FunLike.hasUniqueDiv

end AddMonoid

section AddCommMonoid
variable [AddCommMonoid M] [AddCommMonoid N] [AddCommMonoid O]

instance instAddCommMonoid : AddCommMonoid (ι →₀ M) :=
  fast_instance% FunLike.addCommMonoid

lemma single_add_single_eq_single_add_single {k l m n : ι} {u v : M} (hu : u ≠ 0) (hv : v ≠ 0) :
    single k u + single l v = single m u + single n v ↔
      (k = m ∧ l = n) ∨ (u = v ∧ k = n ∧ l = m) ∨ (u + v = 0 ∧ k = l ∧ m = n) := by
  classical
    simp_rw [DFunLike.ext_iff, FunLike.coe_add, coe_single, ← funext_iff]
    exact Pi.single_add_single_eq_single_add_single hu hv

/-- Composition with a fixed additive homomorphism is itself an additive homomorphism on functions.
-/
@[simps]
def mapRange.addMonoidHom (f : M →+ N) : (ι →₀ M) →+ ι →₀ N where
  toFun := mapRange f f.map_zero
  map_zero' := mapRange_zero
  map_add' := mapRange_add f.map_add

@[simp]
lemma mapRange.addMonoidHom_id :
    mapRange.addMonoidHom (AddMonoidHom.id M) = AddMonoidHom.id (ι →₀ M) :=
  AddMonoidHom.ext mapRange_id

lemma mapRange.addMonoidHom_comp (f : N →+ O) (g : M →+ N) :
    mapRange.addMonoidHom (ι := ι) (f.comp g) =
      (mapRange.addMonoidHom f).comp (mapRange.addMonoidHom g) := by ext; simp

@[simp]
lemma mapRange.addMonoidHom_toZeroHom (f : M →+ N) :
    (mapRange.addMonoidHom f).toZeroHom = mapRange.zeroHom (ι := ι) f.toZeroHom := rfl

/-- `Finsupp.mapRange.AddMonoidHom` as an equiv. -/
@[simps! apply]
def mapRange.addEquiv (em' : M ≃+ N) : (ι →₀ M) ≃+ (ι →₀ N) where
  toEquiv := mapRange.equiv em' em'.map_zero
  __ := mapRange.addMonoidHom em'.toAddMonoidHom

@[simp]
lemma mapRange.addEquiv_refl : mapRange.addEquiv (.refl M) = .refl (ι →₀ M) := by ext; simp

lemma mapRange.addEquiv_trans (e₁ : M ≃+ N) (e₂ : N ≃+ O) :
    mapRange.addEquiv (ι := ι) (e₁.trans e₂) =
      (mapRange.addEquiv e₁).trans (mapRange.addEquiv e₂) := by ext; simp

@[simp]
lemma mapRange.addEquiv_symm (e : M ≃+ N) :
    (mapRange.addEquiv (ι := ι) e).symm = mapRange.addEquiv e.symm := rfl

@[simp]
lemma mapRange.addEquiv_toAddMonoidHom (e : M ≃+ N) :
    mapRange.addEquiv (ι := ι) e = mapRange.addMonoidHom (ι := ι) e.toAddMonoidHom := rfl

@[simp]
lemma mapRange.addEquiv_toEquiv (e : M ≃+ N) :
    mapRange.addEquiv (ι := ι) e = mapRange.equiv (ι := ι) (e : M ≃ N) e.map_zero := rfl

end AddCommMonoid

instance instNeg [NegZeroClass G] : Neg (ι →₀ G) where neg := mapRange Neg.neg neg_zero

instance [NegZeroClass G] : IsNegApply (ι →₀ G) where

@[deprecated FunLike.coe_neg +typeChanged (since := "2026-12-11")]
lemma coe_neg [NegZeroClass G] (g : ι →₀ G) : ⇑(-g) = -g := rfl

@[deprecated neg_apply +typeChanged (since := "2026-12-11")]
protected lemma neg_apply [NegZeroClass G] (g : ι →₀ G) (a : ι) : (-g) a = -g a :=
  rfl

lemma mapRange_neg [NegZeroClass G] [NegZeroClass H] {f : G → H} {hf : f 0 = 0}
    (hf' : ∀ x, f (-x) = -f x) (v : ι →₀ G) : mapRange f hf (-v) = -mapRange f hf v :=
  ext fun _ => by simp [hf']

instance instSub [SubNegZeroMonoid G] : Sub (ι →₀ G) :=
  ⟨zipWith Sub.sub (sub_zero _)⟩

instance [SubNegZeroMonoid G] : IsSubApply (ι →₀ G) where

@[deprecated FunLike.coe_sub +typeChanged (since := "2026-12-11")]
lemma coe_sub [SubNegZeroMonoid G] (g₁ g₂ : ι →₀ G) : ⇑(g₁ - g₂) = g₁ - g₂ := rfl

@[deprecated sub_apply +typeChanged (since := "2026-12-11")]
protected lemma sub_apply [SubNegZeroMonoid G] (g₁ g₂ : ι →₀ G) (a : ι) :
    (g₁ - g₂) a = g₁ a - g₂ a := rfl

lemma mapRange_sub [SubNegZeroMonoid G] [SubNegZeroMonoid H] {f : G → H} {hf : f 0 = 0}
    (hf' : ∀ x y, f (x - y) = f x - f y) (v₁ v₂ : ι →₀ G) :
    mapRange f hf (v₁ - v₂) = mapRange f hf v₁ - mapRange f hf v₂ :=
  ext fun _ => by simp [hf']

section AddGroup
variable [AddGroup G] {v : ι →₀ G}

lemma mapRange_neg' [SubtractionMonoid H] [FunLike F G H] [AddMonoidHomClass F G H]
    {f : F} (v : ι →₀ G) :
    mapRange f (map_zero f) (-v) = -mapRange f (map_zero f) v :=
  mapRange_neg (map_neg f) v

lemma mapRange_sub' [SubtractionMonoid H] [FunLike F G H] [AddMonoidHomClass F G H]
    {f : F} (v₁ v₂ : ι →₀ G) :
    mapRange f (map_zero f) (v₁ - v₂) = mapRange f (map_zero f) v₁ - mapRange f (map_zero f) v₂ :=
  mapRange_sub (map_sub f) v₁ v₂

/-- Note the general `SMul` instance for `Finsupp` doesn't apply as `ℤ` is not distributive
unless `F i`'s addition is commutative. -/
instance instIntSMul : SMul ℤ (ι →₀ G) :=
  ⟨fun n v => v.mapRange (n • ·) (zsmul_zero _)⟩

instance : IsSMulApply ℤ (ι →₀ G) where

instance instAddGroup : AddGroup (ι →₀ G) :=
  fast_instance% FunLike.addGroup

@[simp]
lemma support_neg (f : ι →₀ G) : support (-f) = support f :=
  Finset.Subset.antisymm support_mapRange
    (calc
      support f = support (- -f) := congr(support $((neg_neg _).symm))
      _ ⊆ support (-f) := support_mapRange)

lemma support_sub [DecidableEq ι] {f g : ι →₀ G} : support (f - g) ⊆ support f ∪ support g := by
  rw [sub_eq_add_neg, ← support_neg g]
  exact support_add

lemma erase_eq_sub_single (f : ι →₀ G) (a : ι) : f.erase a = f - single a (f a) := by
  ext a'
  rcases eq_or_ne a' a with (rfl | h)
  · simp
  · simp [h]

lemma update_eq_sub_add_single (f : ι →₀ G) (a : ι) (b : G) :
    f.update a b = f - single a (f a) + single a b := by
  rw [update_eq_erase_add_single, erase_eq_sub_single]

@[simp]
lemma single_neg (a : ι) (b : G) : single a (-b) = -single a b :=
  (singleAddHom a : G →+ _).map_neg b

@[simp]
lemma single_sub (a : ι) (b₁ b₂ : G) : single a (b₁ - b₂) = single a b₁ - single a b₂ :=
  (singleAddHom a : G →+ _).map_sub b₁ b₂

@[simp]
lemma erase_neg (a : ι) (f : ι →₀ G) : erase a (-f) = -erase a f :=
  (eraseAddHom a : (_ →₀ G) →+ _).map_neg f

@[simp]
lemma erase_sub (a : ι) (f₁ f₂ : ι →₀ G) : erase a (f₁ - f₂) = erase a f₁ - erase a f₂ :=
  (eraseAddHom a : (_ →₀ G) →+ _).map_sub f₁ f₂

end AddGroup

instance instAddCommGroup [AddCommGroup G] : AddCommGroup (ι →₀ G) :=
  fast_instance% FunLike.addCommGroup

end Finsupp
