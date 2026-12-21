/-
Copyright (c) 2018 Chris Hughes. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Chris Hughes, Aaron Anderson, Yakov Pechersky, Wrenna Robson
-/
module

public import Mathlib.Algebra.Group.End
public import Mathlib.Data.Set.Subsingleton

import Mathlib.Data.Set.Function

/-!
# Support of a permutation: basic definitions

This file contains material about the points moved by a permutation that does not need any
finiteness assumptions.

## Main definitions

In the following, {given}`α : Type*` and {given}`f : Equiv.Perm α`.

* `Equiv.Perm.support` is the set {lean}`{x | f x ≠ x}`, the set of all elements that are not fixed
  by the permutation.

See {lit}`Mathlib/GroupTheory/Perm/Support/Finset/Basic.lean` for `Equiv.Perm.supportFinset`, the
{lit}`Finset` of points moved by a permutation of a {lit}`Fintype`.
-/

assert_not_exists Finset

public section

open Set

namespace Equiv.Perm

variable {α : Type*}

/-- The {name}`Set` of nonfixed points of a permutation. -/
def support (f : Perm α) : Set α := {x | f x ≠ x}

section Support

variable {f g : Perm α} {s : Set α}

@[simp] theorem mem_support_iff {x : α} : x ∈ f.support ↔ f x ≠ x := Iff.rfl

attribute [irreducible] support

protected theorem support_def : f.support = {x | f x ≠ x} := Set.ext @f.mem_support_iff

alias ⟨apply_ne_of_mem_support, mem_support_of_apply_ne⟩ := mem_support_iff

attribute [grind =>] apply_ne_of_mem_support mem_support_of_apply_ne

theorem compl_support_def : f.supportᶜ = {x | f x = x} := by simp [Set.ext_iff]

theorem mem_compl_support {x} : x ∈ f.supportᶜ ↔ f x = x := by grind

theorem mem_support_iff_not_isFixedPt {x : α} : x ∈ f.support ↔ ¬ (⇑f).IsFixedPt x :=
  mem_support_iff

theorem support_subset_iff : f.support ⊆ s ↔ ∀ x, f x ≠ x → x ∈ s := by grind

alias ⟨_, support_subset_of_forall_apply_ne_mem⟩ := support_subset_iff

theorem compl_support_subset_iff : f.supportᶜ ⊆ s ↔ ∀ x, f x = x → x ∈ s := by grind

alias ⟨_, compl_support_subset_of_forall_apply_eq_mem⟩ := compl_support_subset_iff

theorem subset_support_iff : s ⊆ f.support ↔ ∀ x ∈ s, f x ≠ x := by grind

alias ⟨_, subset_support_of_forall_mem_apply_ne⟩ := subset_support_iff

theorem subset_compl_support_iff : s ⊆ f.supportᶜ ↔ ∀ x ∈ s, f x = x := by grind

alias ⟨_, subset_compl_support_of_forall_mem_apply_eq⟩ := subset_compl_support_iff

instance {s : Set α} [DecidablePred (· ∈ s)] : DecidablePred (· ∈ sᶜ) := inferInstance

instance [DecidableEq α] : DecidablePred (· ∈ f.support) :=
  fun _ => decidable_of_decidable_of_iff mem_support_iff.symm

theorem notMem_support_iff {x : α} : x ∉ f.support ↔ f x = x := mem_support_iff.not_left

alias ⟨apply_eq_of_notMem_support, notMem_support_of_apply_eq⟩ := notMem_support_iff

@[simp, grind =] theorem support_refl : support (Equiv.refl α) = ∅ := by grind

@[simp, grind =] theorem support_one : (1 : Perm α).support = ∅ := support_refl

@[simp] theorem support_symm : support f.symm = f.support := by grind

@[simp] theorem support_inv (f : Perm α) : f⁻¹.support = f.support := support_symm

@[deprecated (since := "2026-11-17")] alias set_support_symm_eq := support_symm

/-- An element is in the support of the conjugate of {lean}`f` by {lean}`g` exactly when
  the element permuted by {lean}`g⁻¹` is in the support of {lean}`f`. -/
theorem mem_conj_support_iff {x} : x ∈ (g * f * g⁻¹).support ↔ g⁻¹ x ∈ f.support := by
  simp [g.eq_symm_apply]

alias ⟨apply_mem_support_of_mem_conj, mem_conj_support_of_apply_mem⟩ := mem_conj_support_iff

/-- An element is in the support of the conjugate of {lean}`f` by {lean}`g⁻¹` exactly when
  the element permuted by {lean}`g` is in the support of {lean}`f`. -/
theorem mem_conj_inv_support_iff {x} : x ∈ (g⁻¹ * f * g).support ↔ g x ∈ f.support := by
  simp [g.symm_apply_eq]

alias ⟨apply_mem_support_of_mem_conj_inv, mem_conj_inv_support_of_apply_mem⟩ :=
  mem_conj_inv_support_iff

/-- If {lean}`g` and {lean}`f` commute, then {lean}`g` stabilizes the support of {lean}`f`. -/
theorem apply_mem_support_iff_of_commute (h : Commute g f) {x} :
    g x ∈ f.support ↔ x ∈ f.support :=
  mem_conj_inv_support_iff.symm.trans <| by simp [h.inv_mul_cancel]

alias _root_.Commute.apply_mem_support_iff := apply_mem_support_iff_of_commute

theorem apply_mem_support_iff {x : α} : f x ∈ f.support ↔ x ∈ f.support :=
  (Commute.refl f).apply_mem_support_iff

alias ⟨_, apply_mem_support⟩ := apply_mem_support_iff

@[deprecated (since := "2026-11-17")] alias set_support_apply_mem := apply_mem_support_iff

theorem inv_apply_mem_support_iff {x : α} : f⁻¹ x ∈ f.support ↔ x ∈ f.support :=
  (Commute.inv_left_self f).apply_mem_support_iff

alias ⟨_, inv_apply_mem_support⟩ := inv_apply_mem_support_iff

theorem pow_apply_mem_support_iff {n : ℕ} {x : α} : (f ^ n) x ∈ f.support ↔ x ∈ f.support :=
  (Commute.pow_self f n).apply_mem_support_iff

alias ⟨_, pow_apply_mem_support⟩ := pow_apply_mem_support_iff

theorem zpow_apply_mem_support_iff {n : ℤ} {x : α} : (f ^ n) x ∈ f.support ↔ x ∈ f.support :=
  (Commute.zpow_self f n).apply_mem_support_iff

alias ⟨_, zpow_apply_mem_support⟩ := zpow_apply_mem_support_iff

@[simp] theorem support_eq_empty_iff : f.support = ∅ ↔ f = 1 := by
  simp [Set.ext_iff, Equiv.ext_iff]

theorem support_nonempty_iff : f.support.Nonempty ↔ f ≠ 1 := by
  rw [iff_not_comm, not_nonempty_iff_eq_empty, support_eq_empty_iff]

alias ⟨_, support_nonempty⟩ := support_nonempty_iff

theorem nontrivial_of_nonempty_support : f.support.Nonempty → f.support.Nontrivial :=
  fun ⟨x, hx⟩ => ⟨f x, apply_mem_support hx, x, hx, apply_ne_of_mem_support hx⟩

alias _root_.Nonempty.nonempty_support := nontrivial_of_nonempty_support

@[simp]
theorem support_nonempty_iff_support_nontrivial : f.support.Nonempty ↔ f.support.Nontrivial :=
  ⟨Nonempty.nonempty_support, Nontrivial.nonempty⟩

theorem support_nontrivial_iff : f.support.Nontrivial ↔ f ≠ 1 :=
  support_nonempty_iff_support_nontrivial.symm.trans support_nonempty_iff

alias ⟨_, support_nontrivial⟩ := support_nontrivial_iff

@[simp] theorem support_subsingleton_iff : f.support.Subsingleton ↔ f = 1 :=
  not_nontrivial_iff.symm.trans support_nontrivial_iff.not_left

theorem eq_one_or_support_nontrivial : f = 1 ∨ f.support.Nontrivial :=
  or_iff_not_imp_left.mpr support_nontrivial

@[simp] theorem support_ne_singleton (x : α) : f.support ≠ {x} :=
  (f.eq_one_or_support_nontrivial).elim (fun h => by simp [h]) Nontrivial.ne_singleton

theorem support_subset_singleton_iff {x} : f.support ⊆ {x} ↔ f = 1 := by
  simp only [subset_singleton_iff_eq, support_eq_empty_iff, support_ne_singleton, or_false]

theorem support_singleton_subset_iff {x : α} : {x} ⊆ f.support ↔ f x ≠ x := by simp

theorem exists_mem_support_ne (hf : f ≠ 1) (x : α) : ∃ y ∈ f.support, y ≠ x :=
  (support_nontrivial hf).exists_ne x

@[simp] theorem pair_subset_support_iff {x y} : {x, y} ⊆ f.support ↔ f x ≠ x ∧ f y ≠ y := by
  simp [pair_subset_iff]

theorem pair_apply_support_subset_iff {x} : {x, f x} ⊆ f.support ↔ f x ≠ x := by simp

theorem support_eq_pair_iff {x y} : f.support = {x, y} ↔ x ≠ y ∧ f x = y ∧ f y = x ∧
    ∀ {z}, z ≠ x → z ≠ y → f z = z := by
  cases (eq_or_ne x y) with | inl => simp_all | inr =>
  have : ∀ {x}, f x ≠ x → f (f x) ≠ f x := f.injective.ne
  grind

theorem support_subset_pair_iff {x y} : f.support ⊆ {x, y} ↔
    ∀ {z}, z ≠ x → z ≠ y → f z = z := by simp [subset_pair_iff, not_imp_comm]

theorem support_subset_pair_iff_eq_one_or_swap {x y} : f.support ⊆ {x, y} ↔
    f = 1 ∨ x ≠ y ∧ f x = y ∧ f y = x ∧
    ∀ {z}, z ≠ x → z ≠ y → f z = z := by simp [subset_pair_iff_eq, support_eq_pair_iff]

theorem support_eq_pair_iff_eq_swap {x y} [DecidableEq α] : f.support = {x, y} ↔
   x ≠ y ∧ f = swap x y := support_eq_pair_iff.trans (and_congr_right (fun _ => eq_swap_iff.symm))

theorem support_swap_subset_pair [DecidableEq α] {x y : α} : (swap x y).support ⊆ {x, y} := by
  rw [support_subset_pair_iff]
  exact swap_apply_of_ne_of_ne

theorem support_swap_eq_pair_iff [DecidableEq α] {x y : α} :
    (swap x y).support = {x, y} ↔ x ≠ y :=
  support_eq_pair_iff_eq_swap.trans <| and_iff_left_of_imp (congrFun rfl)

theorem support_swap_eq_empty_iff [DecidableEq α] {x y : α} :
    (swap x y).support = ∅ ↔ x = y := by simp

@[simp]
theorem support_swap_of_ne [DecidableEq α] {x y : α} (h : x ≠ y) : (swap x y).support = {x, y} :=
  support_swap_eq_pair_iff.mpr h

theorem support_swap [DecidableEq α] {x y : α} : (swap x y).support =
    if x = y then ∅ else {x, y} := by if h : x = y then simp [h] else simp [support_swap_of_ne, h]

theorem support_swap_subset_support_iff [DecidableEq α] {x y : α} :
    (swap x y).support ⊆ f.support ↔ x = y ∨ f x ≠ x ∧ f y ≠ y := by
  rcases h : eq_or_ne x y with (rfl | h) <;> simp_all

theorem not_mem_support_swap_apply_mul [DecidableEq α] {x : α} :
    x ∉ (swap x (f x) * f).support := by grind [mul_apply]

theorem support_swap_apply_subset_support [DecidableEq α] {x : α} :
    (swap x (f x)).support ⊆ f.support := by
  simp [support_swap_subset_support_iff, eq_comm (a := x), Decidable.eq_or_ne]

@[simp]
theorem support_conj_inv : (g⁻¹ * f * g).support = g ⁻¹' f.support :=
  Set.ext (fun _ => mem_conj_inv_support_iff)

@[simp]
theorem support_conj : (g * f * g⁻¹).support = g '' f.support :=
  (Set.preimage_eq_iff_eq_image g.bijective).symm.mpr <|
  support_conj_inv.symm.trans <| by simp [mul_assoc]

theorem support_permCongr : (g.permCongr f).support = g '' f.support := by simp

theorem _root_.MulAut.support_conj_apply : (MulAut.conj g f).support = g '' f.support := by simp

theorem preimage_support_of_commute (h : Commute g f) : g ⁻¹' f.support = f.support :=
  support_conj_inv.symm.trans <| by simp [h.inv_mul_cancel]

alias _root_.Commute.preimage_support := preimage_support_of_commute

theorem bijOn_support_of_commute (h : Commute g f) : BijOn g f.support f.support := by
  simpa [h.preimage_support] using g.bijective.bijOn_preimage (t := f.support)

alias _root_.Commute.bijOn_support := bijOn_support_of_commute

theorem image_support_of_commute (h : Commute g f) : g '' f.support = f.support :=
  h.bijOn_support.image_eq

alias _root_.Commute.image_support := image_support_of_commute

theorem mapsTo_support_of_commute (h : Commute g f) : MapsTo g f.support f.support :=
  h.bijOn_support.mapsTo

alias _root_.Commute.mapsTo_support := mapsTo_support_of_commute

theorem surjOn_support_of_commute (h : Commute g f) : SurjOn g f.support f.support :=
  h.bijOn_support.surjOn

alias _root_.Commute.surjOn_support := surjOn_support_of_commute

theorem bijOn_compl_support_of_commute (h : Commute g f) : BijOn g f.supportᶜ f.supportᶜ :=
  h.bijOn_support.compl g.bijective

alias _root_.Commute.bijOn_compl_support := bijOn_compl_support_of_commute

@[simp] theorem preimage_support : f ⁻¹' f.support = f.support :=
  (Commute.refl f).preimage_support

theorem bijOn_support : BijOn f f.support f.support := (Commute.refl f).bijOn_support

@[simp] theorem image_support : f '' f.support = f.support := (Commute.refl f).image_support

theorem mapsTo_support : MapsTo f f.support f.support := (Commute.refl f).mapsTo_support
theorem surjOn_support : SurjOn f f.support f.support := (Commute.refl f).surjOn_support

theorem bijOn_compl_support : BijOn f f.supportᶜ f.supportᶜ :=
  (Commute.refl f).bijOn_compl_support

theorem eqOn_id_iff_subset_compl_support {s : Set α} : EqOn f id s ↔ s ⊆ f.supportᶜ :=
  subset_compl_support_iff.symm

alias ⟨_, eqOn_id_of_subset_compl_support⟩ := eqOn_id_iff_subset_compl_support

theorem eqOn_id_iff_support_subset_compl {s : Set α} : EqOn f id s ↔ f.support ⊆ sᶜ :=
  eqOn_id_iff_subset_compl_support.trans subset_compl_comm

alias ⟨_, eqOn_id_of_support_subset_compl⟩ := eqOn_id_iff_support_subset_compl

theorem eqOn_id_iff_disjoint_support_right {s : Set α} : EqOn f id s ↔ Disjoint s f.support :=
  eqOn_id_iff_subset_compl_support.trans subset_compl_iff_disjoint_right

alias ⟨_, eqOn_id_of_disjoint_support_right⟩ := eqOn_id_iff_disjoint_support_right

theorem eqOn_id_iff_disjoint_support_left {s : Set α} : EqOn f id s ↔ Disjoint f.support s :=
  eqOn_id_iff_subset_compl_support.trans subset_compl_iff_disjoint_left

alias ⟨_, eqOn_id_of_disjoint_support_left⟩ := eqOn_id_iff_disjoint_support_left

theorem eqOn_compl_support : EqOn f id f.supportᶜ := eqOn_id_of_subset_compl_support Subset.rfl

theorem support_congr (s : Set α) (hf : f.support ⊆ s) (hg : g.support ⊆ s) (h : EqOn f g s) :
    f = g := by
  have hc : EqOn f g sᶜ := (eqOn_id_of_subset_compl_support (by simpa)).trans <|
    (eqOn_id_of_subset_compl_support (by simpa)).symm
  simpa using h.union hc

theorem support_congr_of_subset_support (h : f.support ⊆ g.support) (h' : EqOn f g g.support) :
    f = g := support_congr g.support h Subset.rfl h'

theorem support_pow_subset (n : ℕ) : (f ^ n).support ⊆ f.support := by
  grind [pow_apply_eq_self_of_apply_eq_self]

theorem support_zpow_subset (n : ℤ) : (f ^ n).support ⊆ f.support := by
  grind [zpow_apply_eq_self_of_apply_eq_self]

@[deprecated (since := "2026-11-17")] alias set_support_zpow_subset := support_zpow_subset

theorem support_mul_subset_union : (f * g).support ⊆ f.support ∪ g.support := by grind [mul_apply]

theorem support_subset_union_mul_left :
    f.support ⊆ g.support ∪ (g * f).support := by grind [mul_apply, g.injective]

theorem support_subset_union_mul_right :
    f.support ⊆ g.support ∪ (f * g).support := by grind [mul_apply]

@[deprecated (since := "2026-11-17")] alias support_mul_subset := support_mul_subset_union

@[deprecated (since := "2026-11-17")] alias set_support_mul_subset := support_mul_subset_union

theorem exists_mem_support_of_mem_support_prod {l : List (Perm α)} {x : α}
    (hx : x ∈ l.prod.support) : ∃ f : Perm α, f ∈ l ∧ x ∈ f.support := by
  induction l <;> grind [support_mul_subset_union, support_one]

theorem apply_mem_iff_of_support_subset {c : Perm α} {s : Set α} (hcs : c.support ⊆ s) (x : α) :
    c x ∈ s ↔ x ∈ s := by grind [apply_mem_support, apply_eq_of_notMem_support]

theorem preimage_eq_self_of_support_subset {c : Perm α} {s : Set α} (hcs : c.support ⊆ s) :
    c ⁻¹' s = s := Set.ext (apply_mem_iff_of_support_subset hcs)

theorem bijOn_of_support_subset {c : Perm α} {s : Set α} (hcs : c.support ⊆ s) :
    BijOn c s s := by
  simpa [preimage_eq_self_of_support_subset hcs] using c.bijective.bijOn_preimage (t := s)

theorem image_eq_self_of_support_subset {c : Perm α} {s : Set α} (hcs : c.support ⊆ s) :
    c '' s = s := (bijOn_of_support_subset hcs).image_eq

theorem mapsTo_of_support_subset {c : Perm α} {s : Set α} (hcs : c.support ⊆ s) :
    MapsTo c s s := (bijOn_of_support_subset hcs).mapsTo

theorem surjOn_of_support_subset {c : Perm α} {s : Set α} (hcs : c.support ⊆ s) :
    SurjOn c s s := (bijOn_of_support_subset hcs).surjOn

theorem bijOn_compl_of_support_subset {c : Perm α} {s : Set α} (hcs : c.support ⊆ s) :
    BijOn c sᶜ sᶜ := (bijOn_of_support_subset hcs).compl c.bijective

theorem mapsTo_inter_right_support_of_eqOn_inter_support
    (h : EqOn f g (f.support ∩ g.support)) :
    MapsTo g (f.support ∩ g.support) (f.support ∩ g.support) :=
  ((f.mapsTo_support.mono_left inter_subset_left).congr h).inter <|
      g.mapsTo_support.mono_left inter_subset_right

alias _root_.Set.EqOn.mapsTo_inter_right_support :=
  mapsTo_inter_right_support_of_eqOn_inter_support

theorem mapsTo_inter_left_support_of_eqOn_inter_support
    (h : EqOn f g (f.support ∩ g.support)) :
    MapsTo f (f.support ∩ g.support) (f.support ∩ g.support) :=
  (f.mapsTo_support.mono_left inter_subset_left).inter <|
      (g.mapsTo_support.mono_left inter_subset_right).congr h.symm

alias _root_.Set.EqOn.mapsTo_inter_left_support :=
  mapsTo_inter_left_support_of_eqOn_inter_support

theorem eqOn_pow_inter_support_of_eqOn_inter_support
    (h : Set.EqOn f g (f.support ∩ g.support)) (k : ℕ) :
    Set.EqOn ⇑(f ^ k) ⇑(g ^ k) (f.support ∩ g.support) := by
  induction k with
  | zero => exact eqOn_refl id (f.support ∩ g.support)
  | succ k ih =>
    simpa only [pow_succ, coe_mul] using
      h.comp_left.trans (ih.comp_right h.mapsTo_inter_right_support)

theorem pow_eq_on_of_mem_support (h : ∀ x ∈ f.support ∩ g.support, f x = g x)
    (k : ℕ) : ∀ x ∈ f.support ∩ g.support, (f ^ k) x = (g ^ k) x :=
  eqOn_pow_inter_support_of_eqOn_inter_support h k

theorem ofSubtypeSet_eq_iff {s : Set α} {g : Equiv.Perm s} {c : Equiv.Perm α}
    [DecidablePred (· ∈ s)] : ofSubtype g = c ↔ ∃ (h : c.support ⊆ s),
    g = c.subtypePerm (apply_mem_iff_of_support_subset h) := by
  grind [ofSubtype_apply_of_mem, ofSubtype_apply_of_not_mem, subtypePerm_apply,
    apply_mem_iff_of_support_subset]

theorem ofSubtype_eq_iff {p : α → Prop} {g : Equiv.Perm (Subtype p)} {c : Equiv.Perm α}
    [DecidablePred p] : ofSubtype g = c ↔ ∃ (h : c.support ⊆ {x | p x}),
    g = c.subtypePerm (apply_mem_iff_of_support_subset h) := ofSubtypeSet_eq_iff

theorem ofSubtype_subtypePerm_eq_iff_support_subset {g c : Equiv.Perm α} {s : Set α}
    [DecidablePred (· ∈ s)] (hg : ∀ x, g x ∈ s ↔ x ∈ s) :
    ofSubtype (g.subtypePerm hg) = c ↔ ∃ (h : c.support ⊆ s),
    g.subtypePerm hg = c.subtypePerm (apply_mem_iff_of_support_subset h) := ofSubtypeSet_eq_iff

theorem support_ofSubtype {p : α → Prop} [DecidablePred p] (u : Perm (Subtype p)) :
    (ofSubtype u).support = Subtype.val '' u.support := by
  grind [ofSubtype_apply_of_mem, ofSubtype_apply_of_not_mem]

theorem mem_support_ofSubtype {p : α → Prop} [DecidablePred p] (x : α) (u : Perm (Subtype p)) :
    x ∈ (ofSubtype u).support ↔ ∃ (hx : p x), ⟨x, hx⟩ ∈ u.support := by simp [support_ofSubtype]

theorem support_prod_subset (l : List (Perm α)) : l.prod.support ⊆
    (l.map support).foldr (· ∪ ·) ⊥ := by induction l <;> grind [support_mul_subset_union]

theorem support_swap_mul_swap [DecidableEq α] {x y z : α} (h : List.Nodup [x, y, z]) :
    support (swap x y * swap y z) = {x, y, z} := by grind [mul_apply]

theorem support_sdiff_subset_support_swap_mul [DecidableEq α] (f : Perm α) (x y : α) :
    f.support \ {x, y} ⊆ (swap x y * f).support :=
  Set.sdiff_subset_iff.mpr <| support_subset_union_mul_left.trans <|
    Set.union_subset_union_left _ support_swap_subset_pair

theorem support_swap_mul_subset [DecidableEq α] (f : Perm α) (x : α) :
    (swap x (f x) * f).support ⊆ f.support \ {x} := by
  simp only [subset_sdiff, disjoint_singleton_right]
  exact ⟨support_mul_subset_union.trans <|
    Set.union_subset support_swap_apply_subset_support Subset.rfl, not_mem_support_swap_apply_mul⟩

theorem support_swap_mul_eq [DecidableEq α] (f : Perm α) (x : α) (h : f (f x) ≠ x) :
    (swap x (f x) * f).support = f.support \ {x} := by
  refine (support_swap_mul_subset f x).antisymm <| by grind [mul_apply, f.injective.eq_iff]

theorem mem_support_swap_mul_imp_mem_support_ne [DecidableEq α] {x y : α}
    (hy : y ∈ support (swap x (f x) * f)) :
    y ∈ support f ∧ y ≠ x := support_swap_mul_subset f x hy

end Support

section ExtendDomain

variable {β} {p : β → Prop} [DecidablePred p]

@[simp]
theorem support_extend_domain (f : α ≃ Subtype p) {g : Perm α} :
    support (g.extendDomain f) = Subtype.val ∘ f '' g.support := Set.ext fun b => by
  simp only [mem_support_iff, mem_image]
  grind [extendDomain_apply_subtype, extendDomain_apply_not_subtype]

end ExtendDomain

section SubtypePerm

@[simp]
theorem support_subtypePerm {s : Set α} (f : Perm α) (h) :
    (f.subtypePerm h : Perm s).support = Subtype.val ⁻¹' f.support := by
  grind [subtypePerm_apply]

theorem image_val_support_subtypePerm {s : Set α} (f : Perm α) (h : ∀ x, f x ∈ s ↔ x ∈ s) :
    Subtype.val '' (f.subtypePerm h : Perm s).support = s ∩ f.support := by simp

end SubtypePerm

end Equiv.Perm
