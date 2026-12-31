/-
Copyright (c) 2025 Michael Stoll, Floris van Doorn. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Michael Stoll, Floris van Doorn
-/
module

public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Tactic.NormNum.Inv
public import Mathlib.Tactic.NormNum.Pow

/-!
# Big operators on a finset in groups with zero involving order

This file contains the results concerning the interaction of finset big operators with groups with
zero, where order is involved.
-/

public section

variable {ι R : Type*}

namespace Finset

section CommMonoidWithZero
variable [CommMonoidWithZero R]

section PosMulMono
variable [Preorder R] [ZeroLEOneClass R] [PosMulMono R] {f g : ι → R} {s t : Finset ι}

lemma prod_nonneg (h0 : ∀ i ∈ s, 0 ≤ f i) : 0 ≤ ∏ i ∈ s, f i :=
  prod_induction f (fun i ↦ 0 ≤ i) (fun _ _ ha hb ↦ mul_nonneg ha hb) zero_le_one h0

/-- If all `f i`, `i ∈ s`, are nonnegative and each `f i` is less than or equal to `g i`, then the
product of `f i` is less than or equal to the product of `g i`. See also `Finset.prod_le_prod` for
the case of an ordered commutative multiplicative monoid. -/
@[gcongr]
lemma prod_le_prod₀ (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s has ih =>
    simp only [prod_cons, forall_mem_cons] at h0 h1 ⊢
    have := posMulMono_iff_mulPosMono.1 ‹PosMulMono R›
    gcongr
    exacts [prod_nonneg h0.2, h0.1.trans h1.1, h1.1, ih h0.2 h1.2]

/-- A finite product of nonnegative monotone functions is monotone. See also
`Monotone.finsetProd'` for the case of an ordered commutative multiplicative monoid. -/
theorem _root_.Monotone.finsetProd {γ : Type*} [Preorder γ] {f : ι → γ → R}
    (hf : ∀ i ∈ s, Monotone (f i)) (hf₀ : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    Monotone fun x ↦ ∏ i ∈ s, f i x :=
  fun _ _ hab ↦ prod_le_prod₀ (fun i hi ↦ hf₀ i hi _) fun i hi ↦ hf i hi hab

/-- A finite product of functions nonnegative and monotone on `u` is monotone on `u`. See also
`MonotoneOn.finsetProd'` for the case of an ordered commutative multiplicative monoid. -/
theorem _root_.MonotoneOn.finsetProd {γ : Type*} [Preorder γ] {u : Set γ} {f : ι → γ → R}
    (hf : ∀ i ∈ s, MonotoneOn (f i) u) (hf₀ : ∀ i ∈ s, ∀ x ∈ u, 0 ≤ f i x) :
    MonotoneOn (fun x ↦ ∏ i ∈ s, f i x) u :=
  fun _ ha _ hb hab ↦ prod_le_prod₀ (fun i hi ↦ hf₀ i hi _ ha) fun i hi ↦ hf i hi ha hb hab

/-- A finite product of nonnegative antitone functions is antitone. See also
`Antitone.finsetProd'` for the case of an ordered commutative multiplicative monoid. -/
theorem _root_.Antitone.finsetProd {γ : Type*} [Preorder γ] {f : ι → γ → R}
    (hf : ∀ i ∈ s, Antitone (f i)) (hf₀ : ∀ i ∈ s, ∀ x, 0 ≤ f i x) :
    Antitone fun x ↦ ∏ i ∈ s, f i x :=
  fun _ _ hab ↦ prod_le_prod₀ (fun i hi ↦ hf₀ i hi _) fun i hi ↦ hf i hi hab

/-- A finite product of functions nonnegative and antitone on `u` is antitone on `u`. See also
`AntitoneOn.finsetProd'` for the case of an ordered commutative multiplicative monoid. -/
theorem _root_.AntitoneOn.finsetProd {γ : Type*} [Preorder γ] {u : Set γ} {f : ι → γ → R}
    (hf : ∀ i ∈ s, AntitoneOn (f i) u) (hf₀ : ∀ i ∈ s, ∀ x ∈ u, 0 ≤ f i x) :
    AntitoneOn (fun x ↦ ∏ i ∈ s, f i x) u :=
  fun _ ha _ hb hab ↦ prod_le_prod₀ (fun i hi ↦ hf₀ i hi _ hb) fun i hi ↦ hf i hi ha hb hab

/-- If each `f i`, `i ∈ s` belongs to `[0, 1]`, then their product is less than or equal to one.
See also `Finset.prod_le_one` for the case of an ordered commutative multiplicative monoid. -/
lemma prod_le_one₀ (h0 : ∀ i ∈ s, 0 ≤ f i) (h1 : ∀ i ∈ s, f i ≤ 1) : ∏ i ∈ s, f i ≤ 1 := by
  convert ← prod_le_prod₀ h0 h1
  exact Finset.prod_const_one

/-- A version of `Finset.one_le_prod` for `PosMulMono` in place of `MulLeftMono`. -/
lemma one_le_prod₀ (hf : ∀ i ∈ s, 1 ≤ f i) : 1 ≤ ∏ i ∈ s, f i := by
  simpa using prod_le_prod₀ (by simp) hf

lemma le_prod_max_one {M : Type*} [CommMonoidWithZero M] [LinearOrder M] [ZeroLEOneClass M]
    [PosMulMono M] {i : ι} (hi : i ∈ s) (f : ι → M) :
    f i ≤ ∏ i ∈ s, max (f i) 1 := by
  classical
  rcases lt_or_ge (f i) 0 with hf | hf
  · exact (hf.trans_le <| prod_nonneg fun _ _ ↦ le_sup_of_le_right zero_le_one).le
  have : f i = ∏ j ∈ s, if i = j then f i else 1 := by
    rw [prod_eq_single_of_mem i hi fun _ _ _ ↦ by grind]
    simp
  exact this ▸ prod_le_prod₀ (fun _ _ ↦ by grind [zero_le_one]) fun _ _ ↦ by grind

@[gcongr]
lemma prod_mono_of_subset_of_one_le₀ (h : s ⊆ t) (hf₀ : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hf : ∀ i ∈ t, i ∉ s → 1 ≤ g i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, g i := by
  have := posMulMono_iff_mulPosMono.1 ‹PosMulMono R›
  classical
  calc
      ∏ i ∈ s, f i
    _ ≤ ∏ i ∈ s, g i := by gcongr with i hi; exacts [hf₀, hfg i hi]
    _ ≤ (∏ i ∈ t \ s, g i) * ∏ i ∈ s, g i :=
      le_mul_of_one_le_left (prod_nonneg fun i hi ↦ (hf₀ i hi).trans (hfg i hi)) <|
        one_le_prod₀ <| by simpa only [mem_sdiff, and_imp]
    _ = ∏ i ∈ t \ s ∪ s, g i := (prod_union sdiff_disjoint).symm
    _ = ∏ i ∈ t, g i := by rw [sdiff_union_of_subset h]

lemma prod_mono_of_subset_of_le_one₀ (h : s ⊆ t) (hg₀ : ∀ i ∈ t, 0 ≤ g i) (hgf : ∀ i ∈ s, g i ≤ f i)
    (hf : ∀ i ∈ t, i ∉ s → g i ≤ 1) :
    ∏ i ∈ t, g i ≤ ∏ i ∈ s, f i := by
  have := posMulMono_iff_mulPosMono.1 ‹PosMulMono R›
  classical
  calc
    ∏ i ∈ t, g i
    _ = ∏ i ∈ t \ s ∪ s, g i := by rw [sdiff_union_of_subset h]
    _ = (∏ i ∈ t \ s, g i) * ∏ i ∈ s, g i := prod_union sdiff_disjoint
    _ ≤ ∏ i ∈ s, g i :=
      mul_le_of_le_one_left (prod_nonneg (by grind)) (prod_le_one₀ (by grind) (by grind))
    _ ≤ ∏ i ∈ s, f i := by gcongr with i hi; exacts [fun i hi ↦ hg₀ _ <| h hi, hgf i hi]

@[gcongr]
lemma prod_le_prod_of_subset_of_one_le₀ (h : s ⊆ t) (hf₀ : ∀ i ∈ s, 0 ≤ f i)
    (hf : ∀ i ∈ t, i ∉ s → 1 ≤ f i) : ∏ i ∈ s, f i ≤ ∏ i ∈ t, f i :=
  prod_mono_of_subset_of_one_le₀ h hf₀ (by simp) hf

lemma prod_le_prod_of_subset_of_le_one₀ (h : s ⊆ t) (hf₀ : ∀ i ∈ t, 0 ≤ f i)
    (hf : ∀ i ∈ t, i ∉ s → f i ≤ 1) :
    ∏ i ∈ t, f i ≤ ∏ i ∈ s, f i :=
  prod_mono_of_subset_of_le_one₀ h hf₀ (by simp) hf

theorem prod_mono_set_of_one_le₀ (hf : ∀ x, 1 ≤ f x) :
    Monotone fun s ↦ ∏ x ∈ s, f x :=
  fun _ _ hst ↦ prod_le_prod_of_subset_of_one_le₀ hst
    (fun i _ ↦ zero_le_one.trans (hf i)) (fun x _ _ ↦ hf x)

theorem prod_anti_set_of_le_one₀ (hf0 : ∀ (x : ι), 0 ≤ f x) (hf : ∀ (x : ι), f x ≤ 1) :
    Antitone fun (s : Finset ι) => ∏ x ∈ s, f x :=
  fun _ _ hst ↦ prod_le_prod_of_subset_of_le_one₀ hst (by grind) (by simp [hf])

theorem prod_le_prod_of_injOn₀ {α : Type*} [DecidableEq α]
    {g : α → R} {s : Finset ι} {t : Finset α} (e : ι → α) (he : Set.InjOn e s)
    (ht : image e s ⊆ t) (h : ∀ i ∈ s, f i ≤ g (e i))
    (hf0 : ∀ i ∈ s, 0 ≤ f i) (hg : ∀ a ∈ t, a ∉ image e s → 1 ≤ g a) :
    ∏ i ∈ s, f i ≤ ∏ a ∈ t, g a := by
  refine le_trans ?_ (prod_le_prod_of_subset_of_one_le₀ ht (by grind) hg)
  grw [prod_image he, prod_le_prod₀ hf0 h]

end PosMulMono

section PosMulStrictMono
variable [PartialOrder R] [ZeroLEOneClass R] [PosMulStrictMono R] [Nontrivial R] {f g : ι → R}
  {s : Finset ι}

lemma prod_pos (h0 : ∀ i ∈ s, 0 < f i) : 0 < ∏ i ∈ s, f i :=
  prod_induction f (fun x ↦ 0 < x) (fun _ _ ha hb ↦ mul_pos ha hb) zero_lt_one h0

lemma prod_lt_prod₀ (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hlt : ∃ i ∈ s, f i < g i) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  classical
  obtain ⟨i, hi, hilt⟩ := hlt
  rw [← insert_erase hi, prod_insert (notMem_erase _ _), prod_insert (notMem_erase _ _)]
  have := posMulStrictMono_iff_mulPosStrictMono.1 ‹PosMulStrictMono R›
  refine mul_lt_mul_of_pos_of_nonneg' hilt ?_ ?_ ?_
  · exact prod_le_prod₀ (fun j hj => (hf j (mem_of_mem_erase hj)).le)
      (fun _ hj ↦ hfg _ <| mem_of_mem_erase hj)
  · exact prod_pos fun j hj => hf j (mem_of_mem_erase hj)
  · exact (hf i hi).le.trans hilt.le

lemma prod_lt_prod_of_nonempty₀ (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i < g i)
    (h_ne : s.Nonempty) :
    ∏ i ∈ s, f i < ∏ i ∈ s, g i := by
  apply prod_lt_prod₀ hf fun i hi => le_of_lt (hfg i hi)
  obtain ⟨i, hi⟩ := h_ne
  exact ⟨i, hi, hfg i hi⟩

/-- If `0 ≤ f i ≤ g i` for all `i ∈ s` and the product of the `g i` is positive, then the products
of `f` and `g` over `s` agree if and only if `f` and `g` agree on `s`. See also
`Finset.prod_eq_prod_iff_of_le` for the case of an ordered cancellative commutative monoid. -/
theorem prod_eq_prod_iff_of_le_of_nonneg (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i)
    (hg : 0 < ∏ i ∈ s, g i) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i ↔ ∀ i ∈ s, f i = g i := by
  classical
  refine ⟨fun heq i hi ↦ ?_, prod_congr rfl⟩
  have hf_pos (j) (hj : j ∈ s) : 0 < f j :=
    (hf j hj).lt_of_ne' fun h0 ↦ hg.ne (by rw [← heq, ← mul_prod_erase s f hj, h0, zero_mul])
  by_contra hne
  exact (prod_lt_prod₀ hf_pos hfg ⟨i, hi, (hfg i hi).lt_of_ne hne⟩).ne heq

/-- A version of `Finset.prod_eq_prod_iff_of_le_of_nonneg` which assumes that every `f i` is
positive, instead of the positivity of the product of the `g i`. -/
theorem prod_eq_prod_iff_of_le_of_pos (hf : ∀ i ∈ s, 0 < f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i = ∏ i ∈ s, g i ↔ ∀ i ∈ s, f i = g i :=
  prod_eq_prod_iff_of_le_of_nonneg (fun i hi ↦ (hf i hi).le) hfg <|
    prod_pos fun i hi ↦ (hf i hi).trans_le (hfg i hi)

end PosMulStrictMono
end CommMonoidWithZero

end Finset
