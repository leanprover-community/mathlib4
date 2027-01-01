/-
Copyright (c) 2020 Aaron Anderson. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Aaron Anderson, Jalex Stark
-/
module

public import Mathlib.Algebra.Algebra.Defs
public import Mathlib.Algebra.Order.Ring.Finset
public import Mathlib.Algebra.Polynomial.Monic
public import Mathlib.Data.Finset.Insert
public import Mathlib.LinearAlgebra.LinearIndependent.Defs

/-!
# Lemmas for the interaction between polynomials and `∑` and `∏`.

Recall that `∑` and `∏` are notation for `Finset.sum` and `Finset.prod` respectively.

## Main results

* `Polynomial.natDegree_prod_of_monic` : the degree of a product of monic polynomials is the
  product of degrees. We prove this only for `[CommSemiring R]`,
  but it ought to be true for `[Semiring R]` and `List.prod`.
* `Polynomial.natDegree_prod` : for polynomials over an integral domain,
  the degree of the product is the sum of degrees.
* `Polynomial.leadingCoeff_prod` : for polynomials over an integral domain,
  the leading coefficient is the product of leading coefficients.
* `Polynomial.prod_X_sub_C_coeff_card_pred` carries most of the content for computing
  the second coefficient of the characteristic polynomial.
-/

public section

open AddMonoidAlgebra Finset

open Multiset

open Polynomial

universe u w

variable {R : Type u} {ι : Type w}

namespace Polynomial

variable (s : Finset ι)

section Semiring

variable {S : Type*} [Semiring S]

theorem natDegree_list_sum_le (l : List S[X]) :
    natDegree l.sum ≤ (l.map natDegree).foldr max 0 := by
  apply List.sum_le_foldr_max natDegree
  · simp
  · exact natDegree_add_le

theorem natDegree_multiset_sum_le (l : Multiset S[X]) :
    natDegree l.sum ≤ (l.map natDegree).foldr max 0 :=
  Quotient.inductionOn l (by simpa using natDegree_list_sum_le)

theorem natDegree_sum_le (f : ι → S[X]) :
    natDegree (∑ i ∈ s, f i) ≤ s.fold max 0 (natDegree ∘ f) := by
  simpa using! natDegree_multiset_sum_le (s.val.map f)

lemma natDegree_sum_le_of_forall_le {n : ℕ} (f : ι → S[X]) (h : ∀ i ∈ s, natDegree (f i) ≤ n) :
    natDegree (∑ i ∈ s, f i) ≤ n :=
  le_trans (natDegree_sum_le s f) <| (Finset.fold_max_le n).mpr <| by simpa

omit [Semiring S] in
lemma leadingCoeff_sum_mem_addSubmonoid [Semiring R] [PartialOrder R] [AddLeftMono R] [SetLike S R]
    [AddSubmonoidClass S R] {M : S} [Subsingleton (AddUnits M)] {f : ι → R[X]} {s : Finset ι}
    (hf : ∀ i ∈ s, (f i).leadingCoeff ∈ M) : (∑ i ∈ s, f i).leadingCoeff ∈ M := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his h =>
    obtain ⟨hi, hs⟩ := (Finset.forall_mem_insert _ _ _).mp hf
    rw [Finset.sum_insert his]
    exact leadingCoeff_add_mem_addSubmonoid hi (h hs)

lemma leadingCoeff_sum_nonneg [Semiring R] [PartialOrder R] [AddLeftMono R]
    {f : ι → R[X]} {s : Finset ι} (hf : ∀ i ∈ s, 0 ≤ (f i).leadingCoeff) :
    0 ≤ (∑ i ∈ s, f i).leadingCoeff :=
  leadingCoeff_sum_mem_addSubmonoid (M := AddSubmonoid.nonneg R) hf

lemma inf'_leadingCoeff_le_leadingCoeff_sum [Semiring R] [SemilatticeInf R] [AddLeftMono R]
    {f : ι → R[X]} {s : Finset ι} (hs : s.Nonempty) (hf : ∀ i ∈ s, 0 ≤ (f i).leadingCoeff) :
    s.inf' hs (fun i ↦ (f i).leadingCoeff) ≤ (∑ i ∈ s, f i).leadingCoeff := by
  classical
  induction hs using Finset.Nonempty.cons_induction with
  | singleton i => simp
  | cons i t hit htne hd =>
    obtain ⟨hi, ht⟩ := (Finset.forall_mem_cons _ _).mp hf
    rw [Finset.inf'_cons htne, Finset.sum_cons hit]
    exact le_trans (inf_le_inf_left _ (hd ht))
      (inf_leadingCoeff_le_leadingCoeff_add hi (leadingCoeff_sum_nonneg ht))

omit [Semiring S] in
lemma degree_sum_of_leadingCoeff_mem_addSubmonoid [Semiring R] [PartialOrder R] [AddLeftMono R]
    [SetLike S R] [AddSubmonoidClass S R] {M : S} [Subsingleton (AddUnits M)]
    {f : ι → R[X]} {s : Finset ι} (hf : ∀ i ∈ s, (f i).leadingCoeff ∈ M) :
    (∑ i ∈ s, f i).degree = s.sup fun i ↦ (f i).degree := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s his h =>
    obtain ⟨hi, hs⟩ := (Finset.forall_mem_insert _ _ _).mp hf
    rw [Finset.sup_insert, ← h hs, Finset.sum_insert his]
    exact degree_add_of_leadingCoeff_mem_addSubmonoid hi (leadingCoeff_sum_mem_addSubmonoid hs)

lemma degree_sum_of_leadingCoeff_nonneg [Semiring R] [PartialOrder R]
    [AddLeftMono R] {f : ι → R[X]} {s : Finset ι} (hf : ∀ i ∈ s, 0 ≤ (f i).leadingCoeff) :
    (∑ i ∈ s, f i).degree = s.sup fun i ↦ (f i).degree :=
  degree_sum_of_leadingCoeff_mem_addSubmonoid (M := AddSubmonoid.nonneg R) hf

-- TODO: move where it belongs
lemma Finset.sup'_eq_max'_image {α β : Type*} [LinearOrder β] {s : Finset α} (hs : s.Nonempty)
    (f : α → β) : s.sup' hs f = (s.image f).max' (hs.image f) := by simp [sup', max']

-- TODO: move where it belongs
lemma Monotone.map_finset_sup' {α β γ : Type*} [LinearOrder β] [LinearOrder γ] {f : β → γ}
    (hf : Monotone f) {s : Finset α} (hs : s.Nonempty) (g : α → β) :
    f (s.sup' hs g) = s.sup' hs (f ∘ g) := by
  simpa only [Finset.sup'_eq_max'_image, Finset.image_comp] using hf.map_finset_max' (hs.image g)

omit [Semiring S] in
lemma natDegree_sum_of_leadingCoeff_mem_addSubmonoid [Semiring R] [PartialOrder R] [AddLeftMono R]
    [SetLike S R] [AddSubmonoidClass S R] {M : S} [Subsingleton (AddUnits M)]
    {s : Finset ι} (hs : s.Nonempty) {f : ι → R[X]} (hf : ∀ i ∈ s, (f i).leadingCoeff ∈ M) :
    (∑ i ∈ s, f i).natDegree = s.sup' hs fun i ↦ (f i).natDegree := by
  rw [natDegree, degree_sum_of_leadingCoeff_mem_addSubmonoid hf, ← Finset.sup'_eq_sup hs]
  exact WithBot.unbotD_bot_monotone ℕ |>.map_finset_sup' hs _

lemma natDegree_sum_of_leadingCoeff_nonneg [Semiring R] [PartialOrder R] [AddLeftMono R]
    {s : Finset ι} {f : ι → R[X]} (hf : ∀ i ∈ s, 0 ≤ (f i).leadingCoeff) :
    (∑ i ∈ s, f i).natDegree = s.sup fun i ↦ (f i).natDegree := by
  rcases s.eq_empty_or_nonempty with rfl | hs
  · simp
  · rw [← Finset.sup'_eq_sup hs]
    exact natDegree_sum_of_leadingCoeff_mem_addSubmonoid (M := AddSubmonoid.nonneg R) hs hf

lemma degree_sum_pow_eq_of_even [Semiring R] [LinearOrder R]
    [IsStrictOrderedRing R] [ExistsAddOfLE R] {s : Finset ι} (f : ι → R[X])
    {n : ℕ} (hn : Even n) : (∑ i ∈ s, f i ^ n).degree = s.sup fun i ↦ n * (f i).degree := by
  simp only [← nsmul_eq_mul, ← degree_pow]
  refine degree_sum_of_leadingCoeff_nonneg fun i hi ↦ ?_
  rw [leadingCoeff_pow]
  exact hn.pow_nonneg _

lemma natDegree_sum_pow_eq_of_even [Semiring R] [LinearOrder R] [IsStrictOrderedRing R]
    [ExistsAddOfLE R] {s : Finset ι} (f : ι → R[X]) {n : ℕ} (hn : Even n) :
    (∑ i ∈ s, f i ^ n).natDegree = s.sup fun i ↦ n * (f i).natDegree := by
  simp only [← natDegree_pow]
  refine natDegree_sum_of_leadingCoeff_nonneg fun i hi ↦ ?_
  rw [leadingCoeff_pow]
  exact hn.pow_nonneg _

set_option backward.isDefEq.respectTransparency false in
/-- The leading coefficient of a sum of polynomials with the same degree is
the sum of the leading coefficients, provided that this sum is nonzero.
-/
theorem leadingCoeff_sum_of_degree_eq {f : ι → S[X]} {s : Finset ι} {d}
    (hd : ∀ k ∈ s, (f k).degree = d) (hf : ∑ k ∈ s, (f k).leadingCoeff ≠ 0) :
    (∑ k ∈ s, f k).leadingCoeff = ∑ k ∈ s, (f k).leadingCoeff := by
  obtain - | d := d
  · simp_all [WithBot.none_eq_bot]
  · replace hd k (hk : k ∈ s) : (f k).natDegree = d := natDegree_eq_of_degree_eq_some <| hd k hk
    suffices (∑ k ∈ s, f k).natDegree = d by simp_all [leadingCoeff]
    apply natDegree_eq_of_le_of_coeff_ne_zero
    · aesop (add safe natDegree_sum_le_of_forall_le)
    · simp_all [leadingCoeff]

theorem degree_list_sum_le_of_forall_degree_le (l : List S[X])
    (n : WithBot ℕ) (hl : ∀ p ∈ l, degree p ≤ n) :
    degree l.sum ≤ n := by
  induction l with
  | nil => simp
  | cons hd tl ih =>
    simp only [List.mem_cons, forall_eq_or_imp] at hl
    rcases hl with ⟨hhd, htl⟩
    rw [List.sum_cons]
    exact le_trans (degree_add_le hd tl.sum) (max_le hhd (ih htl))

theorem degree_list_sum_le (l : List S[X]) : degree l.sum ≤ (l.map natDegree).maximum := by
  apply degree_list_sum_le_of_forall_degree_le
  intro p hp
  by_cases h : p = 0
  · subst h
    simp
  · rw [degree_eq_natDegree h]
    apply List.le_maximum_of_mem'
    rw [List.mem_map]
    use p
    simp [hp]

theorem natDegree_list_prod_le (l : List S[X]) : natDegree l.prod ≤ (l.map natDegree).sum :=
  l.apply_prod_le_sum_map _ natDegree_one.le fun _ _ => natDegree_mul_le

theorem degree_list_prod_le (l : List S[X]) : degree l.prod ≤ (l.map degree).sum :=
  l.apply_prod_le_sum_map _ degree_one_le degree_mul_le

theorem coeff_list_prod_of_natDegree_le (l : List S[X]) (n : ℕ) (hl : ∀ p ∈ l, natDegree p ≤ n) :
    coeff (List.prod l) (l.length * n) = (l.map fun p => coeff p n).prod := by
  induction l with
  | nil => simp
  | cons hd tl IH =>
    have hl' : ∀ p ∈ tl, natDegree p ≤ n := fun p hp => hl p (List.mem_cons_of_mem _ hp)
    simp only [List.prod_cons, List.map, List.length]
    rw [add_mul, one_mul, add_comm, ← IH hl', mul_comm tl.length]
    have h : natDegree tl.prod ≤ n * tl.length := by
      refine (natDegree_list_prod_le _).trans ?_
      rw [← tl.length_map natDegree, mul_comm]
      refine List.sum_le_length_nsmul _ _ ?_
      simpa using hl'
    exact coeff_mul_add_eq_of_natDegree_le (hl _ List.mem_cons_self) h

end Semiring

section CommSemiring

variable [CommSemiring R] (f : ι → R[X]) (t : Multiset R[X])

theorem natDegree_multiset_prod_le : t.prod.natDegree ≤ (t.map natDegree).sum :=
  Quotient.inductionOn t (by simpa using natDegree_list_prod_le)

theorem natDegree_prod_le : (∏ i ∈ s, f i).natDegree ≤ ∑ i ∈ s, (f i).natDegree := by
  simpa using natDegree_multiset_prod_le (s.val.map f)

/-- The degree of a product of polynomials is at most the sum of the degrees,
where the degree of the zero polynomial is ⊥.
-/
theorem degree_multiset_prod_le : t.prod.degree ≤ (t.map Polynomial.degree).sum :=
  Quotient.inductionOn t (by simpa using degree_list_prod_le)

theorem degree_prod_le : (∏ i ∈ s, f i).degree ≤ ∑ i ∈ s, (f i).degree := by
  simpa only [Multiset.map_map] using! degree_multiset_prod_le (s.val.map f)

/--
The leading coefficient of a product of polynomials is equal to
the product of the leading coefficients, provided that this product is nonzero.

See `Polynomial.leadingCoeff_multiset_prod` (without the `'`) for a version for integral domains,
where this condition is automatically satisfied.
-/
theorem leadingCoeff_multiset_prod' (h : (t.map leadingCoeff).prod ≠ 0) :
    t.prod.leadingCoeff = (t.map leadingCoeff).prod := by
  induction t using Multiset.induction_on with | zero => simp | cons a t ih
  simp only [Multiset.map_cons, Multiset.prod_cons] at h ⊢
  rw [Polynomial.leadingCoeff_mul']
  · rw [ih]
    simp only [ne_eq]
    apply right_ne_zero_of_mul h
  · rw [ih]
    · exact h
    simp only [ne_eq]
    apply right_ne_zero_of_mul h

/--
The leading coefficient of a product of polynomials is equal to
the product of the leading coefficients, provided that this product is nonzero.

See `Polynomial.leadingCoeff_prod` (without the `'`) for a version for integral domains,
where this condition is automatically satisfied.
-/
theorem leadingCoeff_prod' (h : (∏ i ∈ s, (f i).leadingCoeff) ≠ 0) :
    (∏ i ∈ s, f i).leadingCoeff = ∏ i ∈ s, (f i).leadingCoeff := by
  simpa using leadingCoeff_multiset_prod' (s.val.map f) (by simpa using h)

/--
The degree of a product of polynomials is equal to
the sum of the degrees, provided that the product of leading coefficients is nonzero.

See `Polynomial.natDegree_multiset_prod` (without the `'`) for a version for integral domains,
where this condition is automatically satisfied.
-/
theorem natDegree_multiset_prod' (h : (t.map fun f => leadingCoeff f).prod ≠ 0) :
    t.prod.natDegree = (t.map fun f => natDegree f).sum := by
  induction t using Multiset.induction_on with | zero => simp | cons a t ih
  rw [Multiset.map_cons, Multiset.prod_cons] at h ⊢
  rw [Multiset.sum_cons, Polynomial.natDegree_mul', ih]
  · apply right_ne_zero_of_mul h
  · rwa [Polynomial.leadingCoeff_multiset_prod']
    apply right_ne_zero_of_mul h

/--
The degree of a product of polynomials is equal to
the sum of the degrees, provided that the product of leading coefficients is nonzero.

See `Polynomial.natDegree_prod` (without the `'`) for a version for integral domains,
where this condition is automatically satisfied.
-/
theorem natDegree_prod' (h : (∏ i ∈ s, (f i).leadingCoeff) ≠ 0) :
    (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree := by
  simpa using natDegree_multiset_prod' (s.val.map f) (by simpa using h)

theorem natDegree_multiset_prod_of_monic (h : ∀ f ∈ t, Monic f) :
    t.prod.natDegree = (t.map natDegree).sum := by
  nontriviality R
  apply natDegree_multiset_prod'
  simp_all

theorem degree_multiset_prod_of_monic [Nontrivial R] (h : ∀ f ∈ t, Monic f) :
    t.prod.degree = (t.map degree).sum := by
  have : t.prod ≠ 0 := Monic.ne_zero <| by simpa using monic_multiset_prod_of_monic _ _ h
  rw [degree_eq_natDegree this, natDegree_multiset_prod_of_monic _ h, Nat.cast_multiset_sum,
    Multiset.map_map, Function.comp_def,
    Multiset.map_congr rfl (fun f hf => (degree_eq_natDegree (h f hf).ne_zero).symm)]

theorem natDegree_prod_of_monic (h : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree := by
  simpa using natDegree_multiset_prod_of_monic (s.val.map f) (by simpa using h)

theorem degree_prod_of_monic [Nontrivial R] (h : ∀ i ∈ s, (f i).Monic) :
    (∏ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree := by
  simpa using degree_multiset_prod_of_monic (s.val.map f) (by simpa using h)

theorem coeff_multiset_prod_of_natDegree_le (n : ℕ) (hl : ∀ p ∈ t, natDegree p ≤ n) :
    coeff t.prod ((Multiset.card t) * n) = (t.map fun p => coeff p n).prod := by
  induction t using Quotient.inductionOn
  simpa using coeff_list_prod_of_natDegree_le _ _ hl

theorem coeff_prod_of_natDegree_le (f : ι → R[X]) (n : ℕ) (h : ∀ p ∈ s, natDegree (f p) ≤ n) :
    coeff (∏ i ∈ s, f i) (#s * n) = ∏ i ∈ s, coeff (f i) n := by
  obtain ⟨l, hl⟩ := s
  convert! coeff_multiset_prod_of_natDegree_le (l.map f) n ?_
  · simp
  · simp
  · simpa using h

theorem coeff_zero_multiset_prod : t.prod.coeff 0 = (t.map fun f => coeff f 0).prod := by
  induction t using Multiset.induction_on with | zero => simp | cons a t ht
  rw [Multiset.prod_cons, Multiset.map_cons, Multiset.prod_cons, Polynomial.mul_coeff_zero, ht]

theorem coeff_zero_prod : (∏ i ∈ s, f i).coeff 0 = ∏ i ∈ s, (f i).coeff 0 := by
  simpa using coeff_zero_multiset_prod (s.val.map f)

end CommSemiring

section CommRing

variable [CommRing R]

open Monic

-- Eventually this can be generalized with Vieta's formulas
-- plus the connection between roots and factorization.
theorem multiset_prod_X_sub_C_nextCoeff (t : Multiset R) :
    nextCoeff (t.map fun x => X - C x).prod = -t.sum := by
  rw [nextCoeff_multiset_prod]
  · simp only [nextCoeff_X_sub_C]
    exact t.sum_hom (-AddMonoidHom.id R)
  · intros
    apply monic_X_sub_C

theorem prod_X_sub_C_nextCoeff {s : Finset ι} (f : ι → R) :
    nextCoeff (∏ i ∈ s, (X - C (f i))) = -∑ i ∈ s, f i := by
  simpa using multiset_prod_X_sub_C_nextCoeff (s.val.map f)

theorem multiset_prod_X_sub_C_coeff_card_pred (t : Multiset R) (ht : 0 < Multiset.card t) :
    (t.map fun x => X - C x).prod.coeff ((Multiset.card t) - 1) = -t.sum := by
  nontriviality R
  convert multiset_prod_X_sub_C_nextCoeff (by assumption)
  rw [nextCoeff, ite_eq_right]
  swap
  · rw [natDegree_multiset_prod_of_monic]
    swap
    · simp only [Multiset.mem_map]
      rintro - ⟨-, -, rfl⟩
      apply monic_X_sub_C
    simp_rw [Multiset.sum_eq_zero_iff, Multiset.mem_map]
    obtain ⟨x, hx⟩ := card_pos_iff_exists_mem.mp ht
    exact fun h => one_ne_zero <| h 1 ⟨_, ⟨x, hx, rfl⟩, natDegree_X_sub_C _⟩
  congr; rw [natDegree_multiset_prod_of_monic] <;> simp [monic_X_sub_C]

theorem prod_X_sub_C_coeff_card_pred (s : Finset ι) (f : ι → R) (hs : 0 < #s) :
    (∏ i ∈ s, (X - C (f i))).coeff (#s - 1) = -∑ i ∈ s, f i := by
  simpa using multiset_prod_X_sub_C_coeff_card_pred (s.val.map f) (by simpa using hs)

lemma degree_sum_eq_of_linearIndepOn {A : Type*} [CommRing A] [Algebra R A] {f : ι → R[X]}
    {v : ι → A} (h : LinearIndepOn R v s) :
    (∑ i ∈ s, v i • (f i).map (algebraMap R A)).degree = s.sup (fun i ↦ (f i).degree) := by
  apply le_antisymm
  · exact (degree_sum_le s _).trans <| Finset.sup_le fun i hi ↦ (degree_smul_le _ _).trans <|
      degree_map_le.trans <| Finset.le_sup (f := fun i ↦ (f i).degree) hi
  · apply Finset.sup_le
    intro i hi
    by_cases hf : f i = 0
    · simp [hf]
    rw [degree_eq_natDegree hf]
    apply le_degree_of_ne_zero
    rw [finsetSum_coeff]
    conv in (fun _ ↦ _) =>
      ext
      rw [coeff_smul_apply, smul_eq_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    intro H
    exact hf (leadingCoeff_eq_zero.mp (linearIndepOn_finset_iff.mp h _ H i hi))

-- Note: Proof duplicated from the `degree` version, since the statements don't
-- trivially follow from each other.
lemma natDegree_sum_eq_of_linearIndepOn {A : Type*} [CommRing A] [Algebra R A] {f : ι → R[X]}
    {v : ι → A} (h : LinearIndepOn R v s) :
    (∑ i ∈ s, v i • (f i).map (algebraMap R A)).natDegree = s.sup (fun i ↦ (f i).natDegree) := by
  apply le_antisymm
  · exact natDegree_sum_le_of_forall_le _ _ fun i hi ↦ (natDegree_smul_le _ _).trans <|
      natDegree_map_le.trans <| Finset.le_sup (f := fun i ↦ (f i).natDegree) hi
  · apply Finset.sup_le
    intro i hi
    by_cases hf : f i = 0
    · simp [hf]
    apply le_natDegree_of_ne_zero
    rw [finsetSum_coeff]
    conv in (fun _ ↦ _) =>
      ext
      rw [coeff_smul_apply, smul_eq_mul, coeff_map, mul_comm, ← Algebra.smul_def]
    intro H
    exact hf (leadingCoeff_eq_zero.mp (linearIndepOn_finset_iff.mp h _ H i hi))

variable [Nontrivial R]

@[simp]
lemma natDegree_multiset_prod_X_sub_C_eq_card (s : Multiset R) :
    (s.map (X - C ·)).prod.natDegree = Multiset.card s := by
  rw [natDegree_multiset_prod_of_monic, Multiset.map_map]
  · simp
  · exact Multiset.forall_mem_map_iff.2 fun a _ => monic_X_sub_C a

@[simp] lemma natDegree_finsetProd_X_sub_C_eq_card {α} (s : Finset α) (f : α → R) :
    (∏ a ∈ s, (X - C (f a))).natDegree = s.card := by
  rw [Finset.prod, ← (X - C ·).comp_def f, ← Multiset.map_map,
    natDegree_multiset_prod_X_sub_C_eq_card, Multiset.card_map, Finset.card]

end CommRing

section NoZeroDivisors

section Semiring

variable [Semiring R] [NoZeroDivisors R]

/-- The degree of a product of polynomials is equal to
the sum of the degrees, where the degree of the zero polynomial is ⊥.
`[Nontrivial R]` is needed, otherwise for `l = []` we have `⊥` in the LHS and `0` in the RHS.
-/
theorem degree_list_prod [Nontrivial R] (l : List R[X]) : l.prod.degree = (l.map degree).sum :=
  map_list_prod (@degreeMonoidHom R _ _ _) l

end Semiring

section CommSemiring

variable [CommSemiring R] [NoZeroDivisors R] (f : ι → R[X]) (t : Multiset R[X])

/--
The degree of a product of polynomials is equal to
the sum of the degrees.

See `Polynomial.natDegree_prod'` (with a `'`) for a version for commutative semirings,
where additionally, the product of the leading coefficients must be nonzero.
-/
theorem natDegree_prod (h : ∀ i ∈ s, f i ≠ 0) :
    (∏ i ∈ s, f i).natDegree = ∑ i ∈ s, (f i).natDegree := by
  nontriviality R
  apply natDegree_prod'
  rw [prod_ne_zero_iff]
  intro x hx; simp [h x hx]

theorem natDegree_multiset_prod (h : (0 : R[X]) ∉ t) :
    natDegree t.prod = (t.map natDegree).sum := by
  nontriviality R
  rw [natDegree_multiset_prod']
  simp_rw [Ne, Multiset.prod_eq_zero_iff, Multiset.mem_map, leadingCoeff_eq_zero]
  rintro ⟨-, h, rfl⟩
  contradiction

/-- The degree of a product of polynomials is equal to
the sum of the degrees, where the degree of the zero polynomial is ⊥.
-/
theorem degree_multiset_prod [Nontrivial R] : t.prod.degree = (t.map fun f => degree f).sum :=
  map_multiset_prod (@degreeMonoidHom R _ _ _) _

/-- The degree of a product of polynomials is equal to
the sum of the degrees, where the degree of the zero polynomial is ⊥.
-/
theorem degree_prod [Nontrivial R] : (∏ i ∈ s, f i).degree = ∑ i ∈ s, (f i).degree :=
  map_prod (@degreeMonoidHom R _ _ _) _ _

set_option backward.isDefEq.respectTransparency false in
/--
The leading coefficient of a product of polynomials is equal to
the product of the leading coefficients.

See `Polynomial.leadingCoeff_multiset_prod'` (with a `'`) for a version for commutative semirings,
where additionally, the product of the leading coefficients must be nonzero.
-/
theorem leadingCoeff_multiset_prod :
    t.prod.leadingCoeff = (t.map fun f => leadingCoeff f).prod := by
  rw [← leadingCoeffHom_apply, MonoidHom.map_multiset_prod]
  simp

/--
The leading coefficient of a product of polynomials is equal to
the product of the leading coefficients.

See `Polynomial.leadingCoeff_prod'` (with a `'`) for a version for commutative semirings,
where additionally, the product of the leading coefficients must be nonzero.
-/
theorem leadingCoeff_prod : (∏ i ∈ s, f i).leadingCoeff = ∏ i ∈ s, (f i).leadingCoeff := by
  simpa using leadingCoeff_multiset_prod (s.val.map f)

end CommSemiring

end NoZeroDivisors

end Polynomial
