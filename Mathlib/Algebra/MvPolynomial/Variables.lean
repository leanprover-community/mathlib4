/-
Copyright (c) 2017 Johannes Hölzl. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Johannes Hölzl, Johan Commelin, Mario Carneiro
-/
module

public import Mathlib.Algebra.MvPolynomial.Degrees
public import Mathlib.Data.Finsupp.Lex

/-!
# Variables of polynomials

This file establishes many results about the variable sets of a multivariate polynomial.

The _variable set_ of a polynomial $`P \in R[X]` is a `Finset` containing each $`x \in X`
that appears in a monomial in `P`.

## Main declarations

* `MvPolynomial.vars p` : the finset of variables occurring in `p`.
  For example if `p = x⁴y+yz` then `vars p = {x, y, z}`
* `MvPolynomial.mainDegree p`:
  The degree of `p` with respect to its main variable.
  If `max_vars p = ⊥` (i.e., `p` is a constant or zero), the degree is `0`.

## Notation

As in other polynomial files, we typically use the notation:

* `σ τ : Type*` (indexing the variables)

* `R : Type*` `[CommSemiring R]` (the coefficients)

* `s : σ →₀ ℕ`, a function from `σ` to `ℕ` which is zero away from a finite set.
  This will give rise to a monomial in `MvPolynomial σ R` which mathematicians might call `X^s`.

* `r : R`

* `i : σ`, with corresponding monomial `X i`, often denoted `X_i` by mathematicians

* `p : MvPolynomial σ R`
-/

@[expose] public section

noncomputable section

open Set Function Finsupp AddMonoidAlgebra

universe u v w

variable {R : Type u} {S : Type v}

namespace MvPolynomial

variable {σ τ : Type*} {r : R} {e : ℕ} {n m : σ} {s : σ →₀ ℕ}

section CommSemiring

variable [CommSemiring R] {p q : MvPolynomial σ R}

section Vars

/-! ### `vars` -/

/-- `vars p` is the set of variables appearing in the polynomial `p` -/
def vars (p : MvPolynomial σ R) : Finset σ :=
  letI := Classical.decEq σ
  p.degrees.toFinset

theorem vars_def [DecidableEq σ] (p : MvPolynomial σ R) : p.vars = p.degrees.toFinset := by
  unfold vars
  congr!

theorem coe_vars_subset_iff {p : MvPolynomial σ R} {s : Set σ} :
    (p.vars : Set σ) ⊆ s ↔ p ∈ (rename ((↑) : s → σ)).range := by
  classical
  rw [MvPolynomial.vars_def, AlgHom.mem_range]
  constructor
  · intro h
    refine ⟨p.killCompl Subtype.val_injective, ext _ _ fun m => ?_⟩
    by_cases hm : m ∈ Set.range (Finsupp.mapDomain ((↑) : s → σ))
    · obtain ⟨m, rfl⟩ := hm
      rw [coeff_rename_mapDomain _ Subtype.val_injective, coeff_killCompl]
    · suffices hp : p.coeff m = 0 by
        rw [hp]
        apply coeff_rename_eq_zero
        rintro m rfl
        rw [coeff_killCompl, hp]
      rw [mem_range_mapDomain_iff _ Subtype.val_injective, Subtype.range_coe] at hm
      push Not at hm
      obtain ⟨b, hb, hm⟩ := hm
      contrapose! hb
      apply h
      rw [SetLike.mem_coe, Multiset.mem_toFinset, mem_degrees]
      exact ⟨m, hb, Finsupp.mem_support_iff.2 hm⟩
  · rintro ⟨x, rfl⟩
    rw [degrees_rename_of_injective Subtype.val_injective,
      Multiset.coe_toFinset, Set.ofPred_subset, Multiset.forall_mem_map_iff]
    simp

theorem exists_rename_eq_of_vars_subset_range (p : MvPolynomial σ R) (f : τ → σ) (hfi : Injective f)
    (hf : ↑p.vars ⊆ Set.range f) : ∃ q : MvPolynomial τ R, rename f q = p := by
  rw [coe_vars_subset_iff, AlgHom.mem_range] at hf
  obtain ⟨q, hq⟩ := hf
  refine ⟨q.rename (Equiv.ofInjective f hfi).symm, ?_⟩
  rw [rename_rename, Equiv.self_comp_ofInjective_symm, hq]

theorem exists_rename_coe_vars_eq (p : MvPolynomial σ R) :
    ∃ q : MvPolynomial p.vars R, rename (↑) q = p :=
  exists_rename_eq_of_vars_subset_range p _ Subtype.val_injective Subtype.range_coe.superset

theorem vars_rename [DecidableEq τ] (f : σ → τ) (φ : MvPolynomial σ R) :
    (rename f φ).vars ⊆ φ.vars.image f := by
  obtain ⟨p, hp⟩ := exists_rename_coe_vars_eq φ
  rw [← Finset.coe_subset, coe_vars_subset_iff, AlgHom.mem_range]
  refine ⟨p.rename (fun x => ⟨f x, Finset.mem_image.2 ⟨x, x.property, rfl⟩⟩), ?_⟩
  rw [rename_rename, Function.comp_def, ← Function.comp_def f, ← rename_rename, hp]

theorem mem_vars_rename (f : σ → τ) (φ : MvPolynomial σ R) {j : τ} (h : j ∈ (rename f φ).vars) :
    ∃ i : σ, i ∈ φ.vars ∧ f i = j := by
  classical
  simpa only [exists_prop, Finset.mem_image] using vars_rename f φ h

@[simp]
theorem vars_0 : (0 : MvPolynomial σ R).vars = ∅ := by
  classical rw [vars_def, degrees_zero, Multiset.toFinset_zero]

@[simp]
theorem vars_monomial (h : r ≠ 0) : (monomial s r).vars = s.support := by
  classical rw [vars_def, degrees_monomial_eq _ _ h, Finsupp.toFinset_toMultiset]

theorem vars_monomial_subset : (monomial s r).vars ⊆ s.support := by
  obtain h | h := eq_or_ne r 0 <;> simp [h]

@[simp]
theorem vars_C : (C r : MvPolynomial σ R).vars = ∅ := by
  classical rw [vars_def, degrees_C, Multiset.toFinset_zero]

@[simp]
theorem vars_X [Nontrivial R] : (X n : MvPolynomial σ R).vars = {n} := by
  rw [X, vars_monomial one_ne_zero, Finsupp.support_single _ Nat.one_ne_zero]

theorem vars_X_subset : (X n : MvPolynomial σ R).vars ⊆ {n} := by
  grw [X, vars_monomial_subset, Finsupp.support_single _ Nat.one_ne_zero]

theorem mem_vars_iff_mem_support (i : σ) : i ∈ p.vars ↔ ∃ d ∈ p.support, i ∈ d.support := by
  classical simp only [vars_def, Multiset.mem_toFinset, mem_degrees, mem_support_iff]

theorem mem_vars_iff_degreeOf_ne_zero {i : σ} : i ∈ p.vars ↔ p.degreeOf i ≠ 0 := by
  classical simp [degreeOf, vars_def]

theorem mem_support_notMem_vars_zero {f : MvPolynomial σ R} {x : σ →₀ ℕ} (H : x ∈ f.support)
    {v : σ} (h : v ∉ vars f) : x v = 0 := by
  contrapose! h
  exact (mem_vars_iff_mem_support v).mpr ⟨x, H, Finsupp.mem_support_iff.mpr h⟩

theorem support_subset_vars_of_mem_support {s : σ →₀ ℕ} (h : s ∈ p.support) :
    s.support ⊆ p.vars := fun i hi ↦ by
  contrapose hi
  simp [mem_support_notMem_vars_zero h hi]

theorem vars_eq_empty_iff_eq_C : p.vars = ∅ ↔ p = C (p.coeff 0) := by
  refine ⟨fun h ↦ ?_, fun h ↦ by rw [h]; simp⟩
  rw [← totalDegree_eq_zero_iff_eq_C]
  suffices p.degrees.card = 0 by grind [totalDegree_le_degrees_card p]
  classical rw [vars_def, Multiset.toFinset_eq_empty] at h
  simp_all

theorem vars_add_subset [DecidableEq σ] (p q : MvPolynomial σ R) :
    (p + q).vars ⊆ p.vars ∪ q.vars := by
  intro x hx
  simp only [vars_def, Finset.mem_union, Multiset.mem_toFinset] at hx ⊢
  simpa using Multiset.mem_of_le degrees_add_le hx

theorem vars_add_of_disjoint [DecidableEq σ] (h : Disjoint p.vars q.vars) :
    (p + q).vars = p.vars ∪ q.vars := by
  refine (vars_add_subset p q).antisymm fun x hx => ?_
  simp only [vars_def, Multiset.disjoint_toFinset] at h hx ⊢
  rwa [degrees_add_of_disjoint h, Multiset.toFinset_union]

section Mul

theorem vars_mul [DecidableEq σ] (φ ψ : MvPolynomial σ R) : (φ * ψ).vars ⊆ φ.vars ∪ ψ.vars := by
  simp_rw [vars_def, ← Multiset.toFinset_add, Multiset.toFinset_subset]
  exact Multiset.subset_of_le degrees_mul_le

@[simp]
theorem vars_one : (1 : MvPolynomial σ R).vars = ∅ :=
  vars_C

theorem vars_pow (φ : MvPolynomial σ R) (n : ℕ) : (φ ^ n).vars ⊆ φ.vars := by
  classical
  induction n with
  | zero => simp
  | succ n ih =>
    rw [pow_succ']
    apply Finset.Subset.trans (vars_mul _ _)
    exact Finset.union_subset (Finset.Subset.refl _) ih

/-- The variables of the product of a family of polynomials
are a subset of the union of the sets of variables of each polynomial.
-/
theorem vars_prod {ι : Type*} [DecidableEq σ] {s : Finset ι} (f : ι → MvPolynomial σ R) :
    (∏ i ∈ s, f i).vars ⊆ s.biUnion fun i => (f i).vars := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert _ _ hs hsub =>
    simp only [hs, Finset.biUnion_insert, Finset.prod_insert, not_false_iff]
    apply Finset.Subset.trans (vars_mul _ _)
    exact Finset.union_subset_union (Finset.Subset.refl _) hsub

section IsDomain

variable {A : Type*} [CommRing A] [NoZeroDivisors A]

theorem vars_C_mul (a : A) (ha : a ≠ 0) (φ : MvPolynomial σ A) :
    (C a * φ : MvPolynomial σ A).vars = φ.vars := by
  ext1 i
  simp only [mem_vars_iff_mem_support, mem_support_iff]
  apply exists_congr
  intro d
  rw [coeff_C_mul, mul_ne_zero_iff, eq_true ha, true_and]

end IsDomain

end Mul

section Sum

variable {ι : Type*} (t : Finset ι) (φ : ι → MvPolynomial σ R)

theorem vars_sum_subset [DecidableEq σ] :
    (∑ i ∈ t, φ i).vars ⊆ Finset.biUnion t fun i => (φ i).vars := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ has hsum =>
    rw [Finset.biUnion_insert, Finset.sum_insert has]
    refine Finset.Subset.trans
      (vars_add_subset _ _) (Finset.union_subset_union (Finset.Subset.refl _) ?_)
    assumption

theorem vars_sum_of_disjoint [DecidableEq σ] (h : Pairwise (Disjoint on fun i => (φ i).vars)) :
    (∑ i ∈ t, φ i).vars = Finset.biUnion t fun i => (φ i).vars := by
  classical
  induction t using Finset.induction_on with
  | empty => simp
  | insert _ _ has hsum =>
    rw [Finset.biUnion_insert, Finset.sum_insert has, vars_add_of_disjoint, hsum]
    grind [Pairwise]

end Sum

section Map

variable [CommSemiring S] (f : R →+* S)
variable (p)

theorem vars_map : (map f p).vars ⊆ p.vars := by
  classical simp [vars_def, Multiset.subset_of_le degrees_map_le]

variable {f}

theorem vars_map_of_injective (hf : Injective f) : (map f p).vars = p.vars := by
  simp [vars, degrees_map_of_injective _ hf]

theorem vars_monomial_single (i : σ) {e : ℕ} {r : R} (he : e ≠ 0) (hr : r ≠ 0) :
    (monomial (Finsupp.single i e) r).vars = {i} := by
  rw [vars_monomial hr, Finsupp.support_single _ he]

theorem vars_eq_support_biUnion_support [DecidableEq σ] :
    p.vars = p.support.biUnion Finsupp.support := by
  ext i
  rw [mem_vars_iff_mem_support, Finset.mem_biUnion]

end Map

end Vars

section EvalVars

/-! ### `vars` and `eval` -/

variable [CommSemiring S]

theorem eval₂Hom_congr' {f₁ f₂ : R →+* S} {g₁ g₂ : σ → S} {p₁ p₂ : MvPolynomial σ R} :
    f₁ = f₂ →
      (∀ i, i ∈ p₁.vars → i ∈ p₂.vars → g₁ i = g₂ i) →
        p₁ = p₂ → eval₂Hom f₁ g₁ p₁ = eval₂Hom f₂ g₂ p₂ := by
  rintro rfl h rfl
  obtain ⟨p, hp⟩ := exists_rename_coe_vars_eq p₁
  rw [← hp, eval₂Hom_rename, eval₂Hom_rename]
  congrm eval₂Hom f₁ (fun x : p₁.vars => $(h x.val x.property x.property)) p

theorem eval₂Hom_eq_constantCoeff_of_vars (f : R →+* S) {g : σ → S} {p : MvPolynomial σ R}
    (hp : ∀ i ∈ p.vars, g i = 0) : eval₂Hom f g p = f (constantCoeff p) := by
  rw [← eval₂Hom_zero_apply]
  apply eval₂Hom_congr' <;> simp +contextual [hp]

theorem aeval_eq_constantCoeff_of_vars [Algebra R S] {g : σ → S} {p : MvPolynomial σ R}
    (hp : ∀ i ∈ p.vars, g i = 0) : aeval g p = algebraMap _ _ (constantCoeff p) :=
  eval₂Hom_eq_constantCoeff_of_vars _ hp

/-- If `f₁` and `f₂` are ring homs out of the polynomial ring and `p₁` and `p₂` are polynomials,
  then `f₁ p₁ = f₂ p₂` if `p₁ = p₂` and `f₁` and `f₂` are equal on `R` and on the variables
  of `p₁`. -/
theorem hom_congr_vars {f₁ f₂ : MvPolynomial σ R →+* S} {p₁ p₂ : MvPolynomial σ R}
    (hC : f₁.comp C = f₂.comp C) (hv : ∀ i, i ∈ p₁.vars → i ∈ p₂.vars → f₁ (X i) = f₂ (X i))
    (hp : p₁ = p₂) : f₁ p₁ = f₂ p₂ :=
  calc
    f₁ p₁ = eval₂Hom (f₁.comp C) (f₁ ∘ X) p₁ := RingHom.congr_fun (by ext <;> simp) _
    _ = eval₂Hom (f₂.comp C) (f₂ ∘ X) p₂ := eval₂Hom_congr' hC hv hp
    _ = f₂ p₂ := RingHom.congr_fun (by ext <;> simp) _

lemma aeval_ite_mem_eq (q : MvPolynomial σ R) (s : Set σ) [DecidablePred (· ∈ s)]
    [DecidablePred (fun (x : σ →₀ ℕ) ↦ (x.support : Set σ) ⊆ s)] :
    MvPolynomial.aeval (fun i ↦ if i ∈ s then .X i else 0) q =
      ∑ x ∈ q.support, if (x.support : Set σ) ⊆ s then monomial x (coeff q x) else 0 := by
  rw [MvPolynomial.as_sum q, MvPolynomial.aeval_sum]
  refine Finset.sum_congr (by simp) fun u hu ↦ ?_
  split_ifs with hh
  · rw [aeval_monomial, monomial_eq]
    simp only [algebraMap_eq, support_sum_monomial_coeff]
    congr 1
    exact Finsupp.prod_congr (fun _ _ ↦ by grind)
  · rw [aeval_monomial]
    obtain ⟨y, hy₁, hy₂⟩ := not_subset.mp hh
    refine mul_eq_zero_of_right _ <| Finset.prod_eq_zero hy₁ ?_
    simp [Finsupp.mem_support_iff.mp hy₁, hy₂]

lemma aeval_ite_mem_eq_self (q : MvPolynomial σ R) {s : Set σ} (hs : (q.vars : Set σ) ⊆ s)
    [∀ i, Decidable (i ∈ s)] :
    MvPolynomial.aeval (fun i ↦ if i ∈ s then .X i else 0) q = q := by
  classical
  rw [aeval_ite_mem_eq]
  conv_rhs => rw [MvPolynomial.as_sum q]
  exact Finset.sum_congr rfl (by grind [mem_vars_iff_mem_support])

end EvalVars

section Lex

variable [LinearOrder σ]

lemma leadingCoeff_toLex : p.leadingCoeff toLex = p.coeff (ofLex <| p.supDegree toLex) := by
  rw [leadingCoeff]
  apply congr_arg p.coeff
  apply toLex.injective
  rw [Function.rightInverse_invFun toLex.surjective, toLex_ofLex]

lemma supDegree_toLex_C (r : R) : supDegree toLex (C (σ := σ) r) = 0 := by
  classical
    exact (supDegree_single _ r).trans (ite_eq_iff'.mpr ⟨fun _ => rfl, fun _ => rfl⟩)

lemma leadingCoeff_toLex_C (r : R) : leadingCoeff toLex (C (σ := σ) r) = r :=
  leadingCoeff_single toLex.injective _ r

end Lex

section MainDegree

variable [LinearOrder σ] {i j c : σ}

/-- The "main degree" of `p`: the degree of `p` with respect to its max variable.
If `p.vars.max = ⊥` (i.e., `p` is a constant), the degree is 0. -/
noncomputable def mainDegree (p : MvPolynomial σ R) : ℕ :=
  match p.vars.max with
  | ⊥ => 0
  | Option.some c => p.degreeOf c

theorem mainDegree_of_max_vars_isSome (h : p.vars.max = c) : p.mainDegree = p.degreeOf c := by
  rw [mainDegree, h]

theorem mainDegree_eq_zero_iff : p.mainDegree = 0 ↔ p.vars.max = ⊥ where
  mp h :=
    match hc : p.vars.max with
    | ⊥ => rfl
    | Option.some c => by
      absurd Finset.mem_of_max hc
      rw [mainDegree_of_max_vars_isSome hc, degreeOf] at h
      simpa only [vars_def, Multiset.mem_toFinset, Multiset.count_eq_zero] using h
  mpr h := by rw [mainDegree, h]

theorem mainDegree_eq_zero_iff_eq_C : p.mainDegree = 0 ↔ p = C (p.coeff 0) := by
  rw [mainDegree_eq_zero_iff, Finset.max_eq_bot, vars_eq_empty_iff_eq_C]

theorem degreeOf_max_vars_ne_zero (h : p.vars.max = c) : p.degreeOf c ≠ 0 := by
  simp [← mainDegree_of_max_vars_isSome h, mainDegree_eq_zero_iff, h]

theorem max_vars_mem_degrees (h : p.vars.max = c) : c ∈ p.degrees := by
  rw [← Multiset.count_ne_zero, ← degreeOf_def]
  exact degreeOf_max_vars_ne_zero h

@[simp] theorem mainDegree_zero : (0 : MvPolynomial σ R).mainDegree = 0 := rfl

theorem mainDegree_monomial {s : σ →₀ ℕ} {r : R} (hr : r ≠ 0)
    (hs : s.support.max = c) : (monomial s r).mainDegree = s c := by
  have :((monomial s) r).vars.max = c := by rw [vars_monomial hr, hs]
  rw [mainDegree_of_max_vars_isSome this]
  exact degreeOf_monomial_eq s c hr

@[simp] theorem mainDegree_C (r : R) : (C r : MvPolynomial σ R).mainDegree = 0 :=
  mainDegree_eq_zero_iff.mpr <| congrArg _ (vars_C)

@[simp] theorem mainDegree_X_pow [Nontrivial R] (i : σ) (k : ℕ) :
    ((X i : MvPolynomial σ R) ^ k).mainDegree = k := by
  by_cases hk : k = 0
  · rw [hk, pow_zero]
    exact mainDegree_C 1
  have : (Finsupp.single i k).support.max = i := by rw [Finsupp.support_single i hk]; rfl
  rw [X_pow_eq_monomial, mainDegree_monomial one_ne_zero this, Finsupp.single_eq_same]

@[simp] theorem mainDegree_X [Nontrivial R] (i : σ) : (X i : MvPolynomial σ R).mainDegree = 1 := by
  rw [← pow_one (X i : MvPolynomial σ R), mainDegree_X_pow]

end MainDegree

end CommSemiring

end MvPolynomial
