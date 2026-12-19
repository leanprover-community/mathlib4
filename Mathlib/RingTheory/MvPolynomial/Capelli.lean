/-
Copyright (c) 2026 Nate Nichols. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: Nate Nichols
-/
module

public import Mathlib.Algebra.MvPolynomial.PDeriv
public import Mathlib.GroupTheory.Perm.Fin
public import Mathlib.RingTheory.Derivation.Lie

import Mathlib.Tactic.Ring

/-!
# Polarization operators and the Capelli identity

For polynomials in variables indexed by `ι × κ` (representing a family of vectors in `R^κ`
indexed by `ι`), this file defines the polarization derivations

`MvPolynomial.polarization a b = ∑ i : κ, X (a, i) • pderiv (b, i)`

and proves the classical Capelli identity over an arbitrary commutative ring `R`.

## Main definitions

* `MvPolynomial.polarization a b`: the polarization derivation sending `X (b, i)` to `X (a, i)`
  and annihilating all other variables.
* `MvPolynomial.pderivProd b i`: composition of partial derivatives along tuples `b` and `i`.
* `MvPolynomial.pderivDet b i`: antisymmetrized determinant of partial derivatives
  `∑ σ, sign σ • pderivProd b (i ∘ σ)`.
* `MvPolynomial.capelliNormal a b`: the normal-ordered differential operator
  `∑ i, (∏ p, X (a p, i p)) * pderivDet b i`.
* `MvPolynomial.capelliOp a b`: the column-determinant Capelli operator defined recursively by
  Laplace expansion along column `0`, corresponding to
  `cdet (polarization (a p) (b q) + (s - 1 - q) * δ_{a p, b q})`.

## Main results

* `MvPolynomial.lie_polarization`: the polarization derivations satisfy the `gl` commutation
  relations `[E_{ab}, E_{cd}] = δ_{bc} E_{ad} - δ_{da} E_{cb}`.
* `MvPolynomial.capelliOp_eq_normal`: the **Capelli identity** — for any injective row tuple `a`
  and any column tuple `b`, `capelliOp a b = capelliNormal a b`.
* `MvPolynomial.capelliNormal_eq_zero` and `MvPolynomial.capelliOp_eq_zero_of_card_lt`: both
  operators vanish identically whenever `Fintype.card κ < s`.
-/

public section

noncomputable section

namespace MvPolynomial

open scoped BigOperators

section Polarization

variable {R ι κ : Type*} [CommRing R] [Fintype κ]

/-- The polarization derivation `∑ i : κ, X (a, i) • ∂_{(b, i)}`, replacing coordinates of
index `b` by those of index `a` via the Leibniz rule. -/
def polarization (a b : ι) :
    Derivation R (MvPolynomial (ι × κ) R) (MvPolynomial (ι × κ) R) :=
  ∑ i : κ, (X (a, i) : MvPolynomial (ι × κ) R) • pderiv (b, i)

lemma polarization_apply (a b : ι) (f : MvPolynomial (ι × κ) R) :
    polarization a b f = ∑ i : κ, X (a, i) * pderiv (b, i) f := by
  simp [polarization]

@[simp]
lemma polarization_X [DecidableEq ι] (a b c : ι) (j : κ) :
    polarization (R := R) a b (X (c, j)) = if c = b then X (a, j) else 0 := by
  classical
  rw [polarization_apply]
  by_cases h : c = b
  · subst h
    simp [pderiv_X, Pi.single_apply]
  · simp [pderiv_X, h]

/-- The polarization derivations satisfy the `𝔤𝔩` commutation relations. -/
theorem lie_polarization [DecidableEq ι] (a b c d : ι) :
    ⁅polarization (R := R) (κ := κ) a b, polarization (R := R) (κ := κ) c d⁆ =
      (if b = c then polarization a d else 0) - (if d = a then polarization c b else 0) := by
  refine Derivation.ext_of_adjoin_eq_top (Set.range (X : ι × κ → MvPolynomial (ι × κ) R))
    adjoin_range_X ?_
  rintro _ ⟨⟨e, j⟩, rfl⟩
  have hL1 : polarization (R := R) (κ := κ) a b (polarization c d (X (e, j))) =
      if e = d ∧ c = b then X (a, j) else 0 := by
    rw [polarization_X]
    by_cases h1 : e = d <;> by_cases h2 : c = b <;> simp [h1, h2]
  have hL2 : polarization (R := R) (κ := κ) c d (polarization a b (X (e, j))) =
      if e = b ∧ a = d then X (c, j) else 0 := by
    rw [polarization_X]
    by_cases h1 : e = b <;> by_cases h2 : a = d <;> simp [h1, h2]
  simp only [Derivation.commutator_apply, sub_apply, hL1, hL2]
  by_cases hbc : b = c <;> by_cases hda : d = a
  · simp [hbc, hda, polarization_X]
  · simp [hbc, hda, Ne.symm hda, polarization_X]
  · simp [hbc, Ne.symm hbc, hda, polarization_X]
  · simp [hbc, Ne.symm hbc, hda, Ne.symm hda]

/-- Diagonal polarization derivations commute with off-diagonal ones disjoint from their index. -/
lemma polarization_comm_diag {a b c : ι} (hca : c ≠ a) (hcb : c ≠ b)
    (f : MvPolynomial (ι × κ) R) :
    polarization c c (polarization a b f) = polarization a b (polarization c c f) := by
  classical
  have h := Derivation.congr_fun (lie_polarization (R := R) (κ := κ) c c a b) f
  simp only [hca, hcb.symm, ↓reduceIte, sub_self, zero_apply,
    Derivation.commutator_apply] at h
  exact sub_eq_zero.mp h

end Polarization

section PDerivDet

variable {R ι κ : Type*} [CommRing R]

/-- Composition of partial derivatives `∂_{(b 0, i 0)} ∘ ⋯ ∘ ∂_{(b (s-1), i (s-1))}`. -/
def pderivProd :
    ∀ {s : ℕ}, (Fin s → ι) → (Fin s → κ) → Module.End R (MvPolynomial (ι × κ) R)
  | 0, _, _ => LinearMap.id
  | _ + 1, b, i =>
      (pderiv (b 0, i 0)).toLinearMap.comp (pderivProd (b ∘ Fin.succ) (i ∘ Fin.succ))

lemma pderivProd_pull {s : ℕ} (b : Fin (s + 1) → ι) (i : Fin (s + 1) → κ)
    (r : Fin (s + 1)) :
    pderivProd (R := R) b i =
      (pderiv (b r, i r)).toLinearMap.comp
        (pderivProd (R := R) (b ∘ r.succAbove) (i ∘ r.succAbove)) := by
  induction s with
  | zero =>
    fin_cases r; rfl
  | succ s ih =>
    cases r using Fin.cases with
    | zero => rfl
    | succ r =>
      apply LinearMap.ext; intro g
      have h1 := LinearMap.congr_fun (ih (b ∘ Fin.succ) (i ∘ Fin.succ) r) g
      have hcons : (r.succ.succAbove : Fin (s + 1) → Fin (s + 2)) =
          Fin.cons 0 (Fin.succ ∘ r.succAbove) := by
        funext p; cases p using Fin.cases with
        | zero => simp
        | succ p => simp [Fin.succ_succAbove_succ]
      have hL : pderivProd (R := R) b i g =
          pderiv (b 0, i 0) (pderivProd (R := R) (b ∘ Fin.succ) (i ∘ Fin.succ) g) := rfl
      have hR : pderivProd (R := R) (b ∘ r.succ.succAbove) (i ∘ r.succ.succAbove) g =
          pderiv (b 0, i 0)
            (pderivProd (R := R) (b ∘ Fin.succ ∘ r.succAbove)
              (i ∘ Fin.succ ∘ r.succAbove) g) := by
        rw [hcons]; rfl
      change pderivProd (R := R) b i g =
        pderiv (b r.succ, i r.succ)
          (pderivProd (R := R) (b ∘ r.succ.succAbove) (i ∘ r.succ.succAbove) g)
      rw [hL, hR]
      change (pderivProd (R := R) (b ∘ Fin.succ) (i ∘ Fin.succ)) g =
        pderiv (b r.succ, i r.succ)
          ((pderivProd (R := R) (b ∘ Fin.succ ∘ r.succAbove)
            (i ∘ Fin.succ ∘ r.succAbove)) g) at h1
      rw [h1, pderiv_comm]

lemma pderivProd_perm {s : ℕ} (b : Fin s → ι) (i : Fin s → κ) (σ : Equiv.Perm (Fin s)) :
    pderivProd (R := R) (b ∘ σ) (i ∘ σ) = pderivProd (R := R) b i := by
  induction s with
  | zero => simp [pderivProd]
  | succ s ih =>
    cases s with
    | zero =>
      have : σ = 1 := Equiv.ext fun x ↦ by fin_cases x; exact Fin.eq_zero _
      simp [this]
    | succ s =>
      let r := σ 0
      rw [pderivProd_pull (R := R) b i r]
      let p := Equiv.Perm.decomposeFin' σ
      have hσ := Equiv.Perm.decomposeFin'.symm_apply_apply σ
      have hr : p.1 = r := by
        have h := congrArg (fun ρ : Equiv.Perm (Fin (s + 2)) ↦ ρ 0) hσ
        change Equiv.Perm.decomposeFin'Symm p.1 p.2 0 = σ 0 at h
        rwa [Equiv.Perm.decomposeFin'Symm_zero] at h
      have hsucc : ∀ q : Fin (s + 1), σ q.succ = r.succAbove (p.2 q) := fun q ↦ by
        have := congrArg (fun ρ : Equiv.Perm (Fin (s + 2)) ↦ ρ q.succ) hσ
        rw [Equiv.Perm.decomposeFin'_symm, Equiv.Perm.decomposeFin'Symm_succ, hr] at this
        exact this.symm
      have e1 : (b ∘ σ) ∘ Fin.succ = (b ∘ r.succAbove) ∘ p.2 :=
        funext fun q ↦ by simp [hsucc q]
      have e2 : (i ∘ σ) ∘ Fin.succ = (i ∘ r.succAbove) ∘ p.2 :=
        funext fun q ↦ by simp [hsucc q]
      change (pderiv (b r, i r)).toLinearMap.comp
          (pderivProd (R := R) ((b ∘ σ) ∘ Fin.succ) ((i ∘ σ) ∘ Fin.succ)) = _
      rw [e1, e2, ih (b ∘ r.succAbove) (i ∘ r.succAbove) p.2]

/-- Antisymmetrized determinant of partial derivatives: `det (∂_{(b q, i p)})`. -/
def pderivDet {s : ℕ} (b : Fin s → ι) (i : Fin s → κ) :
    Module.End R (MvPolynomial (ι × κ) R) :=
  ∑ σ : Equiv.Perm (Fin s), (Equiv.Perm.sign σ : ℤ) • pderivProd (R := R) b (i ∘ σ)

lemma pderivDet_perm {s : ℕ} (b : Fin s → ι) (i : Fin s → κ) (τ : Equiv.Perm (Fin s)) :
    pderivDet (R := R) b (i ∘ τ) = (Equiv.Perm.sign τ : ℤ) • pderivDet (R := R) b i := by
  unfold pderivDet
  rw [Finset.smul_sum]
  refine Fintype.sum_equiv (Equiv.mulLeft τ) _ _ fun σ ↦ ?_
  simp only [Equiv.coe_mulLeft, smul_smul, Equiv.Perm.sign_mul]
  have h1 : (i ∘ τ) ∘ σ = i ∘ (τ * σ) := rfl
  rw [h1]
  congr 1
  have hs : (Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign τ : ℤ) = 1 :=
    congrArg Units.val (Int.units_mul_self (Equiv.Perm.sign τ))
  change (Equiv.Perm.sign σ : ℤ) =
    (Equiv.Perm.sign τ : ℤ) * ((Equiv.Perm.sign τ : ℤ) * (Equiv.Perm.sign σ : ℤ))
  rw [← mul_assoc, hs, one_mul]

/-- Laplace expansion along column `0`, pulling `∂_{(b 0, i r)}` to the left. -/
lemma pderivDet_succ {s : ℕ} (b : Fin (s + 1) → ι) (i : Fin (s + 1) → κ) :
    pderivDet (R := R) b i =
      ∑ r : Fin (s + 1), ((-1 : R) ^ (r : ℕ)) •
        (pderiv (b 0, i r)).toLinearMap.comp
          (pderivDet (R := R) (b ∘ Fin.succ) (i ∘ r.succAbove)) := by
  cases s with
  | zero =>
    apply LinearMap.ext; intro f
    simp [pderivDet, pderivProd]
  | succ s =>
    unfold pderivDet
    have hsplit :
        ∑ σ : Equiv.Perm (Fin (s + 2)),
          (Equiv.Perm.sign σ : ℤ) • pderivProd (R := R) b (i ∘ σ) =
        ∑ r : Fin (s + 2), ∑ τ : Equiv.Perm (Fin (s + 1)),
          (Equiv.Perm.sign (Equiv.Perm.decomposeFin'Symm r τ) : ℤ) •
            pderivProd (R := R) b (i ∘ Equiv.Perm.decomposeFin'Symm r τ) := by
      rw [← Fintype.sum_prod_type']
      exact (Fintype.sum_equiv Equiv.Perm.decomposeFin'.symm _ _ fun _ ↦ rfl).symm
    rw [hsplit]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    apply LinearMap.ext; intro f
    simp only [LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      map_sum, map_zsmul, Finset.smul_sum]
    refine Finset.sum_congr rfl fun τ _ ↦ ?_
    rw [Equiv.Perm.sign_decomposeFin'Symm]
    have h0 : Equiv.Perm.decomposeFin'Symm r τ 0 = r := Equiv.Perm.decomposeFin'Symm_zero r τ
    have hs : (i ∘ Equiv.Perm.decomposeFin'Symm r τ) ∘ Fin.succ = (i ∘ r.succAbove) ∘ τ :=
      funext fun p ↦ congrArg i (Equiv.Perm.decomposeFin'Symm_succ r τ p)
    change (((-1 : ℤˣ) ^ (r : ℕ) * Equiv.Perm.sign τ : ℤˣ) : ℤ) •
        pderiv (b 0, i (Equiv.Perm.decomposeFin'Symm r τ 0))
          (pderivProd (R := R) (b ∘ Fin.succ)
            ((i ∘ Equiv.Perm.decomposeFin'Symm r τ) ∘ Fin.succ) f) = _
    rw [h0, hs, ← Int.cast_smul_eq_zsmul R, ← Int.cast_smul_eq_zsmul R,
      Algebra.smul_def, Algebra.smul_def, Algebra.smul_def]
    simp only [Units.val_mul, Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one,
      Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_one, map_mul, map_pow, map_neg, map_one]
    exact mul_assoc _ _ _

/-- If two entries of `i` coincide, then `pderivDet b i = 0` (even in characteristic `2`). -/
lemma pderivDet_eq_zero_of_eq {s : ℕ} (b : Fin s → ι) (i : Fin s → κ)
    {p q : Fin s} (hpq : p ≠ q) (hi : i p = i q) :
    pderivDet (R := R) b i = 0 := by
  have hcomp : ∀ σ : Equiv.Perm (Fin s), i ∘ (Equiv.swap p q * σ) = i ∘ σ := by
    intro σ; funext r
    change i (Equiv.swap p q (σ r)) = i (σ r)
    by_cases h1 : σ r = p
    · simp [h1, hi]
    · by_cases h2 : σ r = q
      · simp [h2, hi]
      · rw [Equiv.swap_apply_of_ne_of_ne h1 h2]
  unfold pderivDet
  let S₁ := Finset.univ.filter (fun σ : Equiv.Perm (Fin s) ↦ σ.symm p < σ.symm q)
  let S₂ := Finset.univ.filter (fun σ : Equiv.Perm (Fin s) ↦ σ.symm q < σ.symm p)
  have hdisj : Disjoint S₁ S₂ := by
    rw [Finset.disjoint_filter]
    intro σ _ h1 h2; exact lt_asymm h1 h2
  have hunion : S₁ ∪ S₂ = Finset.univ := by
    ext σ
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂, iff_true]
    exact lt_or_gt_of_ne (fun h ↦ hpq (σ.symm.injective h))
  rw [← hunion, Finset.sum_union hdisj]
  have hneg : ∑ σ ∈ S₂, (Equiv.Perm.sign σ : ℤ) • pderivProd (R := R) b (i ∘ σ) =
      -(∑ σ ∈ S₁, (Equiv.Perm.sign σ : ℤ) • pderivProd (R := R) b (i ∘ σ)) := by
    rw [← Finset.sum_neg_distrib]
    refine (Finset.sum_bij (fun σ _ ↦ Equiv.swap p q * σ) ?_ ?_ ?_ ?_).symm
    · intro σ hσ
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hσ ⊢
      simpa [Equiv.Perm.mul_def] using hσ
    · intro _ _ _ _ h; exact mul_left_cancel h
    · intro σ hσ
      refine ⟨Equiv.swap p q * σ, ?_, by simp [← mul_assoc]⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, S₁, S₂] at hσ ⊢
      simpa [Equiv.Perm.mul_def] using hσ
    · intro σ _
      rw [hcomp σ, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hpq]
      simp [neg_smul]
  rw [hneg, add_neg_cancel]

end PDerivDet

section Capelli

variable {R ι κ : Type*} [CommRing R] [Fintype κ]

/-- Normal-ordered Capelli operator `∑ i, (∏ p, X (a p, i p)) * pderivDet b i`. -/
def capelliNormal {s : ℕ} (a b : Fin s → ι) : Module.End R (MvPolynomial (ι × κ) R) :=
  ∑ i : Fin s → κ,
    (Algebra.lmul R (MvPolynomial (ι × κ) R) (∏ p : Fin s, X (a p, i p))).comp
      (pderivDet (R := R) b i)

/-- When `Fintype.card κ < s`, every term of `capelliNormal` has a repeated index, so it
vanishes identically. -/
theorem capelliNormal_eq_zero {s : ℕ} (hs : Fintype.card κ < s) (a b : Fin s → ι) :
    capelliNormal (R := R) (κ := κ) a b = 0 := by
  unfold capelliNormal
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  have hnotinj : ¬ Function.Injective i := fun hi ↦ by
    have := Fintype.card_le_of_injective i hi
    simp only [Fintype.card_fin] at this
    omega
  rw [Function.not_injective_iff] at hnotinj
  obtain ⟨p, q, hpq, hne⟩ := hnotinj
  rw [pderivDet_eq_zero_of_eq (R := R) b i hne hpq]
  simp

/-- Column-determinant Capelli operator, defined recursively by Laplace expansion along column `0`.
It represents the column determinant of the matrix with `(p, q)`-entry
`polarization (a p) (b q) + (s - 1 - q) * δ_{a p, b q}`. -/
def capelliOp [DecidableEq ι] :
    ∀ {s : ℕ}, (Fin s → ι) → (Fin s → ι) → Module.End R (MvPolynomial (ι × κ) R)
  | 0, _, _ => LinearMap.id
  | s + 1, a, b =>
      ∑ r : Fin (s + 1), ((-1 : R) ^ (r : ℕ)) •
        ((polarization (a r) (b 0)).toLinearMap +
          if a r = b 0 then (s : R) • LinearMap.id else 0).comp
          (capelliOp (a ∘ r.succAbove) (b ∘ Fin.succ))

omit [Fintype κ] in
private lemma pderiv_fin_prod [DecidableEq ι] [DecidableEq κ] {s : ℕ} (c : ι) (k : κ)
    (a : Fin s → ι) (i : Fin s → κ) :
    pderiv (c, k) (∏ p : Fin s, (X (a p, i p) : MvPolynomial (ι × κ) R)) =
      ∑ t : Fin s, if a t = c ∧ i t = k then
        ∏ p ∈ Finset.univ.erase t, (X (a p, i p) : MvPolynomial (ι × κ) R) else 0 := by
  have hgen : ∀ (S : Finset (Fin s)),
      pderiv (c, k) (∏ p ∈ S, (X (a p, i p) : MvPolynomial (ι × κ) R)) =
        ∑ t ∈ S, (∏ p ∈ S.erase t, (X (a p, i p) : MvPolynomial (ι × κ) R)) *
          pderiv (c, k) (X (a t, i t) : MvPolynomial (ι × κ) R) := by
    intro S
    induction S using Finset.induction_on with
    | empty => simp
    | insert x S hx ihS =>
      rw [Finset.prod_insert hx, pderiv_mul, Finset.sum_insert hx, Finset.erase_insert hx, ihS,
        Finset.mul_sum]
      congr 1
      · ring
      · refine Finset.sum_congr rfl fun t ht ↦ ?_
        have htx : t ≠ x := fun h ↦ hx (h ▸ ht)
        rw [Finset.erase_insert_of_ne htx.symm, Finset.prod_insert (by simp [hx])]
        ring
  rw [hgen Finset.univ]
  refine Finset.sum_congr rfl fun t _ ↦ ?_
  rw [pderiv_X, Pi.single_apply]
  by_cases h : a t = c ∧ i t = k
  · simp [h]
  · have hne : (a t, i t) ≠ (c, k) :=
      fun he ↦ h ⟨congrArg Prod.fst he, congrArg Prod.snd he⟩
    simp [h, hne]

private lemma sign_predAbove_perm {s : ℕ} (r t : Fin (s + 1)) (hrt : r ≠ t) :
    ∃ τ : Equiv.Perm (Fin s),
      (Equiv.Perm.sign τ : ℤ) = -(-1 : ℤ) ^ ((r : ℕ) + (t : ℕ)) ∧
      (∀ q : Fin s,
        (if r.succAbove q = t then r else r.succAbove q) = t.succAbove (τ q)) := by
  have hmem : ∀ q : Fin s, ∃ p : Fin s,
      t.succAbove p = if r.succAbove q = t then r else r.succAbove q := by
    intro q
    split_ifs with h
    · exact Fin.exists_succAbove_eq hrt
    · exact Fin.exists_succAbove_eq h
  let g : Fin s → Fin s := fun q ↦ Classical.choose (hmem q)
  have hg_eq : ∀ q : Fin s,
      t.succAbove (g q) = if r.succAbove q = t then r else r.succAbove q :=
    fun q ↦ Classical.choose_spec (hmem q)
  have hg_inj : Function.Injective g := by
    intro q₁ q₂ he
    have := congrArg t.succAbove he
    rw [hg_eq, hg_eq] at this
    by_cases h1 : r.succAbove q₁ = t <;> by_cases h2 : r.succAbove q₂ = t
    · exact Fin.succAbove_right_injective (h1.trans h2.symm)
    · rw [ite_eq_left h1, ite_eq_right h2] at this
      exact absurd this.symm (Fin.succAbove_ne r q₂)
    · rw [ite_eq_right h1, ite_eq_left h2] at this; exact absurd this (Fin.succAbove_ne r q₁)
    · rw [ite_eq_right h1, ite_eq_right h2] at this; exact Fin.succAbove_right_injective this
  let τ : Equiv.Perm (Fin s) := Equiv.ofBijective g (Finite.injective_iff_bijective.mp hg_inj)
  refine ⟨τ, ?_, fun q ↦ (hg_eq q).symm⟩
  cases s with
  | zero =>
    fin_cases r; fin_cases t; exact absurd rfl hrt
  | succ s =>
    let σ₁ : Equiv.Perm (Fin (s + 2)) := Equiv.Perm.decomposeFin'Symm r 1
    let σ₂ : Equiv.Perm (Fin (s + 2)) := Equiv.Perm.decomposeFin'Symm t τ
    have heq : σ₂ = Equiv.swap r t * σ₁ := by
      ext x
      cases x using Fin.cases with
      | zero => simp [σ₁, σ₂]
      | succ q =>
        simp only [σ₁, σ₂, Equiv.Perm.mul_apply, Equiv.Perm.decomposeFin'Symm_succ,
          Equiv.Perm.coe_one, id_eq]
        have hstep : t.succAbove (τ q) = Equiv.swap r t (r.succAbove q) := by
          change t.succAbove (g q) = Equiv.swap r t (r.succAbove q)
          rw [hg_eq q]
          by_cases h : r.succAbove q = t
          · simp [h]
          · rw [ite_eq_right h, Equiv.swap_apply_of_ne_of_ne (Fin.succAbove_ne r q) h]
        exact congrArg Fin.val hstep
    have hs := congrArg (fun σ ↦ (Equiv.Perm.sign σ : ℤ)) heq
    simp only [σ₁, σ₂, Equiv.Perm.sign_mul, Equiv.Perm.sign_swap hrt,
      Equiv.Perm.sign_decomposeFin'Symm, map_one, mul_one, Units.val_mul,
      Units.val_pow_eq_pow_val, Units.val_neg, Units.val_one] at hs
    have hp : ((-1 : ℤ) ^ (t : ℕ)) * ((-1 : ℤ) ^ (t : ℕ)) = 1 := by
      rw [← mul_pow]; norm_num
    have hmul := congrArg (fun z : ℤ ↦ (-1 : ℤ) ^ (t : ℕ) * z) hs
    rw [show (-1 : ℤ) ^ (t : ℕ) * ((-1 : ℤ) ^ (t : ℕ) * (Equiv.Perm.sign τ : ℤ)) =
        (((-1 : ℤ) ^ (t : ℕ)) * ((-1 : ℤ) ^ (t : ℕ))) * (Equiv.Perm.sign τ : ℤ) by ring,
      hp, one_mul] at hmul
    rw [hmul, pow_add]
    ring

private lemma capelli_comm_cancel [DecidableEq ι] [DecidableEq κ] {s : ℕ}
    (a : Fin (s + 1) → ι) (ha : Function.Injective a) (b : Fin (s + 1) → ι)
    (f : MvPolynomial (ι × κ) R) :
    (∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
      ∑ i : Fin s → κ, ∑ k : κ,
        X (a r, k) *
          ((∑ u : Fin s, if a (r.succAbove u) = b 0 ∧ i u = k then
              ∏ p ∈ Finset.univ.erase u,
                (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)
            else 0) * pderivDet (R := R) (b ∘ Fin.succ) i f)) +
    (∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
      if a r = b 0 then
        (s : R) • capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f else 0) = 0 := by
  by_cases hex : ∃ t : Fin (s + 1), a t = b 0
  · obtain ⟨t, ht⟩ := hex
    have huniq : ∀ r : Fin (s + 1), a r = b 0 ↔ r = t :=
      fun r ↦ ⟨fun h ↦ ha (h.trans ht.symm), fun h ↦ h ▸ ht⟩
    have hdelta :
        (∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
          if a r = b 0 then
            (s : R) • capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f else 0) =
        (-1 : R) ^ (t : ℕ) •
          ((s : R) • capelliNormal (a ∘ t.succAbove) (b ∘ Fin.succ) f) := by
      simp [huniq]
    rw [hdelta]
    have hterm : ∀ r : Fin (s + 1),
        (-1 : R) ^ (r : ℕ) •
          ∑ i : Fin s → κ, ∑ k : κ,
            X (a r, k) *
              ((∑ u : Fin s, if a (r.succAbove u) = b 0 ∧ i u = k then
                  ∏ p ∈ Finset.univ.erase u,
                    (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)
                else 0) * pderivDet (R := R) (b ∘ Fin.succ) i f) =
        if r = t then 0 else
          -((-1 : R) ^ (t : ℕ) • capelliNormal (a ∘ t.succAbove) (b ∘ Fin.succ) f) := by
      intro r
      by_cases hrt : r = t
      · subst hrt
        rw [ite_eq_left rfl]
        have hz : ∀ u : Fin s, ¬ a (r.succAbove u) = b 0 :=
          fun u hu ↦ Fin.succAbove_ne r u ((huniq _).mp hu)
        simp [hz]
      · rw [ite_eq_right hrt]
        obtain ⟨u₀, hu₀⟩ := Fin.exists_succAbove_eq (Ne.symm hrt)
        have hcond : ∀ u : Fin s, a (r.succAbove u) = b 0 ↔ u = u₀ := by
          intro u; rw [huniq]
          exact ⟨fun h ↦ Fin.succAbove_right_injective (h.trans hu₀.symm),
            fun h ↦ h ▸ hu₀⟩
        have hcollapse :
            (∑ i : Fin s → κ, ∑ k : κ,
              X (a r, k) *
                ((∑ u : Fin s, if a (r.succAbove u) = b 0 ∧ i u = k then
                    ∏ p ∈ Finset.univ.erase u,
                      (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)
                  else 0) * pderivDet (R := R) (b ∘ Fin.succ) i f)) =
            ∑ i : Fin s → κ,
              (X (a r, i u₀) *
                ∏ p ∈ Finset.univ.erase u₀,
                  (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)) *
                pderivDet (R := R) (b ∘ Fin.succ) i f := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          have hinner : ∀ k : κ,
              (∑ u : Fin s, if a (r.succAbove u) = b 0 ∧ i u = k then
                  ∏ p ∈ Finset.univ.erase u,
                    (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)
                else 0) =
              if i u₀ = k then
                ∏ p ∈ Finset.univ.erase u₀,
                  (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)
              else 0 := fun k ↦ by
            rw [Finset.sum_eq_single u₀]
            · simp [hcond u₀]
            · intro u _ hu; rw [ite_eq_right]; rintro ⟨h1, _⟩; exact hu ((hcond u).mp h1)
            · intro hn; exact absurd (Finset.mem_univ u₀) hn
          simp_rw [hinner]; simp [mul_assoc]
        rw [hcollapse]
        obtain ⟨τ, hτ_sign, hτ_map⟩ := sign_predAbove_perm r t hrt
        have hperm_prod : ∀ (i : Fin s → κ),
            (X (a r, i u₀) *
              ∏ p ∈ Finset.univ.erase u₀,
                (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)) =
            ∏ q : Fin s,
              (X (a (t.succAbove q), (i ∘ τ.symm) q) : MvPolynomial (ι × κ) R) := by
          intro i
          rw [show (∏ q : Fin s,
                (X (a (t.succAbove q), (i ∘ τ.symm) q) : MvPolynomial (ι × κ) R)) =
                ∏ p : Fin s,
                  (X (a (t.succAbove (τ p)), i p) : MvPolynomial (ι × κ) R) from
            (Fintype.prod_equiv τ _ _ fun p ↦ by simp).symm]
          rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ u₀)]
          congr 1
          · rw [← hτ_map u₀, ite_eq_left hu₀]
          · refine Finset.prod_congr rfl fun p hp ↦ ?_
            have hne : r.succAbove p ≠ t := fun h ↦
              Finset.ne_of_mem_erase hp ((hcond p).mp ((huniq _).mpr h))
            rw [← hτ_map p, ite_eq_right hne]
        have hperm_det : ∀ (i : Fin s → κ),
            pderivDet (R := R) (b ∘ Fin.succ) i f =
              (Equiv.Perm.sign τ : ℤ) •
                pderivDet (R := R) (b ∘ Fin.succ) (i ∘ τ.symm) f := by
          intro i
          have := LinearMap.congr_fun
            (pderivDet_perm (R := R) (b ∘ Fin.succ) (i ∘ τ.symm) τ) f
          have hc : (i ∘ τ.symm) ∘ τ = i := funext fun p ↦ by simp
          rw [hc] at this; exact this
        calc (-1 : R) ^ (r : ℕ) • ∑ i : Fin s → κ,
              (X (a r, i u₀) *
                ∏ p ∈ Finset.univ.erase u₀,
                  (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)) *
                pderivDet (R := R) (b ∘ Fin.succ) i f
            = (-1 : R) ^ (r : ℕ) • ∑ i : Fin s → κ,
                (∏ q : Fin s,
                  (X (a (t.succAbove q), (i ∘ τ.symm) q) : MvPolynomial (ι × κ) R)) *
                ((Equiv.Perm.sign τ : ℤ) •
                  pderivDet (R := R) (b ∘ Fin.succ) (i ∘ τ.symm) f) := by
              congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [hperm_prod i, hperm_det i]
          _ = ((-1 : R) ^ (r : ℕ) * (Equiv.Perm.sign τ : R)) •
                ∑ i : Fin s → κ,
                  (∏ q : Fin s,
                    (X (a (t.succAbove q), (i ∘ τ.symm) q) : MvPolynomial (ι × κ) R)) *
                  pderivDet (R := R) (b ∘ Fin.succ) (i ∘ τ.symm) f := by
              rw [Finset.smul_sum, Finset.smul_sum]
              refine Finset.sum_congr rfl fun i _ ↦ ?_
              rw [mul_smul_comm, ← Int.cast_smul_eq_zsmul R, smul_smul]
          _ = -((-1 : R) ^ (t : ℕ) •
                capelliNormal (a ∘ t.succAbove) (b ∘ Fin.succ) f) := by
              have hsignR :
                  (-1 : R) ^ (r : ℕ) * (Equiv.Perm.sign τ : R) =
                    -((-1 : R) ^ (t : ℕ)) := by
                have hcast :
                    (Equiv.Perm.sign τ : R) = -((-1 : R) ^ ((r : ℕ) + (t : ℕ))) := by
                  simpa using congrArg (Int.cast : ℤ → R) hτ_sign
                rw [hcast, pow_add]
                have hr2 : ((-1 : R) ^ (r : ℕ)) * ((-1 : R) ^ (r : ℕ)) = 1 := by
                  rw [← mul_pow]; norm_num
                calc (-1 : R) ^ (r : ℕ) * -((-1 : R) ^ (r : ℕ) * (-1 : R) ^ (t : ℕ))
                    = -(((-1 : R) ^ (r : ℕ) * (-1 : R) ^ (r : ℕ)) *
                        (-1 : R) ^ (t : ℕ)) := by ring
                  _ = -((-1 : R) ^ (t : ℕ)) := by rw [hr2, one_mul]
              rw [hsignR, neg_smul]
              congr 2
              unfold capelliNormal
              simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.coe_lmul_eq_mul,
                LinearMap.mul_apply']
              exact Fintype.sum_equiv (Equiv.arrowCongr τ (Equiv.refl κ)) _ _ fun _ ↦ rfl
    simp_rw [hterm]
    have hcard : (Finset.univ.erase t : Finset (Fin (s + 1))).card = s := by simp
    rw [← Finset.sum_erase_add _ _ (Finset.mem_univ t), ite_eq_left rfl, add_zero]
    rw [Finset.sum_congr rfl fun r hr ↦ ite_eq_right (Finset.ne_of_mem_erase hr)]
    rw [Finset.sum_const, hcard, ← Nat.cast_smul_eq_nsmul R, smul_neg, smul_comm,
      neg_add_cancel]
  · push Not at hex
    simp [hex]

/-- The **Capelli identity**: for any injective row tuple `a` and any column tuple `b`,
the column-determinant Capelli operator equals the normal-ordered differential operator. -/
theorem capelliOp_eq_normal [DecidableEq ι] {s : ℕ} (a : Fin s → ι)
    (ha : Function.Injective a) (b : Fin s → ι) :
    capelliOp (R := R) (κ := κ) a b = capelliNormal a b := by
  classical
  induction s with
  | zero =>
    apply LinearMap.ext; intro f
    simp [capelliOp, capelliNormal, pderivDet, pderivProd]
  | succ s ih =>
    apply LinearMap.ext; intro f
    simp only [capelliOp, LinearMap.sum_apply, LinearMap.smul_apply, LinearMap.comp_apply,
      LinearMap.add_apply]
    have hih : ∀ r : Fin (s + 1),
        capelliOp (R := R) (κ := κ) (a ∘ r.succAbove) (b ∘ Fin.succ) f =
          capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f :=
      fun r ↦ LinearMap.congr_fun
        (ih (a ∘ r.succAbove) (ha.comp Fin.succAbove_right_injective) (b ∘ Fin.succ)) f
    simp_rw [hih]
    have hsplit :
        ∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
          (polarization (a r) (b 0) (capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f) +
            (if a r = b 0 then
              (s : R) • capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f else 0)) =
        (∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
          ∑ i : Fin s → κ, ∑ k : κ,
            X (a r, k) * ((∏ p : Fin s, X (a (r.succAbove p), i p)) *
              pderiv (b 0, k) (pderivDet (R := R) (b ∘ Fin.succ) i f))) +
        (∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
          ∑ i : Fin s → κ, ∑ k : κ,
            X (a r, k) *
              ((∑ u : Fin s, if a (r.succAbove u) = b 0 ∧ i u = k then
                  ∏ p ∈ Finset.univ.erase u,
                    (X (a (r.succAbove p), i p) : MvPolynomial (ι × κ) R)
                else 0) * pderivDet (R := R) (b ∘ Fin.succ) i f)) +
        (∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
          if a r = b 0 then
            (s : R) • capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f else 0) := by
      rw [← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      rw [← smul_add, ← smul_add]
      congr 1
      refine congrArg (· + _) ?_
      have hL : polarization (a r) (b 0) (capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f) =
          ∑ i : Fin s → κ, ∑ k : κ,
            X (a r, k) * pderiv (b 0, k)
              ((∏ p : Fin s, X (a (r.succAbove p), i p)) *
                pderivDet (R := R) (b ∘ Fin.succ) i f) := by
        rw [polarization_apply, capelliNormal]
        simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.coe_lmul_eq_mul,
          LinearMap.mul_apply', map_sum]
        conv_lhs =>
          arg 2; ext k
          rw [Finset.mul_sum]
        exact Finset.sum_comm
      rw [hL, ← Finset.sum_add_distrib]
      exact Finset.sum_congr rfl fun i _ ↦ by
        rw [← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun k _ ↦ by
          rw [pderiv_mul, pderiv_fin_prod]; ring
    have hgoal_eq : ∀ r : Fin (s + 1),
        (if a r = b 0 then
          (s : R) • (LinearMap.id : Module.End R (MvPolynomial (ι × κ) R)) else 0)
          (capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f) =
        if a r = b 0 then
          (s : R) • capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f else 0 := by
      intro r; split_ifs <;> simp
    simp_rw [hgoal_eq]
    change ∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
        (polarization (a r) (b 0) (capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f) +
          if a r = b 0 then
            (s : R) • capelliNormal (a ∘ r.succAbove) (b ∘ Fin.succ) f else 0) = _
    rw [hsplit]
    have hmain :
        (∑ r : Fin (s + 1), (-1 : R) ^ (r : ℕ) •
          ∑ i : Fin s → κ, ∑ k : κ,
            X (a r, k) * ((∏ p : Fin s, X (a (r.succAbove p), i p)) *
              pderiv (b 0, k) (pderivDet (R := R) (b ∘ Fin.succ) i f))) =
        capelliNormal a b f := by
      unfold capelliNormal
      simp only [LinearMap.sum_apply, LinearMap.comp_apply, Algebra.coe_lmul_eq_mul,
        LinearMap.mul_apply']
      conv_rhs =>
        arg 2; ext i
        rw [pderivDet_succ b, LinearMap.sum_apply]
        simp only [LinearMap.smul_apply, LinearMap.comp_apply, Algebra.smul_mul_assoc]
        rw [Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun r _ ↦ ?_
      simp_rw [Finset.smul_sum]
      rw [← Fintype.sum_prod_type']
      refine Fintype.sum_equiv
        ((Equiv.prodComm (Fin s → κ) κ).trans
          (Fin.insertNthEquiv (fun _ : Fin (s + 1) ↦ κ) r))
        _ _ fun ⟨i, k⟩ ↦ ?_
      simp only [Equiv.trans_apply, Equiv.prodComm_apply, Prod.swap_prod_mk,
        Fin.insertNthEquiv_apply]
      have h0 : @Fin.insertNth s (fun _ ↦ κ) r k i r = k := by
        simp [Fin.insertNth_apply_same]
      have hs : (@Fin.insertNth s (fun _ ↦ κ) r k i) ∘ r.succAbove = i :=
        funext fun p ↦ by simp [Fin.insertNth_apply_succAbove]
      rw [h0, hs]
      have hprod :
          ∏ p : Fin (s + 1),
            (X (a p, @Fin.insertNth s (fun _ ↦ κ) r k i p) : MvPolynomial (ι × κ) R) =
          X (a r, k) * ∏ p : Fin s, X (a (r.succAbove p), i p) := by
        rw [Fin.prod_univ_succAbove _ r, h0]
        congr 1
        refine Finset.prod_congr rfl fun p _ ↦ by simp
      rw [hprod, ← mul_assoc, mul_smul_comm]
      simp only [mul_assoc]
      rfl
    rw [hmain, add_assoc, capelli_comm_cancel a ha b f, add_zero]

/-- The column-determinant Capelli operator vanishes whenever `Fintype.card κ < s`. -/
theorem capelliOp_eq_zero_of_card_lt [DecidableEq ι] {s : ℕ} (hs : Fintype.card κ < s)
    (a : Fin s → ι) (ha : Function.Injective a) (b : Fin s → ι) :
    capelliOp (R := R) (κ := κ) a b = 0 := by
  rw [capelliOp_eq_normal a ha b, capelliNormal_eq_zero hs]

end Capelli

end MvPolynomial
